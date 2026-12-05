import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1
import Mathlib

/- Inlined reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H3.R1 -/

/- Separate the two support sizes, and use divisibility by eleven at support ten. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 10 → ¬ 11 ∣ n → n.Pseudoperfect

def H2 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 10 → 11 ∣ n → n.Pseudoperfect

def H3 : Prop :=
  ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    ¬ 3 ∣ n → n.primeFactors.card = 11 → n.Pseudoperfect

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1.H3 := by
  intro hnotEleven hEleven h11 n hn ho ha hp h3 hlo hhi
  by_cases hten : n.primeFactors.card = 10
  · by_cases h11d : 11 ∣ n
    · exact hEleven n hn ho ha hp h3 hten h11d
    · exact hnotEleven n hn ho ha hp h3 hten h11d
  · exact h11 n hn ho ha hp h3 (by omega)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1


/- Inlined Child 1: OddWeird10No11 -/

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

lemma step_H1 :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OddWeird10No11.odd_weird_ten_no11



/- Inlined Child 2: OddWeird10With11 -/

/- Ten-prime odd primitive abundant numbers below 10^21 divisible by 11 are pseudoperfect. -/

namespace OddWeird10With11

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


def LIMIT : ℕ := 10 ^ 21

def primes15 : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

def primes10_ge7 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

def primes9_ge11 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41]

def isComp (k : ℕ) : Bool :=
  (decide (2 < k) && k % 2 == 0) ||
  (decide (3 < k) && k % 3 == 0) ||
  (decide (5 < k) && k % 5 == 0) ||
  (decide (7 < k) && k % 7 == 0) ||
  (decide (11 < k) && k % 11 == 0) ||
  (decide (13 < k) && k % 13 == 0) ||
  (decide (17 < k) && k % 17 == 0) ||
  (decide (19 < k) && k % 19 == 0)

lemma not_prime_of_isComp {k : ℕ} (h : isComp k = true) : ¬ k.Prime := by
  intro hp
  have hdvd_not : ∀ d, 2 ≤ d → d < k → k % d = 0 → False := by
    intro d hd2 hdk hmod
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  simp only [isComp, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (((((((⟨h2, m2⟩ | ⟨h3, m3⟩) | ⟨h5, m5⟩) | ⟨h7, m7⟩) | ⟨h11, m11⟩) | ⟨h13, m13⟩) | ⟨h17, m17⟩) | ⟨h19, m19⟩)
  · exact hdvd_not 2 (by omega) h2 m2
  · exact hdvd_not 3 (by omega) h3 m3
  · exact hdvd_not 5 (by omega) h5 m5
  · exact hdvd_not 7 (by omega) h7 m7
  · exact hdvd_not 11 (by omega) h11 m11
  · exact hdvd_not 13 (by omega) h13 m13
  · exact hdvd_not 17 (by omega) h17 m17
  · exact hdvd_not 19 (by omega) h19 m19

def allCompBetween (a b : ℕ) : Bool :=
  (List.range' (a + 1) (b - a - 1)).all isComp

def chainOk : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && allCompBetween a b && chainOk (b :: rest)

theorem primes15_chainOk : chainOk primes15 = true := by decide
theorem primes15_ge_two : ∀ q ∈ primes15, 2 ≤ q := by decide
theorem primes10_ge7_chainOk : chainOk primes10_ge7 = true := by decide
theorem primes10_ge7_ge_two : ∀ q ∈ primes10_ge7, 2 ≤ q := by decide
theorem primes9_ge11_chainOk : chainOk primes9_ge11 = true := by decide
theorem primes9_ge11_ge_two : ∀ q ∈ primes9_ge11, 2 ≤ q := by decide

lemma allCompBetween_spec {a b p : ℕ} (h : allCompBetween a b = true)
    (hp : p.Prime) (hgt : a < p) : b ≤ p := by
  by_contra hlt
  have hlt' : p < b := Nat.lt_of_not_ge hlt
  have hmem : p ∈ List.range' (a + 1) (b - a - 1) := by
    rw [List.mem_range']
    refine ⟨p - (a + 1), by omega, by omega⟩
  have hnp := (List.all_eq_true.mp h) p hmem
  exact not_prime_of_isComp hnp hp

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
        have hlt : p < p2 := (List.pairwise_cons.mp hpw).1 p2 (by simp)
        have hq2p2 : q2 ≤ p2 := allCompBetween_spec hch.1.2 (hpr p2 (by simp)) (lt_of_le_of_lt hqp hlt)
        exact forall2_ge_of_chainOk hch.2 (List.pairwise_cons.mp hpw).2
          (fun x hx => hpr x (by simp [hx])) (by simp at hlen ⊢; omega)
          (fun a b ha hb => by simp at ha hb; subst ha; subst hb; exact hq2p2)

lemma prod_le_of_forall2 : ∀ {bs as : List ℕ},
    List.Forall₂ (· ≤ ·) bs as → bs.prod ≤ as.prod
  | [], [], _ => le_refl 1
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | b :: bs, a :: as, List.Forall₂.cons hba hrest => by
    simp only [List.prod_cons]
    exact Nat.mul_le_mul hba (prod_le_of_forall2 hrest)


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

def enumPrefixes6 (rem : ℕ) (qs acc : List ℕ) (num den : ℕ) : Option (List (List ℕ)) :=
  match rem, qs with
  | 0, _ => some [acc.reverse]
  | _ + 1, [] => none
  | r + 1, q :: qs' =>
    if (q :: qs').length < r + 5 then none
    else if num * tailNum (q :: qs') (r + 5) ≤ den * tailDen (q :: qs') (r + 5) then
      some []
    else
      match enumPrefixes6 r qs' (q :: acc) (num * q) (den * (q - 1)),
            enumPrefixes6 (r + 1) qs' acc num den with
      | some l1, some l2 => some (l1 ++ l2)
      | _, _ => none

def validPrefixes6 : List (List ℕ) :=
  (enumPrefixes6 3 primes15 [11, 7, 5] (5 * 7 * 11) (2 * 4 * 6 * 10)).getD []

theorem enumPrefixes6_isSome :
    (enumPrefixes6 3 primes15 [11, 7, 5] (5 * 7 * 11) (2 * 4 * 6 * 10)).isSome = true := by decide

theorem validPrefixes6_eq :
    enumPrefixes6 3 primes15 [11, 7, 5] (5 * 7 * 11) (2 * 4 * 6 * 10) = some validPrefixes6 := by
  unfold validPrefixes6
  have h := enumPrefixes6_isSome
  cases hEq : enumPrefixes6 3 primes15 [11, 7, 5] (5 * 7 * 11) (2 * 4 * 6 * 10) with
  | none => simp [hEq] at h
  | some xs => rfl

lemma enumPrefixes6_sound : ∀ {qs : List ℕ} {rem : ℕ} {acc ps : List ℕ} {num den : ℕ}
    {res : List (List ℕ)},
    enumPrefixes6 rem qs acc num den = some res →
    chainOk qs = true →
    (∀ q ∈ qs, 2 ≤ q) →
    ps.length = rem + 4 →
    ps.Pairwise (· < ·) →
    (∀ p ∈ ps, p.Prime) →
    (∀ q p, qs.head? = some q → ps.head? = some p → q ≤ p) →
    den * (ps.map (· - 1)).prod < num * ps.prod →
    ∃ P6, P6 ∈ res ∧ (acc.reverse ++ ps).take (acc.length + rem) = P6 := by
  intro qs
  induction qs with
  | nil =>
    intro rem acc ps num den res henum _ _ _ _ _ _ _
    cases rem with
    | zero =>
      simp only [enumPrefixes6, Option.some.injEq] at henum
      subst henum
      refine ⟨acc.reverse, by simp, ?_⟩
      simp [List.take_append_of_le_length]
    | succ r => simp [enumPrefixes6] at henum
  | cons q qs' ih =>
    intro rem acc ps num den res henum hch hq2 hlen hpw hpr hhd hineq
    cases rem with
    | zero =>
      simp only [enumPrefixes6, Option.some.injEq] at henum
      subst henum
      refine ⟨acc.reverse, by simp, ?_⟩
      simp [List.take_append_of_le_length]
    | succ r =>
      unfold enumPrefixes6 at henum
      by_cases hshort : (q :: qs').length < r + 5
      · simp only [List.length_cons] at hshort
        simp [show qs'.length + 1 < r + 5 by omega] at henum
      · rw [if_neg hshort] at henum
        by_cases hprune : num * tailNum (q :: qs') (r + 5) ≤ den * tailDen (q :: qs') (r + 5)
        · exfalso
          have hlen_le : ps.length ≤ (q :: qs').length := by omega
          have hf2 := forall2_ge_of_chainOk hch hpw hpr hlen_le hhd
          have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => hq2 x (List.mem_of_mem_take hx))
          rw [hlen] at hpp
          have hden_pos : 0 < tailDen (q :: qs') (r + 5) := by
            unfold tailDen
            apply List.prod_pos
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have hy2 := hq2 y (List.mem_of_mem_take hy)
            omega
          have hmul2 : num * ps.prod * tailDen (q :: qs') (r + 5) ≤
              num * (ps.map (· - 1)).prod * tailNum (q :: qs') (r + 5) := by
            calc num * ps.prod * tailDen (q :: qs') (r + 5)
                = num * (ps.prod * tailDen (q :: qs') (r + 5)) := by ring
              _ ≤ num * ((ps.map (· - 1)).prod * tailNum (q :: qs') (r + 5)) :=
                  Nat.mul_le_mul_left num hpp
              _ = num * (ps.map (· - 1)).prod * tailNum (q :: qs') (r + 5) := by ring
          have hmul3 : num * (ps.map (· - 1)).prod * tailNum (q :: qs') (r + 5) ≤
              den * (ps.map (· - 1)).prod * tailDen (q :: qs') (r + 5) := by
            calc num * (ps.map (· - 1)).prod * tailNum (q :: qs') (r + 5)
                = (ps.map (· - 1)).prod * (num * tailNum (q :: qs') (r + 5)) := by ring
              _ ≤ (ps.map (· - 1)).prod * (den * tailDen (q :: qs') (r + 5)) :=
                  Nat.mul_le_mul_left _ hprune
              _ = den * (ps.map (· - 1)).prod * tailDen (q :: qs') (r + 5) := by ring
          have hmul4 : den * (ps.map (· - 1)).prod * tailDen (q :: qs') (r + 5) <
              num * ps.prod * tailDen (q :: qs') (r + 5) :=
            Nat.mul_lt_mul_of_pos_right hineq hden_pos
          omega
        · rw [if_neg hprune] at henum
          cases h1 : enumPrefixes6 r qs' (q :: acc) (num * q) (den * (q - 1)) with
          | none => simp [h1] at henum
          | some l1 =>
            cases h2 : enumPrefixes6 (r + 1) qs' acc num den with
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
                        simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
                        exact allCompBetween_spec hch.1.2 (hpr p2 (by simp))
                          ((List.pairwise_cons.mp hpw).1 p2 (by simp))
                  have hineq' : (den * (q - 1)) * (ps'.map (· - 1)).prod <
                      (num * q) * ps'.prod := by
                    simp only [List.map_cons, List.prod_cons] at hineq
                    linarith
                  obtain ⟨P6, hmem1, heq⟩ :=
                    ih h1 hch' hq2' (by simp at hlen; omega)
                      (List.pairwise_cons.mp hpw).2 (fun x hx => hpr x (by simp [hx])) hhd' hineq'
                  refine ⟨P6, List.mem_append_left _ hmem1, ?_⟩
                  have hlen_eq : (q :: acc).length + r = acc.length + (r + 1) := by simp; omega
                  rw [hlen_eq] at heq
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
                  obtain ⟨P6, hmem2, heq⟩ :=
                    ih h2 hch' hq2' hlen hpw hpr hhd' hineq
                  exact ⟨P6, List.mem_append_right _ hmem2, heq⟩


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


theorem classify_support_ten_with11 {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (h3 : ¬ 3 ∣ n) (hcard : n.primeFactors.card = 10) (h11 : 11 ∣ n) :
    ∃ P6 p6 p7 p8 q, P6 ∈ validPrefixes6 ∧
      n.primeFactors.sort (· ≤ ·) = P6 ++ [p6, p7, p8, q] ∧
      (∀ p ∈ n.primeFactors.sort (· ≤ ·), p.Prime) ∧
      (n.primeFactors.sort (· ≤ ·)).Pairwise (· < ·) ∧
      5 ∣ n ∧ 7 ∣ n := by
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
  have hprod_lt : 2 * (∏ p ∈ n.primeFactors, (p - 1)) < ∏ p ∈ n.primeFactors, p := by
    have h1 : 2 * n * ∏ p ∈ n.primeFactors, (p - 1) < n * ∏ p ∈ n.primeFactors, p := by
      calc 2 * n * ∏ p ∈ n.primeFactors, (p - 1)
          < sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) :=
            Nat.mul_lt_mul_of_pos_right hsig (Finset.prod_pos fun p hp => by
              have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
        _ < n * ∏ p ∈ n.primeFactors, p := hlt
    exact (Nat.mul_lt_mul_left (by omega : 0 < n)).mp (by linarith)
  obtain ⟨hpw, hpr, hlen, hprod, hpred⟩ := @sort_primeFactors_spec n
  set ps := n.primeFactors.sort (· ≤ ·)
  rw [← hprod, ← hpred] at hprod_lt
  have hlen10 : ps.length = 10 := by rw [hlen, hcard]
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
  have h5_mem : 5 ∈ ps := by
    by_contra h5not
    have hge7 : ∀ p ∈ ps, 7 ≤ p := by
      intro p hp
      have h5p := hge5 p hp
      have hne5 : p ≠ 5 := fun h => h5not (h ▸ hp)
      have hpp := hpr p hp
      by_contra hlt7
      interval_cases p
      · exact hne5 rfl
      · exact absurd hpp (by decide)
    have hf2 := forall2_ge_of_chainOk primes10_ge7_chainOk hpw hpr (by simp [primes10_ge7, hlen10])
      (fun q p hq hp => by simp [primes10_ge7] at hq; subst hq; exact hge7 p (List.mem_of_head? hp))
    have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => primes10_ge7_ge_two x (List.mem_of_mem_take hx))
    rw [hlen10] at hpp
    have htake : primes10_ge7.take 10 = primes10_ge7 := by decide
    rw [htake] at hpp
    have hnum_lt : primes10_ge7.prod ≤ 2 * (primes10_ge7.map (· - 1)).prod := by decide
    have hden_pos : 0 < (primes10_ge7.map (· - 1)).prod := by decide
    have hmul_lt : 2 * (ps.map (· - 1)).prod * (primes10_ge7.map (· - 1)).prod <
        ps.prod * (primes10_ge7.map (· - 1)).prod :=
      Nat.mul_lt_mul_of_pos_right hprod_lt hden_pos
    have hmul_le : (ps.map (· - 1)).prod * primes10_ge7.prod ≤
        2 * (ps.map (· - 1)).prod * (primes10_ge7.map (· - 1)).prod := by
      calc (ps.map (· - 1)).prod * primes10_ge7.prod
          ≤ (ps.map (· - 1)).prod * (2 * (primes10_ge7.map (· - 1)).prod) :=
            Nat.mul_le_mul_left _ hnum_lt
        _ = 2 * (ps.map (· - 1)).prod * (primes10_ge7.map (· - 1)).prod := by ring
    omega
  have h7_mem : 7 ∈ ps := by
    by_contra h7not
    cases hps : ps with
    | nil => simp [hps] at hlen10
    | cons p0 rest =>
      have hp0_eq5 : p0 = 5 := by
        have hp0_ge5 := hge5 p0 (by simp [hps])
        have h5_in : 5 = p0 ∨ 5 ∈ rest := by simpa [hps] using h5_mem
        rcases h5_in with h | h
        · exact h.symm
        · have := (List.pairwise_cons.mp (hps ▸ hpw)).1 5 h
          omega
      subst hp0_eq5
      have hrest_ge11 : ∀ p ∈ rest, 11 ≤ p := by
        intro p hp
        have hgt5 : 5 < p := (List.pairwise_cons.mp (hps ▸ hpw)).1 p hp
        have hne7 : p ≠ 7 := fun h => h7not (by rw [hps]; simp [h ▸ hp])
        have hpp := hpr p (by rw [hps]; simp [hp])
        by_contra hlt11
        interval_cases p <;> first | exact hne7 rfl | exact absurd hpp (by decide)
      have hrest_len : rest.length = 9 := by simp [hps] at hlen10; omega
      have hf2 := forall2_ge_of_chainOk primes9_ge11_chainOk
        (List.pairwise_cons.mp (hps ▸ hpw)).2
        (fun x hx => hpr x (by rw [hps]; simp [hx]))
        (by simp [primes9_ge11, hrest_len])
        (fun q p hq hp => by simp [primes9_ge11] at hq; subst hq; exact hrest_ge11 p (List.mem_of_head? hp))
      have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => primes9_ge11_ge_two x (List.mem_of_mem_take hx))
      rw [hrest_len] at hpp
      have htake : primes9_ge11.take 9 = primes9_ge11 := by decide
      rw [htake] at hpp
      have hnum_lt : 5 * primes9_ge11.prod ≤ 2 * 4 * (primes9_ge11.map (· - 1)).prod := by decide
      have hden_pos : 0 < (primes9_ge11.map (· - 1)).prod := by decide
      rw [hps] at hprod_lt
      simp only [List.map_cons, List.prod_cons] at hprod_lt
      have hmul_lt : 2 * (4 * (rest.map (· - 1)).prod) * (primes9_ge11.map (· - 1)).prod <
          5 * rest.prod * (primes9_ge11.map (· - 1)).prod :=
        Nat.mul_lt_mul_of_pos_right hprod_lt hden_pos
      have hmul_le : 5 * rest.prod * (primes9_ge11.map (· - 1)).prod ≤
          2 * (4 * (rest.map (· - 1)).prod) * (primes9_ge11.map (· - 1)).prod := by
        calc 5 * rest.prod * (primes9_ge11.map (· - 1)).prod
            = 5 * (rest.prod * (primes9_ge11.map (· - 1)).prod) := by ring
          _ ≤ 5 * ((rest.map (· - 1)).prod * primes9_ge11.prod) := Nat.mul_le_mul_left 5 hpp
          _ = (rest.map (· - 1)).prod * (5 * primes9_ge11.prod) := by ring
          _ ≤ (rest.map (· - 1)).prod * (2 * 4 * (primes9_ge11.map (· - 1)).prod) :=
              Nat.mul_le_mul_left _ hnum_lt
          _ = 2 * (4 * (rest.map (· - 1)).prod) * (primes9_ge11.map (· - 1)).prod := by ring
      omega
  have h11_mem : 11 ∈ ps :=
    (Finset.mem_sort (· ≤ ·)).mpr (Nat.mem_primeFactors.mpr ⟨by decide, h11, hn0⟩)
  have h5_dvd : 5 ∣ n := Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp h5_mem)
  have h7_dvd : 7 ∣ n := Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp h7_mem)
  -- ps starts with 5 :: 7 :: 11 :: rest
  rcases ps_eq : ps with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [ps_eq] at hlen10
  · simp [ps_eq] at hlen10
  · simp [ps_eq] at hlen10
  · have ha : a = 5 := by
      have ha5 := hge5 a (by rw [ps_eq]; simp)
      have h5in : 5 = a ∨ 5 = b ∨ 5 = c ∨ 5 ∈ rest := by simpa [ps_eq] using h5_mem
      have hpw' := ps_eq ▸ hpw
      rcases h5in with h | h | h | h
      · exact h.symm
      · have := (List.pairwise_cons.mp hpw').1 b (by simp); omega
      · have := (List.pairwise_cons.mp hpw').1 c (by simp); omega
      · have := (List.pairwise_cons.mp hpw').1 5 (by simp [h]); omega
    subst ha
    have hb : b = 7 := by
      have hpw' := ps_eq ▸ hpw
      have hab : 5 < b := (List.pairwise_cons.mp hpw').1 b (by simp)
      have hbp := hpr b (by rw [ps_eq]; simp)
      have hb7 : 7 ≤ b := by
        by_contra hlt7; interval_cases b; exact absurd hbp (by decide)
      have h7in : 7 = 5 ∨ 7 = b ∨ 7 = c ∨ 7 ∈ rest := by simpa [ps_eq] using h7_mem
      have hpw2 := (List.pairwise_cons.mp hpw').2
      rcases h7in with h | h | h | h
      · omega
      · exact h.symm
      · have := (List.pairwise_cons.mp hpw2).1 c (by simp); omega
      · have := (List.pairwise_cons.mp hpw2).1 7 (by simp [h]); omega
    subst hb
    have hc : c = 11 := by
      have hpw' := ps_eq ▸ hpw
      have hpw2 := (List.pairwise_cons.mp hpw').2
      have hbc : 7 < c := (List.pairwise_cons.mp hpw2).1 c (by simp)
      have hcp := hpr c (by rw [ps_eq]; simp)
      have hc11 : 11 ≤ c := by
        by_contra hlt11; interval_cases c <;> exact absurd hcp (by decide)
      have h11in : 11 = 5 ∨ 11 = 7 ∨ 11 = c ∨ 11 ∈ rest := by simpa [ps_eq] using h11_mem
      have hpw3 := (List.pairwise_cons.mp hpw2).2
      rcases h11in with h | h | h | h
      · omega
      · omega
      · exact h.symm
      · have := (List.pairwise_cons.mp hpw3).1 11 (by simp [h]); omega
    subst hc
    have hrest_len : rest.length = 7 := by simp [ps_eq] at hlen10; omega
    have hpw' := ps_eq ▸ hpw
    have hpw_rest : rest.Pairwise (· < ·) :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw').2).2).2
    have hpr_rest : ∀ p ∈ rest, p.Prime := fun p hp => hpr p (by rw [ps_eq]; simp [hp])
    have hrest_ge13 : ∀ p ∈ rest, 13 ≤ p := by
      intro p hp
      have hgt11 : 11 < p := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw').2).2).1 p hp
      have hpp := hpr_rest p hp
      by_contra hlt13
      interval_cases p
      exact absurd hpp (by decide)
    have hineq : (2 * 4 * 6 * 10) * (rest.map (· - 1)).prod < (5 * 7 * 11) * rest.prod := by
      rw [ps_eq] at hprod_lt
      simp only [List.map_cons, List.prod_cons] at hprod_lt
      linarith
    obtain ⟨P6, hP6mem, hP6eq⟩ :=
      enumPrefixes6_sound validPrefixes6_eq primes15_chainOk primes15_ge_two
        (by omega) hpw_rest hpr_rest
        (fun q p hq hp => by simp [primes15] at hq; subst hq; exact hrest_ge13 p (List.mem_of_head? hp))
        hineq
    have hps_eq_app : ([11, 7, 5] : List ℕ).reverse ++ rest = ps := by
      rw [ps_eq]; rfl
    rw [hps_eq_app] at hP6eq
    have hlen_take : ([11, 7, 5] : List ℕ).length + 3 = 6 := by rfl
    rw [hlen_take] at hP6eq
    have hdrop_len : (ps.drop 6).length = 4 := by simp [hlen10]
    rcases hd_eq : ps.drop 6 with _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨q, extra⟩⟩⟩⟩
    · simp [hd_eq] at hdrop_len
    · simp [hd_eq] at hdrop_len
    · simp [hd_eq] at hdrop_len
    · simp [hd_eq] at hdrop_len
    · have hextra : extra = [] := by
        rw [hd_eq] at hdrop_len
        simp only [List.length_cons] at hdrop_len
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hextra
      have hsplit : ps = P6 ++ [p6, p7, p8, q] := by
        rw [← List.take_append_drop 6 ps, hP6eq, hd_eq]
      exact ⟨P6, p6, p7, p8, q, hP6mem, by rwa [← ps_eq], by rwa [← ps_eq], by rwa [← ps_eq], h5_dvd, h7_dvd⟩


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
  u_ge : 1616615 ≤ u
  C_le : C ≤ 58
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
    (hu_ge : 1616615 ≤ ps.prod) (hC_le : C ≤ 58)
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



def coreSpecs : List (List ℕ × ℕ × List ℕ) := [
  ([5, 7, 11, 13, 17, 19], 16, [2, 10]),
  ([5, 7, 11, 13, 17, 23], 51, [2, 10, 50]),
  ([5, 7, 11, 13, 17, 29], 45, [2, 10]),
  ([5, 7, 11, 13, 17, 31], 28, [2, 10]),
  ([5, 7, 11, 13, 17, 37], 40, [2, 10]),
  ([5, 7, 11, 13, 17, 41], 51, [2, 10, 50]),
  ([5, 7, 11, 13, 17, 43], 46, [2, 10]),
  ([5, 7, 11, 13, 17, 47], 51, [2, 10, 50]),
  ([5, 7, 11, 13, 17, 53], 51, [2, 10, 50]),
  ([5, 7, 11, 13, 19, 23], 58, [2, 10, 22]),
  ([5, 7, 11, 13, 19, 29], 58, [2, 10, 22]),
  ([5, 7, 11, 13, 19, 31], 35, [2, 10, 22, 34]),
  ([5, 7, 11, 13, 19, 37], 35, [2, 10, 22, 34]),
  ([5, 7, 11, 13, 19, 41], 35, [2, 10, 22, 34]),
  ([5, 7, 11, 13, 19, 43], 35, [2, 10, 22, 34]),
  ([5, 7, 11, 13, 19, 47], 58, [2, 10, 22, 34]),
  ([5, 7, 11, 13, 23, 29], 39, [2, 10, 22, 38]),
  ([5, 7, 11, 13, 23, 31], 34, [2, 10, 22]),
  ([5, 7, 11, 13, 23, 37], 34, [2, 10, 22]),
  ([5, 7, 11, 13, 23, 41], 51, [2, 10, 22, 38, 50]),
  ([5, 7, 11, 13, 23, 43], 46, [2, 10, 22, 38]),
  ([5, 7, 11, 13, 29, 31], 34, [2, 10, 22]),
  ([5, 7, 11, 13, 29, 37], 40, [2, 10, 22]),
  ([5, 7, 11, 13, 29, 41], 45, [2, 10, 22, 38]),
  ([5, 7, 11, 13, 31, 37], 35, [2, 10, 22, 34]),
  ([5, 7, 11, 17, 19, 23], 22, [2, 10, 14]),
  ([5, 7, 11, 17, 19, 29], 51, [2, 10, 14, 50]),
  ([5, 7, 11, 17, 19, 31], 46, [2, 10, 14]),
  ([5, 7, 11, 17, 19, 37], 40, [2, 10, 14]),
  ([5, 7, 11, 17, 19, 41], 51, [2, 10, 14, 50]),
  ([5, 7, 11, 17, 23, 29], 51, [2, 10, 14, 26, 38, 50]),
  ([5, 7, 11, 17, 23, 31], 28, [2, 10, 14, 26]),
  ([5, 7, 11, 17, 23, 37], 33, [2, 10, 14, 26]),
  ([5, 7, 11, 17, 29, 31], 28, [2, 10, 14, 26]),
  ([5, 7, 11, 19, 23, 29], 45, [2, 10, 14, 22]),
  ([5, 7, 11, 19, 23, 31], 46, [2, 10, 14, 22])
]

def coreSpecMetaOk (s : List ℕ × ℕ × List ℕ) : Bool :=
  decide (1616615 ≤ s.1.prod) &&
  decide (s.2.1 ≤ 58) &&
  s.1.all (fun p => decide (5 ≤ p && p ≤ 53)) &&
  s.2.2.all (fun E => [2, 10, 14, 22, 26, 34, 38, 50].contains E) &&
  checkCore s.1 s.2.1 s.2.2

theorem coreSpecs_allOk : coreSpecs.all coreSpecMetaOk = true := by decide

theorem validPrefixes6_in_coreSpecs :
    validPrefixes6.all (fun P6 => coreSpecs.any (fun s => s.1 == P6)) = true := by decide


def GapUpTo (n G : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ G + ∑ x ∈ n.properDivisors.filter (· < d), x

lemma gapUpTo_four {u a C : ℕ} (hu : 1616615 ≤ u) (hC : C ≤ 58)
    (hua : u ∣ a) (ha_pos : 0 < a) (hodd : Odd a) (h3 : ¬ 3 ∣ a)
    (hgap_u : ∀ d ≤ C, d ≤ 4 + ∑ x ∈ u.properDivisors.filter (· < d), x)
    (hs : 3 * a ≤ 5 * (∑ d ∈ a.properDivisors, d))
    (hcov : Covered a.properDivisors C ((∑ d ∈ a.properDivisors, d) - C)) :
    GapUpTo a 4 := by
  intro d hd
  set s := ∑ x ∈ a.properDivisors, x
  have ha_ge : 1616615 ≤ a := le_trans hu (Nat.le_of_dvd ha_pos hua)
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
    (hm : 0 < m) (hprimes : ∀ q, q.Prime → q ∣ m → 5 ≤ q ∧ q ≤ 53) :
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
      have ⟨hq5, hq53⟩ := hprimes q hq hqm
      have hprimes_k : ∀ p, p.Prime → p ∣ k → 5 ≤ p ∧ p ≤ 53 :=
        fun p hp hpk => hprimes p hp (hqk_eq ▸ dvd_mul_of_dvd_right hpk q)
      obtain ⟨hs_a, hcov_a⟩ := ih k hk_lt hk hprimes_k
      set a := u * k
      have ha_pos : 0 < a := Nat.mul_pos (by have := hc.u_ge; omega) hk
      have ha_ge : 1616615 ≤ a := le_trans hc.u_ge (Nat.le_mul_of_pos_right u hk)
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
        have hord_u_ge : 1616615 ≤ q * ordCompl[q] u := by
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
          calc 1616615 ≤ u := this
            _ = q ^ u.factorization q * ordCompl[q] u := hproj
            _ ≤ q * ordCompl[q] u := Nat.mul_le_mul_right _ hle_q
        have hord_le : ordCompl[q] u ≤ ordCompl[q] a := Nat.le_of_dvd hord_pos hord_dvd
        have hC := hc.C_le
        nlinarith
      · apply cover_mul_fresh_prime ha_pos hq hqa hgap hcov_a
        · have hC := hc.C_le; omega
        · have hC := hc.C_le; nlinarith



theorem cover_mul_prime_pow {u v p e C : ℕ} {bad : List ℕ}
    (hc : CoreCert u C bad) (huv : u ∣ v)
    (hv_odd : Odd v) (hv3 : ¬ 3 ∣ v)
    (hp : p.Prime) (hpv : ¬ p ∣ v) (hp5 : 5 ≤ p) (he : 1 ≤ e)
    (hp_bound : 20 * p + 10 * C ≤ 3 * v)
    (hs_v : 3 * v ≤ 5 * (∑ d ∈ v.properDivisors, d))
    (hcov_v : Covered v.properDivisors C ((∑ d ∈ v.properDivisors, d) - C)) :
    3 * (v * p ^ e) ≤ 5 * (∑ d ∈ (v * p ^ e).properDivisors, d) ∧
    Covered (v * p ^ e).properDivisors C ((∑ d ∈ (v * p ^ e).properDivisors, d) - C) := by
  have hp_odd : Odd p := by
    rw [Nat.odd_iff]
    by_contra h2
    have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
    omega
  have hp3 : ¬ 3 ∣ p := fun h3p => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
    omega
  have hv_ge : 1616615 ≤ v := le_trans hc.u_ge (Nat.le_of_dvd (by omega) huv)
  have hbase : 3 * (v * p) ≤ 5 * (∑ d ∈ (v * p).properDivisors, d) ∧
      Covered (v * p).properDivisors C ((∑ d ∈ (v * p).properDivisors, d) - C) := by
    have hv_pos : 0 < v := by omega
    have hgap : GapUpTo v 4 :=
      gapUpTo_four hc.u_ge hc.C_le huv hv_pos hv_odd hv3 hc.gap4_small hs_v hcov_v
    have hs_vp : 3 * (v * p) ≤ 5 * ∑ d ∈ (v * p).properDivisors, d := by
      have hge := properDivisors_sum_mul_prime_ge (a := v) hp
      calc 3 * (v * p) = p * (3 * v) := by ring
        _ ≤ p * (5 * ∑ d ∈ v.properDivisors, d) := Nat.mul_le_mul_left p hs_v
        _ = 5 * (p * ∑ d ∈ v.properDivisors, d) := by ring
        _ ≤ 5 * ∑ d ∈ (v * p).properDivisors, d := Nat.mul_le_mul_left 5 hge
    refine ⟨hs_vp, cover_mul_fresh_prime hv_pos hp hpv hgap hcov_v ?_ ?_⟩
    · have := hc.C_le; omega
    · have := hc.C_le; nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  clear he
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    obtain ⟨hs_k, hcov_k⟩ := ih
    set a := v * p ^ (k + 1)
    have ha_pos : 0 < a := Nat.mul_pos (by omega) (pow_pos hp.pos _)
    have ha_odd : Odd a := hv_odd.mul (hp_odd.pow)
    have ha3 : ¬ 3 ∣ a := by
      intro h3a
      rcases Nat.prime_three.dvd_mul.mp h3a with h | h
      · exact hv3 h
      · exact hp3 (Nat.prime_three.dvd_of_dvd_pow h)
    have hgap : GapUpTo a 4 :=
      gapUpTo_four hc.u_ge hc.C_le (huv.trans (dvd_mul_right v _)) ha_pos ha_odd ha3 hc.gap4_small hs_k hcov_k
    have hpa : p ∣ a := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) v
    have ha_next : v * p ^ (k + 1 + 1) = a * p := by
      dsimp only [a]; rw [pow_succ]; ring
    rw [ha_next]
    have hs_ap : 3 * (a * p) ≤ 5 * ∑ d ∈ (a * p).properDivisors, d := by
      have hge := properDivisors_sum_mul_prime_ge (a := a) hp
      calc 3 * (a * p) = p * (3 * a) := by ring
        _ ≤ p * (5 * ∑ d ∈ a.properDivisors, d) := Nat.mul_le_mul_left p hs_k
        _ = 5 * (p * ∑ d ∈ a.properDivisors, d) := by ring
        _ ≤ 5 * ∑ d ∈ (a * p).properDivisors, d := Nat.mul_le_mul_left 5 hge
    refine ⟨hs_ap, cover_raise_existing_prime ha_pos hp hpa hgap hcov_k ?_⟩
    have hv_dvd_ord : v ∣ ordCompl[p] a := by
      have h1 : v ∣ a := dvd_mul_right v _
      have hcop : Nat.Coprime v (p ^ a.factorization p) :=
        ((hp.coprime_iff_not_dvd.mpr hpv).symm).pow_right _
      rw [← Nat.ordProj_mul_ordCompl_eq_self a p] at h1
      exact hcop.dvd_of_dvd_mul_left h1
    have hord_pos : 0 < ordCompl[p] a :=
      Nat.pos_of_ne_zero (Nat.ordCompl_pos p ha_pos.ne').ne'
    have hself_le : ordCompl[p] a ≤ ∑ d ∈ (ordCompl[p] a).divisors, d :=
      Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors_self _ hord_pos.ne')
    have hv_le_ord : v ≤ ordCompl[p] a := Nat.le_of_dvd hord_pos hv_dvd_ord
    have := hc.C_le
    omega


lemma smooth_prefix_divisor {r M : ℕ} (hr : 0 < r) (hM : 1 ≤ M)
    (hprimes : ∀ p, p.Prime → p ∣ r → p ≤ 963020) :
    ∃ r', r' ∣ r ∧ r' ≤ M ∧ (r' = r ∨ M < 963020 * r') := by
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
      have hp963020 : p ≤ 963020 := hprimes p hp hpr
      obtain ⟨r', hr'k, hr'le, hor⟩ :=
        ih k hk_lt hk (fun q hq hqk => hprimes q hq (hpk ▸ dvd_mul_of_dvd_right hqk p))
      rcases hor with rfl | hgt
      · by_cases hfit : r ≤ M
        · exact ⟨r, dvd_refl r, hfit, Or.inl rfl⟩
        · refine ⟨k, hpk ▸ dvd_mul_left k p, hr'le, Or.inr ?_⟩
          calc M < r := by omega
            _ = p * k := hpk.symm
            _ ≤ 963020 * k := Nat.mul_le_mul_right k hp963020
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
    (hq : q.Prime) (hqw : ¬ q ∣ w) (hq37 : 37 ≤ q) (he : 1 ≤ e)
    (hu : 1616615 ≤ u) (hr : 0 < r) (hC : C ≤ 58)
    (hwin_mul : ∀ M r', 0 < r' → r' ≤ M → M ≤ u * r' → ∃ d, d ∣ u ∧ M ≤ d * r' ∧ d * r' ≤ 5 * M)
    (hprimes_r : ∀ p, p.Prime → p ∣ r → p ≤ 963020)
    (h2sig : 2 ∣ ∑ d ∈ w.divisors, d)
    (hs_ge : 3 * w ≤ 5 * (∑ d ∈ w.properDivisors, d))
    (hcov : Covered w.properDivisors C ((∑ d ∈ w.properDivisors, d) - C))
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE_ge : C ≤ ∑ d ∈ n.divisors, d - 2 * n) :
    n.Pseudoperfect := by
  have hw_pos : 0 < w := by rw [hw_eq]; exact Nat.mul_pos (by omega) hr
  have hw_ge : 1616615 ≤ w := by rw [hw_eq]; exact le_trans hu (Nat.le_mul_of_pos_right u hr)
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
  · have h37D : 37 * D < 2 * w := by nlinarith only [hDq, hq37]
    have h2q_le_w : 2 * q ≤ w := by omega
    obtain ⟨r', hr'r, hr'le, hor⟩ := smooth_prefix_divisor hr (by omega : 1 ≤ 2 * q) hprimes_r
    have hr'pos : 0 < r' := Nat.pos_of_dvd_of_pos hr'r hr
    have h2q_le_ur' : 2 * q ≤ u * r' := by
      rcases hor with rfl | hgt
      · rwa [← hw_eq]
      · calc 2 * q ≤ 963020 * r' := by omega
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


lemma sigma_prime_pow_one {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]; omega

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ (a + 1)) = sigma 1 (p ^ a) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  have hsum : ∑ k ∈ Finset.range (a + 1), p ^ (k + 1) = ∑ k ∈ Finset.range (a + 1), p ^ k * p :=
    Finset.sum_congr rfl fun k _ => pow_succ p k
  rw [hsum]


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


-- ==============================================================================
-- Section 6: Small-excess elimination (E in {2, 10, 14, 22, 26, 34, 38, 50})
-- ==============================================================================

def smallPrimes : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
   373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
   463, 467, 479, 487, 491]

theorem smallPrimes_chainOk : chainOk smallPrimes = true := by decide
theorem smallPrimes_ge_two : ∀ q ∈ smallPrimes, 2 ≤ q := by decide

def listProdDen : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | p :: rest =>
    let (mp, md) := listProdDen rest
    (p * mp, (p - 1) * md)

lemma listProdDen_eq (l : List ℕ) : listProdDen l = (l.prod, (l.map (· - 1)).prod) := by
  induction l with
  | nil => rfl
  | cons p rest ih => simp [listProdDen, ih]

def count5 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x % 5 == 0 then 1 + count5 fuel (x / 5) else 0

lemma count5_dvd : ∀ (fuel x : ℕ), 5 ^ count5 fuel x ∣ x
  | 0, x => by simp [count5]
  | fuel + 1, x => by
    unfold count5
    split
    · rename_i h
      have h5 : 5 ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using h)
      have ih := count5_dvd fuel (x / 5)
      rw [pow_add, pow_one]
      calc 5 * 5 ^ count5 fuel (x / 5) ∣ 5 * (x / 5) := mul_dvd_mul_left 5 ih
        _ = x := Nat.mul_div_cancel' h5
    · simp

lemma not_pow5_dvd_of_count5 : ∀ (fuel x : ℕ), 0 < x → x < 5 ^ fuel → ¬ 5 ^ (count5 fuel x + 1) ∣ x
  | 0, x, hx, hlt => by simp at hlt; omega
  | fuel + 1, x, hx, hlt => by
    unfold count5
    split
    · rename_i h
      have h5 : 5 ∣ x := Nat.dvd_of_mod_eq_zero (by simpa using h)
      have hdiv_pos : 0 < x / 5 := Nat.div_pos (Nat.le_of_dvd hx h5) (by omega)
      have hdiv_lt : x / 5 < 5 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [pow_succ] using hlt
      intro hdvd
      have h1 : 5 * 5 ^ (count5 fuel (x / 5) + 1) ∣ 5 * (x / 5) := by
        rw [Nat.mul_div_cancel' h5]
        have heq : 5 * 5 ^ (count5 fuel (x / 5) + 1) = 5 ^ (1 + count5 fuel (x / 5) + 1) := by
          rw [← pow_succ', add_comm 1 (count5 fuel (x / 5))]
        rw [heq]; exact hdvd
      exact not_pow5_dvd_of_count5 fuel (x / 5) hdiv_pos hdiv_lt
        ((Nat.mul_dvd_mul_iff_left (by omega : 0 < 5)).mp h1)
    · rename_i h
      simp only [zero_add, pow_one]
      intro h5
      have hm : x % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
      simp [hm] at h

def checkE2Exp (E w s : ℕ) (chosenP : List ℕ) (q qe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * qe ≥ LIMIT then true
    else
      let okCur :=
        if chosenP.any (fun r => E % r != 0 && sp % r == 0) then true
        else decide (s * sp ≠ 2 * w * qe + E)
      okCur && checkE2Exp E w s chosenP q (qe * q) (sp * q + 1) fuel

def checkLeaf1 (E pmin w s : ℕ) (forb chosenP chosenS : List ℕ) : Bool :=
  if s ≥ 2 * w then true
  else if w * pmin ≥ LIMIT then true
  else if s * pmin ≤ 2 * w * (pmin - 1) then true
  else
    let D := 2 * w - s
    let ok1 :=
      if s > E && (s - E) % D == 0 then
        let q := (s - E) / D
        if q ≥ pmin && w * q < LIMIT && !forb.contains q &&
           !(E % q != 0 && chosenS.any (fun sg => sg % q == 0)) &&
           !chosenP.any (fun r => E % r != 0 && (q + 1) % r == 0)
        then false else true
      else true
    let q2 := s / D + 1
    let ok2 :=
      if q2 ≥ pmin && w * q2 * q2 < LIMIT && !forb.contains q2 &&
         !(E % q2 != 0 && chosenS.any (fun sg => sg % q2 == 0)) then
        checkE2Exp E w s chosenP q2 (q2 * q2) (q2 * q2 + q2 + 1) 12
      else true
    ok1 && ok2

def checkLeft2Exp (E maxV5 q pnext w s v5s : ℕ) (forb chosenP chosenS : List ℕ) (qe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * qe * pnext ≥ LIMIT then true
    else
      let nv5 := v5s + count5 5 sp
      let okCur :=
        if nv5 > maxV5 then true
        else if chosenP.any (fun r => E % r != 0 && sp % r == 0) then true
        else if s * sp ≥ 2 * w * qe then true
        else checkLeaf1 E pnext (w * qe) (s * sp) forb (q :: chosenP) (sp :: chosenS)
      okCur && checkLeft2Exp E maxV5 q pnext w s v5s forb chosenP chosenS (qe * q) (sp * q + 1) fuel

def checkLeft2Tail (E maxV5 w s v5s : ℕ) (forb chosenP chosenS : List ℕ) (p : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * p * (p + 2) ≥ LIMIT then true
    else if s * p * (p + 2) ≤ 2 * w * (p - 1) * (p + 1) then true
    else
      let okCur :=
        if p % 3 == 0 || p % 5 == 0 || p % 7 == 0 || p % 11 == 0 ||
           forb.contains p || (E % p != 0 && chosenS.any (fun sg => sg % p == 0)) then true
        else checkLeft2Exp E maxV5 p (p + 2) w s v5s forb chosenP chosenS p (p + 1) 8
      okCur && checkLeft2Tail E maxV5 w s v5s forb chosenP chosenS (p + 2) fuel

def dfsLeft2 (E maxV5 : ℕ) (forb : List ℕ) :
    List ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | [], w, s, v5s, chosenP, chosenS =>
    checkLeft2Tail E maxV5 w s v5s forb chosenP chosenS 493 1700
  | [q], w, s, v5s, chosenP, chosenS =>
    checkLeft2Tail E maxV5 w s v5s forb chosenP chosenS q 1700
  | q :: q2 :: rest, w, s, v5s, chosenP, chosenS =>
    if w * q * q2 ≥ LIMIT then true
    else if s * q * q2 ≤ 2 * w * (q - 1) * (q2 - 1) then true
    else
      let okSkip := dfsLeft2 E maxV5 forb (q2 :: rest) w s v5s chosenP chosenS
      let okTake :=
        if forb.contains q || (E % q != 0 && chosenS.any (fun sg => sg % q == 0)) then true
        else checkLeft2Exp E maxV5 q q2 w s v5s forb chosenP chosenS q (q + 1) 12
      okSkip && okTake

def dfsSmallEExp (E maxV5 q remMin w s v5s : ℕ)
    (chosenP : List ℕ) (recurse : ℕ → ℕ → ℕ → ℕ → Bool) (qe sp : ℕ) : ℕ → Bool
  | 0 => false
  | expFuel + 1 =>
    if w * qe * remMin ≥ LIMIT then true
    else
      let nv5 := v5s + count5 5 sp
      let okCur :=
        if nv5 > maxV5 then true
        else if chosenP.any (fun r => E % r != 0 && sp % r == 0) then true
        else if s * sp ≥ 2 * w * qe then true
        else recurse (w * qe) (s * sp) nv5 sp
      okCur && dfsSmallEExp E maxV5 q remMin w s v5s chosenP recurse (qe * q) (sp * q + 1) expFuel

def dfsSmallE (E maxV5 : ℕ) (forb : List ℕ) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, 0, _, _, _, _, _ => false
  | _, _, 1, _, _, _, _, _ => false
  | ps, _, 2, w, s, v5s, chosenP, chosenS =>
    dfsLeft2 E maxV5 forb ps w s v5s chosenP chosenS
  | [], _, _ + 3, _, _, _, _, _ => false
  | q :: rest, psLen, left + 3, w, s, v5s, chosenP, chosenS =>
    let need := left + 3
    if psLen < need then false
    else
      let (mp, md) := listProdDen ((q :: rest).take need)
      if w * mp ≥ LIMIT then true
      else if s * mp ≤ 2 * w * md then true
      else
        let okSkip := dfsSmallE E maxV5 forb rest (psLen - 1) need w s v5s chosenP chosenS
        let okTake :=
          if forb.contains q || (E % q != 0 && chosenS.any (fun sg => sg % q == 0)) then true
          else
            let remMin := (listProdDen (rest.take (left + 2))).1
            dfsSmallEExp E maxV5 q remMin w s v5s chosenP
              (fun nw ns nv5 sp =>
                dfsSmallE E maxV5 forb rest (psLen - 1) (left + 2) nw ns nv5
                  (q :: chosenP) (sp :: chosenS))
              q (q + 1) 15
        okSkip && okTake

def min7Rest : ℕ := (listProdDen (smallPrimes.take 7)).1

def checkLoop11 (E maxV5 : ℕ) (forb : List ℕ) (p5 s5 p7 s7 nv5_7 p11 s11 : ℕ) : ℕ → Bool
  | 0 => false
  | f11 + 1 =>
    if p5 * p7 * p11 * min7Rest ≥ LIMIT then true
    else
      let nv5_11 := nv5_7 + count5 5 s11
      let ok11 :=
        if nv5_11 > maxV5 || (E % 5 != 0 && s11 % 5 == 0) ||
           (E % 7 != 0 && s11 % 7 == 0) ||
           (E % 11 != 0 && (s5 % 11 == 0 || s7 % 11 == 0)) then true
        else if s5 * s7 * s11 ≥ 2 * (p5 * p7 * p11) then true
        else dfsSmallE E maxV5 forb smallPrimes smallPrimes.length 7
               (p5 * p7 * p11) (s5 * s7 * s11) nv5_11 [5, 7, 11] [s5, s7, s11]
      ok11 && checkLoop11 E maxV5 forb p5 s5 p7 s7 nv5_7 (p11 * 11) (s11 * 11 + 1) f11

def checkOne57 (E maxV5 : ℕ) (forb : List ℕ) (p5 s5 p7 s7 : ℕ) : Bool :=
  if (E % 5 != 0 && s7 % 5 == 0) || (E % 7 != 0 && s5 % 7 == 0) then true
  else
    let nv5_7 := count5 5 s7
    if nv5_7 > maxV5 then true
    else checkLoop11 E maxV5 forb p5 s5 p7 s7 nv5_7 11 12 12

def checkRange7 (E maxV5 : ℕ) (forb : List ℕ) (p5 s5 p7 s7 : ℕ) : ℕ → Bool
  | 0 => false
  | f7 + 1 =>
    if p5 * p7 * 11 * min7Rest ≥ LIMIT then true
    else checkOne57 E maxV5 forb p5 s5 p7 s7 &&
         checkRange7 E maxV5 forb p5 s5 (p7 * 7) (s7 * 7 + 1) f7

def checkRange5 (E v5E : ℕ) (forb : List ℕ) (e5 p5 s5 : ℕ) : ℕ → Bool
  | 0 => false
  | f5 + 1 =>
    if p5 * 7 * 11 * min7Rest ≥ LIMIT then true
    else
      let maxV5 := if e5 > v5E then v5E else 99
      checkRange7 E maxV5 forb p5 s5 7 8 12 &&
      checkRange5 E v5E forb (e5 + 1) (p5 * 5) (s5 * 5 + 1) f5

def checkRange5E7Eq1 (E v5E : ℕ) (forb : List ℕ) (e5 p5 s5 : ℕ) : ℕ → Bool
  | 0 => false
  | f5 + 1 =>
    if p5 * 7 * 11 * min7Rest ≥ LIMIT then true
    else
      let maxV5 := if e5 > v5E then v5E else 99
      checkOne57 E maxV5 forb p5 s5 7 8 &&
      checkRange5E7Eq1 E v5E forb (e5 + 1) (p5 * 5) (s5 * 5 + 1) f5


-- ==============================================================================
-- Soundness proofs for Section 6 (dfsSmallE & friends)
-- ==============================================================================

lemma not_dvd_sigma_of_excess {n E r sg : ℕ}
    (hsig : sigma 1 n = 2 * n + E) (hrn : r ∣ n) (hEr : E % r ≠ 0) (hsg : sg ∣ sigma 1 n) :
    ¬ r ∣ sg := by
  intro hrsg
  have hr_sig : r ∣ 2 * n + E := hsig ▸ hrsg.trans hsg
  have hr_2n : r ∣ 2 * n := dvd_mul_of_dvd_right hrn 2
  have hr_E : r ∣ E := (Nat.dvd_add_right hr_2n).mp hr_sig
  exact hEr (Nat.mod_eq_zero_of_dvd hr_E)

lemma sigma_prime_pow_succ_eq {q : ℕ} (hq : q.Prime) (a : ℕ) :
    sigma 1 (q ^ (a + 1)) = sigma 1 (q ^ a) * q + 1 :=
  sigma_prime_pow_succ hq a

lemma sigma_prime_pow_ge_two_terms {q e : ℕ} (hq : q.Prime) (he : 2 ≤ e) :
    q ^ e + q ^ (e - 1) + 1 ≤ sigma 1 (q ^ e) := by
  rw [sigma_one_apply_prime_pow hq]
  have hsub : ({0, e - 1, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := fun i => q ^ i) hsub
  have h01 : (0 : ℕ) ≠ e - 1 := by omega
  have h02 : (0 : ℕ) ≠ e := by omega
  have h12 : e - 1 ≠ e := by omega
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton, pow_zero] at hsum
  omega

lemma abundancy_prime_pow_bound {w s q e : ℕ} (hq : q.Prime) (he : 1 ≤ e)
    (hab : 2 * (w * q ^ e) < s * sigma 1 (q ^ e)) :
    2 * w * (q - 1) < s * q := by
  have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
  have hqp1 := sigma_prime_pow_mul_pred_add_one hq e
  have hmul : 2 * w * (q - 1) * q ^ e < s * q * q ^ e := by
    have h1 : 2 * (w * q ^ e) * (q - 1) < s * sigma 1 (q ^ e) * (q - 1) :=
      Nat.mul_lt_mul_of_pos_right hab (by have := hq.two_le; omega)
    calc 2 * w * (q - 1) * q ^ e = 2 * (w * q ^ e) * (q - 1) := by ring
      _ < s * sigma 1 (q ^ e) * (q - 1) := h1
      _ = s * (sigma 1 (q ^ e) * (q - 1)) := by ring
      _ ≤ s * q ^ (e + 1) := Nat.mul_le_mul_left s (by omega)
      _ = s * q * q ^ e := by rw [pow_succ]; ring
  exact (Nat.mul_lt_mul_right hqe_pos).mp hmul

lemma unique_q_of_exp_ge2_clean {w s q e E : ℕ} (hq : q.Prime) (he : 2 ≤ e)
    (hdef : s < 2 * w) (hEs : E < s) (hEpos : 0 < E)
    (heq : s * sigma 1 (q ^ e) = 2 * w * q ^ e + E) :
    q = s / (2 * w - s) + 1 := by
  set D := 2 * w - s
  have hD_pos : 0 < D := by omega
  have hqe1_pos : 0 < q ^ (e - 1) := pow_pos hq.pos (e - 1)
  have hab : 2 * (w * q ^ e) < s * sigma 1 (q ^ e) := by
    have : 2 * (w * q ^ e) = 2 * w * q ^ e := by ring
    omega
  have hub := abundancy_prime_pow_bound hq (by omega) hab
  -- D * (q - 1) < s
  have hhi : D * (q - 1) < s := by
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hDs : D + s = 2 * w := by omega
    zify [hq1, hdef.le] at hub hDs ⊢
    nlinarith only [hub, hDs]
  -- s < D * q
  have hge := sigma_prime_pow_ge_two_terms hq he
  have hmul : s * (q ^ e + q ^ (e - 1) + 1) ≤ 2 * w * q ^ e + E := by
    calc s * (q ^ e + q ^ (e - 1) + 1) ≤ s * sigma 1 (q ^ e) := Nat.mul_le_mul_left s hge
      _ = 2 * w * q ^ e + E := heq
  have hpow : q ^ e = q * q ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
  have hlo_pow : s * q ^ (e - 1) < D * q * q ^ (e - 1) := by
    have hD_add : D + s = 2 * w := by omega
    have h1 : 2 * w * q ^ e = D * q ^ e + s * q ^ e := by
      rw [← hD_add, add_mul]
    rw [h1, hpow] at hmul
    nlinarith only [hmul, hEs]
  have hlo : s < D * q := (Nat.mul_lt_mul_right hqe1_pos).mp hlo_pow
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hdiv : s / D = q - 1 := by
    have h1 : D * (q - 1) ≤ s := hhi.le
    have h2 : s < D * ((q - 1) + 1) := by rwa [Nat.sub_add_cancel hq1]
    have hge_div : q - 1 ≤ s / D := (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact h1)
    have hlt_div : s / D < (q - 1) + 1 := (Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [mul_comm]; exact h2)
    omega
  omega

lemma checkE2Exp_sound {E w s q e : ℕ} {chosenP : List ℕ}
    (hq : q.Prime) (he : 2 ≤ e) (hlim : w * q ^ e < LIMIT)
    (hforbP : ∀ r ∈ chosenP, E % r ≠ 0 → ¬ r ∣ sigma 1 (q ^ e))
    (heq : s * sigma 1 (q ^ e) = 2 * w * q ^ e + E) :
    ∀ {fuel a : ℕ}, 2 ≤ a → a ≤ e →
      checkE2Exp E w s chosenP q (q ^ a) (sigma 1 (q ^ a)) fuel = true → False
  | 0, _, _, _, h => by simp [checkE2Exp] at h
  | fuel + 1, a, ha2, hae, hchk => by
    unfold checkE2Exp at hchk
    have hwa : w * q ^ a < LIMIT := by
      calc w * q ^ a ≤ w * q ^ e := Nat.mul_le_mul_left w (Nat.pow_le_pow_right hq.pos hae)
        _ < LIMIT := hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a = e
    · subst ha_eq
      by_cases hany : chosenP.any (fun r => E % r != 0 && sigma 1 (q ^ a) % r == 0) = true
      · rw [List.any_eq_true] at hany
        obtain ⟨r, hr, hcond⟩ := hany
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
        exact hforbP r hr hcond.1 (Nat.dvd_of_mod_eq_zero hcond.2)
      · have hanyf : chosenP.any (fun r => E % r != 0 && sigma 1 (q ^ a) % r == 0) = false :=
          Bool.eq_false_iff.mpr hany
        simp only [hanyf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
        exact hok heq
    · have ha1 : a + 1 ≤ e := by omega
      have hpow : q ^ a * q = q ^ (a + 1) := (pow_succ q a).symm
      have hsp : sigma 1 (q ^ a) * q + 1 = sigma 1 (q ^ (a + 1)) :=
        (sigma_prime_pow_succ_eq hq a).symm
      rw [hpow, hsp] at hrec
      exact checkE2Exp_sound hq he hlim hforbP heq (by omega) ha1 hrec

lemma checkLeaf1_sound {n w q e E pmin : ℕ} {forb chosenP chosenS : List ℕ}
    (hchk : checkLeaf1 E pmin w (sigma 1 w) forb chosenP chosenS = true)
    (hn_eq : n = w * q ^ e) (hlim : n < LIMIT) (hq : q.Prime) (hqw : ¬ q ∣ w) (he : 1 ≤ e)
    (hpmin : pmin ≤ q) (hpmin2 : 2 ≤ pmin)
    (hdef : sigma 1 w < 2 * w) (hEs : E < sigma 1 w) (hEpos : 0 < E)
    (hsig_eq : sigma 1 n = 2 * n + E)
    (hq_forb : q ∉ forb)
    (hchP : ∀ r ∈ chosenP, r ∣ w)
    (hchS : ∀ sg ∈ chosenS, sg ∣ sigma 1 w) : False := by
  set s := sigma 1 w
  have hcop : Nat.Coprime w (q ^ e) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
  have hsn : sigma 1 n = s * sigma 1 (q ^ e) := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have heq : s * sigma 1 (q ^ e) = 2 * w * q ^ e + E := by
    rw [← hsn, hsig_eq, hn_eq]; ring
  have hw_pos : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    subst hw0; simp at hdef
  have hq_le_qe : q ≤ q ^ e := by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos he
  have hw_pmin : w * pmin < LIMIT := by
    calc w * pmin ≤ w * q := Nat.mul_le_mul_left w hpmin
      _ ≤ w * q ^ e := Nat.mul_le_mul_left w hq_le_qe
      _ < LIMIT := hn_eq ▸ hlim
  have hab : 2 * (w * q ^ e) < s * sigma 1 (q ^ e) := by
    have : 2 * (w * q ^ e) = 2 * w * q ^ e := by ring
    omega
  have hub_q := abundancy_prime_pow_bound hq he hab
  have hub_pmin : 2 * w * (pmin - 1) < s * pmin := by
    -- pmin / (pmin - 1) >= q / (q - 1) <=> pmin * (q - 1) >= q * (pmin - 1)
    have hmon : q * (pmin - 1) ≤ pmin * (q - 1) := by
      have hq1 : 1 ≤ q := hq.one_lt.le
      zify [hq1, show 1 ≤ pmin by omega]
      nlinarith only [hpmin]
    have h1 : 2 * w * (pmin - 1) * q < s * pmin * q := by
      calc 2 * w * (pmin - 1) * q = 2 * w * (q * (pmin - 1)) := by ring
        _ ≤ 2 * w * (pmin * (q - 1)) := Nat.mul_le_mul_left (2 * w) hmon
        _ = pmin * (2 * w * (q - 1)) := by ring
        _ < pmin * (s * q) := Nat.mul_lt_mul_of_pos_left hub_q (by omega)
        _ = s * pmin * q := by ring
    exact (Nat.mul_lt_mul_right hq.pos).mp h1
  unfold checkLeaf1 at hchk
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hok1, hok2⟩ := hchk
  have hqn : q ∣ n := hn_eq ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) w
  have hforbS : ¬ (E % q != 0 && chosenS.any (fun sg => sg % q == 0)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq]
    rintro ⟨hEq, sg, hsg, hmod⟩
    exact not_dvd_sigma_of_excess hsig_eq hqn hEq
      ((hchS sg hsg).trans (hsn ▸ dvd_mul_right s _)) (Nat.dvd_of_mod_eq_zero hmod)
  have hforbP : ∀ r ∈ chosenP, E % r ≠ 0 → ¬ r ∣ sigma 1 (q ^ e) := by
    intro r hr hEr
    exact not_dvd_sigma_of_excess hsig_eq ((hchP r hr).trans (hn_eq ▸ dvd_mul_right w _)) hEr
      (hsn ▸ dvd_mul_left _ s)
  have hq_not_forb : forb.contains q = false := by
    simp [List.contains_eq_mem, hq_forb]
  have hforbS_f : (E % q != 0 && chosenS.any (fun sg => sg % q == 0)) = false :=
    Bool.eq_false_iff.mpr hforbS
  by_cases he1 : e = 1
  · subst he1
    have hsp1 : sigma 1 q = q + 1 := sigma_prime_pow_one hq
    rw [pow_one, hsp1] at heq hforbP
    set D := 2 * w - s
    have hD_pos : 0 < D := by omega
    have hDq : D * q = s - E := by
      have hmul_s : s * (q + 1) = s * q + s := by ring
      have hDs : D * q + s * q = 2 * w * q := by
        rw [← add_mul, show D + s = 2 * w by omega]
      omega
    have hmod0 : (s - E) % D = 0 := by rw [← hDq]; exact Nat.mul_mod_right D q
    have hdiv_eq : (s - E) / D = q := by rw [← hDq, Nat.mul_div_cancel_left q hD_pos]
    have hforbP_f : chosenP.any (fun r => E % r != 0 && (q + 1) % r == 0) = false := by
      rw [Bool.eq_false_iff]; intro hany
      rw [List.any_eq_true] at hany
      obtain ⟨r, hr, hcond⟩ := hany
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
      exact hforbP r hr hcond.1 (Nat.dvd_of_mod_eq_zero hcond.2)
    have hwq : w * q < LIMIT := by simpa [hn_eq] using hlim
    have hcond1 : decide (s > E) = true ∧ ((s - E) % D == 0) = true := ⟨by simpa using hEs, by simpa using hmod0⟩
    rw [if_pos hcond1, hdiv_eq] at hok1
    have hinner : ((((decide (q ≥ pmin) = true ∧ decide (w * q < LIMIT) = true) ∧
        (!forb.contains q) = true) ∧
        (!(E % q != 0 && chosenS.any (fun sg => sg % q == 0))) = true) ∧
        (!chosenP.any (fun r => E % r != 0 && (q + 1) % r == 0)) = true) :=
      ⟨⟨⟨⟨by simpa using hpmin, by simpa using hwq⟩, by rw [hq_not_forb]; rfl⟩,
        by rw [hforbS_f]; rfl⟩, by rw [hforbP_f]; rfl⟩
    rw [if_pos hinner] at hok1
    exact Bool.false_ne_true hok1
  · have he2 : 2 ≤ e := by omega
    have hq2_eq : s / (2 * w - s) + 1 = q := (unique_q_of_exp_ge2_clean hq he2 hdef hEs hEpos heq).symm
    have hwq2 : w * q * q < LIMIT := by
      have hq2_le : q * q ≤ q ^ e := by
        rw [← sq]; exact Nat.pow_le_pow_right hq.pos he2
      calc w * q * q = w * (q * q) := by ring
        _ ≤ w * q ^ e := Nat.mul_le_mul_left w hq2_le
        _ < LIMIT := hn_eq ▸ hlim
    rw [hq2_eq] at hok2
    have hcond2 : (((decide (q ≥ pmin) = true ∧ decide (w * q * q < LIMIT) = true) ∧
        (!forb.contains q) = true) ∧
        (!(E % q != 0 && chosenS.any (fun sg => sg % q == 0))) = true) :=
      ⟨⟨⟨by simpa using hpmin, by simpa using hwq2⟩, by rw [hq_not_forb]; rfl⟩,
        by rw [hforbS_f]; rfl⟩
    rw [if_pos hcond2] at hok2
    have hsp2 : q * q + q + 1 = sigma 1 (q ^ 2) := by
      rw [sigma_one_apply_prime_pow hq]
      simp [Finset.sum_range_succ]
      ring
    have hpow2 : q * q = q ^ 2 := by ring
    rw [hsp2, hpow2] at hok2
    exact checkE2Exp_sound hq he2 (hn_eq ▸ hlim) hforbP heq (le_refl 2) he2 hok2

lemma checkLeft2Exp_sound {n w p q ep eq E maxV5 pnext v5s : ℕ} {forb chosenP chosenS : List ℕ}
    (hn_eq : n = w * p ^ ep * q ^ eq) (hlim : n < LIMIT)
    (hp : p.Prime) (hq : q.Prime) (hpw : ¬ p ∣ w) (hqw : ¬ q ∣ w) (hpq : p < q)
    (hep : 1 ≤ ep) (heq : 1 ≤ eq) (hpnext : pnext ≤ q) (hpnext2 : 2 ≤ pnext)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEs : E < sigma 1 w) (hEpos : 0 < E) (hsig_eq : sigma 1 n = 2 * n + E)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hv5w : 5 ^ v5s ∣ sigma 1 w)
    (hq_forb : q ∉ forb)
    (hchP : ∀ r ∈ chosenP, r ∣ w)
    (hchS : ∀ sg ∈ chosenS, sg ∣ sigma 1 w) :
    ∀ {fuel a : ℕ}, 1 ≤ a → a ≤ ep →
      checkLeft2Exp E maxV5 p pnext w (sigma 1 w) v5s forb chosenP chosenS
        (p ^ a) (sigma 1 (p ^ a)) fuel = true → False
  | 0, _, _, _, h => by simp [checkLeft2Exp] at h
  | fuel + 1, a, ha1, haep, hchk => by
    unfold checkLeft2Exp at hchk
    have hlim_cur : w * p ^ a * pnext < LIMIT := by
      have hpa : p ^ a ≤ p ^ ep := Nat.pow_le_pow_right hp.pos haep
      have hqle : pnext ≤ q ^ eq := hpnext.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos heq)
      calc w * p ^ a * pnext ≤ w * p ^ ep * q ^ eq :=
            Nat.mul_le_mul (Nat.mul_le_mul_left w hpa) hqle
        _ < LIMIT := hn_eq ▸ hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a = ep
    · subst ha_eq
      set wp := w * p ^ a
      have hcop_wp : Nat.Coprime w (p ^ a) := ((hp.coprime_iff_not_dvd.mpr hpw).symm).pow_right a
      have hswp : sigma 1 wp = sigma 1 w * sigma 1 (p ^ a) :=
        isMultiplicative_sigma.map_mul_of_coprime hcop_wp
      have hcop_q : Nat.Coprime wp (q ^ eq) := by
        apply Nat.Coprime.pow_right
        apply Nat.Coprime.mul_left
        · exact (hq.coprime_iff_not_dvd.mpr hqw).symm
        · exact ((Nat.coprime_primes hp hq).mpr (by omega)).pow_left a
      have hsn : sigma 1 n = sigma 1 wp * sigma 1 (q ^ eq) := by
        rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_q]
      have hnv5_le : v5s + count5 5 (sigma 1 (p ^ a)) ≤ maxV5 := by
        apply hv5_bound
        rw [pow_add]
        have h1 : 5 ^ v5s * 5 ^ count5 5 (sigma 1 (p ^ a)) ∣ sigma 1 wp := by
          rw [hswp]; exact mul_dvd_mul hv5w (count5_dvd 5 _)
        exact h1.trans (hsn ▸ dvd_mul_right _ _)
      have hnot_any : chosenP.any (fun r => E % r != 0 && sigma 1 (p ^ a) % r == 0) = false := by
        rw [Bool.eq_false_iff]; intro hany
        rw [List.any_eq_true] at hany
        obtain ⟨r, hr, hcond⟩ := hany
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
        have hrn : r ∣ n := (hchP r hr).trans (hn_eq ▸ (dvd_mul_right w _).trans (dvd_mul_right _ _))
        have hsp_dvd : sigma 1 (p ^ a) ∣ sigma 1 n := by
          rw [hsn, hswp]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
        exact not_dvd_sigma_of_excess hsig_eq hrn hcond.1 hsp_dvd (Nat.dvd_of_mod_eq_zero hcond.2)
      have hwp_def : sigma 1 wp < 2 * wp := by
        have hwp_pdiv : wp ∈ n.properDivisors := by
          refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_right wp _, ?_⟩
          have hw_pos : 0 < w := by
            by_contra h0; have hw0 : w = 0 := by omega
            subst hw0; simp at hEs
          have hwp_pos : 0 < wp := Nat.mul_pos hw_pos (pow_pos hp.pos a)
          have hqgt : 1 < q ^ eq := one_lt_pow₀ hq.one_lt (by omega)
          rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqgt hwp_pos
        have hd := hprim wp hwp_pdiv
        unfold Nat.Deficient at hd
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      have hwp_def' : ¬ (sigma 1 w * sigma 1 (p ^ a) ≥ 2 * w * p ^ a) := by
        rw [← hswp, show 2 * w * p ^ a = 2 * wp by dsimp only [wp]; ring]
        exact not_le.mpr hwp_def
      have hnv5_ng : ¬ (v5s + count5 5 (sigma 1 (p ^ a)) > maxV5) := Nat.not_lt.mpr hnv5_le
      rw [if_neg hnv5_ng, if_neg (by rw [hnot_any]; decide), if_neg hwp_def'] at hok
      rw [← hswp] at hok
      have hq_not_wp : ¬ q ∣ wp := by
        intro hqwp
        rcases hq.dvd_mul.mp hqwp with h | h
        · exact hqw h
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
          omega
      have hEs' : E < sigma 1 wp := by
        rw [hswp]
        have h1 : 1 ≤ sigma 1 (p ^ a) := by
          rw [sigma_one_apply_prime_pow hp]
          have h0 : (1 : ℕ) = p ^ 0 := (pow_zero p).symm
          rw [h0]
          exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.zero_lt_succ a))
        calc E < sigma 1 w := hEs
          _ = sigma 1 w * 1 := (mul_one _).symm
          _ ≤ sigma 1 w * sigma 1 (p ^ a) := Nat.mul_le_mul_left _ h1
      have hchP' : ∀ r ∈ p :: chosenP, r ∣ wp := by
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact dvd_mul_of_dvd_right (dvd_pow_self r (Nat.ne_of_gt (by omega : 0 < a))) w
        · exact (hchP r hr).trans (dvd_mul_right w _)
      have hchS' : ∀ sg ∈ sigma 1 (p ^ a) :: chosenS, sg ∣ sigma 1 wp := by
        intro sg hsg
        simp only [List.mem_cons] at hsg
        rcases hsg with rfl | hsg
        · rw [hswp]; exact dvd_mul_left _ _
        · rw [hswp]; exact (hchS sg hsg).trans (dvd_mul_right _ _)
      have hlim_wp : n = wp * q ^ eq := hn_eq
      exact checkLeaf1_sound hok hlim_wp hlim hq hq_not_wp heq hpnext hpnext2 hwp_def hEs' hEpos
        hsig_eq hq_forb hchP' hchS'
    · have ha_next : a + 1 ≤ ep := by omega
      have hpow : p ^ a * p = p ^ (a + 1) := (pow_succ p a).symm
      have hsp : sigma 1 (p ^ a) * p + 1 = sigma 1 (p ^ (a + 1)) :=
        (sigma_prime_pow_succ_eq hp a).symm
      rw [hpow, hsp] at hrec
      exact checkLeft2Exp_sound hn_eq hlim hp hq hpw hqw hpq hep heq hpnext hpnext2
        hprim hEs hEpos hsig_eq hv5_bound hv5w hq_forb hchP hchS (by omega) ha_next hrec

lemma abundancy_two_primes_bound {w s p q ep eq : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hep : 1 ≤ ep) (heq : 1 ≤ eq)
    (hab : 2 * (w * p ^ ep * q ^ eq) < s * (sigma 1 (p ^ ep) * sigma 1 (q ^ eq))) :
    2 * w * (p - 1) * (q - 1) < s * p * q := by
  have hpe_pos : 0 < p ^ ep := pow_pos hp.pos ep
  have hqe_pos : 0 < q ^ eq := pow_pos hq.pos eq
  have hp1 := sigma_prime_pow_mul_pred_add_one hp ep
  have hq1 := sigma_prime_pow_mul_pred_add_one hq eq
  have hpos : 0 < (p - 1) * (q - 1) := Nat.mul_pos (by have := hp.two_le; omega) (by have := hq.two_le; omega)
  have hmul := Nat.mul_lt_mul_of_pos_right hab hpos
  have h1 : 2 * w * (p - 1) * (q - 1) * (p ^ ep * q ^ eq) < s * p * q * (p ^ ep * q ^ eq) := by
    calc 2 * w * (p - 1) * (q - 1) * (p ^ ep * q ^ eq)
        = 2 * (w * p ^ ep * q ^ eq) * ((p - 1) * (q - 1)) := by ring
      _ < s * (sigma 1 (p ^ ep) * sigma 1 (q ^ eq)) * ((p - 1) * (q - 1)) := hmul
      _ = s * ((sigma 1 (p ^ ep) * (p - 1)) * (sigma 1 (q ^ eq) * (q - 1))) := by ring
      _ ≤ s * (p ^ (ep + 1) * q ^ (eq + 1)) :=
            Nat.mul_le_mul_left s (Nat.mul_le_mul (by omega) (by omega))
      _ = s * p * q * (p ^ ep * q ^ eq) := by rw [pow_succ, pow_succ]; ring
  exact (Nat.mul_lt_mul_right (Nat.mul_pos hpe_pos hqe_pos)).mp h1

lemma checkLeft2Tail_sound {n w p q ep eq E maxV5 v5s : ℕ} {forb chosenP chosenS : List ℕ}
    (hn_eq : n = w * p ^ ep * q ^ eq) (hlim : n < LIMIT)
    (hp : p.Prime) (hq : q.Prime) (hpw : ¬ p ∣ w) (hqw : ¬ q ∣ w)
    (hp13 : 13 ≤ p) (hpq : p < q) (hep : 1 ≤ ep) (heq : 1 ≤ eq)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEs : E < sigma 1 w) (hEpos : 0 < E) (hsig_eq : sigma 1 n = 2 * n + E)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hv5w : 5 ^ v5s ∣ sigma 1 w)
    (hp_forb : p ∉ forb) (hq_forb : q ∉ forb)
    (hchP : ∀ r ∈ chosenP, r ∣ w)
    (hchS : ∀ sg ∈ chosenS, sg ∣ sigma 1 w) :
    ∀ {fuel cur : ℕ}, Odd cur → 13 ≤ cur → cur ≤ p →
      checkLeft2Tail E maxV5 w (sigma 1 w) v5s forb chosenP chosenS cur fuel = true → False
  | 0, _, _, _, _, h => by simp [checkLeft2Tail] at h
  | fuel + 1, cur, hcur_odd, hcur13, hcur_le, hchk => by
    unfold checkLeft2Tail at hchk
    have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    have hp2_le_q : p + 2 ≤ q := by
      obtain ⟨a, ha⟩ := hp_odd; obtain ⟨b, hb⟩ := hq_odd; omega
    have hcur2_le_q : cur + 2 ≤ q := by omega
    have hlim_cur : w * cur * (cur + 2) < LIMIT := by
      have hpe : cur ≤ p ^ ep := hcur_le.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hep)
      have hqe : cur + 2 ≤ q ^ eq := hcur2_le_q.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos heq)
      calc w * cur * (cur + 2) ≤ w * p ^ ep * q ^ eq :=
            Nat.mul_le_mul (Nat.mul_le_mul_left w hpe) hqe
        _ < LIMIT := hn_eq ▸ hlim
    have hcop_pq : Nat.Coprime (p ^ ep) (q ^ eq) := ((Nat.coprime_primes hp hq).mpr (by omega)).pow _ _
    have hcop_w : Nat.Coprime w (p ^ ep * q ^ eq) :=
      Nat.Coprime.mul_right (((hp.coprime_iff_not_dvd.mpr hpw).symm).pow_right ep)
        (((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right eq)
    have hsn : sigma 1 n = sigma 1 w * (sigma 1 (p ^ ep) * sigma 1 (q ^ eq)) := by
      rw [hn_eq, mul_assoc, isMultiplicative_sigma.map_mul_of_coprime hcop_w,
        isMultiplicative_sigma.map_mul_of_coprime hcop_pq]
    have hab : 2 * (w * p ^ ep * q ^ eq) < sigma 1 w * (sigma 1 (p ^ ep) * sigma 1 (q ^ eq)) := by
      rw [← hsn, hsig_eq, hn_eq]; omega
    have hub_pq := abundancy_two_primes_bound hp hq hep heq hab
    have hub_cur : 2 * w * (cur - 1) * (cur + 1) < sigma 1 w * cur * (cur + 2) := by
      have hmon1 : p * (cur - 1) ≤ cur * (p - 1) := by
        zify [show 1 ≤ cur by omega, hp.one_lt.le]; nlinarith only [hcur_le]
      have hmon2 : q * (cur + 1) ≤ (cur + 2) * (q - 1) := by
        zify [hq.one_lt.le]; nlinarith only [hcur2_le_q]
      have h1 : 2 * w * (cur - 1) * (cur + 1) * (p * q) < sigma 1 w * cur * (cur + 2) * (p * q) := by
        calc 2 * w * (cur - 1) * (cur + 1) * (p * q)
            = 2 * w * ((p * (cur - 1)) * (q * (cur + 1))) := by ring
          _ ≤ 2 * w * ((cur * (p - 1)) * ((cur + 2) * (q - 1))) :=
                Nat.mul_le_mul_left (2 * w) (Nat.mul_le_mul hmon1 hmon2)
          _ = cur * (cur + 2) * (2 * w * (p - 1) * (q - 1)) := by ring
          _ < cur * (cur + 2) * (sigma 1 w * p * q) :=
                Nat.mul_lt_mul_of_pos_left hub_pq (Nat.mul_pos (by omega) (by omega))
          _ = sigma 1 w * cur * (cur + 2) * (p * q) := by ring
      exact (Nat.mul_lt_mul_right (Nat.mul_pos hp.pos hq.pos)).mp h1
    rw [if_neg (not_le.mpr hlim_cur), if_neg (not_le.mpr hub_cur)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases heq_cur : cur = p
    · subst heq_cur
      have hp3 : cur % 3 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h); omega
      have hp5 : cur % 5 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
      have hp7 : cur % 7 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
      have hp11 : cur % 11 ≠ 0 := fun h => by
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h); omega
      have hpn : cur ∣ n := hn_eq ▸ (dvd_mul_of_dvd_right (dvd_pow_self cur (Nat.ne_of_gt (by omega : 0 < ep))) w).trans (dvd_mul_right _ _)
      have hforbS : (E % cur != 0 && chosenS.any (fun sg => sg % cur == 0)) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq] at h
        obtain ⟨hEp, sg, hsg, hmod⟩ := h
        exact not_dvd_sigma_of_excess hsig_eq hpn hEp
          ((hchS sg hsg).trans (hsn ▸ dvd_mul_right _ _)) (Nat.dvd_of_mod_eq_zero hmod)
      have hp_nf : forb.contains cur = false := by simp [List.contains_eq_mem, hp_forb]
      have hcond_f : ((cur % 3 == 0) || (cur % 5 == 0) || (cur % 7 == 0) || (cur % 11 == 0) ||
          forb.contains cur || (E % cur != 0 && chosenS.any (fun sg => sg % cur == 0))) = false := by
        rw [hp_nf, hforbS]; simp [hp3, hp5, hp7, hp11]
      rw [if_neg (by rw [hcond_f]; decide)] at hok
      have hsp1 : sigma 1 (cur ^ 1) = cur + 1 := by rw [pow_one]; exact sigma_prime_pow_one hp
      have hpow1 : cur ^ 1 = cur := pow_one cur
      have hok' : checkLeft2Exp E maxV5 cur (cur + 2) w (sigma 1 w) v5s forb chosenP chosenS
          (cur ^ 1) (sigma 1 (cur ^ 1)) 8 = true := by rw [hsp1, hpow1]; exact hok
      exact checkLeft2Exp_sound hn_eq hlim hp hq hpw hqw hpq hep heq hp2_le_q (by omega)
        hprim hEs hEpos hsig_eq hv5_bound hv5w hq_forb hchP hchS (le_refl 1) hep hok'
    · have hcur2_le : cur + 2 ≤ p := by
        obtain ⟨a, ha⟩ := hcur_odd; obtain ⟨b, hb⟩ := hp_odd; omega
      have hcur2_odd : Odd (cur + 2) := by obtain ⟨a, ha⟩ := hcur_odd; exact ⟨a + 1, by omega⟩
      exact checkLeft2Tail_sound hn_eq hlim hp hq hpw hqw hp13 hpq hep heq hprim
        hEs hEpos hsig_eq hv5_bound hv5w hp_forb hq_forb hchP hchS hcur2_odd (by omega) hcur2_le hrec

lemma dfsLeft2_sound {n w p q ep eq E maxV5 v5s : ℕ} {forb chosenP chosenS : List ℕ}
    (hn_eq : n = w * p ^ ep * q ^ eq) (hlim : n < LIMIT)
    (hp : p.Prime) (hq : q.Prime) (hpw : ¬ p ∣ w) (hqw : ¬ q ∣ w)
    (hp13 : 13 ≤ p) (hpq : p < q) (hep : 1 ≤ ep) (heq : 1 ≤ eq)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEs : E < sigma 1 w) (hEpos : 0 < E) (hsig_eq : sigma 1 n = 2 * n + E)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hv5w : 5 ^ v5s ∣ sigma 1 w)
    (hp_forb : p ∉ forb) (hq_forb : q ∉ forb)
    (hchP : ∀ r ∈ chosenP, r ∣ w)
    (hchS : ∀ sg ∈ chosenS, sg ∣ sigma 1 w) :
    ∀ {ps : List ℕ}, chainOk ps = true → (∀ x ∈ ps, 13 ≤ x) →
      (∀ x ∈ ps, Odd x) →
      (match ps with | [] => 493 ≤ p | x :: _ => x ≤ p) →
      dfsLeft2 E maxV5 forb ps w (sigma 1 w) v5s chosenP chosenS = true → False
  | [], _, _, _, hlo, hchk => by
    unfold dfsLeft2 at hchk
    exact checkLeft2Tail_sound hn_eq hlim hp hq hpw hqw hp13 hpq hep heq hprim
      hEs hEpos hsig_eq hv5_bound hv5w hp_forb hq_forb hchP hchS ⟨246, by omega⟩ (by omega) hlo hchk
  | [r], _, hr13, hrodd, hlo, hchk => by
    unfold dfsLeft2 at hchk
    exact checkLeft2Tail_sound hn_eq hlim hp hq hpw hqw hp13 hpq hep heq hprim
      hEs hEpos hsig_eq hv5_bound hv5w hp_forb hq_forb hchP hchS
      (hrodd r (by simp)) (hr13 r (by simp)) hlo hchk
  | r :: r2 :: rest, hch, hr13, hrodd, hlo, hchk => by
    unfold dfsLeft2 at hchk
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
    have hr2_le_q : r2 ≤ q := allCompBetween_spec hch.1.2 hq (lt_of_le_of_lt hlo hpq)
    have hlim_cur : w * r * r2 < LIMIT := by
      have hpe : r ≤ p ^ ep := hlo.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hep)
      have hqe : r2 ≤ q ^ eq := hr2_le_q.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos heq)
      calc w * r * r2 ≤ w * p ^ ep * q ^ eq := Nat.mul_le_mul (Nat.mul_le_mul_left w hpe) hqe
        _ < LIMIT := hn_eq ▸ hlim
    have hcop_pq : Nat.Coprime (p ^ ep) (q ^ eq) := ((Nat.coprime_primes hp hq).mpr (by omega)).pow _ _
    have hcop_w : Nat.Coprime w (p ^ ep * q ^ eq) :=
      Nat.Coprime.mul_right (((hp.coprime_iff_not_dvd.mpr hpw).symm).pow_right ep)
        (((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right eq)
    have hsn : sigma 1 n = sigma 1 w * (sigma 1 (p ^ ep) * sigma 1 (q ^ eq)) := by
      rw [hn_eq, mul_assoc, isMultiplicative_sigma.map_mul_of_coprime hcop_w,
        isMultiplicative_sigma.map_mul_of_coprime hcop_pq]
    have hab : 2 * (w * p ^ ep * q ^ eq) < sigma 1 w * (sigma 1 (p ^ ep) * sigma 1 (q ^ eq)) := by
      rw [← hsn, hsig_eq, hn_eq]; omega
    have hub_pq := abundancy_two_primes_bound hp hq hep heq hab
    have hr1 : 1 ≤ r := by have := hr13 r (by simp); omega
    have hr21 : 1 ≤ r2 := by have := hr13 r2 (by simp); omega
    have hub_rr2 : 2 * w * (r - 1) * (r2 - 1) < sigma 1 w * r * r2 := by
      have hmon1 : p * (r - 1) ≤ r * (p - 1) := by
        zify [hr1, hp.one_lt.le]; nlinarith only [hlo]
      have hmon2 : q * (r2 - 1) ≤ r2 * (q - 1) := by
        zify [hr21, hq.one_lt.le]; nlinarith only [hr2_le_q]
      have h1 : 2 * w * (r - 1) * (r2 - 1) * (p * q) < sigma 1 w * r * r2 * (p * q) := by
        calc 2 * w * (r - 1) * (r2 - 1) * (p * q)
            = 2 * w * ((p * (r - 1)) * (q * (r2 - 1))) := by ring
          _ ≤ 2 * w * ((r * (p - 1)) * (r2 * (q - 1))) :=
                Nat.mul_le_mul_left (2 * w) (Nat.mul_le_mul hmon1 hmon2)
          _ = r * r2 * (2 * w * (p - 1) * (q - 1)) := by ring
          _ < r * r2 * (sigma 1 w * p * q) :=
                Nat.mul_lt_mul_of_pos_left hub_pq (Nat.mul_pos (by omega) (by omega))
          _ = sigma 1 w * r * r2 * (p * q) := by ring
      exact (Nat.mul_lt_mul_right (Nat.mul_pos hp.pos hq.pos)).mp h1
    rw [if_neg (not_le.mpr hlim_cur), if_neg (not_le.mpr hub_rr2)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hskip, htake⟩ := hchk
    by_cases hrp : r = p
    · subst hrp
      have hpn : r ∣ n := hn_eq ▸ (dvd_mul_of_dvd_right (dvd_pow_self r (Nat.ne_of_gt (by omega : 0 < ep))) w).trans (dvd_mul_right _ _)
      have hforbS : (E % r != 0 && chosenS.any (fun sg => sg % r == 0)) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq] at h
        obtain ⟨hEp, sg, hsg, hmod⟩ := h
        exact not_dvd_sigma_of_excess hsig_eq hpn hEp
          ((hchS sg hsg).trans (hsn ▸ dvd_mul_right _ _)) (Nat.dvd_of_mod_eq_zero hmod)
      have hp_nf : forb.contains r = false := by simp [List.contains_eq_mem, hp_forb]
      have hcond_f : (forb.contains r || (E % r != 0 && chosenS.any (fun sg => sg % r == 0))) = false := by
        rw [hp_nf, hforbS]; rfl
      rw [if_neg (by rw [hcond_f]; decide)] at htake
      have hsp1 : sigma 1 (r ^ 1) = r + 1 := by rw [pow_one]; exact sigma_prime_pow_one hp
      have hpow1 : r ^ 1 = r := pow_one r
      have htake' : checkLeft2Exp E maxV5 r r2 w (sigma 1 w) v5s forb chosenP chosenS
          (r ^ 1) (sigma 1 (r ^ 1)) 12 = true := by rw [hsp1, hpow1]; exact htake
      exact checkLeft2Exp_sound hn_eq hlim hp hq hpw hqw hpq hep heq hr2_le_q (by omega)
        hprim hEs hEpos hsig_eq hv5_bound hv5w hq_forb hchP hchS (le_refl 1) hep htake'
    · have hrlt : r < p := lt_of_le_of_ne hlo hrp
      have hr2_le_p : r2 ≤ p := allCompBetween_spec hch.1.2 hp hrlt
      exact dfsLeft2_sound hn_eq hlim hp hq hpw hqw hp13 hpq hep heq hprim
        hEs hEpos hsig_eq hv5_bound hv5w hp_forb hq_forb hchP hchS
        hch.2 (fun x hx => hr13 x (by simp [hx])) (fun x hx => hrodd x (by simp [hx])) hr2_le_p hskip


-- ==============================================================================
-- Remaining soundness proofs: dfsSmallEExp, dfsSmallE, checkLoop11..checkRange5
-- ==============================================================================

lemma list_prod_pow_ge_prod {f : ℕ → ℕ} : ∀ {l : List ℕ},
    (∀ p ∈ l, 1 ≤ f p) → l.prod ≤ (l.map (fun p => p ^ f p)).prod
  | [], _ => le_refl 1
  | p :: ps, hf => by
    simp only [List.map_cons, List.prod_cons]
    have h1 : p ≤ p ^ f p := by
      have hp1 : 1 ≤ f p := hf p (by simp)
      rcases Nat.eq_zero_or_pos p with rfl | hpos
      · simp
      · simpa only [pow_one] using Nat.pow_le_pow_right hpos hp1
    exact Nat.mul_le_mul h1 (list_prod_pow_ge_prod (fun x hx => hf x (by simp [hx])))

lemma sigma_prod_pow_mul_pred_lt {f : ℕ → ℕ} : ∀ {l : List ℕ},
    l.Pairwise (· ≠ ·) → (∀ p ∈ l, p.Prime) → (∀ p ∈ l, 1 ≤ f p) →
    l ≠ [] →
    sigma 1 (l.map (fun p => p ^ f p)).prod * (l.map (· - 1)).prod <
      (l.map (fun p => p ^ f p)).prod * l.prod
  | [], _, _, _, hne => absurd rfl hne
  | [p], _, hpr, hf, _ => by
    have hp := hpr p (by simp)
    have h1 := sigma_prime_pow_mul_pred_add_one hp (f p)
    rw [pow_succ] at h1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    omega
  | p :: q :: rest, hpw, hpr, hf, _ => by
    have hp := hpr p (by simp)
    have hpw' := (List.pairwise_cons.mp hpw).2
    have hpr' : ∀ x ∈ q :: rest, x.Prime := fun x hx => hpr x (by simp [hx])
    have hf' : ∀ x ∈ q :: rest, 1 ≤ f x := fun x hx => hf x (by simp [hx])
    have ih := sigma_prod_pow_mul_pred_lt hpw' hpr' hf' (by simp)
    have hcop : Nat.Coprime (p ^ f p) ((q :: rest).map (fun x => x ^ f x)).prod := by
      apply coprime_list_prod_right
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hne := (List.pairwise_cons.mp hpw).1 x hx
      exact ((Nat.coprime_primes hp (hpr' x hx)).mpr hne).pow _ _
    have hmul_sig : sigma 1 ((p :: q :: rest).map (fun x => x ^ f x)).prod =
        sigma 1 (p ^ f p) * sigma 1 ((q :: rest).map (fun x => x ^ f x)).prod := by
      rw [List.map_cons, List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime hcop]
    rw [hmul_sig]
    conv_lhs => rw [List.map_cons, List.prod_cons]
    conv_rhs => rw [List.map_cons, List.prod_cons, List.prod_cons]
    have h1 := sigma_prime_pow_mul_pred_add_one hp (f p)
    rw [pow_succ] at h1
    have hpos1 : 0 < sigma 1 (p ^ f p) * (p - 1) := by
      have h2 : 2 ≤ p ^ f p * p := by
        have := hp.two_le
        have hpe : 1 ≤ p ^ f p := Nat.one_le_pow _ _ hp.pos
        nlinarith
      omega
    have hpos2 : 0 < ((q :: rest).map (fun x => x ^ f x)).prod * (q :: rest).prod := by
      apply Nat.mul_pos <;> apply List.prod_pos
      · intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact pow_pos (hpr' x hx).pos _
      · intro x hx; exact (hpr' x hx).pos
    calc sigma 1 (p ^ f p) * sigma 1 ((q :: rest).map (fun x => x ^ f x)).prod *
            ((p - 1) * ((q :: rest).map (· - 1)).prod)
        = (sigma 1 (p ^ f p) * (p - 1)) *
            (sigma 1 ((q :: rest).map (fun x => x ^ f x)).prod * ((q :: rest).map (· - 1)).prod) := by ring
      _ < (p ^ f p * p) *
            (sigma 1 ((q :: rest).map (fun x => x ^ f x)).prod * ((q :: rest).map (· - 1)).prod) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by
            have h1 := sigma_prod_pow_mul_pred_lt hpw' hpr' hf' (by simp)
            apply Nat.mul_pos
            · rw [sigma_one_apply]
              have hne0 : ((q :: rest).map (fun x => x ^ f x)).prod ≠ 0 := (List.prod_pos fun y hy => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact pow_pos (hpr' x hx).pos _).ne'
              exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd) ⟨1, Nat.one_mem_divisors.mpr hne0⟩
            · exact List.prod_pos fun y hy => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := (hpr' x hx).two_le; omega)
      _ < (p ^ f p * p) * (((q :: rest).map (fun x => x ^ f x)).prod * (q :: rest).prod) :=
          Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos (pow_pos hp.pos _) hp.pos)
      _ = p ^ f p * ((q :: rest).map (fun x => x ^ f x)).prod * (p * (q :: rest).prod) := by ring

lemma abundancy_list_bound {w s : ℕ} {f : ℕ → ℕ} {rem : List ℕ}
    (hpw : rem.Pairwise (· ≠ ·)) (hpr : ∀ p ∈ rem, p.Prime) (hf : ∀ p ∈ rem, 1 ≤ f p)
    (hne : rem ≠ []) (hs : 0 < s)
    (hab : 2 * (w * (rem.map (fun p => p ^ f p)).prod) <
           s * sigma 1 (rem.map (fun p => p ^ f p)).prod) :
    2 * w * (rem.map (· - 1)).prod < s * rem.prod := by
  set M := (rem.map (fun p => p ^ f p)).prod
  have hM_pos : 0 < M := List.prod_pos fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact pow_pos (hpr x hx).pos _
  have hden_pos : 0 < (rem.map (· - 1)).prod := List.prod_pos fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := (hpr x hx).two_le; omega
  have hlt := sigma_prod_pow_mul_pred_lt hpw hpr hf hne
  have h1 : 2 * w * (rem.map (· - 1)).prod * M < s * rem.prod * M := by
    calc 2 * w * (rem.map (· - 1)).prod * M
        = 2 * (w * M) * (rem.map (· - 1)).prod := by ring
      _ < s * sigma 1 M * (rem.map (· - 1)).prod := Nat.mul_lt_mul_of_pos_right hab hden_pos
      _ = s * (sigma 1 M * (rem.map (· - 1)).prod) := by ring
      _ < s * (M * rem.prod) := Nat.mul_lt_mul_of_pos_left hlt hs
      _ = s * rem.prod * M := by ring
  exact (Nat.mul_lt_mul_right hM_pos).mp h1

lemma dfsSmallEExp_sound {n w q E maxV5 remMin v5s : ℕ} {f : ℕ → ℕ}
    {chosenP : List ℕ} {remTail : List ℕ} {recurse : ℕ → ℕ → ℕ → ℕ → Bool}
    (hn_eq : n = w * q ^ f q * (remTail.map (fun p => p ^ f p)).prod)
    (hlim : n < LIMIT) (hq : q.Prime) (hqw : ¬ q ∣ w)
    (hfq : 1 ≤ f q) (hrem_ge : remMin ≤ (remTail.map (fun p => p ^ f p)).prod)
    (hrem_gt1 : 1 < (remTail.map (fun p => p ^ f p)).prod)
    (hcop_tail : Nat.Coprime (w * q ^ f q) (remTail.map (fun p => p ^ f p)).prod)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEs : E < sigma 1 w) (hsig_eq : sigma 1 n = 2 * n + E)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hv5w : 5 ^ v5s ∣ sigma 1 w)
    (hchP : ∀ r ∈ chosenP, r ∣ w)
    (hrec_sound : recurse (w * q ^ f q) (sigma 1 w * sigma 1 (q ^ f q))
        (v5s + count5 5 (sigma 1 (q ^ f q))) (sigma 1 (q ^ f q)) = true → False) :
    ∀ {fuel a : ℕ}, 1 ≤ a → a ≤ f q →
      dfsSmallEExp E maxV5 q remMin w (sigma 1 w) v5s chosenP recurse
        (q ^ a) (sigma 1 (q ^ a)) fuel = true → False
  | 0, _, _, _, h => by simp [dfsSmallEExp] at h
  | fuel + 1, a, ha1, haf, hchk => by
    unfold dfsSmallEExp at hchk
    have hlim_cur : w * q ^ a * remMin < LIMIT := by
      have hqa : q ^ a ≤ q ^ f q := Nat.pow_le_pow_right hq.pos haf
      calc w * q ^ a * remMin ≤ w * q ^ f q * (remTail.map (fun p => p ^ f p)).prod :=
            Nat.mul_le_mul (Nat.mul_le_mul_left w hqa) hrem_ge
        _ < LIMIT := hn_eq ▸ hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a = f q
    · subst ha_eq
      set wq := w * q ^ f q
      have hcop_wq : Nat.Coprime w (q ^ f q) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right (f q)
      have hswq : sigma 1 wq = sigma 1 w * sigma 1 (q ^ f q) :=
        isMultiplicative_sigma.map_mul_of_coprime hcop_wq
      have hsn : sigma 1 n = sigma 1 wq * sigma 1 (remTail.map (fun p => p ^ f p)).prod := by
        dsimp only [wq]
        rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_tail]
      have hnv5_le : v5s + count5 5 (sigma 1 (q ^ f q)) ≤ maxV5 := by
        apply hv5_bound
        rw [pow_add]
        have h1 : 5 ^ v5s * 5 ^ count5 5 (sigma 1 (q ^ f q)) ∣ sigma 1 wq := by
          rw [hswq]; exact mul_dvd_mul hv5w (count5_dvd 5 _)
        exact h1.trans (hsn ▸ dvd_mul_right _ _)
      have hnot_any : chosenP.any (fun r => E % r != 0 && sigma 1 (q ^ f q) % r == 0) = false := by
        rw [Bool.eq_false_iff]; intro hany
        rw [List.any_eq_true] at hany
        obtain ⟨r, hr, hcond⟩ := hany
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
        have hrn : r ∣ n := (hchP r hr).trans (hn_eq ▸ (dvd_mul_right w _).trans (dvd_mul_right _ _))
        have hsp_dvd : sigma 1 (q ^ f q) ∣ sigma 1 n := by
          rw [hsn, hswq]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
        exact not_dvd_sigma_of_excess hsig_eq hrn hcond.1 hsp_dvd (Nat.dvd_of_mod_eq_zero hcond.2)
      have hwq_def : sigma 1 wq < 2 * wq := by
        have hw_pos : 0 < w := by
          by_contra h0; have hw0 : w = 0 := by omega
          subst hw0; simp at hEs
        have hwq_pos : 0 < wq := Nat.mul_pos hw_pos (pow_pos hq.pos (f q))
        have hwq_pdiv : wq ∈ n.properDivisors := by
          refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_right (w * q ^ f q) _, ?_⟩
          rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hrem_gt1 hwq_pos
        have hd := hprim wq hwq_pdiv
        unfold Nat.Deficient at hd
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      have hwq_def' : ¬ (sigma 1 w * sigma 1 (q ^ f q) ≥ 2 * w * q ^ f q) := by
        rw [← hswq, show 2 * w * q ^ f q = 2 * wq by dsimp only [wq]; ring]
        exact not_le.mpr hwq_def
      have hnv5_ng : ¬ (v5s + count5 5 (sigma 1 (q ^ f q)) > maxV5) := Nat.not_lt.mpr hnv5_le
      rw [if_neg hnv5_ng, if_neg (by rw [hnot_any]; decide), if_neg hwq_def'] at hok
      exact hrec_sound hok
    · have ha_next : a + 1 ≤ f q := by omega
      have hpow : q ^ a * q = q ^ (a + 1) := (pow_succ q a).symm
      have hsp : sigma 1 (q ^ a) * q + 1 = sigma 1 (q ^ (a + 1)) :=
        (sigma_prime_pow_succ_eq hq a).symm
      rw [hpow, hsp] at hrec
      exact dfsSmallEExp_sound hn_eq hlim hq hqw hfq hrem_ge hrem_gt1 hcop_tail
        hprim hEs hsig_eq hv5_bound hv5w hchP hrec_sound (by omega) ha_next hrec

lemma dfsSmallE_sound {n E maxV5 : ℕ} {forb : List ℕ} {f : ℕ → ℕ}
    (hlim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEpos : 0 < E) (hsig_eq : sigma 1 n = 2 * n + E)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5) :
    ∀ {ps : List ℕ} {left w v5s : ℕ} {chosenP chosenS rem : List ℕ},
      2 ≤ left →
      rem.length = left →
      n = w * (rem.map (fun p => p ^ f p)).prod →
      rem.Pairwise (· < ·) →
      (∀ p ∈ rem, p.Prime) →
      (∀ p ∈ rem, 13 ≤ p) →
      (∀ p ∈ rem, 1 ≤ f p) →
      (∀ p ∈ rem, ¬ p ∣ w) →
      (∀ p ∈ rem, p ∉ forb) →
      E < sigma 1 w →
      5 ^ v5s ∣ sigma 1 w →
      (∀ r ∈ chosenP, r ∣ w) →
      (∀ sg ∈ chosenS, sg ∣ sigma 1 w) →
      chainOk ps = true →
      (∀ x ∈ ps, 13 ≤ x) →
      (∀ x ∈ ps, Odd x) →
      (∀ x, ps.head? = some x → ∀ p, rem.head? = some p → x ≤ p) →
      (ps = [] → ∀ p, rem.head? = some p → 493 ≤ p) →
      dfsSmallE E maxV5 forb ps ps.length left w (sigma 1 w) v5s chosenP chosenS = true → False
  | ps, left, w, v5s, chosenP, chosenS, rem, hleft2, hremlen, hn_eq, hpw, hpr, hr13, hfr, hnotw, hforb,
      hEs, hv5w, hchP, hchS, hch, hps13, hpsodd, hlo, hlo_nil, hchk => by
    match left with
    | 0 => omega
    | 1 => omega
    | 2 =>
      rcases rem with _ | ⟨p, _ | ⟨q, _ | _⟩⟩ <;> try (simp at hremlen)
      unfold dfsSmallE at hchk
      have hp := hpr p (by simp)
      have hq := hpr q (by simp)
      have hpq : p < q := (List.pairwise_cons.mp hpw).1 q (by simp)
      have hn_eq' : n = w * p ^ f p * q ^ f q := by
        simpa [List.map_cons, List.prod_cons, mul_assoc] using hn_eq
      cases ps with
      | nil =>
        exact dfsLeft2_sound hn_eq' hlim hp hq (hnotw p (by simp)) (hnotw q (by simp))
          (hr13 p (by simp)) hpq (hfr p (by simp)) (hfr q (by simp)) hprim hEs hEpos hsig_eq
          hv5_bound hv5w (hforb p (by simp)) (hforb q (by simp)) hchP hchS hch hps13 hpsodd
          (hlo_nil rfl p rfl) hchk
      | cons x xs =>
        exact dfsLeft2_sound hn_eq' hlim hp hq (hnotw p (by simp)) (hnotw q (by simp))
          (hr13 p (by simp)) hpq (hfr p (by simp)) (hfr q (by simp)) hprim hEs hEpos hsig_eq
          hv5_bound hv5w (hforb p (by simp)) (hforb q (by simp)) hchP hchS hch hps13 hpsodd
          (hlo x rfl p rfl) hchk
    | left' + 3 =>
      cases ps with
      | nil => simp [dfsSmallE] at hchk
      | cons r rest =>
        unfold dfsSmallE at hchk
        by_cases hshort : (r :: rest).length < left' + 3
        · rw [if_pos hshort] at hchk; simp at hchk
        · rw [if_neg hshort] at hchk
          rw [listProdDen_eq] at hchk
          dsimp only at hchk
          have hps2 : ∀ x ∈ r :: rest, 2 ≤ x := fun x hx => by have := hps13 x hx; omega
          have hf2 := forall2_ge_of_chainOk hch hpw hpr (by omega)
            (fun a b ha hb => hlo a ha b hb)
          rw [hremlen] at hf2
          have hprod_le := prod_le_of_forall2 hf2
          have hpow_ge := list_prod_pow_ge_prod hfr
          have hlim_cur : w * ((r :: rest).take (left' + 3)).prod < LIMIT := by
            calc w * ((r :: rest).take (left' + 3)).prod
                ≤ w * rem.prod := Nat.mul_le_mul_left w hprod_le
              _ ≤ w * (rem.map (fun p => p ^ f p)).prod := Nat.mul_le_mul_left w hpow_ge
              _ < LIMIT := hn_eq ▸ hlim
          have hcop_w : Nat.Coprime w (rem.map (fun p => p ^ f p)).prod := by
            apply coprime_list_prod_right
            intro y hy
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact (((hpr x hx).coprime_iff_not_dvd.mpr (hnotw x hx)).symm).pow_right _
          have hsn : sigma 1 n = sigma 1 w * sigma 1 (rem.map (fun p => p ^ f p)).prod := by
            rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w]
          have hab : 2 * (w * (rem.map (fun p => p ^ f p)).prod) <
              sigma 1 w * sigma 1 (rem.map (fun p => p ^ f p)).prod := by
            rw [← hsn, hsig_eq, hn_eq]; omega
          have hrem_ne : rem ≠ [] := by intro h; simp [h] at hremlen
          have hpw_ne : rem.Pairwise (· ≠ ·) := hpw.imp (fun h => ne_of_lt h)
          have hub_rem := abundancy_list_bound hpw_ne hpr hfr hrem_ne (by omega) hab
          have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => hps2 x (List.mem_of_mem_take hx))
          have hden_pos : 0 < (((r :: rest).take (left' + 3)).map (· - 1)).prod := by
            apply List.prod_pos
            intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            have := hps2 x (List.mem_of_mem_take hx); omega
          have hub_take : 2 * w * (((r :: rest).take (left' + 3)).map (· - 1)).prod <
              sigma 1 w * ((r :: rest).take (left' + 3)).prod := by
            have h1 : 2 * w * (((r :: rest).take (left' + 3)).map (· - 1)).prod * (rem.map (· - 1)).prod <
                sigma 1 w * ((r :: rest).take (left' + 3)).prod * (rem.map (· - 1)).prod := by
              calc 2 * w * (((r :: rest).take (left' + 3)).map (· - 1)).prod * (rem.map (· - 1)).prod
                  = (((r :: rest).take (left' + 3)).map (· - 1)).prod * (2 * w * (rem.map (· - 1)).prod) := by ring
                _ < (((r :: rest).take (left' + 3)).map (· - 1)).prod * (sigma 1 w * rem.prod) :=
                      Nat.mul_lt_mul_of_pos_left hub_rem hden_pos
                _ = sigma 1 w * (rem.prod * (((r :: rest).take (left' + 3)).map (· - 1)).prod) := by ring
                _ ≤ sigma 1 w * ((rem.map (· - 1)).prod * ((r :: rest).take (left' + 3)).prod) :=
                      Nat.mul_le_mul_left _ hpp
                _ = sigma 1 w * ((r :: rest).take (left' + 3)).prod * (rem.map (· - 1)).prod := by ring
            have hrem_den_pos : 0 < (rem.map (· - 1)).prod := List.prod_pos fun y hy => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; have := (hpr x hx).two_le; omega
            exact (Nat.mul_lt_mul_right hrem_den_pos).mp h1
          rw [if_neg (by omega), if_neg (by omega)] at hchk
          simp only [Bool.and_eq_true] at hchk
          obtain ⟨hskip, htake⟩ := hchk
          have hch' : chainOk rest = true := by
            cases rest with
            | nil => rfl
            | cons r2 rest' =>
              simp only [chainOk, Bool.and_eq_true] at hch; exact hch.2
          have hlen_sub : (r :: rest).length - 1 = rest.length := by simp
          cases rem with
          | nil => simp at hremlen
          | cons p rem' =>
            have hrp : r ≤ p := hlo r rfl p rfl
            by_cases heqp : r = p
            · subst heqp
              have hp := hpr r (by simp)
              have hrn : r ∣ n := by
                rw [hn_eq]; simp only [List.map_cons, List.prod_cons]
                exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self r (by have := hfr r (by simp); omega)) _) w
              have hforbS : (E % r != 0 && chosenS.any (fun sg => sg % r == 0)) = false := by
                rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq] at h
                obtain ⟨hEr, sg, hsg, hmod⟩ := h
                exact not_dvd_sigma_of_excess hsig_eq hrn hEr
                  ((hchS sg hsg).trans (hsn ▸ dvd_mul_right _ _)) (Nat.dvd_of_mod_eq_zero hmod)
              have hr_nf : forb.contains r = false := by simp [List.contains_eq_mem, hforb r (by simp)]
              have hcond_f : (forb.contains r || (E % r != 0 && chosenS.any (fun sg => sg % r == 0))) = false := by
                rw [hr_nf, hforbS]; rfl
              rw [if_neg (by rw [hcond_f]; decide)] at htake
              rw [listProdDen_eq] at htake
              dsimp only at htake
              have hrem'_len : rem'.length = left' + 2 := by simp at hremlen; omega
              have hpw' : rem'.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
              have hpr' : ∀ x ∈ rem', x.Prime := fun x hx => hpr x (by simp [hx])
              have hlo_rest : ∀ x, rest.head? = some x → ∀ q, rem'.head? = some q → x ≤ q := by
                intro x hx q hqhead
                cases rest with
                | nil => simp at hx
                | cons r2 rest' =>
                  simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
                  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
                  have hqmem : q ∈ rem' := List.mem_of_head? hqhead
                  exact allCompBetween_spec hch.1.2 (hpr' q hqmem) ((List.pairwise_cons.mp hpw).1 q hqmem)
              have hlo_nil_rest : rest = [] → ∀ q, rem'.head? = some q → 493 ≤ q := by
                intro hnil; simp [hnil] at hshort
              have hf2' := forall2_ge_of_chainOk hch' hpw' hpr' (by simp at hshort; omega)
                (fun a b ha hb => hlo_rest a ha b hb)
              rw [hrem'_len] at hf2'
              have hrem_ge : (rest.take (left' + 2)).prod ≤ (rem'.map (fun x => x ^ f x)).prod :=
                (prod_le_of_forall2 hf2').trans (list_prod_pow_ge_prod (fun x hx => hfr x (by simp [hx])))
              have hrem_gt1 : 1 < (rem'.map (fun x => x ^ f x)).prod := by
                cases rem' with
                | nil => simp at hrem'_len
                | cons p2 rem'' =>
                  simp only [List.map_cons, List.prod_cons]
                  have hp2 : 1 < p2 ^ f p2 := one_lt_pow₀ (hpr' p2 (by simp)).one_lt (by have := hfr p2 (by simp); omega)
                  have hpos : 1 ≤ (rem''.map (fun x => x ^ f x)).prod := Nat.succ_le_of_lt (List.prod_pos fun y hy => by
                    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact pow_pos (hpr' x (by simp [hx])).pos _)
                  nlinarith
              have hn_eq' : n = w * r ^ f r * (rem'.map (fun x => x ^ f x)).prod := by
                simpa [List.map_cons, List.prod_cons, mul_assoc] using hn_eq
              have hcop_tail : Nat.Coprime (w * r ^ f r) (rem'.map (fun x => x ^ f x)).prod := by
                apply coprime_list_prod_right
                intro y hy
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                apply Nat.Coprime.mul_left
                · exact (((hpr' x hx).coprime_iff_not_dvd.mpr (hnotw x (by simp [hx]))).symm).pow_right _
                · have hne : r ≠ x := ne_of_lt ((List.pairwise_cons.mp hpw).1 x hx)
                  exact ((Nat.coprime_primes hp (hpr' x hx)).mpr hne).pow _ _
              have hsp1 : sigma 1 (r ^ 1) = r + 1 := by rw [pow_one]; exact sigma_prime_pow_one hp
              have hpow1 : r ^ 1 = r := pow_one r
              have htake' : dfsSmallEExp E maxV5 r (rest.take (left' + 2)).prod w (sigma 1 w) v5s chosenP
                  (fun nw ns nv5 sp =>
                    dfsSmallE E maxV5 forb rest ((r :: rest).length - 1) (left' + 2) nw ns nv5
                      (r :: chosenP) (sp :: chosenS))
                  (r ^ 1) (sigma 1 (r ^ 1)) 15 = true := by rw [hsp1, hpow1]; exact htake
              apply dfsSmallEExp_sound hn_eq' hlim hp (hnotw r (by simp)) (hfr r (by simp))
                hrem_ge hrem_gt1 hcop_tail hprim hEs hsig_eq hv5_bound hv5w hchP ?_ (le_refl 1)
                (hfr r (by simp)) htake'
              intro hrec_ok
              rw [hlen_sub] at hrec_ok
              set wr := w * r ^ f r
              have hcop_wr : Nat.Coprime w (r ^ f r) :=
                ((hp.coprime_iff_not_dvd.mpr (hnotw r (by simp))).symm).pow_right _
              have hswr : sigma 1 wr = sigma 1 w * sigma 1 (r ^ f r) :=
                isMultiplicative_sigma.map_mul_of_coprime hcop_wr
              rw [← hswr] at hrec_ok
              have hEs' : E < sigma 1 wr := by
                rw [hswr]
                have h1 : 1 ≤ sigma 1 (r ^ f r) := by
                  rw [sigma_one_apply_prime_pow hp]
                  have h0 : (1 : ℕ) = r ^ 0 := (pow_zero r).symm
                  rw [h0]
                  exact Finset.single_le_sum (f := fun i => r ^ i) (fun _ _ => Nat.zero_le _)
                    (Finset.mem_range.mpr (Nat.zero_lt_succ (f r)))
                calc E < sigma 1 w := hEs
                  _ = sigma 1 w * 1 := (mul_one _).symm
                  _ ≤ sigma 1 w * sigma 1 (r ^ f r) := Nat.mul_le_mul_left _ h1
              have hv5' : 5 ^ (v5s + count5 5 (sigma 1 (r ^ f r))) ∣ sigma 1 wr := by
                rw [pow_add, hswr]; exact mul_dvd_mul hv5w (count5_dvd 5 _)
              have hnotwr : ∀ x ∈ rem', ¬ x ∣ wr := by
                intro x hx hdiv
                rcases (hpr' x hx).dvd_mul.mp hdiv with h | h
                · exact hnotw x (by simp [hx]) h
                · have := (Nat.prime_dvd_prime_iff_eq (hpr' x hx) hp).mp ((hpr' x hx).dvd_of_dvd_pow h)
                  have hlt := (List.pairwise_cons.mp hpw).1 x hx
                  omega
              have hchP' : ∀ x ∈ r :: chosenP, x ∣ wr := by
                intro x hx; simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact dvd_mul_of_dvd_right (dvd_pow_self x (Nat.ne_of_gt (by have := hfr x (by simp); omega))) w
                · exact (hchP x hx).trans (dvd_mul_right w _)
              have hchS' : ∀ sg ∈ sigma 1 (r ^ f r) :: chosenS, sg ∣ sigma 1 wr := by
                intro sg hsg; simp only [List.mem_cons] at hsg
                rcases hsg with rfl | hsg
                · rw [hswr]; exact dvd_mul_left _ _
                · rw [hswr]; exact (hchS sg hsg).trans (dvd_mul_right _ _)
              exact dfsSmallE_sound hlim hprim hEpos hsig_eq hv5_bound (by omega) hrem'_len hn_eq'
                hpw' hpr' (fun x hx => hr13 x (by simp [hx])) (fun x hx => hfr x (by simp [hx]))
                hnotwr (fun x hx => hforb x (by simp [hx])) hEs' hv5' hchP' hchS' hch'
                (fun x hx => hps13 x (by simp [hx])) (fun x hx => hpsodd x (by simp [hx]))
                hlo_rest hlo_nil_rest hrec_ok
            · have hrlt : r < p := lt_of_le_of_ne hrp heqp
              have hlo_rest : ∀ x, rest.head? = some x → ∀ q, (p :: rem').head? = some q → x ≤ q := by
                intro x hx q hqhead
                cases rest with
                | nil => simp at hx
                | cons r2 rest' =>
                  simp only [List.head?_cons, Option.some.injEq] at hx hqhead
                  subst hx; subst hqhead
                  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
                  exact allCompBetween_spec hch.1.2 (hpr p (by simp)) hrlt
              have hlo_nil_rest : rest = [] → ∀ q, (p :: rem').head? = some q → 493 ≤ q := by
                intro hnil; simp [hnil] at hshort
              rw [hlen_sub] at hskip
              exact dfsSmallE_sound hlim hprim hEpos hsig_eq hv5_bound hleft2 hremlen hn_eq
                hpw hpr hr13 hfr hnotw hforb hEs hv5w hchP hchS hch'
                (fun x hx => hps13 x (by simp [hx])) (fun x hx => hpsodd x (by simp [hx]))
                hlo_rest hlo_nil_rest hskip


-- ==============================================================================
-- Section 7: Outer loops (5, 7, 11) soundness, small-excess checks, and main theorem
-- ==============================================================================

theorem smallPrimes_ge13 : ∀ x ∈ smallPrimes, 13 ≤ x := by decide
theorem smallPrimes_odd : ∀ x ∈ smallPrimes, Odd x := by
  intro x hx
  have h : smallPrimes.all (fun p => p % 2 == 1) = true := by decide
  have hx1 := (List.all_eq_true.mp h) x hx
  exact Nat.odd_iff.mpr (by simpa using hx1)

lemma checkLoop11_sound {n E maxV5 e5 e7 e11 : ℕ} {forb : List ℕ} {f : ℕ → ℕ} {rem : List ℕ}
    (hn_eq : n = 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod)
    (hlim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEpos : 0 < E) (hE58 : E ≤ 58) (hsig_eq : sigma 1 n = 2 * n + E)
    (he5 : 1 ≤ e5) (he7 : 1 ≤ e7) (he11 : 1 ≤ e11)
    (hrem_len : rem.length = 7) (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ p ∈ rem, p.Prime) (hr13 : ∀ p ∈ rem, 13 ≤ p) (hfr : ∀ p ∈ rem, 1 ≤ f p)
    (hforb : ∀ p ∈ rem, p ∉ forb)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hmin7_le : min7Rest ≤ (rem.map (fun p => p ^ f p)).prod) :
    ∀ {fuel a11 : ℕ}, 1 ≤ a11 → a11 ≤ e11 →
      checkLoop11 E maxV5 forb (5 ^ e5) (sigma 1 (5 ^ e5)) (7 ^ e7) (sigma 1 (7 ^ e7))
        (count5 5 (sigma 1 (7 ^ e7))) (11 ^ a11) (sigma 1 (11 ^ a11)) fuel = true → False
  | 0, _, _, _, h => by simp [checkLoop11] at h
  | fuel + 1, a11, ha1, hae, hchk => by
    unfold checkLoop11 at hchk
    have h11_le : 11 ^ a11 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by omega) hae
    have hlim_cur : 5 ^ e5 * 7 ^ e7 * 11 ^ a11 * min7Rest < LIMIT := by
      calc 5 ^ e5 * 7 ^ e7 * 11 ^ a11 * min7Rest
          ≤ 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h11_le) hmin7_le
        _ < LIMIT := hn_eq ▸ hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a11 = e11
    · subst ha_eq
      set w := 5 ^ e5 * 7 ^ e7 * 11 ^ a11
      have hcop57 : Nat.Coprime (5 ^ e5) (7 ^ e7) := (by decide : Nat.Coprime 5 7).pow _ _
      have hcop57_11 : Nat.Coprime (5 ^ e5 * 7 ^ e7) (11 ^ a11) :=
        Nat.Coprime.mul_left ((by decide : Nat.Coprime 5 11).pow _ _) ((by decide : Nat.Coprime 7 11).pow _ _)
      have hsw : sigma 1 w = sigma 1 (5 ^ e5) * sigma 1 (7 ^ e7) * sigma 1 (11 ^ a11) := by
        dsimp only [w]
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop57_11,
          isMultiplicative_sigma.map_mul_of_coprime hcop57]
      have hnotw : ∀ p ∈ rem, ¬ p ∣ w := by
        intro p hp hpw'
        have hpp := hpr p hp
        have hp13 := hr13 p hp
        rcases hpp.dvd_mul.mp hpw' with h57 | h11'
        · rcases hpp.dvd_mul.mp h57 with h5' | h7'
          · have := (Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (hpp.dvd_of_dvd_pow h5'); omega
          · have := (Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (hpp.dvd_of_dvd_pow h7'); omega
        · have := (Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp (hpp.dvd_of_dvd_pow h11'); omega
      have hcop_w : Nat.Coprime w (rem.map (fun p => p ^ f p)).prod := by
        apply coprime_list_prod_right
        intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        exact (((hpr x hx).coprime_iff_not_dvd.mpr (hnotw x hx)).symm).pow_right _
      have hsn : sigma 1 n = sigma 1 w * sigma 1 (rem.map (fun p => p ^ f p)).prod := by
        rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w]
      have h5n : 5 ∣ n := hn_eq ▸ ((dvd_pow_self 5 (by omega)).trans (dvd_mul_right _ _)).trans
        ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
      have h7n : 7 ∣ n := hn_eq ▸ ((dvd_pow_self 7 (by omega)).trans (dvd_mul_left _ _)).trans
        ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
      have h11n : 11 ∣ n := hn_eq ▸ ((dvd_pow_self 11 (by omega)).trans (dvd_mul_left _ _)).trans
        (dvd_mul_right _ _)
      have hs5_dvd : sigma 1 (5 ^ e5) ∣ sigma 1 n := by
        rw [hsn, hsw]; exact ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
      have hs7_dvd : sigma 1 (7 ^ e7) ∣ sigma 1 n := by
        rw [hsn, hsw]; exact ((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
      have hs11_dvd : sigma 1 (11 ^ a11) ∣ sigma 1 n := by
        rw [hsn, hsw]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
      have hv5_w : 5 ^ (count5 5 (sigma 1 (7 ^ e7)) + count5 5 (sigma 1 (11 ^ a11))) ∣ sigma 1 w := by
        rw [pow_add, hsw]
        exact (mul_dvd_mul (count5_dvd 5 _) (count5_dvd 5 _)).trans
          (by rw [mul_assoc]; exact dvd_mul_left _ _)
      have hnv5_le : count5 5 (sigma 1 (7 ^ e7)) + count5 5 (sigma 1 (11 ^ a11)) ≤ maxV5 :=
        hv5_bound _ (hv5_w.trans (hsn ▸ dvd_mul_right _ _))
      have hbad1 : (E % 5 != 0 && sigma 1 (11 ^ a11) % 5 == 0) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
        exact not_dvd_sigma_of_excess hsig_eq h5n h.1 hs11_dvd (Nat.dvd_of_mod_eq_zero h.2)
      have hbad2 : (E % 7 != 0 && sigma 1 (11 ^ a11) % 7 == 0) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
        exact not_dvd_sigma_of_excess hsig_eq h7n h.1 hs11_dvd (Nat.dvd_of_mod_eq_zero h.2)
      have hbad3 : (E % 11 != 0 && (sigma 1 (5 ^ e5) % 11 == 0 || sigma 1 (7 ^ e7) % 11 == 0)) = false := by
        rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
        rcases h.2 with hm | hm
        · exact not_dvd_sigma_of_excess hsig_eq h11n h.1 hs5_dvd (Nat.dvd_of_mod_eq_zero hm)
        · exact not_dvd_sigma_of_excess hsig_eq h11n h.1 hs7_dvd (Nat.dvd_of_mod_eq_zero hm)
      have hcond_f : (decide (count5 5 (sigma 1 (7 ^ e7)) + count5 5 (sigma 1 (11 ^ a11)) > maxV5) ||
          (E % 5 != 0 && sigma 1 (11 ^ a11) % 5 == 0) ||
          (E % 7 != 0 && sigma 1 (11 ^ a11) % 7 == 0) ||
          (E % 11 != 0 && (sigma 1 (5 ^ e5) % 11 == 0 || sigma 1 (7 ^ e7) % 11 == 0))) = false := by
        simp [show ¬ (count5 5 (sigma 1 (7 ^ e7)) + count5 5 (sigma 1 (11 ^ a11)) > maxV5) by omega,
          hbad1, hbad2, hbad3]
      have hw_def : sigma 1 w < 2 * w := by
        have hw_pos : 0 < w := by positivity
        have hrem_gt1 : 1 < (rem.map (fun p => p ^ f p)).prod := by
          have : 1 < min7Rest := by decide
          omega
        have hw_pdiv : w ∈ n.properDivisors := by
          refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_right w _, ?_⟩
          rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hrem_gt1 hw_pos
        have hd := hprim w hw_pdiv
        unfold Nat.Deficient at hd
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      have hw_def' : ¬ (sigma 1 (5 ^ e5) * sigma 1 (7 ^ e7) * sigma 1 (11 ^ a11) ≥ 2 * (5 ^ e5 * 7 ^ e7 * 11 ^ a11)) := by
        rw [← hsw]; exact not_le.mpr hw_def
      rw [if_neg (by rw [hcond_f]; decide), if_neg hw_def'] at hok
      rw [← hsw] at hok
      have hEs : E < sigma 1 w := by
        have hw_ge : 385 ≤ w := by
          have h5 : 5 ≤ 5 ^ e5 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 5) he5
          have h7 : 7 ≤ 7 ^ e7 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 7) he7
          have h11 : 11 ≤ 11 ^ a11 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 11) ha1
          have h57 : 5 * 7 ≤ 5 ^ e5 * 7 ^ e7 := Nat.mul_le_mul h5 h7
          have h5711 : 5 * 7 * 11 ≤ 5 ^ e5 * 7 ^ e7 * 11 ^ a11 := Nat.mul_le_mul h57 h11
          dsimp only [w]; omega
        have hsw_ge : w ≤ sigma 1 w := by
          rw [sigma_one_apply]
          exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
            (Nat.mem_divisors_self w (by omega))
        omega
      have hchP : ∀ r ∈ [5, 7, 11], r ∣ w := by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ((dvd_pow_self 5 (by omega)).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
        · exact ((dvd_pow_self 7 (by omega)).trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)
        · exact (dvd_pow_self 11 (by omega)).trans (dvd_mul_left _ _)
      have hchS : ∀ sg ∈ [sigma 1 (5 ^ e5), sigma 1 (7 ^ e7), sigma 1 (11 ^ a11)], sg ∣ sigma 1 w := by
        intro sg hsg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsg
        rw [hsw]
        rcases hsg with rfl | rfl | rfl
        · exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
        · exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
        · exact dvd_mul_left _ _
      exact dfsSmallE_sound hlim hprim hEpos hsig_eq hv5_bound (by omega) hrem_len hn_eq
        hpw hpr hr13 hfr hnotw hforb hEs hv5_w hchP hchS smallPrimes_chainOk
        smallPrimes_ge13 smallPrimes_odd
        (fun x hx p hp => by simp [smallPrimes] at hx; subst hx; exact hr13 p (List.mem_of_head? hp))
        (fun hnil => by simp [smallPrimes] at hnil) hok
    · have ha_next : a11 + 1 ≤ e11 := by omega
      have hpow : 11 ^ a11 * 11 = 11 ^ (a11 + 1) := (pow_succ 11 a11).symm
      have hsp : sigma 1 (11 ^ a11) * 11 + 1 = sigma 1 (11 ^ (a11 + 1)) :=
        (sigma_prime_pow_succ_eq (by decide) a11).symm
      rw [hpow, hsp] at hrec
      exact checkLoop11_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he7 he11 hrem_len
        hpw hpr hr13 hfr hforb hv5_bound hmin7_le (by omega) ha_next hrec

lemma checkOne57_sound {n E maxV5 e5 e7 e11 : ℕ} {forb : List ℕ} {f : ℕ → ℕ} {rem : List ℕ}
    (hn_eq : n = 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod)
    (hlim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEpos : 0 < E) (hE58 : E ≤ 58) (hsig_eq : sigma 1 n = 2 * n + E)
    (he5 : 1 ≤ e5) (he7 : 1 ≤ e7) (he11 : 1 ≤ e11)
    (hrem_len : rem.length = 7) (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ p ∈ rem, p.Prime) (hr13 : ∀ p ∈ rem, 13 ≤ p) (hfr : ∀ p ∈ rem, 1 ≤ f p)
    (hforb : ∀ p ∈ rem, p ∉ forb)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hmin7_le : min7Rest ≤ (rem.map (fun p => p ^ f p)).prod)
    (hchk : checkOne57 E maxV5 forb (5 ^ e5) (sigma 1 (5 ^ e5)) (7 ^ e7) (sigma 1 (7 ^ e7)) = true) : False := by
  unfold checkOne57 at hchk
  have h5n : 5 ∣ n := hn_eq ▸ ((dvd_pow_self 5 (by omega)).trans (dvd_mul_right _ _)).trans
    ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have h7n : 7 ∣ n := hn_eq ▸ ((dvd_pow_self 7 (by omega)).trans (dvd_mul_left _ _)).trans
    ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hcop57 : Nat.Coprime (5 ^ e5) (7 ^ e7) := (by decide : Nat.Coprime 5 7).pow _ _
  have hcop57_11 : Nat.Coprime (5 ^ e5 * 7 ^ e7) (11 ^ e11) :=
    Nat.Coprime.mul_left ((by decide : Nat.Coprime 5 11).pow _ _) ((by decide : Nat.Coprime 7 11).pow _ _)
  have hcop_w : Nat.Coprime (5 ^ e5 * 7 ^ e7 * 11 ^ e11) (rem.map (fun p => p ^ f p)).prod := by
    apply coprime_list_prod_right
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hpp := hpr x hx; have hx13 := hr13 x hx
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.mul_left
      · exact ((Nat.coprime_primes (by decide) hpp).mpr (by omega)).pow_left _
      · exact ((Nat.coprime_primes (by decide) hpp).mpr (by omega)).pow_left _
    · exact ((Nat.coprime_primes (by decide) hpp).mpr (by omega)).pow_left _
  have hsn : sigma 1 n = sigma 1 (5 ^ e5) * sigma 1 (7 ^ e7) * sigma 1 (11 ^ e11) *
      sigma 1 (rem.map (fun p => p ^ f p)).prod := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w,
      isMultiplicative_sigma.map_mul_of_coprime hcop57_11,
      isMultiplicative_sigma.map_mul_of_coprime hcop57]
  have hs5_dvd : sigma 1 (5 ^ e5) ∣ sigma 1 n := by
    rw [hsn]; exact ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hs7_dvd : sigma 1 (7 ^ e7) ∣ sigma 1 n := by
    rw [hsn]; exact ((dvd_mul_left _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hbad57 : ((E % 5 != 0 && sigma 1 (7 ^ e7) % 5 == 0) ||
      (E % 7 != 0 && sigma 1 (5 ^ e5) % 7 == 0)) = false := by
    rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with ⟨hE5, hm⟩ | ⟨hE7, hm⟩
    · exact not_dvd_sigma_of_excess hsig_eq h5n hE5 hs7_dvd (Nat.dvd_of_mod_eq_zero hm)
    · exact not_dvd_sigma_of_excess hsig_eq h7n hE7 hs5_dvd (Nat.dvd_of_mod_eq_zero hm)
  have hv5_7 : count5 5 (sigma 1 (7 ^ e7)) ≤ maxV5 :=
    hv5_bound _ ((count5_dvd 5 _).trans hs7_dvd)
  rw [if_neg (by rw [hbad57]; decide), if_neg (by omega)] at hchk
  have h11_1 : (11 : ℕ) = 11 ^ 1 := rfl
  have hs11_1 : (12 : ℕ) = sigma 1 (11 ^ 1) := by decide
  rw [h11_1, hs11_1] at hchk
  exact checkLoop11_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he7 he11 hrem_len
    hpw hpr hr13 hfr hforb hv5_bound hmin7_le (le_refl 1) he11 hchk

lemma checkRange7_sound {n E maxV5 e5 e7 e11 : ℕ} {forb : List ℕ} {f : ℕ → ℕ} {rem : List ℕ}
    (hn_eq : n = 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod)
    (hlim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEpos : 0 < E) (hE58 : E ≤ 58) (hsig_eq : sigma 1 n = 2 * n + E)
    (he5 : 1 ≤ e5) (he7 : 1 ≤ e7) (he11 : 1 ≤ e11)
    (hrem_len : rem.length = 7) (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ p ∈ rem, p.Prime) (hr13 : ∀ p ∈ rem, 13 ≤ p) (hfr : ∀ p ∈ rem, 1 ≤ f p)
    (hforb : ∀ p ∈ rem, p ∉ forb)
    (hv5_bound : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ maxV5)
    (hmin7_le : min7Rest ≤ (rem.map (fun p => p ^ f p)).prod) :
    ∀ {fuel a7 : ℕ}, 1 ≤ a7 → a7 ≤ e7 →
      checkRange7 E maxV5 forb (5 ^ e5) (sigma 1 (5 ^ e5)) (7 ^ a7) (sigma 1 (7 ^ a7)) fuel = true → False
  | 0, _, _, _, h => by simp [checkRange7] at h
  | fuel + 1, a7, ha1, hae, hchk => by
    unfold checkRange7 at hchk
    have h7_le : 7 ^ a7 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by omega) hae
    have h11_le : 11 ≤ 11 ^ e11 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 11) he11
    have hlim_cur : 5 ^ e5 * 7 ^ a7 * 11 * min7Rest < LIMIT := by
      calc 5 ^ e5 * 7 ^ a7 * 11 * min7Rest
          ≤ 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h7_le) h11_le) hmin7_le
        _ < LIMIT := hn_eq ▸ hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a7 = e7
    · subst ha_eq
      exact checkOne57_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he7 he11 hrem_len
        hpw hpr hr13 hfr hforb hv5_bound hmin7_le hok
    · have ha_next : a7 + 1 ≤ e7 := by omega
      have hpow : 7 ^ a7 * 7 = 7 ^ (a7 + 1) := (pow_succ 7 a7).symm
      have hsp : sigma 1 (7 ^ a7) * 7 + 1 = sigma 1 (7 ^ (a7 + 1)) :=
        (sigma_prime_pow_succ_eq (by decide) a7).symm
      rw [hpow, hsp] at hrec
      exact checkRange7_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he7 he11 hrem_len
        hpw hpr hr13 hfr hforb hv5_bound hmin7_le (by omega) ha_next hrec

lemma v5_bound_of_exp {n E e5 : ℕ} (hEpos : 0 < E) (hE58 : E ≤ 58)
    (hsig_eq : sigma 1 n = 2 * n + E) (h5pow : 5 ^ e5 ∣ n)
    (he5_gt : count5 5 E < e5) : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ count5 5 E := by
  intro k hk
  by_contra hgt
  have h1 : 5 ^ (count5 5 E + 1) ∣ sigma 1 n := (pow_dvd_pow 5 (by omega)).trans hk
  have h2 : 5 ^ (count5 5 E + 1) ∣ 2 * n :=
    ((pow_dvd_pow 5 (by omega)).trans h5pow).trans (dvd_mul_left n 2)
  have h3 : 5 ^ (count5 5 E + 1) ∣ E := (Nat.dvd_add_right h2).mp (hsig_eq ▸ h1)
  exact not_pow5_dvd_of_count5 5 E hEpos (by omega) h3

lemma v5_bound_99 {n : ℕ} (hn0 : n ≠ 0) (hlim : n < LIMIT) : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ 99 := by
  intro k hk
  by_contra hgt
  have h100 : 5 ^ 100 ∣ sigma 1 n := (pow_dvd_pow 5 (by omega)).trans hk
  have hsig_pos : 0 < sigma 1 n := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd) ⟨1, Nat.one_mem_divisors.mpr hn0⟩
  have hle := Nat.le_of_dvd hsig_pos h100
  have hsig_lt : sigma 1 n < n * n + 1 := by
    rw [sigma_one_apply]
    have hcard : n.divisors.card ≤ n := by
      have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hsum : ∑ d ∈ n.divisors, d ≤ ∑ _ ∈ n.divisors, n :=
      Finset.sum_le_sum fun d hd => Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd)
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    have : n.divisors.card * n ≤ n * n := Nat.mul_le_mul_right n hcard
    omega
  have hbig : LIMIT * LIMIT + 1 ≤ 5 ^ 100 := by decide
  have hnn : n * n < LIMIT * LIMIT := Nat.mul_lt_mul_of_lt_of_lt hlim hlim
  omega

lemma checkRange5_sound {n E e5 e7 e11 : ℕ} {forb : List ℕ} {f : ℕ → ℕ} {rem : List ℕ}
    (hn_eq : n = 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod)
    (hlim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEpos : 0 < E) (hE58 : E ≤ 58) (hsig_eq : sigma 1 n = 2 * n + E)
    (he5 : 1 ≤ e5) (he7 : 1 ≤ e7) (he11 : 1 ≤ e11)
    (hrem_len : rem.length = 7) (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ p ∈ rem, p.Prime) (hr13 : ∀ p ∈ rem, 13 ≤ p) (hfr : ∀ p ∈ rem, 1 ≤ f p)
    (hforb : ∀ p ∈ rem, p ∉ forb)
    (hmin7_le : min7Rest ≤ (rem.map (fun p => p ^ f p)).prod) :
    ∀ {fuel a5 : ℕ}, 1 ≤ a5 → a5 ≤ e5 →
      checkRange5 E (count5 5 E) forb a5 (5 ^ a5) (sigma 1 (5 ^ a5)) fuel = true → False
  | 0, _, _, _, h => by simp [checkRange5] at h
  | fuel + 1, a5, ha1, hae, hchk => by
    unfold checkRange5 at hchk
    have h5_le : 5 ^ a5 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by omega) hae
    have h7_le : 7 ≤ 7 ^ e7 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 7) he7
    have h11_le : 11 ≤ 11 ^ e11 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 11) he11
    have hlim_cur : 5 ^ a5 * 7 * 11 * min7Rest < LIMIT := by
      calc 5 ^ a5 * 7 * 11 * min7Rest
          ≤ 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h5_le h7_le) h11_le) hmin7_le
        _ < LIMIT := hn_eq ▸ hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a5 = e5
    · subst ha_eq
      have hv5_b : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ (if a5 > count5 5 E then count5 5 E else 99) := by
        split_ifs with hgt
        · exact v5_bound_of_exp hEpos hE58 hsig_eq
            (hn_eq ▸ ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)) hgt
        · exact v5_bound_99 (by
            have : 0 < min7Rest := by decide
            have hrem_pos : 0 < (rem.map (fun p => p ^ f p)).prod := by omega
            have : 0 < 5 ^ a5 * 7 ^ e7 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod := by positivity
            omega) hlim
      have h7_1 : (7 : ℕ) = 7 ^ 1 := rfl
      have hs7_1 : (8 : ℕ) = sigma 1 (7 ^ 1) := by decide
      rw [h7_1, hs7_1] at hok
      exact checkRange7_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he7 he11 hrem_len
        hpw hpr hr13 hfr hforb hv5_b hmin7_le (le_refl 1) he7 hok
    · have ha_next : a5 + 1 ≤ e5 := by omega
      have hpow : 5 ^ a5 * 5 = 5 ^ (a5 + 1) := (pow_succ 5 a5).symm
      have hsp : sigma 1 (5 ^ a5) * 5 + 1 = sigma 1 (5 ^ (a5 + 1)) :=
        (sigma_prime_pow_succ_eq (by decide) a5).symm
      rw [hpow, hsp] at hrec
      exact checkRange5_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he7 he11 hrem_len
        hpw hpr hr13 hfr hforb hmin7_le (by omega) ha_next hrec

lemma checkRange5E7Eq1_sound {n E e5 e11 : ℕ} {forb : List ℕ} {f : ℕ → ℕ} {rem : List ℕ}
    (hn_eq : n = 5 ^ e5 * 7 ^ 1 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod)
    (hlim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hEpos : 0 < E) (hE58 : E ≤ 58) (hsig_eq : sigma 1 n = 2 * n + E)
    (he5 : 1 ≤ e5) (he11 : 1 ≤ e11)
    (hrem_len : rem.length = 7) (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ p ∈ rem, p.Prime) (hr13 : ∀ p ∈ rem, 13 ≤ p) (hfr : ∀ p ∈ rem, 1 ≤ f p)
    (hforb : ∀ p ∈ rem, p ∉ forb)
    (hmin7_le : min7Rest ≤ (rem.map (fun p => p ^ f p)).prod) :
    ∀ {fuel a5 : ℕ}, 1 ≤ a5 → a5 ≤ e5 →
      checkRange5E7Eq1 E (count5 5 E) forb a5 (5 ^ a5) (sigma 1 (5 ^ a5)) fuel = true → False
  | 0, _, _, _, h => by simp [checkRange5E7Eq1] at h
  | fuel + 1, a5, ha1, hae, hchk => by
    unfold checkRange5E7Eq1 at hchk
    have h5_le : 5 ^ a5 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by omega) hae
    have h11_le : 11 ≤ 11 ^ e11 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < 11) he11
    have hlim_cur : 5 ^ a5 * 7 * 11 * min7Rest < LIMIT := by
      calc 5 ^ a5 * 7 * 11 * min7Rest
          ≤ 5 ^ e5 * 7 ^ 1 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod := by
            rw [pow_one]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h5_le) h11_le) hmin7_le
        _ < LIMIT := hn_eq ▸ hlim
    rw [if_neg (by omega)] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    by_cases ha_eq : a5 = e5
    · subst ha_eq
      have hv5_b : ∀ k, 5 ^ k ∣ sigma 1 n → k ≤ (if a5 > count5 5 E then count5 5 E else 99) := by
        split_ifs with hgt
        · exact v5_bound_of_exp hEpos hE58 hsig_eq
            (hn_eq ▸ ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)) hgt
        · exact v5_bound_99 (by
            have : 0 < min7Rest := by decide
            have hrem_pos : 0 < (rem.map (fun p => p ^ f p)).prod := by omega
            have : 0 < 5 ^ a5 * 7 ^ 1 * 11 ^ e11 * (rem.map (fun p => p ^ f p)).prod := by positivity
            omega) hlim
      have h7_1 : (7 : ℕ) = 7 ^ 1 := rfl
      have hs7_1 : (8 : ℕ) = sigma 1 (7 ^ 1) := by decide
      rw [h7_1, hs7_1] at hok
      exact checkOne57_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 (le_refl 1) he11 hrem_len
        hpw hpr hr13 hfr hforb hv5_b hmin7_le hok
    · have ha_next : a5 + 1 ≤ e5 := by omega
      have hpow : 5 ^ a5 * 5 = 5 ^ (a5 + 1) := (pow_succ 5 a5).symm
      have hsp : sigma 1 (5 ^ a5) * 5 + 1 = sigma 1 (5 ^ (a5 + 1)) :=
        (sigma_prime_pow_succ_eq (by decide) a5).symm
      rw [hpow, hsp] at hrec
      exact checkRange5E7Eq1_sound hn_eq hlim hprim hEpos hE58 hsig_eq he5 he11 hrem_len
        hpw hpr hr13 hfr hforb hmin7_le (by omega) ha_next hrec


-- ==============================================================================
-- Section 8: Computational small-excess certificates & main theorem
-- ==============================================================================

set_option maxRecDepth 20000 in
theorem chk_E14 : checkRange5 14 0 [13] 1 5 6 14 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E22 : checkRange5 22 0 [17] 1 5 6 14 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E26 : checkRange7 26 0 [19] 5 6 7 8 12 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E34 : checkRange5 34 0 [17, 23, 29] 1 5 6 14 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E38 : checkRange7 38 0 [31, 37] 5 6 7 8 12 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E50_13 : checkRange5E7Eq1 50 2 [31, 37, 43, 13] 1 5 6 14 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E50_17 : checkRange5E7Eq1 50 2 [31, 37, 43, 17] 1 5 6 14 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E50_19 : checkRange5E7Eq1 50 2 [31, 37, 43, 19] 1 5 6 14 = true := by decide

set_option maxRecDepth 20000 in
theorem chk_E2_e1 : checkRange7 2 0 [] 5 6 7 8 12 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E2_e2 : checkRange7 2 0 [] 25 31 7 8 12 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E2_ge3 : checkRange5 2 0 [] 3 125 156 12 = true := by decide

theorem chk_E2 : checkRange5 2 0 [] 1 5 6 14 = true := by
  have h1 : 5 * 7 * 11 * min7Rest < LIMIT := by decide
  have h2 : 25 * 7 * 11 * min7Rest < LIMIT := by decide
  unfold checkRange5
  rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E2_e1, ?_⟩
  unfold checkRange5
  rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E2_e2, chk_E2_ge3⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_e1_7_1 : checkOne57 10 99 [] 5 6 7 8 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_e1_7_2 : checkOne57 10 99 [] 5 6 49 57 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_e1_7_3 : checkOne57 10 99 [] 5 6 343 400 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_e1_7_ge4 : checkRange7 10 99 [] 5 6 2401 2801 9 = true := by decide

theorem chk_E10_e1 : checkRange7 10 99 [] 5 6 7 8 12 = true := by
  have h1 : 5 * 7 * 11 * min7Rest < LIMIT := by decide
  have h2 : 5 * 49 * 11 * min7Rest < LIMIT := by decide
  have h3 : 5 * 343 * 11 * min7Rest < LIMIT := by decide
  unfold checkRange7; rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e1_7_1, ?_⟩
  unfold checkRange7; rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e1_7_2, ?_⟩
  unfold checkRange7; rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e1_7_3, chk_E10_e1_7_ge4⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem chk_E10_e2_7_1 : checkOne57 10 1 [] 25 31 7 8 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_e2_7_2 : checkOne57 10 1 [] 25 31 49 57 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_e2_7_ge3 : checkRange7 10 1 [] 25 31 343 400 10 = true := by decide

theorem chk_E10_e2 : checkRange7 10 1 [] 25 31 7 8 12 = true := by
  have h1 : 25 * 7 * 11 * min7Rest < LIMIT := by decide
  have h2 : 25 * 49 * 11 * min7Rest < LIMIT := by decide
  unfold checkRange7; rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e2_7_1, ?_⟩
  unfold checkRange7; rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e2_7_2, chk_E10_e2_7_ge3⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem chk_E10_ge3 : checkRange5 10 1 [] 3 125 156 12 = true := by decide

theorem chk_E10 : checkRange5 10 1 [] 1 5 6 14 = true := by
  have h1 : 5 * 7 * 11 * min7Rest < LIMIT := by decide
  have h2 : 25 * 7 * 11 * min7Rest < LIMIT := by decide
  unfold checkRange5
  rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e1, ?_⟩
  unfold checkRange5
  rw [if_neg (by omega)]
  refine Bool.and_eq_true_iff.mpr ⟨chk_E10_e2, chk_E10_ge3⟩

lemma pseudoperfect_of_list_subset {n : ℕ} (ha : n.Abundant) {ds : List ℕ}
    (hnd : ds.Nodup) (hsub : ∀ d ∈ ds, d ∣ n ∧ d < n)
    (hsum : ds.sum = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  refine pseudoperfect_of_excess_subset (t := ds.toFinset) ha ?_ ?_
  · intro d hd
    obtain ⟨h1, h2⟩ := hsub d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨h1, h2⟩
  · rw [← list_sum_eq_toFinset_sum hnd, hsum]

lemma prod_factorization_eq_split {n : ℕ} (hn0 : n ≠ 0) {l : List ℕ}
    (hnd : l.Nodup) (heq : l.toFinset = n.primeFactors) :
    n = (l.map (fun p => p ^ n.factorization p)).prod := by
  have h1 : ∀ (L : List ℕ), L.Nodup →
      (L.map (fun p => p ^ n.factorization p)).prod = ∏ p ∈ L.toFinset, p ^ n.factorization p := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
      obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hL
      rw [List.map_cons, List.prod_cons, List.toFinset_cons,
        Finset.prod_insert (by simpa using hna), ih hnd']
  rw [h1 l hnd, heq]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  rw [Finsupp.prod, Nat.support_factorization]

set_option maxHeartbeats 600000 in
lemma handle_bad_small_E {n E : ℕ} {rem : List ℕ}
    (hn_lim : n < LIMIT) (hn0 : n ≠ 0) (hn_big : 1000 < n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n)
    (hsort : n.primeFactors.sort (· ≤ ·) = 5 :: 7 :: 11 :: rem)
    (hpw_all : (n.primeFactors.sort (· ≤ ·)).Pairwise (· < ·))
    (hpr_all : ∀ p ∈ n.primeFactors.sort (· ≤ ·), p.Prime)
    (hrem_len : rem.length = 7)
    (hE_def : E = ∑ d ∈ n.divisors, d - 2 * n)
    (hE_in : E ∈ [2, 10, 14, 22, 26, 34, 38, 50]) : n.Pseudoperfect := by
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hsig_eq : sigma 1 n = 2 * n + E := by rw [sigma_one_apply, hE_def]; omega
  set f := fun p => n.factorization p
  have hnd_all : (5 :: 7 :: 11 :: rem).Nodup := hsort ▸ Finset.sort_nodup n.primeFactors (· ≤ ·)
  have hto_all : (5 :: 7 :: 11 :: rem).toFinset = n.primeFactors := by
    rw [← hsort]; ext p; simp
  have hn_eq_raw := prod_factorization_eq_split hn0 hnd_all hto_all
  have hn_eq : n = 5 ^ f 5 * 7 ^ f 7 * 11 ^ f 11 * (rem.map (fun p => p ^ f p)).prod := by
    simpa [List.map_cons, List.prod_cons, mul_assoc] using hn_eq_raw
  have he5 : 1 ≤ f 5 := (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn0).mp h5
  have he7 : 1 ≤ f 7 := (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn0).mp h7
  have he11 : 1 ≤ f 11 := (Nat.Prime.dvd_iff_one_le_factorization (by decide) hn0).mp h11
  have hpw_all' := hsort ▸ hpw_all
  have hpw_rem : rem.Pairwise (· < ·) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_all').2).2).2
  have hpr_rem : ∀ p ∈ rem, p.Prime := fun p hp => hpr_all p (by rw [hsort]; simp [hp])
  have hr13 : ∀ p ∈ rem, 13 ≤ p := by
    intro p hp
    have hgt11 : 11 < p :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_all').2).2).1 p hp
    have hpp := hpr_rem p hp
    by_contra hlt13; interval_cases p; exact absurd hpp (by decide)
  have hfr : ∀ p ∈ rem, 1 ≤ f p := fun p hp => by
    have hmem : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort]; simp [hp])
    exact (Nat.Prime.dvd_iff_one_le_factorization (hpr_rem p hp) hn0).mp (Nat.dvd_of_mem_primeFactors hmem)
  have hmin7_le : min7Rest ≤ (rem.map (fun p => p ^ f p)).prod := by
    have hf2 := forall2_ge_of_chainOk smallPrimes_chainOk hpw_rem hpr_rem (by simp [smallPrimes, hrem_len])
      (fun a b ha hb => by simp [smallPrimes] at ha; subst ha; exact hr13 b (List.mem_of_head? hb))
    rw [hrem_len] at hf2
    have h1 : (smallPrimes.take 7).prod ≤ rem.prod := prod_le_of_forall2 hf2
    have h2 : min7Rest = (smallPrimes.take 7).prod := by unfold min7Rest; rw [listProdDen_eq]
    rw [h2]
    exact h1.trans (list_prod_pow_ge_prod hfr)
  have hnot_mem_of_not_dvd : ∀ p, ¬ p ∣ n → p ∉ rem := by
    intro p hndvd hmem
    have hpm : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort]; simp [hmem])
    exact hndvd (Nat.dvd_of_mem_primeFactors hpm)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE_in
  rcases hE_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- E = 2
    exfalso
    exact checkRange5_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he7 he11
      hrem_len hpw_rem hpr_rem hr13 hfr (fun p _ => by simp) hmin7_le (le_refl 1) he5 chk_E2
  · -- E = 10
    exfalso
    exact checkRange5_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he7 he11
      hrem_len hpw_rem hpr_rem hr13 hfr (fun p _ => by simp) hmin7_le (le_refl 1) he5 chk_E10
  · -- E = 14
    by_cases h13 : 13 ∣ n
    · exact pseudoperfect_of_list_subset ha (ds := [1, 13]) (by decide)
        (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
    · exfalso
      have hforb : ∀ p ∈ rem, p ∉ [13] := fun p hp h => by rw [List.mem_singleton] at h; subst h; exact hnot_mem_of_not_dvd 13 h13 hp
      exact checkRange5_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he7 he11
        hrem_len hpw_rem hpr_rem hr13 hfr hforb hmin7_le (le_refl 1) he5 chk_E14
  · -- E = 22
    by_cases h17 : 17 ∣ n
    · exact pseudoperfect_of_list_subset ha (ds := [5, 17]) (by decide)
        (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
    · exfalso
      have hforb : ∀ p ∈ rem, p ∉ [17] := fun p hp h => by rw [List.mem_singleton] at h; subst h; exact hnot_mem_of_not_dvd 17 h17 hp
      exact checkRange5_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he7 he11
        hrem_len hpw_rem hpr_rem hr13 hfr hforb hmin7_le (le_refl 1) he5 chk_E22
  · -- E = 26
    by_cases h19 : 19 ∣ n
    · exact pseudoperfect_of_list_subset ha (ds := [7, 19]) (by decide)
        (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
    · by_cases h25 : 25 ∣ n
      · exact pseudoperfect_of_list_subset ha (ds := [1, 25]) (by decide)
          (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
      · exfalso
        have hf5_eq1 : f 5 = 1 := by
          by_contra hne1
          have h2 : 2 ≤ f 5 := by omega
          have h52 : 5 ^ 2 ∣ n := ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn0).mpr h2)
          exact h25 (by simpa using h52)
        have hforb : ∀ p ∈ rem, p ∉ [19] := fun p hp h => by rw [List.mem_singleton] at h; subst h; exact hnot_mem_of_not_dvd 19 h19 hp
        have hv5_b := v5_bound_of_exp (E := 26) (e5 := 1) (by omega) (by omega) hsig_eq (by simpa using h5) (by decide)
        rw [hf5_eq1] at hn_eq he5
        have h7_1 : (7 : ℕ) = 7 ^ 1 := rfl
        have hs7_1 : (8 : ℕ) = sigma 1 (7 ^ 1) := by decide
        have h5_1 : (5 : ℕ) = 5 ^ 1 := rfl
        have hs5_1 : (6 : ℕ) = sigma 1 (5 ^ 1) := by decide
        have hchk := chk_E26
        rw [h5_1, hs5_1, h7_1, hs7_1] at hchk
        exact checkRange7_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq (le_refl 1) he7 he11
          hrem_len hpw_rem hpr_rem hr13 hfr hforb hv5_b hmin7_le (le_refl 1) he7 hchk
  · -- E = 34
    by_cases h17 : 17 ∣ n
    · exact pseudoperfect_of_list_subset ha (ds := [1, 5, 11, 17]) (by decide)
        (fun d hd => by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
    · by_cases h23 : 23 ∣ n
      · exact pseudoperfect_of_list_subset ha (ds := [11, 23]) (by decide)
          (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
      · by_cases h29 : 29 ∣ n
        · exact pseudoperfect_of_list_subset ha (ds := [5, 29]) (by decide)
            (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
        · exfalso
          have hforb : ∀ p ∈ rem, p ∉ [17, 23, 29] := by
            intro p hp hmem; simp at hmem
            rcases hmem with rfl | rfl | rfl
            · exact hnot_mem_of_not_dvd 17 h17 hp
            · exact hnot_mem_of_not_dvd 23 h23 hp
            · exact hnot_mem_of_not_dvd 29 h29 hp
          exact checkRange5_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he7 he11
            hrem_len hpw_rem hpr_rem hr13 hfr hforb hmin7_le (le_refl 1) he5 chk_E34
  · -- E = 38
    by_cases h31 : 31 ∣ n
    · exact pseudoperfect_of_list_subset ha (ds := [7, 31]) (by decide)
        (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
    · by_cases h37 : 37 ∣ n
      · exact pseudoperfect_of_list_subset ha (ds := [1, 37]) (by decide)
          (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
      · by_cases h25 : 25 ∣ n
        · exact pseudoperfect_of_list_subset ha (ds := [1, 5, 7, 25]) (by decide)
            (fun d hd => by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
        · exfalso
          have hf5_eq1 : f 5 = 1 := by
            by_contra hne1
            have h2 : 2 ≤ f 5 := by omega
            have h52 : 5 ^ 2 ∣ n := ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn0).mpr h2)
            exact h25 (by simpa using h52)
          have hforb : ∀ p ∈ rem, p ∉ [31, 37] := by
            intro p hp hmem; simp at hmem
            rcases hmem with rfl | rfl
            · exact hnot_mem_of_not_dvd 31 h31 hp
            · exact hnot_mem_of_not_dvd 37 h37 hp
          have hv5_b := v5_bound_of_exp (E := 38) (e5 := 1) (by omega) (by omega) hsig_eq (by simpa using h5) (by decide)
          rw [hf5_eq1] at hn_eq he5
          have h7_1 : (7 : ℕ) = 7 ^ 1 := rfl
          have hs7_1 : (8 : ℕ) = sigma 1 (7 ^ 1) := by decide
          have h5_1 : (5 : ℕ) = 5 ^ 1 := rfl
          have hs5_1 : (6 : ℕ) = sigma 1 (5 ^ 1) := by decide
          have hchk := chk_E38
          rw [h5_1, hs5_1, h7_1, hs7_1] at hchk
          exact checkRange7_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq (le_refl 1) he7 he11
            hrem_len hpw_rem hpr_rem hr13 hfr hforb hv5_b hmin7_le (le_refl 1) he7 hchk
  · -- E = 50
    by_cases h31 : 31 ∣ n
    · exact pseudoperfect_of_list_subset ha (ds := [1, 7, 11, 31]) (by decide)
        (fun d hd => by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
    · by_cases h37 : 37 ∣ n
      · exact pseudoperfect_of_list_subset ha (ds := [1, 5, 7, 37]) (by decide)
          (fun d hd => by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
      · by_cases h43 : 43 ∣ n
        · exact pseudoperfect_of_list_subset ha (ds := [7, 43]) (by decide)
            (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
        · by_cases h49 : 49 ∣ n
          · exact pseudoperfect_of_list_subset ha (ds := [1, 49]) (by decide)
              (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
          · have hf7_eq1 : f 7 = 1 := by
              by_contra hne1
              have h2 : 2 ≤ f 7 := by omega
              have h72 : 7 ^ 2 ∣ n := ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn0).mpr h2)
              exact h49 (by simpa using h72)
            rw [hf7_eq1] at hn_eq
            by_cases h13 : 13 ∣ n
            · by_cases h17 : 17 ∣ n
              · by_cases h19 : 19 ∣ n
                · exact pseudoperfect_of_list_subset ha (ds := [1, 13, 17, 19]) (by decide)
                    (fun d hd => by simp at hd; rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨by first | exact one_dvd n | assumption, lt_trans (by decide) hn_big⟩) (by rw [← hE_def]; rfl)
                · exfalso
                  have hforb : ∀ p ∈ rem, p ∉ [31, 37, 43, 19] := by
                    intro p hp hmem; simp at hmem
                    rcases hmem with rfl | rfl | rfl | rfl
                    · exact hnot_mem_of_not_dvd 31 h31 hp
                    · exact hnot_mem_of_not_dvd 37 h37 hp
                    · exact hnot_mem_of_not_dvd 43 h43 hp
                    · exact hnot_mem_of_not_dvd 19 h19 hp
                  exact checkRange5E7Eq1_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he11
                    hrem_len hpw_rem hpr_rem hr13 hfr hforb hmin7_le (le_refl 1) he5 chk_E50_19
              · exfalso
                have hforb : ∀ p ∈ rem, p ∉ [31, 37, 43, 17] := by
                  intro p hp hmem; simp at hmem
                  rcases hmem with rfl | rfl | rfl | rfl
                  · exact hnot_mem_of_not_dvd 31 h31 hp
                  · exact hnot_mem_of_not_dvd 37 h37 hp
                  · exact hnot_mem_of_not_dvd 43 h43 hp
                  · exact hnot_mem_of_not_dvd 17 h17 hp
                exact checkRange5E7Eq1_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he11
                  hrem_len hpw_rem hpr_rem hr13 hfr hforb hmin7_le (le_refl 1) he5 chk_E50_17
            · exfalso
              have hforb : ∀ p ∈ rem, p ∉ [31, 37, 43, 13] := by
                intro p hp hmem; simp at hmem
                rcases hmem with rfl | rfl | rfl | rfl
                · exact hnot_mem_of_not_dvd 31 h31 hp
                · exact hnot_mem_of_not_dvd 37 h37 hp
                · exact hnot_mem_of_not_dvd 43 h43 hp
                · exact hnot_mem_of_not_dvd 13 h13 hp
              exact checkRange5E7Eq1_sound hn_eq hn_lim hprim (by omega) (by omega) hsig_eq he5 he11
                hrem_len hpw_rem hpr_rem hr13 hfr hforb hmin7_le (le_refl 1) he5 chk_E50_13

lemma forall2_take {α β : Type*} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β} (k : ℕ),
    List.Forall₂ R l1 l2 → List.Forall₂ R (l1.take k) (l2.take k)
  | _, _, 0, _ => by simp
  | [], [], _ + 1, _ => by simp
  | a :: as, b :: bs, k + 1, List.Forall₂.cons h hr => List.Forall₂.cons h (forall2_take k hr)

lemma forall2_drop {α β : Type*} {R : α → β → Prop} : ∀ {l1 : List α} {l2 : List β} (k : ℕ),
    List.Forall₂ R l1 l2 → List.Forall₂ R (l1.drop k) (l2.drop k)
  | _, _, 0, h => h
  | [], [], _ + 1, _ => by simp
  | _ :: _, _ :: _, k + 1, List.Forall₂.cons _ hr => forall2_drop k hr

lemma list_prod_sq : ∀ (l : List ℕ), l.prod ^ 2 = (l.map (fun p => p ^ 2)).prod
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.prod_cons, ← list_prod_sq as]
    ring

lemma mem_erase_ne_of_nodup {a x : ℕ} : ∀ {l : List ℕ}, l.Nodup → x ∈ l.erase a → x ≠ a
  | [], _, hx => by simp at hx
  | b :: bs, hnd, hx => by
    obtain ⟨hnb, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hba : b = a
    · subst hba
      simp only [List.erase_cons_head] at hx
      intro hxa; subst hxa; exact hnb hx
    · rw [List.erase_cons_tail (by simp [hba])] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hba
      · exact mem_erase_ne_of_nodup hnd' hx'

lemma mod4_of_four_dvd_and_odd {n S : ℕ} (h4 : 4 ∣ S) (ho : Odd n) (hab : 2 * n < S) :
    (S - 2 * n) % 4 = 2 := by
  obtain ⟨k, rfl⟩ := h4
  obtain ⟨m, rfl⟩ := ho
  omega

set_option maxHeartbeats 800000 in
theorem odd_weird_ten_with11 :
    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      ¬ 3 ∣ n → n.primeFactors.card = 10 → 11 ∣ n → n.Pseudoperfect := by
  intro n hn ho ha hprim h3 hcard h11
  have hn0 : n ≠ 0 := by rintro rfl; simp at ho
  obtain ⟨P6, p6, p7, p8, q, hP6mem, hsort, hpr, hpw, h5, h7⟩ :=
    classify_support_ten_with11 ho ha h3 hcard h11
  set ps := n.primeFactors.sort (· ≤ ·)
  -- Find coreSpec matching P6
  have hany := (List.all_eq_true.mp validPrefixes6_in_coreSpecs) P6 hP6mem
  rw [List.any_eq_true] at hany
  obtain ⟨⟨csP, C, bad⟩, hcs_mem, hcs_eq⟩ := hany
  simp only [beq_iff_eq] at hcs_eq
  subst csP
  have hmeta := (List.all_eq_true.mp coreSpecs_allOk) (P6, C, bad) hcs_mem
  simp only [coreSpecMetaOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at hmeta
  obtain ⟨⟨⟨⟨hu_ge, hC_le⟩, hP6_bounds⟩, hbad_sub⟩, hchk_core⟩ := hmeta
  have hP6_pr : ∀ p ∈ P6, p.Prime := fun p hp => hpr p (by rw [hsort]; simp [hp])
  have hP6_pw_lt : P6.Pairwise (· < ·) := (List.pairwise_append.mp (hsort ▸ hpw)).1
  have hP6_pw_ne : P6.Pairwise (· ≠ ·) := hP6_pw_lt.imp (fun h => ne_of_lt h)
  have hc : CoreCert P6.prod C bad :=
    coreCert_of_check hP6_pw_ne hP6_pr hu_ge hC_le hchk_core
  -- Extract properties of p6, p7, p8, q and P9 = P6 ++ [p6, p7, p8]
  set P9 := P6 ++ [p6, p7, p8]
  have hsort9 : ps = P9 ++ [q] := by rw [hsort]; simp [P9]
  have htail_pw : ([p6, p7, p8, q] : List ℕ).Pairwise (· < ·) :=
    (List.pairwise_append.mp (hsort ▸ hpw)).2.1
  have hcross_pw : ∀ a ∈ P6, ∀ b ∈ ([p6, p7, p8, q] : List ℕ), a < b :=
    (List.pairwise_append.mp (hsort ▸ hpw)).2.2
  have hp6_pr : p6.Prime := hpr p6 (by rw [hsort]; simp)
  have hp7_pr : p7.Prime := hpr p7 (by rw [hsort]; simp)
  have hp8_pr : p8.Prime := hpr p8 (by rw [hsort]; simp)
  have hq_pr : q.Prime := hpr q (by rw [hsort]; simp)
  have hp67 : p6 < p7 := (List.pairwise_cons.mp htail_pw).1 p7 (by simp)
  have hp78 : p7 < p8 := (List.pairwise_cons.mp (List.pairwise_cons.mp htail_pw).2).1 p8 (by simp)
  have hp8q : p8 < q := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp htail_pw).2).2).1 q (by simp)
  -- Split n = w * q ^ e
  set e := n.factorization q
  have hq_mem_pf : q ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (show q ∈ ps by rw [hsort]; simp)
  have hq_dvd_n : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem_pf
  have he : 1 ≤ e := (Nat.Prime.dvd_iff_one_le_factorization hq_pr hn0).mp hq_dvd_n
  set w := ordCompl[q] n
  have hn_eq : n = w * q ^ e := by
    rw [mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self n q).symm
  have hqw : ¬ q ∣ w := Nat.not_dvd_ordCompl hq_pr hn0
  have hw_pos : 0 < w := Nat.pos_of_ne_zero (Nat.ordCompl_pos q hn0).ne'
  have hw_dvd_n : w ∣ n := hn_eq ▸ dvd_mul_right w _
  have hw_odd : Odd w := by
    rw [Nat.odd_iff]; by_contra h2
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr ((Nat.dvd_of_mod_eq_zero (by omega)).trans hw_dvd_n))
  have hw3 : ¬ 3 ∣ w := fun h => h3 (h.trans hw_dvd_n)
  -- Lower bounds on P6, p6, p7, p8, q from ps >= [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
  have hps_ge10 : List.Forall₂ (· ≤ ·) [5, 7, 11, 13, 17, 19, 23, 29, 31, 37] ps := by
    have hch10 : chainOk [5, 7, 11, 13, 17, 19, 23, 29, 31, 37] = true := by decide
    have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
    have hge5 : ∀ p ∈ ps, 5 ≤ p := by
      intro p hp
      have hpm := (Finset.mem_sort (· ≤ ·)).mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hpd := Nat.dvd_of_mem_primeFactors hpm
      have hp2 : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
      have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpd
      have := hpp.two_le
      by_contra hlt5; interval_cases p <;> first | exact hp2 rfl | exact hp3 rfl | exact absurd hpp (by decide)
    have hf := forall2_ge_of_chainOk hch10 hpw hpr (by simp [hlen10])
      (fun a b ha hb => by simp at ha; subst ha; exact hge5 b (List.mem_of_head? hb))
    simpa [hlen10] using hf
  have hP9_prod_ge : 33426748355 ≤ P9.prod := by
    have hf9 : List.Forall₂ (· ≤ ·) [5, 7, 11, 13, 17, 19, 23, 29, 31] P9 := by
      have h := forall2_take 9 hps_ge10
      have hP9_len : P9.length = 9 := by
        have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
        rw [hsort9] at hlen10; simp at hlen10; omega
      have htk : ps.take 9 = P9 := by rw [hsort9, List.take_left' hP9_len]
      rw [htk] at h; simpa using h
    have hp := prod_le_of_forall2 hf9
    have hval : ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).prod = 33426748355 := by decide
    omega
  have hq37 : 37 ≤ q := by
    have h := forall2_drop 9 hps_ge10
    have hP9_len : P9.length = 9 := by
      have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
      rw [hsort9] at hlen10; simp at hlen10; omega
    have hdp : ps.drop 9 = [q] := by rw [hsort9, List.drop_left' hP9_len]
    rw [hdp] at h; simpa using h
  have hp6_ge23 : 23 ≤ p6 := by
    have h := forall2_drop 6 hps_ge10
    have hP6_len : P6.length = 6 := by
      have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
      rw [hsort] at hlen10; simp at hlen10; omega
    have hdp : ps.drop 6 = [p6, p7, p8, q] := by rw [hsort, List.drop_left' hP6_len]
    rw [hdp] at h
    cases h with | cons h1 _ => exact h1
  have hp7_ge29 : 29 ≤ p7 := by
    have h := forall2_drop 7 hps_ge10
    have hP6_len : P6.length = 6 := by
      have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
      rw [hsort] at hlen10; simp at hlen10; omega
    have hdp : ps.drop 7 = [p7, p8, q] := by
      have : ps = (P6 ++ [p6]) ++ [p7, p8, q] := by rw [hsort]; simp
      rw [this, List.drop_left' (by simp [hP6_len])]
    rw [hdp] at h
    cases h with | cons h1 _ => exact h1
  -- Split w = w6 * p6^e6 * p7^e7 * p8^e8
  have hnd_all : ps.Nodup := Finset.sort_nodup n.primeFactors (· ≤ ·)
  have hto_all : ps.toFinset = n.primeFactors := by ext p; simp [ps]
  have hn_prod := prod_factorization_eq_split hn0 hnd_all hto_all
  rw [hsort] at hn_prod
  simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one] at hn_prod
  set w6 := (P6.map (fun p => p ^ n.factorization p)).prod
  set e6 := n.factorization p6
  set e7 := n.factorization p7
  set e8 := n.factorization p8
  have he6 : 1 ≤ e6 := (Nat.Prime.dvd_iff_one_le_factorization hp6_pr hn0).mp
    (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp (show p6 ∈ ps by rw [hsort]; simp)))
  have he7 : 1 ≤ e7 := (Nat.Prime.dvd_iff_one_le_factorization hp7_pr hn0).mp
    (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp (show p7 ∈ ps by rw [hsort]; simp)))
  have he8 : 1 ≤ e8 := (Nat.Prime.dvd_iff_one_le_factorization hp8_pr hn0).mp
    (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp (show p8 ∈ ps by rw [hsort]; simp)))
  have hw_split : w = w6 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 := by
    have hqe_pos : 0 < q ^ e := pow_pos hq_pr.pos e
    have hmul : w * q ^ e = (w6 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8) * q ^ e := by
      rw [← hn_eq]; convert hn_prod using 1; ring
    exact mul_right_cancel₀ hqe_pos.ne' hmul
  -- Divisibility & bounds on u = P6.prod, w6, w7, w8, w
  set u := P6.prod
  have hu_dvd_w6 : u ∣ w6 := by
    apply list_prod_dvd_of_prime_dvd hP6_pw_ne hP6_pr
    intro p hp
    have hfp : 1 ≤ n.factorization p := (Nat.Prime.dvd_iff_one_le_factorization (hP6_pr p hp) hn0).mp
      (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp (show p ∈ ps by rw [hsort]; simp [hp])))
    have hmem : p ^ n.factorization p ∈ P6.map (fun x => x ^ n.factorization x) :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    exact (dvd_pow_self p (by omega)).trans (List.dvd_prod hmem)
  have hu_odd : Odd u := by
    have hu_dvd_n : u ∣ n := hu_dvd_w6.trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (hw_split ▸ hw_dvd_n))))
    rw [Nat.odd_iff]; by_contra h2
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr ((Nat.dvd_of_mod_eq_zero (by omega)).trans hu_dvd_n))
  have hu3 : ¬ 3 ∣ u := fun h => h3 (h.trans (hu_dvd_w6.trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (hw_split ▸ hw_dvd_n))))))
  have hu_sqf : Squarefree u := core_squarefree hP6_pw_ne hP6_pr
  have hw6_pos : 0 < w6 := List.prod_pos fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact pow_pos (hP6_pr x hx).pos _
  have hw6_ge : 1616615 ≤ w6 := le_trans hu_ge (Nat.le_of_dvd hw6_pos hu_dvd_w6)
  have hprime_dvd_w6_mem : ∀ p, p.Prime → p ∣ w6 → p ∈ P6 := by
    intro p hp hdvd
    have hnd6 : P6.Nodup := (List.nodup_append.mp (hsort ▸ hnd_all)).1
    have hprod_fin : ∀ (L : List ℕ), L.Nodup →
        (L.map (fun x => x ^ n.factorization x)).prod = ∏ x ∈ L.toFinset, x ^ n.factorization x := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hL
        rw [List.map_cons, List.prod_cons, List.toFinset_cons,
          Finset.prod_insert (by simpa using hna), ih hnd']
    have h2 : w6 = ∏ x ∈ P6.toFinset, x ^ n.factorization x := hprod_fin P6 hnd6
    rw [h2] at hdvd
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_finset_prod_iff hp.prime (fun x => x ^ n.factorization x)).mp hdvd
    have hxP6 : x ∈ P6 := List.mem_toFinset.mp hx
    have hpeq : p = x := (Nat.prime_dvd_prime_iff_eq hp (hP6_pr x hxP6)).mp (hp.dvd_of_dvd_pow hpx)
    exact hpeq ▸ hxP6
  have hw6_primes : ∀ p, p.Prime → p ∣ w6 → 5 ≤ p ∧ p ≤ 53 := by
    intro p hp hdvd
    have hb := hP6_bounds p (hprime_dvd_w6_mem p hp hdvd)
    exact hb
  -- Lift coverage: u -> w6 -> w7 -> w8 -> w
  set r6 := w6 / u
  have hw6_eq : w6 = u * r6 := (Nat.mul_div_cancel' hu_dvd_w6).symm
  have hr6_pos : 0 < r6 :=
    Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hw6_eq; exact hw6_pos.ne' hw6_eq
  have hr6_primes : ∀ p, p.Prime → p ∣ r6 → 5 ≤ p ∧ p ≤ 53 :=
    fun p hp hpr' => hw6_primes p hp (hw6_eq ▸ dvd_mul_of_dvd_right hpr' u)
  obtain ⟨hs_w6, hcov_w6⟩ := cover_mul_smooth hc hu_odd hu3 hu_sqf hr6_pos hr6_primes
  rw [← hw6_eq] at hs_w6 hcov_w6
  have hw6_odd : Odd w6 := by
    have h : w6 ∣ w := hw_split ▸ (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    rw [Nat.odd_iff]; by_contra h2
    exact (Nat.not_even_iff_odd.mpr hw_odd) (even_iff_two_dvd.mpr ((Nat.dvd_of_mod_eq_zero (by omega)).trans h))
  have hw6_3 : ¬ 3 ∣ w6 := fun h => hw3 (h.trans (hw_split ▸ (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))))
  have hp6_not_w6 : ¬ p6 ∣ w6 := fun h => lt_irrefl p6 (hcross_pw p6 (hprime_dvd_w6_mem p6 hp6_pr h) p6 (by simp))
  have hp7_not_w6 : ¬ p7 ∣ w6 := fun h => lt_irrefl p7 (hcross_pw p7 (hprime_dvd_w6_mem p7 hp7_pr h) p7 (by simp))
  have hp8_not_w6 : ¬ p8 ∣ w6 := fun h => lt_irrefl p8 (hcross_pw p8 (hprime_dvd_w6_mem p8 hp8_pr h) p8 (by simp))
  -- Bounds on p6, p7, p8 from n < 10^21
  have hp6_le : p6 ≤ 4989 := by
    by_contra hgt
    have hp6_ge : 4990 ≤ p6 := by omega
    have h1 : 1616615 * 4990 * 4990 * 4990 * 4990 ≤ w6 * p6 ^ e6 * p7 ^ e7 * p8 ^ e8 * q ^ e := by
      have h6 : 4990 ≤ p6 ^ e6 := hp6_ge.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp6_pr.pos he6)
      have h7' : 4990 ≤ p7 ^ e7 := (by omega : 4990 ≤ p7).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp7_pr.pos he7)
      have h8' : 4990 ≤ p8 ^ e8 := (by omega : 4990 ≤ p8).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp8_pr.pos he8)
      have hq' : 4990 ≤ q ^ e := (by omega : 4990 ≤ q).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hq_pr.pos he)
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw6_ge h6) h7') h8') hq'
    have hbig : 10 ^ 21 ≤ 1616615 * 4990 * 4990 * 4990 * 4990 := by decide
    rw [← hw_split, ← hn_eq] at h1
    omega
  set w7 := w6 * p6 ^ e6
  have hw7_ge : 37182145 ≤ w7 := by
    have h6 : 23 ≤ p6 ^ e6 := hp6_ge23.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp6_pr.pos he6)
    have : 1616615 * 23 ≤ w6 * p6 ^ e6 := Nat.mul_le_mul hw6_ge h6
    omega
  have hp7_le : p7 ≤ 29960 := by
    by_contra hgt
    have hp7_ge : 29961 ≤ p7 := by omega
    have h1 : 37182145 * 29961 * 29961 * 29961 ≤ w7 * p7 ^ e7 * p8 ^ e8 * q ^ e := by
      have h7' : 29961 ≤ p7 ^ e7 := hp7_ge.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp7_pr.pos he7)
      have h8' : 29961 ≤ p8 ^ e8 := (by omega : 29961 ≤ p8).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp8_pr.pos he8)
      have hq' : 29961 ≤ q ^ e := (by omega : 29961 ≤ q).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hq_pr.pos he)
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hw7_ge h7') h8') hq'
    have hbig : 10 ^ 21 ≤ 37182145 * 29961 * 29961 * 29961 := by decide
    have heq_n : w7 * p7 ^ e7 * p8 ^ e8 * q ^ e = n := by rw [hn_eq, hw_split]
    omega
  set w8 := w7 * p7 ^ e7
  have hw8_ge : 1078282205 ≤ w8 := by
    have h7' : 29 ≤ p7 ^ e7 := hp7_ge29.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp7_pr.pos he7)
    have : 37182145 * 29 ≤ w7 * p7 ^ e7 := Nat.mul_le_mul hw7_ge h7'
    omega
  have hp8_le : p8 ≤ 963020 := by
    by_contra hgt
    have hp8_ge : 963021 ≤ p8 := by omega
    have h1 : 1078282205 * 963021 * 963021 ≤ w8 * p8 ^ e8 * q ^ e := by
      have h8' : 963021 ≤ p8 ^ e8 := hp8_ge.trans (by simpa only [pow_one] using Nat.pow_le_pow_right hp8_pr.pos he8)
      have hq' : 963021 ≤ q ^ e := (by omega : 963021 ≤ q).trans (by simpa only [pow_one] using Nat.pow_le_pow_right hq_pr.pos he)
      exact Nat.mul_le_mul (Nat.mul_le_mul hw8_ge h8') hq'
    have hbig : 10 ^ 21 ≤ 1078282205 * 963021 * 963021 := by decide
    have heq_n : w8 * p8 ^ e8 * q ^ e = n := by rw [hn_eq, hw_split]
    omega
  -- Lift w6 -> w7 -> w8 -> w
  obtain ⟨hs_w7, hcov_w7⟩ := cover_mul_prime_pow hc hu_dvd_w6 hw6_odd hw6_3 hp6_pr hp6_not_w6
    (by omega) he6 (by omega) hs_w6 hcov_w6
  have hw7_odd : Odd w7 := hw6_odd.mul (hp6_pr.odd_of_ne_two (by omega)).pow
  have hw7_3 : ¬ 3 ∣ w7 := fun h => hw3 (h.trans (hw_split ▸ (dvd_mul_right _ _).trans (dvd_mul_right _ _)))
  have hp7_not_w7 : ¬ p7 ∣ w7 := fun h => by
    rcases hp7_pr.dvd_mul.mp h with h1 | h2
    · exact hp7_not_w6 h1
    · have := (Nat.prime_dvd_prime_iff_eq hp7_pr hp6_pr).mp (hp7_pr.dvd_of_dvd_pow h2); omega
  obtain ⟨hs_w8, hcov_w8⟩ := cover_mul_prime_pow hc (hu_dvd_w6.trans (dvd_mul_right w6 _))
    hw7_odd hw7_3 hp7_pr hp7_not_w7 (by omega) he7 (by omega) hs_w7 hcov_w7
  have hw8_odd : Odd w8 := hw7_odd.mul (hp7_pr.odd_of_ne_two (by omega)).pow
  have hw8_3 : ¬ 3 ∣ w8 := fun h => hw3 (h.trans (hw_split ▸ dvd_mul_right _ _))
  have hp8_not_w8 : ¬ p8 ∣ w8 := fun h => by
    rcases hp8_pr.dvd_mul.mp h with h1 | h2
    · rcases hp8_pr.dvd_mul.mp h1 with h1a | h1b
      · exact hp8_not_w6 h1a
      · have := (Nat.prime_dvd_prime_iff_eq hp8_pr hp6_pr).mp (hp8_pr.dvd_of_dvd_pow h1b); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp8_pr hp7_pr).mp (hp8_pr.dvd_of_dvd_pow h2); omega
  obtain ⟨hs_w, hcov_w⟩ := cover_mul_prime_pow hc
    ((hu_dvd_w6.trans (dvd_mul_right w6 _)).trans (dvd_mul_right w7 _))
    hw8_odd hw8_3 hp8_pr hp8_not_w8 (by omega) he8 (by omega) hs_w8 hcov_w8
  rw [← hw_split] at hs_w hcov_w
  -- Parity: P9.prod^2 > 10^21 => at least one prime in P9 has odd exponent (2 | sigma(w)),
  -- and at least two primes in ps have odd exponent (4 | sigma(n) => E % 4 = 2)
  have hP9_pr : ∀ p ∈ P9, p.Prime := fun p hp => hpr p (by rw [hsort9]; simp [hp])
  have hP9_pw_lt : P9.Pairwise (· < ·) := (List.pairwise_append.mp (hsort9 ▸ hpw)).1
  have hP9_pw_ne : P9.Pairwise (· ≠ ·) := hP9_pw_lt.imp (fun h => ne_of_lt h)
  have hP9_dvd_w : ∀ p ∈ P9, p ∣ w := by
    intro p hp
    have hpm : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (show p ∈ ps by rw [hsort9]; simp [hp])
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hpm
    have hne : p ≠ q := ne_of_lt ((List.pairwise_append.mp (hsort9 ▸ hpw)).2.2 p hp q (by simp))
    have hcop : Nat.Coprime p (q ^ e) := ((Nat.coprime_primes (hP9_pr p hp) hq_pr).mpr hne).pow_right e
    exact hcop.dvd_of_dvd_mul_right (hn_eq ▸ hpd)
  have hP9_odd_ex : ∃ p ∈ P9, ¬ 2 ∣ w.factorization p := by
    by_contra hall
    push_neg at hall
    have hsq_dvd : P9.prod ^ 2 ∣ w := by
      rw [list_prod_sq]
      have h1 : ∀ p ∈ P9, p ^ 2 ∣ w := fun p hp => by
        have hpp := hP9_pr p hp
        have h1le : 1 ≤ w.factorization p := (Nat.Prime.dvd_iff_one_le_factorization hpp hw_pos.ne').mp (hP9_dvd_w p hp)
        have h2d := hall p hp
        have h2le : 2 ≤ w.factorization p := by obtain ⟨k, hk⟩ := h2d; omega
        exact (Nat.Prime.pow_dvd_iff_le_factorization hpp hw_pos.ne').mpr h2le
      clear hall
      have hcop_sq : ∀ {l : List ℕ}, l.Pairwise (· ≠ ·) → (∀ p ∈ l, p.Prime) → (∀ p ∈ l, p ^ 2 ∣ w) →
          (l.map (fun p => p ^ 2)).prod ∣ w := by
        intro l
        induction l with
        | nil => intros; simp
        | cons a as ih =>
          intro hpwl hprl hdl
          simp only [List.map_cons, List.prod_cons]
          have hcop : Nat.Coprime (a ^ 2) (as.map (fun p => p ^ 2)).prod := by
            apply coprime_list_prod_right
            intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            exact ((Nat.coprime_primes (hprl a (by simp)) (hprl x (by simp [hx]))).mpr
              ((List.pairwise_cons.mp hpwl).1 x hx)).pow _ _
          exact hcop.mul_dvd_of_dvd_of_dvd (hdl a (by simp))
            (ih (List.pairwise_cons.mp hpwl).2 (fun x hx => hprl x (by simp [hx])) (fun x hx => hdl x (by simp [hx])))
      exact hcop_sq hP9_pw_ne hP9_pr h1
    have hle := Nat.le_of_dvd hw_pos hsq_dvd
    have hw_lt_n : w < n := by
      have hqgt : 1 < q ^ e := one_lt_pow₀ hq_pr.one_lt (by omega)
      rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqgt hw_pos
    have hbig : 10 ^ 21 < 33426748355 ^ 2 := by decide
    have hsq_ge : 33426748355 ^ 2 ≤ P9.prod ^ 2 := Nat.pow_le_pow_left hP9_prod_ge 2
    omega
  obtain ⟨p_odd, hp_odd_mem, hp_odd_exp⟩ := hP9_odd_ex
  have hp_odd_pr : p_odd.Prime := hP9_pr p_odd hp_odd_mem
  have hp_odd_o : Odd p_odd := by
    have hge5 : 5 ≤ p_odd := by
      have hpd := (hP9_dvd_w p_odd hp_odd_mem).trans hw_dvd_n
      have hp2 : p_odd ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
      have hp3 : p_odd ≠ 3 := by rintro rfl; exact h3 hpd
      have := hp_odd_pr.two_le
      by_contra hlt; interval_cases p_odd <;> first | exact hp2 rfl | exact hp3 rfl | exact absurd hp_odd_pr (by decide)
    exact hp_odd_pr.odd_of_ne_two (by omega)
  have h2sig_w : 2 ∣ ∑ d ∈ w.divisors, d := two_dvd_sigma_of_odd_exp hw_pos.ne' hp_odd_pr hp_odd_o hp_odd_exp
  -- Also at least 2 primes in ps have odd exponent => 4 | sigma(n) => E % 4 = 2
  have h4sig_n : 4 ∣ ∑ d ∈ n.divisors, d := by
    by_cases hqe_odd : ¬ 2 ∣ e
    · have hne : p_odd ≠ q := ne_of_lt ((List.pairwise_append.mp (hsort9 ▸ hpw)).2.2 p_odd hp_odd_mem q (by simp))
      have hfac_eq : n.factorization p_odd = w.factorization p_odd := by
        have hcop : Nat.Coprime w (q ^ e) := ((hq_pr.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
        rw [hn_eq, Nat.factorization_mul hw_pos.ne' (pow_pos hq_pr.pos e).ne', Finsupp.add_apply]
        have hq0 : (q ^ e).factorization p_odd = 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hq_pr.factorization, Finsupp.single_eq_of_ne hne, mul_zero]
        omega
      exact four_dvd_sigma_of_two_odd_exps hn0 hp_odd_pr hq_pr hne hp_odd_o
        (hq_pr.odd_of_ne_two (by omega)) (hfac_eq ▸ hp_odd_exp) hqe_odd
    · push_neg at hqe_odd
      have h2_ex : ∃ p2 ∈ P9, p2 ≠ p_odd ∧ ¬ 2 ∣ n.factorization p2 := by
        by_contra hall
        push_neg at hall
        -- Every prime in ps except p_odd has even exponent >= 2!
        set ps_even := ps.erase p_odd
        have hmem_podd : p_odd ∈ ps := by rw [hsort9]; simp [hp_odd_mem]
        have hlen_ev : ps_even.length = 9 := by
          have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
          rw [List.length_erase_of_mem hmem_podd, hlen10]
        have hpw_ev : ps_even.Pairwise (· < ·) := hpw.sublist List.erase_sublist
        have hpr_ev : ∀ p ∈ ps_even, p.Prime := fun p hp => hpr p (List.mem_of_mem_erase hp)
        have hge5_ev : ∀ p ∈ ps_even, 5 ≤ p := fun p hp => by
          have hpm := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_erase hp)
          have hpp := Nat.prime_of_mem_primeFactors hpm
          have hpd := Nat.dvd_of_mem_primeFactors hpm
          have hp2 : p ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
          have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpd
          have := hpp.two_le
          by_contra hlt; interval_cases p <;> first | exact hp2 rfl | exact hp3 rfl | exact absurd hpp (by decide)
        have hf9 := forall2_ge_of_chainOk (by decide : chainOk [5, 7, 11, 13, 17, 19, 23, 29, 31] = true)
          hpw_ev hpr_ev (by simp [hlen_ev])
          (fun a b ha hb => by simp at ha; subst ha; exact hge5_ev b (List.mem_of_head? hb))
        have hprod_ev_ge : 33426748355 ≤ ps_even.prod := by
          have h := prod_le_of_forall2 hf9
          rw [hlen_ev] at h
          have hval : ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).take 9 = [5, 7, 11, 13, 17, 19, 23, 29, 31] := by decide
          rw [hval] at h
          have hval2 : ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).prod = 33426748355 := by decide
          omega
        have hsq_dvd : ps_even.prod ^ 2 ∣ n := by
          rw [list_prod_sq]
          have hdl : ∀ p ∈ ps_even, p ^ 2 ∣ n := fun p hp => by
            have hpp := hpr_ev p hp
            have hpm : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_erase hp)
            have h1le : 1 ≤ n.factorization p := (Nat.Prime.dvd_iff_one_le_factorization hpp hn0).mp (Nat.dvd_of_mem_primeFactors hpm)
            have hne : p ≠ p_odd :=
              mem_erase_ne_of_nodup (Finset.sort_nodup n.primeFactors (· ≤ ·)) hp
            have h2d : 2 ∣ n.factorization p := by
              have hmem_ps : p ∈ ps := List.mem_of_mem_erase hp
              rw [hsort9, List.mem_append, List.mem_singleton] at hmem_ps
              rcases hmem_ps with hP9m | rfl
              · exact hall p hP9m hne
              · exact hqe_odd
            have h2le : 2 ≤ n.factorization p := by obtain ⟨k, hk⟩ := h2d; omega
            exact (Nat.Prime.pow_dvd_iff_le_factorization hpp hn0).mpr h2le
          have hcop_sq : ∀ {l : List ℕ}, l.Pairwise (· ≠ ·) → (∀ p ∈ l, p.Prime) → (∀ p ∈ l, p ^ 2 ∣ n) →
              (l.map (fun p => p ^ 2)).prod ∣ n := by
            intro l
            induction l with
            | nil => intros; simp
            | cons a as ih =>
              intro hpwl hprl hdl'
              simp only [List.map_cons, List.prod_cons]
              have hcop : Nat.Coprime (a ^ 2) (as.map (fun p => p ^ 2)).prod := by
                apply coprime_list_prod_right
                intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                exact ((Nat.coprime_primes (hprl a (by simp)) (hprl x (by simp [hx]))).mpr
                  ((List.pairwise_cons.mp hpwl).1 x hx)).pow _ _
              exact hcop.mul_dvd_of_dvd_of_dvd (hdl' a (by simp))
                (ih (List.pairwise_cons.mp hpwl).2 (fun x hx => hprl x (by simp [hx])) (fun x hx => hdl' x (by simp [hx])))
          exact hcop_sq (hpw_ev.imp (fun h => ne_of_lt h)) hpr_ev hdl
        have hle := Nat.le_of_dvd (by omega) hsq_dvd
        have hbig : 10 ^ 21 < 33426748355 ^ 2 := by decide
        have hsq_ge : 33426748355 ^ 2 ≤ ps_even.prod ^ 2 := Nat.pow_le_pow_left hprod_ev_ge 2
        omega
      obtain ⟨p2, hp2_mem, hp2_ne, hp2_exp⟩ := h2_ex
      have hp2_pr := hP9_pr p2 hp2_mem
      have hp2_o : Odd p2 := by
        have hpd := (hP9_dvd_w p2 hp2_mem).trans hw_dvd_n
        have hp2_2 : p2 ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
        exact hp2_pr.odd_of_ne_two hp2_2
      have hfac_eq : n.factorization p_odd = w.factorization p_odd := by
        have hne : p_odd ≠ q := ne_of_lt ((List.pairwise_append.mp (hsort9 ▸ hpw)).2.2 p_odd hp_odd_mem q (by simp))
        have hcop : Nat.Coprime w (q ^ e) := ((hq_pr.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
        rw [hn_eq, Nat.factorization_mul hw_pos.ne' (pow_pos hq_pr.pos e).ne', Finsupp.add_apply]
        have hq0 : (q ^ e).factorization p_odd = 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hq_pr.factorization, Finsupp.single_eq_of_ne hne, mul_zero]
        omega
      exact four_dvd_sigma_of_two_odd_exps hn0 hp_odd_pr hp2_pr hp2_ne.symm hp_odd_o hp2_o
        (hfac_eq ▸ hp_odd_exp) hp2_exp
  set E := ∑ d ∈ n.divisors, d - 2 * n
  have hE_mod4 : E % 4 = 2 :=
    mod4_of_four_dvd_and_odd h4sig_n ho (Nat.abundant_iff_sum_divisors.mp ha)
  -- Split E >= C vs E < C
  by_cases hEC : C ≤ E
  · set r := w / u
    have hu_dvd_w : u ∣ w := hu_dvd_w6.trans (hw_split ▸ (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
    have hw_eq : w = u * r := (Nat.mul_div_cancel' hu_dvd_w).symm
    have hr_pos : 0 < r :=
      Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at hw_eq; exact hw_pos.ne' hw_eq
    have hprimes_r : ∀ p, p.Prime → p ∣ r → p ≤ 963020 := by
      intro p hp hpr'
      have hpw' : p ∣ w := hw_eq ▸ dvd_mul_of_dvd_right hpr' u
      rw [hw_split] at hpw'
      rcases hp.dvd_mul.mp hpw' with h1 | h8
      · rcases hp.dvd_mul.mp h1 with h2 | h7'
        · rcases hp.dvd_mul.mp h2 with h6' | h6p
          · have := (hw6_primes p hp h6').2; omega
          · have := (Nat.prime_dvd_prime_iff_eq hp hp6_pr).mp (hp.dvd_of_dvd_pow h6p); omega
        · have := (Nat.prime_dvd_prime_iff_eq hp hp7_pr).mp (hp.dvd_of_dvd_pow h7'); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp hp8_pr).mp (hp.dvd_of_dvd_pow h8); omega
    exact pseudoperfect_of_excess_ge_C hn_eq hw_eq hq_pr hqw hq37 he hc.u_ge hr_pos hc.C_le
      hc.window hprimes_r h2sig_w hs_w hcov_w ha hprim hEC
  · by_cases hEbad : E ∈ bad
    · have hE_in8 : E ∈ [2, 10, 14, 22, 26, 34, 38, 50] := hbad_sub E hEbad
      have hps_5711 : ∃ rem, ps = 5 :: 7 :: 11 :: rem ∧ rem.length = 7 := by
        have hlen10 : ps.length = 10 := by rw [Finset.length_sort, hcard]
        have hP6_5711 : P6.take 3 = [5, 7, 11] := by
          have hall : coreSpecs.all (fun s => s.1.take 3 == [5, 7, 11]) = true := by decide
          simpa using (List.all_eq_true.mp hall) (P6, C, bad) hcs_mem
        have hP6_len : P6.length = 6 := by
          have hall : coreSpecs.all (fun s => s.1.length == 6) = true := by decide
          simpa using (List.all_eq_true.mp hall) (P6, C, bad) hcs_mem
        have hps_take3 : ps.take 3 = [5, 7, 11] := by
          rw [hsort, List.take_append_of_le_length (by omega), hP6_5711]
        refine ⟨ps.drop 3, ?_, by simp [hlen10]⟩
        rw [← List.take_append_drop 3 ps, hps_take3]; rfl
      obtain ⟨rem, hrem_eq, hrem_len⟩ := hps_5711
      have hn_big : 1000 < n := by
        have hw_lt : w < n := by
          have hqgt : 1 < q ^ e := one_lt_pow₀ hq_pr.one_lt (by omega)
          rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqgt hw_pos
        have hw_ge : 1616615 ≤ w := le_trans hu_ge (Nat.le_of_dvd hw_pos (hu_dvd_w6.trans (hw_split ▸ (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))))
        omega
      exact handle_bad_small_E hn hn0 hn_big ha hprim h5 h7 h11 hrem_eq hpw hpr hrem_len rfl hE_in8
    · obtain ⟨t, ht, hsum⟩ := hc.small_cov E (by omega) hE_mod4 hEbad
      have hu_dvd_w : u ∣ w := hu_dvd_w6.trans (hw_split ▸ (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
      have hu_lt_n : u < n := by
        have hqe_gt1 : 1 < q ^ e := one_lt_pow₀ hq_pr.one_lt (by omega)
        have hw_lt_n : w < n := by
          rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqe_gt1 hw_pos
        exact lt_of_le_of_lt (Nat.le_of_dvd hw_pos hu_dvd_w) hw_lt_n
      have hu_dvd_n : u ∣ n := hu_dvd_w.trans hw_dvd_n
      have hu_sub_n : u.properDivisors ⊆ n.properDivisors := fun d hd => by
        obtain ⟨hd1, hd2⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hd1.trans hu_dvd_n, hd2.trans hu_lt_n⟩
      exact pseudoperfect_of_excess_subset ha (ht.trans hu_sub_n) hsum

end OddWeird10With11

lemma step_H2 :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1.H2 :=
  OddWeird10With11.odd_weird_ten_with11




/- Inlined Child 3: OddWeirdEleven -/

/- A bounded prime-power search and divisor interval certificates for the eleven-prime branch.
The interval-lifting lemmas are adapted from the merged Erdős 470 thirteen-prime proof for
`R1.H2.R1.H2.R1.H4.R1.H4`. The final repeated-prime bounds and parity lemmas use
the neighbouring ten-prime proofs `R1.H2.R1.H2.R1.H3.R1.H1` and
`R1.H2.R1.H2.R1.H3.R1.H2`. The small-excess search uses the divisor-mask and
congruence pruning suggested by gemini-1.
-/

namespace OddWeirdEleven

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

def threshold : ℕ := 100

lemma sigma_one_prime_pow_one {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 1) = p + 1 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  omega

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le
    omega

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

lemma sigma_mul_prod_pred_lt (m : ℕ) (hm : 2 ≤ m) :
    sigma 1 m * ∏ p ∈ m.primeFactors, (p - 1) < m * ∏ p ∈ m.primeFactors, p := by
  have hm0 : m ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hsig_prod : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
    conv_lhs => rw [← hfac]
    apply sigma_prod_coprime
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  rw [hsig_prod]
  conv_rhs => arg 1; rw [← hfac]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  apply Finset.prod_lt_prod_of_nonempty
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hsig_pos : 0 < sigma 1 (p ^ m.factorization p) := by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
        (pow_pos hp'.pos _)) ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ hp'.ne_zero)⟩
    exact Nat.mul_pos hsig_pos (by have := hp'.two_le; omega)
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have h1 := sigma_prime_pow_mul_pred_add_one hp' (m.factorization p)
    rw [pow_succ] at h1
    omega
  · exact hne

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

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

lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := by
    intro t
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · have hlo' : C ≤ x - p * T := by omega
    have hhi' : x - p * T ≤ S - C := by omega
    obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) hlo' hhi'
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C := by
      have hy2 : y ≤ (x - C) / p := min_le_right _ _
      calc p * y ≤ p * ((x - C) / p) := Nat.mul_le_mul_left p hy2
        _ ≤ x - C := Nat.mul_div_le (x - C) p
    set z := x - p * y
    have hz_lo : C ≤ z := by omega
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]
        omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]
        omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z hz_lo hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

lemma covered_mul_prime_pow {D : Finset ℕ} {m p e C S : ℕ}
    (hp : p.Prime) (hpm : ¬ p ∣ m) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m) (hD_lt : ∀ d ∈ D, d < m)
    (hS : ∑ d ∈ D, d = S)
    (hcov : Covered D C (S - C))
    (hstep : (p + 2) * C ≤ S + 1) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * p ^ e ∧ d < m * p ^ e) ∧
      ∑ d ∈ D', d = sigma 1 (p ^ e) * S ∧
      Covered D' C (sigma 1 (p ^ e) * S - C) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hS_ge : 2 * C ≤ S := by nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, (Nat.sub_add_cancel he).symm⟩
  clear he
  induction k with
  | zero =>
    have hdisj : Disjoint D (D.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd (p * d) hx))
    have hsum : ∑ d ∈ D ∪ D.image (p * ·), d = sigma 1 (p ^ 1) * S := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h =>
        Nat.eq_of_mul_eq_mul_left hp.pos h), ← Finset.mul_sum, hS,
        sigma_one_prime_pow_one hp]
      ring
    refine ⟨D ∪ D.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx) _, ?_⟩
        calc x < m := hD_lt x hx
          _ ≤ m * p ^ 1 := Nat.le_mul_of_pos_right m (pow_pos hp.pos 1)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨by rw [pow_one, mul_comm p d]; exact mul_dvd_mul (hD_dvd d hd) dvd_rfl, ?_⟩
        rw [pow_one, mul_comm p d]
        exact Nat.mul_lt_mul_of_pos_right (hD_lt d hd) hp.pos
    · have hc := covered_mul_add hp2 hC hdisj hS hS hcov hcov hstep hS_ge
      have heq : S + p * S = sigma 1 (p ^ 1) * S := by
        rw [sigma_one_prime_pow_one hp]; ring
      rwa [heq] at hc
  | succ k ih =>
    obtain ⟨E, hE_prop, hE_sum, hE_cov⟩ := ih
    have hdisj : Disjoint D (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd (p * d) hx))
    have hsig_rec : sigma 1 (p ^ (k + 1 + 1)) = 1 + p * sigma 1 (p ^ (k + 1)) := by
      rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
        Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ']
    have hsum : ∑ d ∈ D ∪ E.image (p * ·), d = sigma 1 (p ^ (k + 1 + 1)) * S := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h =>
        Nat.eq_of_mul_eq_mul_left hp.pos h), ← Finset.mul_sum, hS, hE_sum, hsig_rec]
      ring
    have hT_ge : 2 * C ≤ sigma 1 (p ^ (k + 1)) * S := by
      have hsig_pos : 1 ≤ sigma 1 (p ^ (k + 1)) := by
        rw [sigma_one_apply_prime_pow hp]
        have h0 : p ^ 0 ≤ ∑ i ∈ Finset.range (k + 1 + 1), p ^ i :=
          Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        simpa using h0
      nlinarith
    refine ⟨D ∪ E.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx) _, ?_⟩
        calc x < m := hD_lt x hx
          _ ≤ m * p ^ (k + 1 + 1) := Nat.le_mul_of_pos_right m (pow_pos hp.pos _)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_prop d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · have hc := covered_mul_add hp2 hC hdisj hS hE_sum hcov hE_cov hstep hT_ge
      have heq : S + p * (sigma 1 (p ^ (k + 1)) * S) = sigma 1 (p ^ (k + 1 + 1)) * S := by
        rw [hsig_rec]; ring
      rwa [heq] at hc

def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S - C + d) :=
      subsetSumIntervalInsert hdD hcov (by omega)
    have hcov1' : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact hcov1
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1'
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1



lemma list_sum_eq_toFinset_sum : ∀ {l : List ℕ}, l.Nodup → ∑ d ∈ l.toFinset, d = l.sum
  | [], _ => by simp
  | a :: as, hnd => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hna), List.sum_cons,
      list_sum_eq_toFinset_sum hnd']

def mergeFuel : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeFuel k xs (y :: ys)
    else y :: mergeFuel k (x :: xs) ys

def divisorsOfPowers : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := divisorsOfPowers rest
    (List.range e).foldl
      (fun acc j ↦
        mergeFuel (acc.length + ds.length) acc (ds.map fun d ↦ p ^ (j + 1) * d)) ds

def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

def baseDivisors (m : ℕ) (xs : List (ℕ × ℕ)) : List ℕ :=
  (divisorsOfPowers xs).filter fun d ↦ decide (d < m)

def checkInterval (m : ℕ) (xs : List (ℕ × ℕ)) (seed minimum : ℕ) : Bool :=
  let ds := baseDivisors m xs
  let pref := ds.take seed
  let rest := ds.drop seed
  strictlyInc ds &&
    ds.all (fun d ↦ (m % d == 0) && decide (d < m)) &&
    decide (minimum ≤ ds.sum ∧ m ≤ 2 * ds.sum ∧ 2 * threshold ≤ pref.sum) &&
    checkBitsRange (subsetMask pref) threshold (pref.sum - threshold) &&
    checkGreedy threshold pref.sum rest

lemma checkInterval_sound {m seed minimum : ℕ} {xs : List (ℕ × ℕ)}
    (hcheck : checkInterval m xs seed minimum = true) :
    ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧
      (∑ d ∈ D, d) = (baseDivisors m xs).sum ∧
      minimum ≤ ∑ d ∈ D, d ∧ m ≤ 2 * (∑ d ∈ D, d) ∧
      Covered D threshold ((∑ d ∈ D, d) - threshold) := by
  simp only [checkInterval, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hcheck
  obtain ⟨⟨⟨⟨hinc, hdvd⟩, hlo, hmass, hwidth⟩, hbits⟩, hgreedy⟩ := hcheck
  set ds := baseDivisors m xs
  set pref := ds.take seed
  set rest := ds.drop seed
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop seed ds
  have hnd_app : (pref ++ rest).Nodup := hsplit ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_app).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_app).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_app).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset threshold (pref.sum - threshold) := by
    intro x hx1 hx2
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hx1 hx2)
  have hcov_all := checkGreedy_sound hgreedy hnd_rest hdisj (by omega) hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = ds.sum := by rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split] at hcov_all
  refine ⟨ds.toFinset, ?_, ?_⟩
  · intro d hd
    obtain ⟨h1, h2⟩ := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  · rw [list_sum_eq_toFinset_sum hnd]
    exact ⟨rfl, hlo, hmass, hcov_all⟩

def checkBase (m : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  checkInterval m xs 11 60000

lemma checkBase_sound {m : ℕ} {xs : List (ℕ × ℕ)} (hcheck : checkBase m xs = true) :
    ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧
      60000 ≤ ∑ d ∈ D, d ∧ m ≤ 2 * (∑ d ∈ D, d) ∧
      Covered D threshold ((∑ d ∈ D, d) - threshold) := by
  obtain ⟨D, hD, _, hmass, hsize, hcover⟩ := checkInterval_sound hcheck
  exact ⟨D, hD, hmass, hsize, hcover⟩

def fourthSum (m : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  if checkInterval m xs 12 1 then (baseDivisors m xs).sum else 0

def checkFifth (S p w s v t : ℕ) : Bool :=
  decide (0 < S ∧ (p + 2) * threshold ≤ S + 1 ∧
    60000 ≤ t / s * S ∧ 85085 ≤ v ∧ 19 ≤ p + 2 ∧ w ≤ 2 * S)

lemma sigma_prime_pow_ge_pow {p e : ℕ} (hp : p.Prime) :
    p ^ e ≤ sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  exact Finset.single_le_sum (f := fun i ↦ p ^ i) (fun _ _ ↦ Nat.zero_le _) (by simp)

lemma covered_lift {m p e S : ℕ} {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hS : ∑ d ∈ D, d = S)
    (hcov : Covered D threshold (S - threshold))
    (hp : p.Prime) (hpm : ¬ p ∣ m) (he : 1 ≤ e)
    (hmass : m ≤ 2 * S) (hlo : 60000 ≤ S)
    (hfit : (p + 2) * threshold ≤ S + 1) :
    ∃ T : Finset ℕ, T ⊆ (m * p ^ e).properDivisors ∧
      60000 ≤ ∑ d ∈ T, d ∧ m * p ^ e ≤ 2 * (∑ d ∈ T, d) ∧
      Covered T threshold ((∑ d ∈ T, d) - threshold) := by
  obtain ⟨T, hT, hST, hTc⟩ := covered_mul_prime_pow hp hpm he (by decide : 1 ≤ threshold)
    (fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).1)
    (fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).2) hS hcov hfit
  refine ⟨T, fun d hd ↦ Nat.mem_properDivisors.mpr (hT d hd), ?_⟩
  rw [hST]
  have hpow := sigma_prime_pow_ge_pow (e := e) hp
  have hs : 1 ≤ sigma 1 (p ^ e) := (pow_pos hp.pos e).trans_le hpow
  refine ⟨hlo.trans (Nat.le_mul_of_pos_left _ hs), ?_, hTc⟩
  calc
    m * p ^ e ≤ (2 * S) * sigma 1 (p ^ e) := Nat.mul_le_mul hmass hpow
    _ = 2 * (sigma 1 (p ^ e) * S) := by ring

lemma finish_of_interval {n : ℕ} {D : Finset ℕ} (ha : n.Abundant) (hD : D ⊆ n.properDivisors)
    (hwidth : n ≤ 2 * (∑ d ∈ D, d))
    (hcover : Covered D threshold ((∑ d ∈ D, d) - threshold))
    (hElo : threshold ≤ sigma 1 n - 2 * n) (hEhi : 3 * (sigma 1 n - 2 * n) < n)
    (hn : 6 * threshold ≤ n) : n.Pseudoperfect := by
  obtain ⟨T, hT, hsum⟩ := hcover (sigma 1 n - 2 * n) hElo (by omega)
  apply pseudoperfect_of_excess_subset ha (hT.trans hD)
  simpa only [sigma_one_apply] using hsum


lemma sigma_prime_pow_ge_two_terms {q e : ℕ} (hq : q.Prime) (he : 2 ≤ e) :
    q ^ e + q ^ (e - 1) + 1 ≤ sigma 1 (q ^ e) := by
  rw [sigma_one_apply_prime_pow hq]
  have hsub : ({0, e - 1, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := fun i => q ^ i) hsub
  have h01 : (0 : ℕ) ≠ e - 1 := by omega
  have h02 : (0 : ℕ) ≠ e := by omega
  have h12 : e - 1 ≠ e := by omega
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton, pow_zero] at hsum
  omega

lemma abundancy_prime_pow_bound {w s q e : ℕ} (hq : q.Prime) (_he : 1 ≤ e)
    (hab : 2 * (w * q ^ e) < s * sigma 1 (q ^ e)) :
    2 * w * (q - 1) < s * q := by
  have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
  have hqp1 := sigma_prime_pow_mul_pred_add_one hq e
  have hmul : 2 * w * (q - 1) * q ^ e < s * q * q ^ e := by
    have h1 : 2 * (w * q ^ e) * (q - 1) < s * sigma 1 (q ^ e) * (q - 1) :=
      Nat.mul_lt_mul_of_pos_right hab (by have := hq.two_le; omega)
    calc 2 * w * (q - 1) * q ^ e = 2 * (w * q ^ e) * (q - 1) := by ring
      _ < s * sigma 1 (q ^ e) * (q - 1) := h1
      _ = s * (sigma 1 (q ^ e) * (q - 1)) := by ring
      _ ≤ s * q ^ (e + 1) := Nat.mul_le_mul_left s (by omega)
      _ = s * q * q ^ e := by rw [pow_succ]; ring
  exact (Nat.mul_lt_mul_right hqe_pos).mp hmul

lemma unique_q_of_exp_ge2_clean {w s q e E : ℕ} (hq : q.Prime) (he : 2 ≤ e)
    (hdef : s < 2 * w) (hEs : E < s) (hEpos : 0 < E)
    (heq : s * sigma 1 (q ^ e) = 2 * w * q ^ e + E) :
    q = s / (2 * w - s) + 1 := by
  set D := 2 * w - s
  have hD_pos : 0 < D := by omega
  have hqe1_pos : 0 < q ^ (e - 1) := pow_pos hq.pos (e - 1)
  have hab : 2 * (w * q ^ e) < s * sigma 1 (q ^ e) := by
    have : 2 * (w * q ^ e) = 2 * w * q ^ e := by ring
    omega
  have hub := abundancy_prime_pow_bound hq (by omega) hab
  -- D * (q - 1) < s
  have hhi : D * (q - 1) < s := by
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hDs : D + s = 2 * w := by omega
    zify [hq1, hdef.le] at hub hDs ⊢
    nlinarith only [hub, hDs]
  -- s < D * q
  have hge := sigma_prime_pow_ge_two_terms hq he
  have hmul : s * (q ^ e + q ^ (e - 1) + 1) ≤ 2 * w * q ^ e + E := by
    calc s * (q ^ e + q ^ (e - 1) + 1) ≤ s * sigma 1 (q ^ e) := Nat.mul_le_mul_left s hge
      _ = 2 * w * q ^ e + E := heq
  have hpow : q ^ e = q * q ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
  have hlo_pow : s * q ^ (e - 1) < D * q * q ^ (e - 1) := by
    have hD_add : D + s = 2 * w := by omega
    have h1 : 2 * w * q ^ e = D * q ^ e + s * q ^ e := by
      rw [← hD_add, add_mul]
    rw [h1, hpow] at hmul
    nlinarith only [hmul, hEs]
  have hlo : s < D * q := (Nat.mul_lt_mul_right hqe1_pos).mp hlo_pow
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hdiv : s / D = q - 1 := by
    have h1 : D * (q - 1) ≤ s := hhi.le
    have h2 : s < D * ((q - 1) + 1) := by rwa [Nat.sub_add_cancel hq1]
    have hge_div : q - 1 ≤ s / D := (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact h1)
    have hlt_div : s / D < (q - 1) + 1 := (Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [mul_comm]; exact h2)
    omega
  omega


def nextOdd (q : ℕ) : ℕ := q + (q + 1) % 2

def checkLastPowers (w s q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, power, sig =>
    if w * power ≥ LIMIT then true
    else decide (s * sig ≤ 2 * (w * power) ∨ 2 * (w * power) + threshold ≤ s * sig) &&
      checkLastPowers w s q fuel (power * q) (sig * q + 1)

def checkLast (lo w s : ℕ) : Bool :=
  let D := 2 * w - s
  let lower := nextOdd (max lo ((s - (threshold - 1) + (D - 1)) / D))
  let upper := min ((LIMIT - 1) / w) ((s - 1) / D)
  let repeated := s / D + 1
  decide (threshold ≤ s ∧ upper < lower) &&
    (decide (repeated < lo) || repeated % 2 == 0 ||
      checkLastPowers w s repeated 30 (repeated ^ 2) (repeated ^ 2 + repeated + 1))

lemma checkLastPowers_sound {fuel w s q e k E : ℕ} (hq : q.Prime)
    (hle : e ≤ k) (hlt : k < e + fuel) (hlim : w * q ^ k < LIMIT)
    (hE : 0 < E ∧ E < threshold) (hs : s * sigma 1 (q ^ k) = 2 * (w * q ^ k) + E)
    (hok : checkLastPowers w s q fuel (q ^ e) (sigma 1 (q ^ e)) = true) : False := by
  induction fuel generalizing e with
  | zero => omega
  | succ fuel ih =>
    have hpow : q ^ e ≤ q ^ k := Nat.pow_le_pow_right hq.pos hle
    have hv := lt_of_le_of_lt (Nat.mul_le_mul_left w hpow) hlim
    simp only [checkLastPowers, not_le.mpr hv, if_false, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    by_cases he : k = e
    · subst k
      omega
    · have hnext := hok.2
      rw [← pow_succ, ← sigma_prime_pow_succ hq] at hnext
      exact ih (e := e + 1) (by omega) (by omega) hnext

lemma checkLast_sound {lo w s q e E : ℕ} (hcheck : checkLast lo w s = true)
    (hw : 0 < w) (hdef : s < 2 * w) (hq : q.Prime) (hodd : Odd q)
    (hlo : lo ≤ q) (hq5 : 5 ≤ q) (he : 1 ≤ e)
    (hlim : w * q ^ e < LIMIT) (hE : 0 < E ∧ E < threshold)
    (hval : s * sigma 1 (q ^ e) = 2 * (w * q ^ e) + E) : False := by
  let D := 2 * w - s
  have hDpos : 0 < D := by dsimp [D]; omega
  have hDadd : D + s = 2 * w := by dsimp [D]; omega
  simp only [checkLast, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hcheck
  change (threshold ≤ s ∧ min ((LIMIT - 1) / w) ((s - 1) / D) <
      nextOdd (max lo ((s - (threshold - 1) + (D - 1)) / D))) ∧ _ at hcheck
  obtain ⟨⟨hs, hno⟩, hrep⟩ := hcheck
  by_cases h1 : e = 1
  · subst e
    rw [sigma_one_prime_pow_one hq, pow_one] at hval
    have hlinear : D * q + E = s := by nlinarith
    have hlo' : (s - (threshold - 1) + (D - 1)) / D ≤ q := by
      suffices (s - (threshold - 1) + (D - 1)) / D < q + 1 by omega
      apply (Nat.div_lt_iff_lt_mul hDpos).2
      have h₁ : s - (threshold - 1) ≤ D * q := by omega
      nlinarith only [h₁, hDpos, Nat.sub_add_cancel (show 1 ≤ D by omega)]
    have hlower : nextOdd (max lo ((s - (threshold - 1) + (D - 1)) / D)) ≤ q := by
      obtain ⟨u, hu⟩ := hodd
      have h := max_le hlo hlo'
      unfold nextOdd
      omega
    have hupper1 : q ≤ (LIMIT - 1) / w := by
      apply (Nat.le_div_iff_mul_le hw).2
      rw [mul_comm]
      simpa [pow_one] using (show w * q ^ 1 ≤ LIMIT - 1 by omega)
    have hupper2 : q ≤ (s - 1) / D := by
      rw [Nat.le_div_iff_mul_le hDpos, mul_comm]
      omega
    exact (not_lt_of_ge (hlower.trans (le_min hupper1 hupper2))) hno
  · have hge : 2 ≤ e := by omega
    have hqeq : q = s / D + 1 :=
      unique_q_of_exp_ge2_clean hq hge hdef (by omega) hE.1 (by simpa [mul_assoc] using hval)
    have hqmod : q % 2 = 1 := Nat.odd_iff.mp hodd
    have hp : checkLastPowers w s q 30 (q ^ 2) (q ^ 2 + q + 1) = true := by
      change ((s / D + 1 < lo ∨ (s / D + 1) % 2 = 0) ∨ _) at hrep
      rw [← hqeq] at hrep
      rcases hrep with (h | h) | h
      · omega
      · omega
      · exact h
    have he32 : e < 32 := by
      by_contra! h
      have hq32 : (5 : ℕ) ^ 32 ≤ q ^ 32 := Nat.pow_le_pow_left hq5 _
      have hpp : q ^ 32 ≤ q ^ e := Nat.pow_le_pow_right hq.pos h
      have hew : q ^ e ≤ w * q ^ e := Nat.le_mul_of_pos_left _ hw
      have hconst : LIMIT ≤ (5 : ℕ) ^ 32 := by decide
      exact (not_le_of_gt hlim) (hconst.trans (hq32.trans (hpp.trans hew)))
    rw [show q ^ 2 + q + 1 = sigma 1 (q ^ 2) by
      rw [show (2 : ℕ) = 1 + 1 by decide, sigma_prime_pow_succ hq,
        sigma_one_prime_pow_one hq, pow_succ, pow_one]
      ring] at hp
    exact checkLastPowers_sound hq hge (by omega) hlim hE hval hp


def hasNoOddDiv (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > p then true
    else if p % d == 0 then false
    else hasNoOddDiv p (d + 2) fuel

lemma hasNoOddDiv_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ (d fuel : ℕ), 3 ≤ d → hasNoOddDiv p d fuel = true
  | _, 0, _ => rfl
  | d, fuel + 1, hd => by
    simp only [hasNoOddDiv]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
      · omega
      · subst h; nlinarith
    · exact hasNoOddDiv_of_prime hp (d + 2) fuel (by omega)


lemma prod_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs) :
    bs.prod ≤ qs.prod := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.prod_cons]
    exact Nat.mul_le_mul hab ih

lemma cross_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs)
    (hb : ∀ b ∈ bs, 2 ≤ b) :
    qs.prod * (bs.map (· - 1)).prod ≤ bs.prod * (qs.map (· - 1)).prod := by
  induction h with
  | nil => simp
  | @cons b q bs qs hbq _ ih =>
    simp only [List.prod_cons, List.map_cons]
    have hb2 : 2 ≤ b := hb b (by simp)
    have hstep : q * (b - 1) ≤ b * (q - 1) := by
      zify [show 1 ≤ b by omega, show 1 ≤ q by omega]
      nlinarith
    have hih := ih (fun x hx => hb x (by simp [hx]))
    calc q * qs.prod * ((b - 1) * (bs.map (· - 1)).prod)
        = (q * (b - 1)) * (qs.prod * (bs.map (· - 1)).prod) := by ring
      _ ≤ (b * (q - 1)) * (bs.prod * (qs.map (· - 1)).prod) := Nat.mul_le_mul hstep hih
      _ = b * bs.prod * ((q - 1) * (qs.map (· - 1)).prod) := by ring

def listProdDen : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | p :: ps =>
    let (a, b) := listProdDen ps
    (p * a, (p - 1) * b)

lemma listProdDen_eq (l : List ℕ) : listProdDen l = (l.prod, (l.map (· - 1)).prod) := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [listProdDen, ih]

lemma prod_map_eq_finset_prod_of_nodup {l : List ℕ} {g : ℕ → ℕ} (hnd : l.Nodup) :
    (l.map g).prod = ∏ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hna), ih hnd']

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

lemma list_prod_le_pow_prod {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x ∧ 1 ≤ f x) → l.prod ≤ (l.map (fun x => x ^ f x)).prod
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.prod_cons, List.map_cons]
    have ⟨ha1, haf⟩ := h a (by simp)
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) a)
      (list_prod_le_pow_prod (fun x hx => h x (by simp [hx])))


lemma coprime_list_prod_right {w : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, Nat.Coprime w x) → Nat.Coprime w l.prod
  | [], _ => Nat.coprime_one_right w
  | a :: as, h =>
    Nat.Coprime.mul_right (h a (by simp)) (coprime_list_prod_right (fun x hx => h x (by simp [hx])))

lemma abundancy_bound_split {n w : ℕ} {rem : List ℕ} {f : ℕ → ℕ}
    (ha : n.Abundant)
    (hw_pos : 0 < w)
    (hrem_pw : rem.Pairwise (· < ·))
    (hrem_pr : ∀ p ∈ rem, p.Prime ∧ 1 ≤ f p)
    (hrem_nd : ∀ p ∈ rem, ¬ p ∣ w)
    (hrem_ne : rem ≠ [])
    (hn_eq : n = w * (rem.map (fun p => p ^ f p)).prod) :
    2 * w * (rem.map (· - 1)).prod < sigma 1 w * rem.prod := by
  set tail := (rem.map (fun p => p ^ f p)).prod
  have htail_ge2 : 2 ≤ tail := by
    cases rem with
    | nil => contradiction
    | cons p rs =>
      simp only [tail, List.map_cons, List.prod_cons]
      have ⟨hp, hfp⟩ := hrem_pr p (by simp)
      have h1 : 2 ≤ p ^ f p := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have h2 : 1 ≤ (rs.map (fun x => x ^ f x)).prod :=
        Nat.one_le_of_lt (List.prod_pos fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          exact pow_pos (hrem_pr r (by simp [hr])).1.pos _)
      exact le_trans (by omega : 2 ≤ p ^ f p * 1) (Nat.mul_le_mul_left _ h2)
  have hcop : Nat.Coprime w tail := by
    apply coprime_list_prod_right
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact ((hrem_pr r hr).1.coprime_iff_not_dvd.mpr (hrem_nd r hr)).symm.pow_right _
  have hpf_tail : tail.primeFactors = rem.toFinset := by
    ext r
    simp only [Nat.mem_primeFactors, ne_eq, show tail ≠ 0 by omega, not_false_eq_true,
      and_true, List.mem_toFinset]
    constructor
    · rintro ⟨hr, hrt⟩
      exact prime_dvd_map_pow_prod hr (fun x hx => (hrem_pr x hx).1) hrt
    · intro hr
      have ⟨hrp, hrf⟩ := hrem_pr r hr
      have hmem : r ^ f r ∈ rem.map (fun x => x ^ f x) := List.mem_map.mpr ⟨r, hr, rfl⟩
      exact ⟨hrp, (dvd_pow_self r (by omega)).trans (List.dvd_prod hmem)⟩
  have hnd : rem.Nodup := hrem_pw.imp Nat.ne_of_lt
  have hprod_pf : ∏ r ∈ tail.primeFactors, r = rem.prod := by
    have h1 := prod_map_eq_finset_prod_of_nodup hnd (g := fun r => r)
    simpa [hpf_tail] using h1.symm
  have hpred_pf : ∏ r ∈ tail.primeFactors, (r - 1) = (rem.map (· - 1)).prod := by
    rw [hpf_tail, ← prod_map_eq_finset_prod_of_nodup hnd]
  have hsig_lt := sigma_mul_prod_pred_lt tail htail_ge2
  rw [hprod_pf, hpred_pf] at hsig_lt
  have hsn : sigma 1 n = sigma 1 w * sigma 1 tail := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hab : 2 * w * tail < sigma 1 w * sigma 1 tail := by
    have h1 := Nat.abundant_iff_sum_divisors.mp ha
    rw [← sigma_one_apply, hsn, hn_eq] at h1
    linarith
  have hden_pos : 0 < (rem.map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := (hrem_pr r hr).1.two_le; omega
  have hsw_pos : 0 < sigma 1 w := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hw_pos)
      ⟨1, Nat.one_mem_divisors.mpr hw_pos.ne'⟩
  have h1 : 2 * w * tail * (rem.map (· - 1)).prod < sigma 1 w * (tail * rem.prod) := by
    calc 2 * w * tail * (rem.map (· - 1)).prod
        < (sigma 1 w * sigma 1 tail) * (rem.map (· - 1)).prod :=
          Nat.mul_lt_mul_of_pos_right hab hden_pos
      _ = sigma 1 w * (sigma 1 tail * (rem.map (· - 1)).prod) := by ring
      _ < sigma 1 w * (tail * rem.prod) := Nat.mul_lt_mul_of_pos_left hsig_lt hsw_pos
  have htail_pos : 0 < tail := by omega
  exact (Nat.mul_lt_mul_left htail_pos).mp (by linarith)


def primeCap : ℕ := 8000

def validTail (lo : ℕ) (ps : List ℕ) : Prop :=
  5 ≤ lo ∧ Odd lo ∧ ps.Pairwise (· < ·) ∧
    (∀ p ∈ ps, lo ≤ p ∧ p ≤ primeCap ∧ Odd p) ∧
    (∀ q, q.Prime → Odd q → lo ≤ q → q ≤ primeCap → q ∈ ps)

lemma validTail_next {lo p : ℕ} {ps : List ℕ} (h : validTail lo (p :: ps)) :
    validTail (p + 2) ps := by
  obtain ⟨hlo, _, hpw, hb, hc⟩ := h
  obtain ⟨hp, _, hpo⟩ := hb p (by simp)
  have hstep : ∀ q, Odd q → p < q → p + 2 ≤ q := by
    intro q hqo hlt
    obtain ⟨a, ha⟩ := hpo
    obtain ⟨b, hb'⟩ := hqo
    omega
  refine ⟨by omega, ?_, (List.pairwise_cons.mp hpw).2, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hpo
    exact ⟨a + 1, by omega⟩
  · intro q hq
    obtain ⟨_, hcap, hqo⟩ := hb q (by simp [hq])
    exact ⟨hstep q hqo ((List.pairwise_cons.mp hpw).1 q hq), hcap, hqo⟩
  · intro q hqp hqo hql hqcap
    have hm := hc q hqp hqo (by omega) hqcap
    rcases List.mem_cons.mp hm with h | h
    · omega
    · exact h

lemma min_first {lo p q : ℕ} {ps : List ℕ} (h : validTail lo (p :: ps))
    (hq : q.Prime) (hqo : Odd q) (hql : lo ≤ q) : p ≤ q := by
  by_cases hcap : q ≤ primeCap
  · rcases List.mem_cons.mp (h.2.2.2.2 q hq hqo hql hcap) with rfl | hq
    · rfl
    · exact ((List.pairwise_cons.mp h.2.2.1).1 q hq).le
  · exact ((h.2.2.2.1 p (by simp)).2.1).trans (not_le.mp hcap).le

def lowerPrimes (lo : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | k + 1, [] => lo :: lowerPrimes (lo + 2) k []
  | k + 1, p :: ps => p :: lowerPrimes (p + 2) k ps

lemma validTail_empty_next {lo : ℕ} (h : validTail lo []) : validTail (lo + 2) [] := by
  refine ⟨by have := h.1; omega, ?_, .nil, by simp, ?_⟩
  · obtain ⟨a, ha⟩ := h.2.1
    exact ⟨a + 1, by omega⟩
  · intro q hq ho hl hc
    exact h.2.2.2.2 q hq ho (by omega) hc

lemma lowerPrimes_le : ∀ {lo : ℕ} {ps qs : List ℕ},
    validTail lo ps → qs.Pairwise (· < ·) →
    (∀ q ∈ qs, q.Prime ∧ Odd q ∧ lo ≤ q) →
    List.Forall₂ (· ≤ ·) (lowerPrimes lo qs.length ps) qs
  | _, _, [], _, _, _ => .nil
  | lo, [], q :: qs, h, hpw, hq => by
    obtain ⟨_, ho, hl⟩ := hq q (by simp)
    refine .cons hl (lowerPrimes_le (validTail_empty_next h) (List.pairwise_cons.mp hpw).2 ?_)
    intro r hr
    obtain ⟨hrp, hro, _⟩ := hq r (by simp [hr])
    have hlt := (List.pairwise_cons.mp hpw).1 r hr
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := hro
    exact ⟨hrp, ⟨b, hb⟩, by omega⟩
  | lo, p :: ps, q :: qs, h, hpw, hq => by
    obtain ⟨hqp, ho, hl⟩ := hq q (by simp)
    have hmin := min_first h hqp ho hl
    refine .cons hmin (lowerPrimes_le (validTail_next h) (List.pairwise_cons.mp hpw).2 ?_)
    intro r hr
    obtain ⟨hrp, hro, _⟩ := hq r (by simp [hr])
    have hlt := (List.pairwise_cons.mp hpw).1 r hr
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := hro
    exact ⟨hrp, ⟨b, hb⟩, by omega⟩

lemma lowerPrimes_ge {lo : ℕ} {ps : List ℕ} (h : validTail lo ps) (k : ℕ) :
    ∀ p ∈ lowerPrimes lo k ps, 5 ≤ p := by
  induction k generalizing lo ps with
  | zero => simp [lowerPrimes]
  | succ k ih =>
    cases ps with
    | nil =>
      simp only [lowerPrimes, List.mem_cons]
      intro p hp
      rcases hp with rfl | hp
      · exact h.1
      · exact ih (validTail_empty_next h) p hp
    | cons q qs =>
      simp only [lowerPrimes, List.mem_cons]
      intro p hp
      rcases hp with rfl | hp
      · exact h.1.trans ((h.2.2.2.1 p (by simp)).1)
      · exact ih (validTail_next h) p hp

/- Compute the products directly during the search. -/
def tailBounds (lo : ℕ) : ℕ → List ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | k + 1, [] =>
    let t := tailBounds (lo + 2) k []
    (lo * t.1, (lo - 1) * t.2)
  | k + 1, p :: ps =>
    let t := tailBounds (p + 2) k ps
    (p * t.1, (p - 1) * t.2)

lemma tailBounds_eq (k lo : ℕ) (ps : List ℕ) :
    tailBounds lo k ps = listProdDen (lowerPrimes lo k ps) := by
  induction k generalizing lo ps with
  | zero => rfl
  | succ k ih => cases ps <;> simp [tailBounds, lowerPrimes, listProdDen, ih]

structure Candidate (n w lo : ℕ) (rs : List ℕ) (f : ℕ → ℕ) : Prop where
  pos : 0 < w
  ordered : rs.Pairwise (· < ·)
  primes : ∀ p ∈ rs, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p
  fresh : ∀ p ∈ rs, ¬ p ∣ w
  split : n = w * (rs.map fun p ↦ p ^ f p).prod

lemma bound_on_candidate {n w lo : ℕ} {ps rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) (ht : validTail lo ps) (hr : rs ≠ []) (ha : n.Abundant) :
    w * (tailBounds lo rs.length ps).1 ≤ n ∧
      2 * w * (tailBounds lo rs.length ps).2 < sigma 1 w * (tailBounds lo rs.length ps).1 := by
  let bs := lowerPrimes lo rs.length ps
  have hle : List.Forall₂ (· ≤ ·) bs rs :=
    lowerPrimes_le ht h.ordered (fun p hp ↦ ⟨(h.primes p hp).1, (h.primes p hp).2.1, (h.primes p hp).2.2.1⟩)
  have h5 : ∀ p ∈ bs, 2 ≤ p := fun p hp ↦ le_trans (by decide) (lowerPrimes_ge ht _ p hp)
  have hsize := prod_le_of_forall2 hle
  have hmax := cross_le_of_forall2 hle h5
  have hprod := list_prod_le_pow_prod (f := f) (fun p hp ↦ ⟨(h.primes p hp).1.one_lt.le, (h.primes p hp).2.2.2⟩)
  have hratio := abundancy_bound_split ha h.pos h.ordered
    (fun p hp ↦ ⟨(h.primes p hp).1, (h.primes p hp).2.2.2⟩) h.fresh hr h.split
  rw [tailBounds_eq, listProdDen_eq]
  refine ⟨?_, ?_⟩
  · rw [h.split]
    exact Nat.mul_le_mul_left w (hsize.trans hprod)
  · have hdenpos : 0 < (rs.map (· - 1)).prod := by
      apply List.prod_pos
      intro d hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      have := (h.primes p hp).1.two_le
      omega
    have hbpos : 0 < (bs.map (· - 1)).prod := by
      apply List.prod_pos
      intro d hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      have := h5 p hp
      omega
    change 2 * w * (bs.map (· - 1)).prod < sigma 1 w * bs.prod
    apply (Nat.mul_lt_mul_right hdenpos).mp
    calc
      _ = (2 * w * (rs.map (· - 1)).prod) * (bs.map (· - 1)).prod := by ring
      _ < (sigma 1 w * rs.prod) * (bs.map (· - 1)).prod :=
        Nat.mul_lt_mul_of_pos_right hratio hbpos
      _ = sigma 1 w * (rs.prod * (bs.map (· - 1)).prod) := by ring
      _ ≤ sigma 1 w * (bs.prod * (rs.map (· - 1)).prod) := Nat.mul_le_mul_left _ hmax
      _ = _ := by ring


def noPrimesBelow (lo hi : ℕ) : Bool :=
  (List.range ((hi - lo + 1) / 2)).all fun i ↦ !hasNoOddDiv (lo + 2 * i) 3 45

lemma noPrimesBelow_sound {lo hi q : ℕ} (h : noPrimesBelow lo hi = true)
    (hlo : Odd lo) (hq : q.Prime) (hqo : Odd q) (hl : lo ≤ q) (hh : q < hi) : False := by
  let i := (q - lo) / 2
  have hqeq : lo + 2 * i = q := by
    obtain ⟨a, ha⟩ := hlo
    obtain ⟨b, hb⟩ := hqo
    dsimp [i]
    omega
  have himem : i ∈ List.range ((hi - lo + 1) / 2) := by
    rw [List.mem_range]
    omega
  have hbad := List.all_eq_true.mp h i himem
  rw [hqeq, hasNoOddDiv_of_prime hq 3 45 (by decide)] at hbad
  contradiction

def primeChain (lo : ℕ) : List ℕ → Bool
  | [] => noPrimesBelow lo (primeCap + 1)
  | p :: ps =>
    decide (lo ≤ p ∧ p ≤ primeCap ∧ Odd p) &&
      noPrimesBelow lo p && primeChain (p + 2) ps

lemma primeChain_sound {lo : ℕ} {ps : List ℕ} (hlo : 5 ≤ lo) (ho : Odd lo)
    (h : primeChain lo ps = true) : validTail lo ps := by
  induction ps generalizing lo with
  | nil =>
    refine ⟨hlo, ho, .nil, by simp, ?_⟩
    intro q hq hqo hql hqc
    exact (noPrimesBelow_sound h ho hq hqo hql (by omega)).elim
  | cons p ps ih =>
    simp only [primeChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hlp, hpc, hpo⟩, hgap⟩, hchain⟩ := h
    have ho2 : Odd (p + 2) := by
      obtain ⟨a, ha⟩ := hpo
      exact ⟨a + 1, by omega⟩
    have ht := ih (show 5 ≤ p + 2 by omega) ho2 hchain
    refine ⟨hlo, ho, .cons (fun q hq ↦ ?_) ht.2.2.1, ?_, ?_⟩
    · have := (ht.2.2.2.1 q hq).1
      omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hlp, hpc, hpo⟩
      · obtain ⟨hql, hqc, hqo⟩ := ht.2.2.2.1 q hq
        exact ⟨by omega, hqc, hqo⟩
    · intro q hq hqo hql hqc
      rcases lt_trichotomy q p with hlt | rfl | hgt
      · exact (noPrimesBelow_sound hgap ho hq hqo hql hlt).elim
      · simp
      · have hstep : p + 2 ≤ q := by
          obtain ⟨a, ha⟩ := hpo
          obtain ⟨b, hb⟩ := hqo
          omega
        exact List.mem_cons_of_mem _ (ht.2.2.2.2 q hq hqo hstep hqc)

def hasRoom (w s : ℕ) (b : ℕ × ℕ) : Bool :=
  decide (w * b.1 < LIMIT ∧ 2 * w * b.2 < s * b.1)

def checkPowers (p w s tailProduct : ℕ) (cont : ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, exponent, power, sig =>
    let v := w * power
    let t := s * sig
    if v * tailProduct ≥ LIMIT || 2 * v ≤ t then true
    else cont exponent v t && checkPowers p w s tailProduct cont fuel
      (exponent + 1) (power * p) (sig * p + 1)

def checkChoices (left : ℕ) (w s : ℕ)
    (cont : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → List ℕ → Bool
  | lo, [] => !(hasRoom w s (tailBounds lo (left + 1) []))
  | _, p :: ps =>
    let tail := tailBounds (p + 2) left ps
    if hasRoom w s (p * tail.1, (p - 1) * tail.2) then
      checkPowers p w s tail.1 (fun e v t ↦
        !(hasRoom v t tail) || cont p ps e v t) 31 1 p (p + 1) &&
      checkChoices left w s cont (p + 2) ps
    else true

def checkBaseSearch :
    ℕ → ℕ → List ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, _, _ => false
  | k + 1, lo, ps, w, s, factors =>
    if k == 5 then
      decide (85085 ≤ w ∧ 19 ≤ lo) && checkBase w factors
    else
      let seed := if k == 6 then fourthSum w factors else 0
      checkChoices k w s
        (fun p qs e v t ↦ checkFifth seed p w s v t ||
          checkBaseSearch k (p + 2) qs v t ((p, e) :: factors)) lo ps

def primeBlock0 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487,
   491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577,
   587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
   659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
   751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
   839, 853, 857, 859, 863, 877, 881]

def primeBlock1 : List ℕ :=
  [883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
   983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061,
   1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153,
   1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249,
   1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
   1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451,
   1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
   1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
   1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723,
   1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831,
   1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933,
   1949, 1951, 1973, 1979, 1987, 1993, 1997]

def primeBlock2 : List ℕ :=
  [1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
   2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203,
   2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293,
   2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383,
   2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477,
   2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
   2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699,
   2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791,
   2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897,
   2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
   3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121,
   3137, 3163, 3167, 3169, 3181, 3187, 3191]

def primeBlock3 : List ℕ :=
  [3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307,
   3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391,
   3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517,
   3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
   3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701,
   3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821,
   3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919,
   3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021,
   4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133,
   4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243,
   4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357,
   4363, 4373, 4391, 4397, 4409, 4421, 4423]

def primeBlock4 : List ℕ :=
  [4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523,
   4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649,
   4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759,
   4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889,
   4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987,
   4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087,
   5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209,
   5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333,
   5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441,
   5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531,
   5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657,
   5659, 5669, 5683, 5689, 5693, 5701, 5711]

def primeBlock5 : List ℕ :=
  [5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827,
   5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923,
   5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067,
   6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173,
   6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277,
   6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367,
   6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521,
   6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637,
   6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737,
   6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857,
   6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967,
   6971, 6977, 6983, 6991, 6997, 7001, 7013]

def primeBlock6 : List ℕ :=
  [7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151,
   7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253,
   7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417,
   7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529,
   7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607,
   7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723,
   7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867,
   7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963,
   7993]

def primeTable : List ℕ :=
  [primeBlock0, primeBlock1, primeBlock2, primeBlock3, primeBlock4,
   primeBlock5, primeBlock6].flatten

lemma Candidate.advance {n w lo p : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo (p :: rs) f) : Candidate n (w * p ^ f p) (p + 2) rs f := by
  have hp := h.primes p (by simp)
  refine ⟨Nat.mul_pos h.pos (pow_pos hp.1.pos _), (List.pairwise_cons.mp h.ordered).2, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqp, hqo, _, hf⟩ := h.primes q (by simp [hq])
    have hlt := (List.pairwise_cons.mp h.ordered).1 q hq
    obtain ⟨a, ha⟩ := hp.2.1
    obtain ⟨b, hb⟩ := hqo
    exact ⟨hqp, ⟨b, hb⟩, by omega, hf⟩
  · intro q hq hdiv
    have hqp := (h.primes q (by simp [hq])).1
    rcases hqp.dvd_mul.mp hdiv with hqw | hpow
    · exact h.fresh q (by simp [hq]) hqw
    · have heq := (Nat.prime_dvd_prime_iff_eq hqp hp.1).mp (hqp.dvd_of_dvd_pow hpow)
      exact ((List.pairwise_cons.mp h.ordered).1 q hq).ne heq.symm
  · simpa only [List.map_cons, List.prod_cons, mul_assoc] using h.split

lemma Candidate.raiseLower {n w lo p q : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo (q :: rs) f) (hpo : Odd p) (hpq : p < q) :
    Candidate n w (p + 2) (q :: rs) f := by
  refine ⟨h.pos, h.ordered, ?_, h.fresh, h.split⟩
  intro r hr
  obtain ⟨hrp, hro, _, hf⟩ := h.primes r hr
  have hlt : p < r := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hpq
    · exact hpq.trans ((List.pairwise_cons.mp h.ordered).1 r hr)
  obtain ⟨a, ha⟩ := hpo
  obtain ⟨b, hb⟩ := hro
  exact ⟨hrp, ⟨b, hb⟩, by omega, hf⟩

lemma Candidate.proper {n w lo : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) (hne : rs ≠ []) : w ∈ n.properDivisors := by
  refine Nat.mem_properDivisors.mpr ⟨h.split ▸ dvd_mul_right w _, ?_⟩
  cases rs with
  | nil => contradiction
  | cons p rs =>
    have hp := h.primes p (by simp)
    have hpp : 1 < p ^ f p := one_lt_pow₀ hp.1.one_lt (by have := hp.2.2.2; omega)
    have hrem : 0 < (rs.map fun r ↦ r ^ f r).prod := by
      apply List.prod_pos
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact pow_pos (h.primes q (by simp [hq])).1.pos _
    rw [h.split, List.map_cons, List.prod_cons]
    have ht : 1 < p ^ f p * (rs.map fun r ↦ r ^ f r).prod :=
      hpp.trans_le (Nat.le_mul_of_pos_right _ hrem)
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left ht h.pos

lemma Candidate.deficient {n w lo : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) (hne : rs ≠ [])
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) : sigma 1 w < 2 * w := by
  have hd := hprim w (h.proper hne)
  unfold Nat.Deficient at hd
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma Candidate.coprime {n w lo : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) : w.Coprime (rs.map fun p ↦ p ^ f p).prod := by
  apply coprime_list_prod_right
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact (((h.primes p hp).1.coprime_iff_not_dvd.mpr (h.fresh p hp)).symm).pow_right _

lemma Candidate.sigma_eq {n w lo : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) :
    sigma 1 n = sigma 1 w * sigma 1 (rs.map fun p ↦ p ^ f p).prod := by
  rw [h.split, isMultiplicative_sigma.map_mul_of_coprime h.coprime]

lemma Candidate.sigma_advance {n w lo p : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo (p :: rs) f) :
    sigma 1 (w * p ^ f p) = sigma 1 w * sigma 1 (p ^ f p) :=
  isMultiplicative_sigma.map_mul_of_coprime
    ((((h.primes p (by simp)).1.coprime_iff_not_dvd.mpr (h.fresh p (by simp))).symm).pow_right _)

lemma no_def_at_larger_exp {w s p a b : ℕ} (hp : p.Prime) (hab : a ≤ b)
    (h : 2 * (w * p ^ a) ≤ s * sigma 1 (p ^ a)) :
    2 * (w * p ^ b) ≤ s * sigma 1 (p ^ b) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.add_succ, sigma_prime_pow_succ hp, pow_succ]
    have hm := Nat.mul_le_mul_right p (ih (by omega))
    nlinarith only [hm, Nat.zero_le s]

lemma checkPowers_capture {p w s M fuel a b : ℕ} {cont : ℕ → ℕ → ℕ → Bool}
    (hp : p.Prime) (hle : a ≤ b) (hhi : b < a + fuel)
    (hlim : (w * p ^ b) * M < LIMIT) (hdef : s * sigma 1 (p ^ b) < 2 * (w * p ^ b))
    (h : checkPowers p w s M cont fuel a (p ^ a) (sigma 1 (p ^ a)) = true) :
    cont b (w * p ^ b) (s * sigma 1 (p ^ b)) = true := by
  induction fuel generalizing a with
  | zero => omega
  | succ fuel ih =>
    have hsize : (w * p ^ a) * M < LIMIT := by
      exact lt_of_le_of_lt
        (Nat.mul_le_mul_right M (Nat.mul_le_mul_left w (Nat.pow_le_pow_right hp.pos hle))) hlim
    have hdefa : s * sigma 1 (p ^ a) < 2 * (w * p ^ a) := by
      by_contra! hbad
      exact (not_le_of_gt hdef) (no_def_at_larger_exp hp hle hbad)
    simp only [checkPowers, Bool.or_eq_true, decide_eq_true_eq, not_le.mpr hsize, false_or,
      not_le.mpr hdefa, if_false, Bool.and_eq_true] at h
    by_cases he : a = b
    · simpa only [← he] using h.1
    · have hnext := h.2
      rw [← pow_succ, ← sigma_prime_pow_succ hp] at hnext
      exact ih (by omega) (by omega) hnext

lemma exp_lt_32 {w p e : ℕ} (hw : 0 < w) (hp5 : 5 ≤ p) (hlim : w * p ^ e < LIMIT) :
    e < 32 := by
  by_contra! h
  have hmin : LIMIT ≤ (5 : ℕ) ^ 32 := by decide
  have hp32 : (5 : ℕ) ^ 32 ≤ p ^ 32 := Nat.pow_le_pow_left hp5 _
  have hpow : p ^ 32 ≤ p ^ e := Nat.pow_le_pow_right (by omega) h
  exact (not_le_of_gt hlim) (hmin.trans (hp32.trans (hpow.trans (Nat.le_mul_of_pos_left _ hw))))

lemma checkChoices_choose {n w lo q : ℕ} {ps rs : List ℕ} {f : ℕ → ℕ}
    {cont : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool}
    (h : Candidate n w lo (q :: rs) f) (ht : validTail lo ps)
    (hne : rs ≠ []) (ha : n.Abundant) (hlim : n < LIMIT)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hcheck : checkChoices rs.length w (sigma 1 w) cont lo ps = true) :
    ∃ ts, validTail (q + 2) ts ∧
      cont q ts (f q) (w * q ^ f q) (sigma 1 (w * q ^ f q)) = true := by
  induction ps generalizing lo with
  | nil =>
    have hb := bound_on_candidate h ht (List.cons_ne_nil _ _) ha
    have hroom : hasRoom w (sigma 1 w) (tailBounds lo (rs.length + 1) []) = true :=
      decide_eq_true ⟨hb.1.trans_lt hlim, hb.2⟩
    simp [checkChoices, hroom] at hcheck
  | cons p ps ih =>
    have hb := bound_on_candidate h ht (List.cons_ne_nil _ _) ha
    let tail := tailBounds (p + 2) rs.length ps
    have hroom : hasRoom w (sigma 1 w) (p * tail.1, (p - 1) * tail.2) = true :=
      decide_eq_true ⟨hb.1.trans_lt hlim, hb.2⟩
    rw [checkChoices, show hasRoom w (sigma 1 w) (p * (tailBounds (p + 2) rs.length ps).1,
      (p - 1) * (tailBounds (p + 2) rs.length ps).2) = true from hroom, if_pos rfl, Bool.and_eq_true] at hcheck
    have hq := h.primes q (by simp)
    have hmin := min_first ht hq.1 hq.2.1 hq.2.2.1
    rcases eq_or_lt_of_le hmin with rfl | hpq
    · have ht' := validTail_next ht
      have hb' := bound_on_candidate h.advance ht' hne ha
      have hdef := h.advance.deficient hne hprim
      have hlim' : w * p ^ f p < LIMIT := by
        exact (Nat.mem_properDivisors.mp (h.advance.proper hne)).2.trans hlim
      have hpow := hcheck.1
      have hpow' : checkPowers p w (sigma 1 w) tail.1
          (fun e v t ↦ !(hasRoom v t tail) || cont p ps e v t)
          31 1 (p ^ 1) (sigma 1 (p ^ 1)) = true := by
        rw [sigma_one_prime_pow_one hq.1, pow_one]
        exact hpow
      have hk := checkPowers_capture hq.1 hq.2.2.2
        (exp_lt_32 h.pos (ht.1.trans hq.2.2.1) hlim') (hb'.1.trans_lt hlim)
        (by rwa [← h.sigma_advance]) hpow'
      rw [← h.sigma_advance] at hk
      have hroom' : hasRoom (w * p ^ f p) (sigma 1 (w * p ^ f p)) tail = true :=
        decide_eq_true ⟨hb'.1.trans_lt hlim, hb'.2⟩
      refine ⟨ps, ht', ?_⟩
      simpa [hroom'] using hk
    · exact ih (h.raiseLower (ht.2.2.2.1 p (by simp)).2.2 hpq) (validTail_next ht) hcheck.2

def minBefore : ℕ → ℕ
  | 6 => 85085
  | 5 => 1616615
  | 4 => 33948915
  | 3 => 780825045
  | 2 => 19520626125
  | 1 => 527056905375
  | _ => 0

def maxNext : ℕ → ℕ
  | 6 => 500
  | 5 => 1000
  | 4 => 5000
  | 3 => 20000
  | 2 => 300000
  | 1 => 2000000000
  | _ => 0

lemma lift_numeric {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    LIMIT ≤ minBefore k * maxNext k ^ k ∧
      (maxNext k + 1) * threshold ≤ max 60000 (minBefore k / 2) := by
  interval_cases k <;> decide

lemma next_minimum {k : ℕ} (hk : k < 6) :
    minBefore k ≤ minBefore (k + 1) * (19 + 2 * (6 - (k + 1))) := by
  interval_cases k <;> decide

lemma power_le_product {q : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : ∀ r ∈ rs, q ≤ r ^ f r) : q ^ rs.length ≤ (rs.map fun r ↦ r ^ f r).prod := by
  induction rs with
  | nil => simp
  | cons p rs ih =>
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun r hr ↦ h r (by simp [hr])))

lemma liftCandidate {n w lo : ℕ} {rs : List ℕ} {f : ℕ → ℕ} {D : Finset ℕ}
    (h : Candidate n w lo rs f) (hn : n < LIMIT) (hcount : rs.length ≤ 6)
    (hw : minBefore rs.length ≤ w) (hlo : 19 + 2 * (6 - rs.length) ≤ lo)
    (hD : D ⊆ w.properDivisors) (hmass : w ≤ 2 * (∑ d ∈ D, d))
    (hlarge : 60000 ≤ ∑ d ∈ D, d)
    (hcover : Covered D threshold ((∑ d ∈ D, d) - threshold)) :
    ∃ T : Finset ℕ, T ⊆ n.properDivisors ∧
      n ≤ 2 * (∑ d ∈ T, d) ∧ Covered T threshold ((∑ d ∈ T, d) - threshold) := by
  induction rs generalizing w lo D with
  | nil =>
    have heq : n = w := by simpa using h.split
    rw [heq]
    exact ⟨D, hD, hmass, hcover⟩
  | cons q rs ih =>
    set k := rs.length + 1
    have hk6 : k ≤ 6 := hcount
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hp := h.primes q (by simp)
    have hqmin : 19 + 2 * (6 - k) ≤ q := hlo.trans hp.2.2.1
    have hbound : w * q ^ k ≤ n := by
      rw [h.split]
      apply Nat.mul_le_mul_left
      change q ^ (q :: rs).length ≤ _
      apply power_le_product
      intro r hr
      have hqr : q ≤ r := by
        rcases List.mem_cons.mp hr with rfl | hr
        · rfl
        · exact ((List.pairwise_cons.mp h.ordered).1 r hr).le
      have hrpow := (h.primes r hr).2.2.2
      exact hqr.trans (Nat.le_self_pow (by omega) r)
    change minBefore k ≤ w at hw
    obtain ⟨hsize, hmass'⟩ := lift_numeric hk1 hk6
    have hqcap : q < maxNext k := by
      by_contra! hqge
      have hnew : minBefore k * maxNext k ^ k ≤ w * q ^ k :=
        Nat.mul_le_mul hw (Nat.pow_le_pow_left hqge _)
      exact (not_lt_of_ge (hsize.trans (hnew.trans hbound))) hn
    have hfit : (q + 2) * threshold ≤ (∑ d ∈ D, d) + 1 := by
      have hh : (q + 2) * threshold ≤ (maxNext k + 1) * threshold :=
        Nat.mul_le_mul_right _ (by omega)
      have hS : max 60000 (minBefore k / 2) ≤ ∑ d ∈ D, d := max_le hlarge (by omega)
      exact (hh.trans (hmass'.trans hS)).trans (Nat.le_succ _)
    obtain ⟨T, hT, hTlarge, hTmass, hTcov⟩ := covered_lift
      hD rfl hcover hp.1 (h.fresh q (by simp)) hp.2.2.2 hmass hlarge hfit
    apply ih h.advance (by omega) _ _ hT hTmass hTlarge hTcov
    · have hpow : q ≤ q ^ f q := Nat.le_self_pow (by have := hp.2.2.2; omega) _
      exact (next_minimum (by omega : rs.length < 6)).trans
        (Nat.mul_le_mul hw (hqmin.trans hpow))
    · dsimp [k] at hqmin
      omega

lemma checkFifth_sound {n w lo p : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    {factors : List (ℕ × ℕ)} (h : Candidate n w lo (p :: rs) f)
    (h6 : rs.length = 6) (ha : n.Abundant) (hn : n < LIMIT)
    (hElo : threshold ≤ sigma 1 n - 2 * n)
    (hEhi : 3 * (sigma 1 n - 2 * n) < n)
    (hc : checkFifth (fourthSum w factors) p w (sigma 1 w) (w * p ^ f p)
      (sigma 1 (w * p ^ f p)) = true) : n.Pseudoperfect := by
  simp only [checkFifth, decide_eq_true_eq] at hc
  obtain ⟨hpos, hfit, hsum, hm0, hlo0, _⟩ := hc
  have hcore : checkInterval w factors 12 1 = true := by
    by_contra hh
    simp [fourthSum, hh] at hpos
  obtain ⟨D, hD, hDsum, _, hmass, hcov⟩ := checkInterval_sound hcore
  have hDsum' : (∑ d ∈ D, d) = fourthSum w factors := by
    rw [fourthSum, hcore, if_pos rfl]
    exact hDsum
  have hstep : (p + 2) * threshold ≤ (∑ d ∈ D, d) + 1 := by rwa [hDsum']
  have hp := h.primes p (by simp)
  obtain ⟨T, hT, hTsum, hTcov⟩ := covered_mul_prime_pow hp.1 (h.fresh p (by simp))
    hp.2.2.2 (by decide : 1 ≤ threshold)
    (fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).1)
    (fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).2)
    rfl hcov hstep
  have hspos : 0 < sigma 1 w := by
    rw [sigma_one_apply]
    exact Finset.sum_pos
      (fun d hd ↦ Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) h.pos)
      ⟨1, Nat.one_mem_divisors.mpr h.pos.ne'⟩
  rw [h.sigma_advance, mul_comm (sigma 1 w), Nat.mul_div_cancel _ hspos, ← hDsum'] at hsum
  have hTproper : T ⊆ (w * p ^ f p).properDivisors :=
    fun d hd ↦ Nat.mem_properDivisors.mpr (hT d hd)
  have hTmass : w * p ^ f p ≤ 2 * (∑ d ∈ T, d) := by
    rw [hTsum]
    calc
      w * p ^ f p ≤ (2 * (∑ d ∈ D, d)) * sigma 1 (p ^ f p) :=
        Nat.mul_le_mul hmass (sigma_prime_pow_ge_pow hp.1)
      _ = _ := by ring
  obtain ⟨U, hU, hUmass, hUcov⟩ := liftCandidate h.advance hn h6.le
    (by simpa [h6, minBefore] using hm0) (by simpa [h6] using hlo0)
    hTproper hTmass (by rwa [hTsum]) (by rwa [hTsum])
  have hwlt := (Nat.mem_properDivisors.mp (h.advance.proper (by intro hh; simp [hh] at h6))).2
  exact finish_of_interval ha hU hUmass hUcov hElo hEhi (by unfold threshold; omega)

lemma checkSearch_large_sound {n w lo : ℕ} {rs ps : List ℕ} {f : ℕ → ℕ}
    {factors : List (ℕ × ℕ)}
    (h : Candidate n w lo rs f) (ht : validTail lo ps) (hlen : 6 ≤ rs.length)
    (ha : n.Abundant) (hnl : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hElo : threshold ≤ sigma 1 n - 2 * n)
    (hEhi : 3 * (sigma 1 n - 2 * n) < n)
    (hcheck : checkBaseSearch rs.length lo ps w (sigma 1 w) factors = true) :
    n.Pseudoperfect := by
  induction rs generalizing w lo ps factors with
  | nil => simp at hlen
  | cons p rs ih =>
    by_cases he : rs.length = 5
    · have hbase : (85085 ≤ w ∧ 19 ≤ lo) ∧ checkBase w factors = true := by
        simpa [checkBaseSearch, he] using hcheck
      obtain ⟨D, hD, hDlo, hmass, hcov⟩ := checkBase_sound hbase.2
      have hlen' : (p :: rs).length = 6 := by simp [he]
      have hw : minBefore ((p :: rs).length) ≤ w := by simpa [hlen', minBefore] using hbase.1.1
      have hlo : 19 + 2 * (6 - (p :: rs).length) ≤ lo := by simpa [hlen'] using hbase.1.2
      obtain ⟨T, hT, hTmass, hTcov⟩ :=
        liftCandidate h hnl hlen'.le hw hlo hD hmass hDlo hcov
      have hwn := (Nat.mem_properDivisors.mp (h.proper (List.cons_ne_nil _ _))).2
      exact finish_of_interval ha hT hTmass hTcov hElo hEhi (by unfold threshold; omega)
    · have hpos : 0 < rs.length := by simp at hlen; omega
      let seed := if rs.length == 6 then fourthSum w factors else 0
      let cont := fun p tt e v t ↦ checkFifth seed p w (sigma 1 w) v t ||
        checkBaseSearch rs.length (p + 2) tt v t ((p, e) :: factors)
      have hc : checkChoices rs.length w (sigma 1 w) cont lo ps = true := by
        simpa [checkBaseSearch, he, cont, seed] using hcheck
      have hne : rs ≠ [] := by intro hnil; simp [hnil] at hpos
      obtain ⟨tt, htt, hcont⟩ := checkChoices_choose h ht hne ha hnl hprim hc
      change (checkFifth seed p w (sigma 1 w) (w * p ^ f p) (sigma 1 (w * p ^ f p)) ||
        checkBaseSearch rs.length (p + 2) tt (w * p ^ f p)
          (sigma 1 (w * p ^ f p)) ((p, f p) :: factors)) = true at hcont
      simp only [Bool.or_eq_true] at hcont
      rcases hcont with hfast | hslow
      · by_cases h6 : rs.length = 6
        · apply checkFifth_sound h h6 ha hnl hElo hEhi (factors := factors)
          simpa [seed, h6] using hfast
        · simp [checkFifth, seed, h6] at hfast
      · exact ih h.advance htt (by simp at hlen; omega) hslow

lemma excess_lt_sigma_ordCompl {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime)
    (hk : 1 ≤ n.factorization p)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[p] n) := by
  set k := n.factorization p
  set u := ordCompl[p] n
  have hn_eq : n = p ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hcop : Nat.Coprime (p ^ k) u := (Nat.coprime_ordCompl hp hn0).pow_left k
  have hcop1 : Nat.Coprime (p ^ (k - 1)) u := (Nat.coprime_ordCompl hp hn0).pow_left (k - 1)
  set m := p ^ (k - 1) * u
  have hm_mul : p * m = n := by
    rw [hn_eq]
    have : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    calc p * (p ^ (k - 1) * u) = (p * p ^ (k - 1)) * u := by ring
      _ = p ^ k * u := by rw [this]
  have hm_lt : m < n := by
    have hm_pos : 0 < m := Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero hu0)
    have hp2 := hp.two_le
    nlinarith
  have hm_mem : m ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨p, by linarith⟩, hm_lt⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_mem
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig_n : sigma 1 n = sigma 1 (p ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsig_m : sigma 1 m = sigma 1 (p ^ (k - 1)) * sigma 1 u := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
  have hsig_pk : sigma 1 (p ^ k) = sigma 1 (p ^ (k - 1)) * p + 1 := by
    have := sigma_prime_pow_succ hp (k - 1)
    rwa [Nat.sub_add_cancel hk] at this
  have hsig_rel : sigma 1 n = p * sigma 1 m + sigma 1 u := by
    rw [hsig_n, hsig_pk, hsig_m]; ring
  have h2n : 2 * n = p * (2 * m) := by linarith
  have hp2 := hp.two_le
  have hlt : sigma 1 n < 2 * n + sigma 1 u := by nlinarith
  have hsu_pos : 1 ≤ sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hu0)
  omega

lemma excess_lt_of_big_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpd : p ∣ n) (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    3 * (sigma 1 n - 2 * n) < n := by
  set u := ordCompl[p] n
  set k := n.factorization p
  have hk : 1 ≤ k := (hp.dvd_iff_one_le_factorization hn).mp hpd
  have h := excess_lt_sigma_ordCompl hn hp hk hprim
  have hn_eq : n = p ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hu : 0 < u := by
    by_contra! hu
    rw [Nat.eq_zero_of_le_zero hu, mul_zero] at hn_eq
    exact hn hn_eq
  have hpw : 7 ≤ p ^ k := hp7.trans (Nat.le_self_pow (by omega) _)
  have h7 : 7 * u ≤ n := hn_eq ▸ Nat.mul_le_mul_right u hpw
  have hup : u ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨p ^ k, by rw [hn_eq, mul_comm]⟩, ?_⟩
    omega
  have hdef := hprim u hup
  have hsig : sigma 1 u < 2 * u := by
    unfold Nat.Deficient at hdef
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  change sigma 1 n - 2 * n < sigma 1 u at h
  omega

def shardCount : ℕ := 64

def shardKey (w : ℕ) (rs : List ℕ) (f : ℕ → ℕ) : ℕ :=
  (w * ((rs.take (rs.length - 8)).map fun p ↦ p ^ f p).prod) / 2 % shardCount

def shardGate (tag len w : ℕ) : Bool :=
  if len = 8 then w / 2 % shardCount == tag else true

lemma shard_for_now {tag w : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : rs.length < 8 ∨ shardKey w rs f = tag) :
    shardGate tag rs.length w = true := by
  by_cases he : rs.length = 8
  · have hk := h.resolve_left (by omega)
    simpa [shardGate, he, shardKey] using hk
  · simp [shardGate, he]

lemma shard_for_next {tag w p : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : (p :: rs).length < 8 ∨ shardKey w (p :: rs) f = tag) :
    rs.length < 8 ∨ shardKey (w * p ^ f p) rs f = tag := by
  by_cases hr : rs.length < 8
  · exact Or.inl hr
  · right
    have hk := h.resolve_left (by simp; omega)
    have hs : (p :: rs).length - 8 = (rs.length - 8) + 1 := by simp; omega
    simpa only [shardKey, hs, List.take_succ_cons, List.map_cons, List.prod_cons, mul_assoc] using hk

def tinyDivisors : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := tinyDivisors rest
    (List.range (min (e + 1) 3)).flatMap fun j ↦
      (ds.map fun d ↦ p ^ j * d).filter fun d ↦ decide (d < threshold)

def filteredTiny (w : ℕ) (factors : List (ℕ × ℕ)) : List ℕ :=
  insSort ((tinyDivisors factors).filter fun d ↦ decide (d < w ∧ w % d = 0))

def tinyMask (w : ℕ) (factors : List (ℕ × ℕ)) : ℕ :=
  let ds := filteredTiny w factors
  if strictlyInc ds then subsetMask ds else 0

lemma mem_insNat {x a : ℕ} {l : List ℕ} (h : x ∈ insNat a l) : x = a ∨ x ∈ l := by
  induction l with
  | nil => simpa [insNat] using h
  | cons b bs ih =>
    by_cases hab : a ≤ b
    · simpa [insNat, hab] using h
    · simp only [insNat, if_neg hab, List.mem_cons] at h
      rcases h with rfl | hx
      · exact Or.inr (by simp)
      · rcases ih hx with he | hm
        · exact Or.inl he
        · exact Or.inr (List.mem_cons_of_mem _ hm)

lemma mem_of_mem_insSort {x : ℕ} {l : List ℕ} (h : x ∈ insSort l) : x ∈ l := by
  induction l with
  | nil => simp [insSort] at h
  | cons a rest ih =>
    rcases mem_insNat h with rfl | hr
    · simp
    · exact List.mem_cons_of_mem _ (ih hr)

lemma tinyMask_sound {w n E : ℕ} {rs : List ℕ} {f : ℕ → ℕ} {lo : ℕ}
    {factors : List (ℕ × ℕ)} (h : Candidate n w lo rs f) (hne : rs ≠ [])
    (ha : n.Abundant) (heq : sigma 1 n = 2 * n + E)
    (htest : (tinyMask w factors).testBit E = true) : n.Pseudoperfect := by
  by_cases hstrict : strictlyInc (filteredTiny w factors) = true
  · simp only [tinyMask, hstrict, if_pos] at htest
    obtain ⟨T, hT, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup hstrict) htest
    have hw := Nat.mem_properDivisors.mp (h.proper hne)
    apply pseudoperfect_of_excess_subset ha (t := T)
    · intro d hd
      have hm := List.mem_toFinset.mp (hT hd)
      have hcheck := (List.mem_filter.mp (mem_of_mem_insSort hm)).2
      simp only [decide_eq_true_eq] at hcheck
      exact Nat.mem_properDivisors.mpr
        ⟨(Nat.dvd_of_mod_eq_zero hcheck.2).trans hw.1, hcheck.1.trans hw.2⟩
    · rw [← sigma_one_apply, heq]
      omega
  · simp [tinyMask, hstrict] at htest

def excesses : List ℕ := (List.range 25).map fun i ↦ 4 * i + 2

lemma excesses_mem {E : ℕ} (hE : E < threshold) (hm : E % 4 = 2) : E ∈ excesses := by
  apply List.mem_map.mpr
  refine ⟨E / 4, List.mem_range.mpr ?_, by omega⟩
  unfold threshold at hE
  omega

/-- Bounded Euclid supplies candidate Bézout coefficients. -/
def bezoutCoeffs : ℕ → ℕ → ℕ → ℤ × ℤ
  | 0, _, _ => (0, 0)
  | fuel + 1, a, m =>
    if m = 0 then (1, 0)
    else
      let uv := bezoutCoeffs fuel m (a % m)
      (uv.2, uv.1 - (a / m : ℕ) * uv.2)

def cofactorRoom (w s minimum : ℕ) (es : List ℕ) : Bool :=
  let g := Nat.gcd (4 * w) s
  let a := 4 * w / g
  let m := s / g
  let cap := ((LIMIT - 1) / w - 1) / 2
  if m ≤ cap / 4 ∨ m ≤ 1 then true
  else
    let uv := bezoutCoeffs 64 a m
    if (a : ℤ) * uv.1 + (m : ℤ) * uv.2 ≠ 1 then true
    else
      es.any fun E ↦
        let z := 2 * w + E
        let L := (minimum / 2 : ℕ)
        (z % g == 0) &&
          decide ((L : ℤ) + (-((z / g : ℕ) : ℤ) * uv.1 - (L : ℤ)) % (m : ℤ) ≤ cap)

lemma cofactorRoom_sound {w s minimum x E : ℕ} {es : List ℕ}
    (hw : 0 < w) (hmin : minimum ≤ x) (hsize : w * x < LIMIT) (hodd : Odd x)
    (hs : s ∣ 2 * w * x + E) (hm : E ∈ es) : cofactorRoom w s minimum es = true := by
  let g := Nat.gcd (4 * w) s
  let a := 4 * w / g
  let m := s / g
  let cap := ((LIMIT - 1) / w - 1) / 2
  let uv := bezoutCoeffs 64 a m
  change (if m ≤ cap / 4 ∨ m ≤ 1 then true
    else if (a : ℤ) * uv.1 + (m : ℤ) * uv.2 ≠ 1 then true
    else _) = true
  split
  · rfl
  rename_i htest
  split
  · rfl
  rename_i hbez
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hbez' : (a : ℤ) * uv.1 + (m : ℤ) * uv.2 = 1 := by simpa using hbez
  obtain ⟨y, hy⟩ := hodd
  have hx : x = 2 * y + 1 := by omega
  let z := 2 * w + E
  have hdiv : s ∣ (4 * w) * y + z := by
    have hsum : 2 * w * (2 * y + 1) + E = 4 * w * y + z := by
      dsimp [z]
      ring
    rwa [hx, hsum] at hs
  have hgS : g ∣ s := Nat.gcd_dvd_right _ _
  have hgW : g ∣ 4 * w := Nat.gcd_dvd_left _ _
  have hgZ : g ∣ z := (Nat.dvd_add_right (dvd_mul_of_dvd_left hgW y)).mp (hgS.trans hdiv)
  obtain ⟨t, ht⟩ := hdiv
  have hsg : g * m = s := Nat.mul_div_cancel' hgS
  have hwg : g * a = 4 * w := Nat.mul_div_cancel' hgW
  have hzg : g * (z / g) = z := Nat.mul_div_cancel' hgZ
  have hnorm : m * t = a * y + z / g := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * (m * t) = s * t := by rw [← mul_assoc, hsg]
      _ = 4 * w * y + z := ht.symm
      _ = g * (a * y + z / g) := by rw [mul_add, ← mul_assoc, hwg, hzg]
  have hnorm' : (m : ℤ) * (t : ℤ) = (a : ℤ) * (y : ℤ) + ((z / g : ℕ) : ℤ) := by
    exact_mod_cast hnorm
  let L := (minimum / 2 : ℕ)
  have hres : (y : ℤ) - (L : ℤ) =
      (-((z / g : ℕ) : ℤ) * uv.1 - (L : ℤ)) + (m : ℤ) * (t * uv.1 + uv.2 * y) := by
    linear_combination -uv.1 * hnorm' - (y : ℤ) * hbez'
  have hcong : ((y : ℤ) - (L : ℤ)) % (m : ℤ) =
      (-((z / g : ℕ) : ℤ) * uv.1 - (L : ℤ)) % (m : ℤ) := by
    rw [hres, Int.add_mul_emod_self_left]
  have hL : L ≤ y := by dsimp [L]; omega
  have hmp : (0 : ℤ) < (m : ℤ) := by
    have hm1 : 1 < m := by omega
    exact_mod_cast (by omega : 0 < m)
  have hnon : 0 ≤ ((y : ℤ) - (L : ℤ)) / (m : ℤ) :=
    Int.ediv_nonneg (by omega) hmp.le
  have hmod := Int.emod_add_mul_ediv ((y : ℤ) - (L : ℤ)) (m : ℤ)
  have hmul := Int.mul_nonneg hmp.le hnon
  have hresle : (L : ℤ) + (-((z / g : ℕ) : ℤ) * uv.1 - (L : ℤ)) % (m : ℤ) ≤ (y : ℤ) := by
    rw [← hcong]
    omega
  have hxcap : x ≤ (LIMIT - 1) / w := by
    apply (Nat.le_div_iff_mul_le hw).mpr
    rw [mul_comm]
    omega
  have hcap : y ≤ cap := by dsimp [cap]; omega
  refine List.any_eq_true.mpr ⟨E, hm, ?_⟩
  have hz0 : z % g = 0 := Nat.mod_eq_zero_of_dvd hgZ
  change ((z % g == 0) &&
    decide ((L : ℤ) + (-((z / g : ℕ) : ℤ) * uv.1 - (L : ℤ)) % (m : ℤ) ≤ cap)) = true
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨hz0, hresle.trans (by exact_mod_cast hcap)⟩

lemma odd_power_product {qs : List ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ qs, Odd p) : Odd ((qs.map fun p ↦ p ^ f p).prod) := by
  induction qs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (Odd.pow (h p (by simp)) : Odd (p ^ f p)).mul (ih (fun q hq ↦ h q (by simp [hq])))

lemma Candidate.cofactor_room {n w lo E : ℕ} {rs ps es : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) (ht : validTail lo ps) (hr : rs ≠ [])
    (ha : n.Abundant) (hlim : n < LIMIT) (heq : sigma 1 n = 2 * n + E) (hm : E ∈ es) :
    cofactorRoom w (sigma 1 w) (tailBounds lo rs.length ps).1 es = true := by
  let x := (rs.map fun p ↦ p ^ f p).prod
  have hn : n = w * x := h.split
  have hs := (bound_on_candidate h ht hr ha).1
  rw [hn] at hs
  have hmono := Nat.le_of_mul_le_mul_left hs h.pos
  have hodd : Odd x := odd_power_product (fun p hp ↦ (h.primes p hp).2.1)
  have hd : sigma 1 w ∣ 2 * w * x + E := by
    refine ⟨sigma 1 x, ?_⟩
    have hsigma := h.sigma_eq
    change sigma 1 n = sigma 1 w * sigma 1 x at hsigma
    rw [heq, hn] at hsigma
    simpa only [mul_assoc] using hsigma
  exact cofactorRoom_sound h.pos hmono (hn ▸ hlim) hodd hd hm

def checkSmall (tag : ℕ) :
    ℕ → ℕ → List ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | k + 1, lo, ps, w, s, factors, excess =>
    if !(shardGate tag (k + 1) w) then true
    else
      let common := w.gcd s
      let mask := if k == 5 then tinyMask w factors else 0
      let possible := excess.filter fun E ↦ (E % common == 0) && !(mask.testBit E)
      if possible.isEmpty ||
        (decide (k ≤ 6) && !(cofactorRoom w s (tailBounds lo (k + 1) ps).1 possible)) then true
      else if k == 0 then checkLast (ps.headD lo) w s
      else checkChoices k w s
        (fun p rest e v t ↦ checkSmall tag k (p + 2) rest v t
          (if k ≥ 6 then (p, e) :: factors else []) possible) lo ps

lemma checkSmall_sound {n w lo E tag : ℕ} {rs ps es : List ℕ} {f : ℕ → ℕ}
    {factors : List (ℕ × ℕ)} (h : Candidate n w lo rs f) (ht : validTail lo ps)
    (hne : rs ≠ []) (ha : n.Abundant) (hnl : n < LIMIT)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE : 0 < E ∧ E < threshold) (heq : sigma 1 n = 2 * n + E)
    (hmem : E ∈ es) (hsh : rs.length < 8 ∨ shardKey w rs f = tag)
    (hcheck : checkSmall tag rs.length lo ps w (sigma 1 w) factors es = true) :
    n.Pseudoperfect := by
  induction rs generalizing w lo ps es factors with
  | nil => contradiction
  | cons p rs ih =>
    let g := Nat.gcd w (sigma 1 w)
    let mask := if rs.length == 5 then tinyMask w factors else 0
    let keep := es.filter fun e ↦ (e % g == 0) && !(mask.testBit e)
    have hdiv : E % g = 0 := by
      have hns : g ∣ sigma 1 n := by
        rw [h.sigma_eq]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
      have hnn : g ∣ 2 * n := by
        rw [h.split]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
      rw [heq] at hns
      exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right hnn).mp hns)
    by_cases hcovered : mask.testBit E = true
    · have hmask : (tinyMask w factors).testBit E = true := by
        by_cases hlen : rs.length == 5
        · simpa [mask, hlen] using hcovered
        · simp [mask, hlen] at hcovered
      exact tinyMask_sound h hne ha heq hmask
    · have hkeep : E ∈ keep := by simp [keep, hmem, hdiv, hcovered]
      have hnon : keep.isEmpty = false := by
        cases hks : keep with
        | nil => simp [hks] at hkeep
        | cons => rfl
      have hroom := h.cofactor_room ht hne ha hnl heq hkeep
      change cofactorRoom w (sigma 1 w) (tailBounds lo (rs.length + 1) ps).1 keep = true at hroom
      have hgate := shard_for_now hsh
      change shardGate tag (rs.length + 1) w = true at hgate
      have hrun :
          (if rs.length == 0 then checkLast (ps.headD lo) w (sigma 1 w)
            else checkChoices rs.length w (sigma 1 w)
              (fun p rest e v t ↦ checkSmall tag rs.length (p + 2) rest v t
                (if rs.length ≥ 6 then (p, e) :: factors else []) keep) lo ps) = true := by
        change checkSmall tag (rs.length + 1) lo ps w (sigma 1 w) factors es = true at hcheck
        rw [checkSmall] at hcheck
        change (if !(shardGate tag (rs.length + 1) w) then true
          else if keep.isEmpty ||
            (decide (rs.length ≤ 6) &&
              !(cofactorRoom w (sigma 1 w) (tailBounds lo (rs.length + 1) ps).1 keep))
            then true else _) = true at hcheck
        rw [hgate, if_neg (show Bool.not true ≠ true by decide), hnon, hroom,
          Bool.not_true, Bool.and_false, Bool.or_self,
          if_neg (by decide : false ≠ true)] at hcheck
        exact hcheck
      cases rs with
      | nil =>
        have hp := h.primes p (by simp)
        have hcheck' : checkLast (ps.headD lo) w (sigma 1 w) = true := by simpa using hrun
        have hmin : ps.headD lo ≤ p := by
          cases ps with
          | nil => exact hp.2.2.1
          | cons q ps => exact min_first ht hp.1 hp.2.1 hp.2.2.1
        have heq' : sigma 1 w * sigma 1 (p ^ f p) = 2 * (w * p ^ f p) + E := by
          simpa only [h.sigma_eq, h.split, h.sigma_advance, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one] using heq
        have hlim' : w * p ^ f p < LIMIT := by simpa [h.split] using hnl
        exact (checkLast_sound hcheck' h.pos (h.deficient hne hprim) hp.1 hp.2.1 hmin
          (ht.1.trans hp.2.2.1) hp.2.2.2 hlim' hE heq').elim
      | cons q qs =>
        let cont := fun p ps e v t ↦ checkSmall tag (q :: qs).length (p + 2) ps v t
          (if (q :: qs).length ≥ 6 then (p, e) :: factors else []) keep
        have hc : checkChoices (q :: qs).length w (sigma 1 w) cont lo ps = true := by
          simpa [cont] using hrun
        obtain ⟨ts, hts, hcont⟩ := checkChoices_choose h ht (List.cons_ne_nil _ _) ha hnl hprim hc
        exact ih h.advance hts (List.cons_ne_nil _ _) hkeep (shard_for_next hsh) hcont


lemma sigma_prime_pow_even_of_odd_exp {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    2 ∣ sigma 1 (p ^ (2 * k + 1)) := by
  induction k with
  | zero =>
    rw [mul_zero, zero_add, sigma_one_prime_pow_one hp]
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


lemma list_prod_sq : ∀ (l : List ℕ), l.prod ^ 2 = (l.map (fun p => p ^ 2)).prod
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.prod_cons, ← list_prod_sq as]
    ring

lemma mem_erase_ne_of_nodup {a x : ℕ} : ∀ {l : List ℕ}, l.Nodup → x ∈ l.erase a → x ≠ a
  | [], _, hx => by simp at hx
  | b :: bs, hnd, hx => by
    obtain ⟨hnb, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hba : b = a
    · subst hba
      simp only [List.erase_cons_head] at hx
      intro hxa; subst hxa; exact hnb hx
    · rw [List.erase_cons_tail (by simp [hba])] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hba
      · exact mem_erase_ne_of_nodup hnd' hx'

lemma pow_prod_at_least_square {l : List ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ l, 0 < p ∧ 2 ≤ f p) :
    l.prod ^ 2 ≤ (l.map fun p ↦ p ^ f p).prod := by
  rw [list_prod_sq]
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    obtain ⟨hp, hf⟩ := h p (by simp)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp hf) (ih (fun x hx ↦ h x (by simp [hx])))

lemma two_odd_exponents {n : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n 1 5 ps f) (hlen : ps.length = 11) (hlim : n < LIMIT)
    (ht : validTail 5 primeTable) :
    ∃ p ∈ ps, ∃ q ∈ ps, p ≠ q ∧ ¬ 2 ∣ f p ∧ ¬ 2 ∣ f q := by
  have hnone (r : ℕ) (hr : r ∈ ps) (hall : ∀ p ∈ ps, p ≠ r → 2 ∣ f p) : False := by
    let rs := ps.erase r
    have hrl : rs.length = 10 := by rw [List.length_erase_of_mem hr, hlen]
    have hsub : List.Sublist rs ps := List.erase_sublist
    have hrs : ∀ p ∈ rs, p.Prime ∧ Odd p ∧ 5 ≤ p :=
      fun p hp ↦ ⟨(h.primes p (hsub.subset hp)).1, (h.primes p (hsub.subset hp)).2.1,
        (h.primes p (hsub.subset hp)).2.2.1⟩
    have hprod := prod_le_of_forall2 (lowerPrimes_le ht (h.ordered.sublist hsub) hrs)
    rw [hrl] at hprod
    have hmin : LIMIT ≤ (lowerPrimes 5 10 primeTable).prod ^ 2 := by decide
    have hsq : rs.prod ^ 2 ≤ (rs.map fun p ↦ p ^ f p).prod := by
      apply pow_prod_at_least_square
      intro p hp
      have had := h.primes p (hsub.subset hp)
      have hne := mem_erase_ne_of_nodup (h.ordered.imp Nat.ne_of_lt) hp
      obtain ⟨a, ha⟩ := hall p (hsub.subset hp) hne
      exact ⟨had.1.pos, by have := had.2.2.2; omega⟩
    have hle : (rs.map fun p ↦ p ^ f p).prod ≤ (ps.map fun p ↦ p ^ f p).prod :=
      (hsub.map _).prod_le_prod' fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact pow_pos (h.primes p hp).1.pos _
    have hn : (ps.map fun p ↦ p ^ f p).prod = n := by simpa using h.split.symm
    exact (not_lt_of_ge (hmin.trans
      ((Nat.pow_le_pow_left hprod 2).trans (hsq.trans (hle.trans_eq hn))))) hlim
  by_cases ho : ∃ p ∈ ps, ¬ 2 ∣ f p
  · obtain ⟨p, hp, hpo⟩ := ho
    by_contra! hh
    apply hnone p hp
    intro q hq hne
    exact hh p hp q hq hne.symm hpo
  · push Not at ho
    have hh : ps ≠ [] := by intro hnil; simp [hnil] at hlen
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps hh
    exact (hnone p hp (fun q hq _ ↦ ho q hq)).elim

structure Seed where
  value : ℕ
  sig : ℕ
  lo : ℕ
  factors : List (ℕ × ℕ)

inductive SeedTree where
  | one (row : Seed)
  | split (pivot : ℕ) (left right : SeedTree)

def SeedTree.lookup (w : ℕ) : SeedTree → Option Seed
  | .one row => if row.value = w then some row else none
  | .split pivot left right =>
    if w < pivot then left.lookup w else right.lookup w

def SeedTree.rows : SeedTree → List Seed
  | .one row => [row]
  | .split _ left right => left.rows ++ right.rows

lemma SeedTree.lookup_mem {w : ℕ} {tree : SeedTree} {row : Seed}
    (h : tree.lookup w = some row) : row ∈ tree.rows := by
  induction tree with
  | one r =>
    by_cases heq : r.value = w
    · simp [SeedTree.lookup, heq] at h
      subst r
      simp [SeedTree.rows]
    · simp [SeedTree.lookup, heq] at h
  | split k a b ia ib =>
    by_cases hk : w < k
    · simp only [SeedTree.lookup, if_pos hk] at h
      exact List.mem_append_left _ (ia h)
    · simp only [SeedTree.lookup, if_neg hk] at h
      exact List.mem_append_right _ (ib h)

def lookupSeed (w : ℕ) : List SeedTree → Option Seed
  | [] => none
  | t :: ts => (t.lookup w).orElse (fun _ ↦ lookupSeed w ts)

lemma lookupSeed_mem {w : ℕ} {ts : List SeedTree} {r : Seed}
    (h : lookupSeed w ts = some r) : r ∈ ts.flatMap SeedTree.rows := by
  induction ts with
  | nil => simp [lookupSeed] at h
  | cons t ts ih =>
    cases hopt : t.lookup w with
    | none =>
      simp only [lookupSeed, hopt, Option.orElse_none] at h
      exact List.mem_append_right _ (ih h)
    | some r' =>
      simp only [lookupSeed, hopt, Option.orElse_some, Option.some.injEq] at h
      subst r'
      exact List.mem_append_left _ (SeedTree.lookup_mem hopt)

def certifyPrefix (seeds : List SeedTree) : ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k + 1, lo, ps, w, s =>
    if k = 7 then
      match lookupSeed w seeds with
      | none => false
      | some row => decide (row.value = w ∧ row.lo = lo ∧ row.sig = s)
    else checkChoices k w s (fun p ts _ v t ↦ certifyPrefix seeds k (p + 2) ts v t) lo ps

lemma certifyPrefix_capture {seeds : List SeedTree}
    {n w lo : ℕ} {ps rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) (ht : validTail lo ps)
    (h8 : 8 ≤ rs.length) (ha : n.Abundant) (hlim : n < LIMIT)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hcheck : certifyPrefix seeds rs.length lo ps w (sigma 1 w) = true) :
    ∃ row ∈ seeds.flatMap SeedTree.rows, ∃ qs : List ℕ,
      qs.length = 8 ∧ Candidate n row.value row.lo qs f ∧
      row.sig = sigma 1 row.value ∧ Odd row.lo ∧ 5 ≤ row.lo := by
  induction rs generalizing w lo ps with
  | nil => simp at h8
  | cons p rs ih =>
    by_cases h7 : rs.length = 7
    · have hrow :
          (match lookupSeed w seeds with
           | none => false
           | some row => decide (row.value = w ∧ row.lo = lo ∧ row.sig = sigma 1 w)) = true := by
        simpa [certifyPrefix, h7] using hcheck
      cases hlookup : lookupSeed w seeds with
      | none => simp [hlookup] at hrow
      | some row =>
        simp only [hlookup, decide_eq_true_eq] at hrow
        obtain ⟨hw, hlo, hs⟩ := hrow
        refine ⟨row, lookupSeed_mem hlookup, p :: rs, by simp [h7], ?_, ?_, ?_, ?_⟩
        · simpa only [hw, hlo] using h
        · rwa [hw]
        · rw [hlo]; exact ht.2.1
        · rw [hlo]; exact ht.1
    · have hroom : checkChoices rs.length w (sigma 1 w)
          (fun p ts _ v t ↦ certifyPrefix seeds rs.length (p + 2) ts v t) lo ps = true := by
        simpa [certifyPrefix, h7] using hcheck
      have h8' : 8 ≤ rs.length := by simp at h8; omega
      have hr : rs ≠ [] := by intro hh; simp [hh] at h8'
      obtain ⟨ts, ht', hc⟩ := checkChoices_choose h ht hr ha hlim hprim hroom
      exact ih h.advance ht' h8' hc

def truncatePrimes (lo : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => if p < lo then truncatePrimes lo ps else p :: ps

lemma truncatePrimes_valid {lo base : ℕ} {ps : List ℕ} (ht : validTail base ps)
    (hb : base ≤ lo) (ho : Odd lo) : validTail lo (truncatePrimes lo ps) := by
  induction ps generalizing base with
  | nil =>
    refine ⟨ht.1.trans hb, ho, .nil, by simp [truncatePrimes], ?_⟩
    intro q hq hqo hqlo hcap
    exact ht.2.2.2.2 q hq hqo (hb.trans hqlo) hcap
  | cons p ps ih =>
    by_cases hpl : p < lo
    · have hpo := (ht.2.2.2.1 p (by simp)).2.2
      have hpl2 : p + 2 ≤ lo := by
        obtain ⟨a, ha⟩ := hpo
        obtain ⟨b, hb'⟩ := ho
        omega
      simpa [truncatePrimes, hpl] using ih (validTail_next ht) hpl2
    · have hlep := not_lt.mp hpl
      simp only [truncatePrimes, if_neg hpl]
      refine ⟨ht.1.trans hb, ho, ht.2.2.1, ?_, ?_⟩
      · intro q hq
        obtain ⟨_, hcap, hqo⟩ := ht.2.2.2.1 q hq
        refine ⟨hlep.trans ?_, hcap, hqo⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · exact ((List.pairwise_cons.mp ht.2.2.1).1 q hq).le
      · intro q hq hqo hl hcap
        exact ht.2.2.2.2 q hq hqo (hb.trans hl) hcap

def verifiesSeedLarge (row : Seed) : Bool :=
  checkBaseSearch 8 row.lo (truncatePrimes row.lo primeTable) row.value row.sig row.factors

def verifiesSeedSmall (row : Seed) : Bool :=
  checkSmall (row.value / 2 % shardCount) 8 row.lo (truncatePrimes row.lo primeTable)
    row.value row.sig row.factors excesses

theorem main_proof {seeds : List SeedTree}
    (hfront : certifyPrefix seeds 11 5 primeTable 1 1 = true)
    (hsmall : ∀ row ∈ seeds.flatMap SeedTree.rows, verifiesSeedSmall row = true)
    (hlarge : ∀ row ∈ seeds.flatMap SeedTree.rows, verifiesSeedLarge row = true)
    (hchain : primeChain 5 primeTable = true) :
    ∀ n < LIMIT, Odd n → n.Abundant →
      (∀ d ∈ n.properDivisors, d.Deficient) → ¬ 3 ∣ n →
      n.primeFactors.card = 11 → n.Pseudoperfect := by
  intro n hnlim ho ha hprim h3 hcard
  have hn0 : n ≠ 0 := by rintro rfl; simp at ho
  have hfs : ∀ p ∈ n.primeFactors, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 1 ≤ n.factorization p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hpodd : Odd p := by
      rcases hpr.eq_two_or_odd with htwo | hodd
      · exfalso
        exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (htwo ▸ hd))
      · exact Nat.odd_iff.mpr hodd
    have hp3 : p ≠ 3 := fun he ↦ h3 (he ▸ hd)
    refine ⟨hpr, hpodd, ?_, (hpr.dvd_iff_one_le_factorization hn0).mp hd⟩
    obtain ⟨i, hi⟩ := hpodd
    have := hpr.two_le
    omega
  let ps := n.primeFactors.sort (· ≤ ·)
  have hpsl : ps.length = 11 := by rw [Finset.length_sort, hcard]
  have hnd : ps.Nodup := Finset.sort_nodup _ _
  have hps : ∀ p, p ∈ ps ↔ p ∈ n.primeFactors := fun p ↦ Finset.mem_sort (a := p) _
  have hpw : ps.Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and hnd).imp (fun {a b} h ↦ lt_of_le_of_ne h.1 h.2)
  have hfac := Nat.prod_factorization_pow_eq_self hn0
  have hfin : ps.toFinset = n.primeFactors := by
    ext p
    simp only [List.mem_toFinset, hps]
  rw [Finsupp.prod, Nat.support_factorization, ← hfin,
    ← prod_map_eq_finset_prod_of_nodup hnd] at hfac
  have hc : Candidate n 1 5 ps n.factorization := by
    refine ⟨by decide, hpw, fun p hp ↦ hfs p ((hps p).mp hp), ?_, ?_⟩
    · intro p hp
      exact (hfs p ((hps p).mp hp)).1.not_dvd_one
    · simpa only [one_mul] using hfac.symm
  have hp7 : ∃ p ∈ n.primeFactors, 7 ≤ p := by
    by_contra! hh
    have hsub : n.primeFactors ⊆ ({5} : Finset ℕ) := by
      intro p hp
      have ht := hfs p hp
      obtain ⟨i, hi⟩ := ht.2.1
      have := hh p hp
      have := ht.2.2.1
      simpa using (show p = 5 by omega)
    have hfin' := Finset.card_le_card hsub
    simp [hcard] at hfin'
  obtain ⟨p, hp, hp7⟩ := hp7
  have hhi := excess_lt_of_big_prime hn0 (Nat.prime_of_mem_primeFactors hp) hp7
    (Nat.dvd_of_mem_primeFactors hp) hprim
  have ht := primeChain_sound (by decide) (by decide : Odd 5) hchain
  have hs1 : sigma 1 1 = 1 := isMultiplicative_sigma.map_one
  have hsa : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hgo : certifyPrefix seeds ps.length 5 primeTable 1 (sigma 1 1) = true := by
    simpa only [hpsl, hs1] using hfront
  obtain ⟨row, hm, qs, h8, hq, hs, hlo, hlo5⟩ :=
    certifyPrefix_capture hc ht (by omega) ha hnlim hprim hgo
  have htail := truncatePrimes_valid ht hlo5 hlo
  by_cases hlow : threshold ≤ sigma 1 n - 2 * n
  · apply checkSearch_large_sound hq htail (by omega) ha hnlim hprim hlow hhi
      (factors := row.factors)
    simpa only [verifiesSeedLarge, h8, hs] using hlarge row hm
  · obtain ⟨p, hp, q, hpq', hpq, hpodd, hqodd⟩ := two_odd_exponents hc hpsl hnlim ht
    have h4 := four_dvd_sigma_of_two_odd_exps hn0
      (hc.primes p hp).1 (hc.primes q hpq').1 hpq (hc.primes p hp).2.1 (hc.primes q hpq').2.1
      hpodd hqodd
    rw [← sigma_one_apply] at h4
    have hmod : (sigma 1 n - 2 * n) % 4 = 2 := by
      obtain ⟨k, hk⟩ := ho
      omega
    have hsh : shardKey row.value qs n.factorization = row.value / 2 % shardCount := by
      simp [shardKey, h8]
    have hrun := hsmall row hm
    rw [verifiesSeedSmall, hs, ← h8] at hrun
    exact checkSmall_sound hq htail (by intro he; simp [he] at h8) ha hnlim hprim
      (E := sigma 1 n - 2 * n) (by omega) (by omega) (excesses_mem (by omega) hmod)
      (Or.inr hsh) hrun

def seedGroup00 : SeedTree :=
  .one ⟨1925, 2976, 13, [(11, 1), (7, 1), (5, 2)]⟩

def seedGroup01 : SeedTree :=
  .one ⟨385, 576, 13, [(11, 1), (7, 1), (5, 1)]⟩

def seedGroup02 : SeedTree :=
  .one ⟨18865, 28800, 13, [(11, 1), (7, 3), (5, 1)]⟩

def seedGroup03 : SeedTree :=
  .split 91109375
    (.one ⟨13475, 21204, 13, [(11, 1), (7, 2), (5, 2)]⟩)
    (.split 594790625
      (.one ⟨91109375, 140623200, 19, [(17, 1), (7, 3), (5, 6)]⟩)
      (.one ⟨594790625, 880685820, 15, [(13, 1), (11, 4), (5, 5)]⟩))

def seedGroup04 : SeedTree :=
  .split 752303125
    (.split 248828125
      (.split 13015625
        (.one ⟨9625, 14976, 13, [(11, 1), (7, 1), (5, 3)]⟩)
        (.one ⟨13015625, 20038806, 19, [(17, 1), (7, 2), (5, 6)]⟩))
      (.split 636767495
        (.one ⟨248828125, 389648238, 15, [(13, 1), (7, 2), (5, 8)]⟩)
        (.one ⟨636767495, 965361600, 15, [(13, 5), (7, 3), (5, 1)]⟩)))
    (.split 1019046875
      (.split 986437375
        (.one ⟨752303125, 1162191240, 19, [(17, 3), (7, 2), (5, 5)]⟩)
        (.one ⟨986437375, 1575271152, 13, [(11, 5), (7, 2), (5, 3)]⟩))
      (.split 1308539375
        (.one ⟨1019046875, 1629822888, 13, [(11, 3), (7, 2), (5, 6)]⟩)
        (.split 4394130125
          (.one ⟨1308539375, 1937023704, 15, [(13, 1), (11, 5), (5, 4)]⟩)
          (.one ⟨4394130125, 7037176380, 13, [(11, 4), (7, 4), (5, 3)]⟩))))

def seedGroup05 : SeedTree :=
  .split 191179625
    (.split 67283125
      (.split 9953125
        (.one ⟨2695, 4104, 13, [(11, 1), (7, 2), (5, 1)]⟩)
        (.one ⟨9953125, 15585738, 15, [(13, 1), (7, 2), (5, 6)]⟩))
      (.split 140586875
        (.one ⟨67283125, 105950460, 15, [(13, 3), (7, 2), (5, 4)]⟩)
        (.one ⟨140586875, 209239272, 15, [(13, 2), (11, 3), (5, 4)]⟩)))
    (.split 659374625
      (.split 433680625
        (.one ⟨191179625, 299769288, 15, [(13, 1), (7, 6), (5, 3)]⟩)
        (.one ⟨433680625, 671587367, 19, [(17, 2), (7, 4), (5, 4)]⟩))
      (.split 1182568205
        (.one ⟨659374625, 1039955280, 15, [(13, 3), (7, 4), (5, 3)]⟩)
        (.split 2063359375
          (.one ⟨1182568205, 1788332706, 15, [(13, 6), (7, 2), (5, 1)]⟩)
          (.one ⟨2063359375, 3282413472, 13, [(11, 1), (7, 4), (5, 7)]⟩))))

def seedGroup06 : SeedTree :=
  .split 71009575
    (.split 4915625
      (.split 999635
        (.one ⟨46585, 70272, 13, [(11, 3), (7, 1), (5, 1)]⟩)
        (.one ⟨999635, 1485168, 15, [(13, 4), (7, 1), (5, 1)]⟩))
      (.split 34987225
        (.one ⟨4915625, 7272972, 15, [(13, 1), (11, 2), (5, 5)]⟩)
        (.split 35546875
          (.one ⟨34987225, 54672747, 15, [(13, 4), (7, 2), (5, 2)]⟩)
          (.one ⟨35546875, 54687472, 15, [(13, 1), (7, 1), (5, 8)]⟩))))
    (.split 342874805
      (.split 161767375
        (.one ⟨71009575, 111236184, 15, [(13, 2), (7, 5), (5, 2)]⟩)
        (.split 270359375
          (.one ⟨161767375, 256945104, 13, [(11, 1), (7, 6), (5, 3)]⟩)
          (.one ⟨270359375, 400307376, 15, [(13, 1), (11, 3), (5, 6)]⟩)))
      (.split 1550115875
        (.one ⟨342874805, 519994446, 15, [(13, 4), (7, 4), (5, 1)]⟩)
        (.split 1775239375
          (.one ⟨1550115875, 2431998816, 13, [(11, 6), (7, 1), (5, 3)]⟩)
          (.one ⟨1775239375, 2802434184, 15, [(13, 2), (7, 5), (5, 4)]⟩))))

def seedGroup07 : SeedTree :=
  .split 330859375
    (.split 54071875
      (.split 1770125
        (.one ⟨232925, 363072, 13, [(11, 3), (7, 1), (5, 2)]⟩)
        (.split 18484375
          (.one ⟨1770125, 2729844, 19, [(17, 2), (7, 2), (5, 3)]⟩)
          (.one ⟨18484375, 28593384, 15, [(13, 2), (7, 1), (5, 6)]⟩)))
      (.split 129390625
        (.one ⟨54071875, 80057376, 15, [(13, 1), (11, 3), (5, 5)]⟩)
        (.split 261707875
          (.one ⟨129390625, 203727861, 15, [(13, 2), (7, 2), (5, 6)]⟩)
          (.one ⟨261707875, 386908704, 15, [(13, 1), (11, 5), (5, 3)]⟩))))
    (.split 2170162225
      (.split 462109375
        (.one ⟨330859375, 519530984, 13, [(11, 2), (7, 1), (5, 8)]⟩)
        (.split 607152875
          (.one ⟨462109375, 714843384, 15, [(13, 2), (7, 1), (5, 8)]⟩)
          (.one ⟨607152875, 939066336, 19, [(17, 2), (7, 5), (5, 3)]⟩)))
      (.split 4774356895
        (.one ⟨2170162225, 3443382939, 13, [(11, 6), (7, 2), (5, 2)]⟩)
        (.split 6151782175
          (.one ⟨4774356895, 7331073696, 13, [(11, 7), (7, 2), (5, 1)]⟩)
          (.one ⟨6151782175, 9789392040, 13, [(11, 4), (7, 5), (5, 2)]⟩))))

def seedGroup08 : SeedTree :=
  .split 90966785
    (.split 2603125
      (.split 660275
        (.one ⟨56875, 87472, 15, [(13, 1), (7, 1), (5, 4)]⟩)
        (.split 1092455
          (.one ⟨660275, 1041972, 13, [(11, 1), (7, 4), (5, 2)]⟩)
          (.one ⟨1092455, 1647072, 15, [(13, 1), (7, 5), (5, 1)]⟩)))
      (.split 12390875
        (.one ⟨2603125, 4007556, 19, [(17, 1), (7, 2), (5, 5)]⟩)
        (.split 24990875
          (.one ⟨12390875, 19156800, 19, [(17, 2), (7, 3), (5, 3)]⟩)
          (.one ⟨24990875, 38614368, 15, [(13, 4), (7, 1), (5, 3)]⟩))))
    (.split 637765625
      (.split 309291125
        (.one ⟨90966785, 137564028, 15, [(13, 5), (7, 2), (5, 1)]⟩)
        (.split 355888225
          (.one ⟨309291125, 459765540, 15, [(13, 2), (11, 4), (5, 3)]⟩)
          (.one ⟨355888225, 565910611, 13, [(11, 2), (7, 6), (5, 2)]⟩)))
      (.split 751953125
        (.one ⟨637765625, 984713958, 19, [(17, 1), (7, 4), (5, 6)]⟩)
        (.split 888671875
          (.one ⟨751953125, 1171874976, 13, [(11, 1), (7, 1), (5, 10)]⟩)
          (.one ⟨888671875, 1367187472, 15, [(13, 1), (7, 1), (5, 10)]⟩))))

def seedGroup09 : SeedTree :=
  .split 150390625
    (.split 89676125
      (.split 8850625
        (.one ⟨132055, 201672, 13, [(11, 1), (7, 4), (5, 1)]⟩)
        (.one ⟨8850625, 13666719, 19, [(17, 2), (7, 2), (5, 4)]⟩))
      (.split 99413405
        (.one ⟨89676125, 143205660, 13, [(11, 4), (7, 2), (5, 3)]⟩)
        (.split 145578125
          (.one ⟨99413405, 150708186, 15, [(13, 2), (7, 6), (5, 1)]⟩)
          (.one ⟨145578125, 228747072, 13, [(11, 3), (7, 1), (5, 6)]⟩))))
    (.split 878826025
      (.split 166148125
        (.one ⟨150390625, 234374976, 13, [(11, 1), (7, 1), (5, 9)]⟩)
        (.split 448380625
          (.one ⟨166148125, 247217740, 15, [(13, 3), (11, 2), (5, 4)]⟩)
          (.one ⟨448380625, 716946285, 13, [(11, 4), (7, 2), (5, 4)]⟩)))
      (.split 1827629375
        (.one ⟨878826025, 1398413255, 13, [(11, 4), (7, 4), (5, 2)]⟩)
        (.split 2159925625
          (.one ⟨1827629375, 2721253920, 15, [(13, 3), (11, 3), (5, 4)]⟩)
          (.one ⟨2159925625, 3213934493, 15, [(13, 4), (11, 2), (5, 4)]⟩))))

def seedGroup10 : SeedTree :=
  .split 61954375
    (.split 14201915
      (.split 2786875
        (.one ⟨67375, 106704, 13, [(11, 1), (7, 2), (5, 3)]⟩)
        (.split 6997445
          (.one ⟨2786875, 4373600, 15, [(13, 1), (7, 3), (5, 4)]⟩)
          (.one ⟨6997445, 10581822, 15, [(13, 4), (7, 2), (5, 1)]⟩)))
      (.split 28183925
        (.one ⟨14201915, 21529584, 15, [(13, 2), (7, 5), (5, 1)]⟩)
        (.split 48059375
          (.one ⟨28183925, 43934688, 13, [(11, 5), (7, 1), (5, 2)]⟩)
          (.one ⟨48059375, 74370240, 15, [(13, 3), (7, 1), (5, 5)]⟩))))
    (.split 210546875
      (.split 64976275
        (.one ⟨61954375, 95906800, 19, [(17, 2), (7, 3), (5, 4)]⟩)
        (.split 125546575
          (.one ⟨64976275, 99754032, 15, [(13, 5), (7, 1), (5, 2)]⟩)
          (.one ⟨125546575, 199702000, 13, [(11, 4), (7, 3), (5, 2)]⟩)))
      (.split 431985125
        (.split 294902825
          (.one ⟨210546875, 333984204, 13, [(11, 1), (7, 2), (5, 8)]⟩)
          (.one ⟨294902825, 453257820, 19, [(17, 3), (7, 4), (5, 2)]⟩))
        (.split 5263671875
          (.one ⟨431985125, 641963868, 15, [(13, 4), (11, 2), (5, 3)]⟩)
          (.one ⟨5263671875, 8349609204, 13, [(11, 1), (7, 2), (5, 10)]⟩))))

def seedGroup11 : SeedTree :=
  .split 82534375
    (.split 30092125
      (.split 1203125
        (.one ⟨41405, 62586, 15, [(13, 2), (7, 2), (5, 1)]⟩)
        (.split 16506875
          (.one ⟨1203125, 1874976, 13, [(11, 1), (7, 1), (5, 6)]⟩)
          (.one ⟨16506875, 26250972, 13, [(11, 1), (7, 4), (5, 4)]⟩)))
      (.split 45294865
        (.one ⟨30092125, 46416240, 19, [(17, 3), (7, 2), (5, 3)]⟩)
        (.split 65078125
          (.one ⟨45294865, 69177600, 13, [(11, 1), (7, 7), (5, 1)]⟩)
          (.one ⟨65078125, 100195056, 19, [(17, 1), (7, 2), (5, 7)]⟩))))
    (.split 830740625
      (.split 399466375
        (.one ⟨82534375, 131288472, 13, [(11, 1), (7, 4), (5, 5)]⟩)
        (.split 695893835
          (.one ⟨399466375, 639703584, 13, [(11, 3), (7, 4), (5, 3)]⟩)
          (.one ⟨695893835, 1054958400, 15, [(13, 2), (7, 7), (5, 1)]⟩)))
      (.split 1268028125
        (.split 907878125
          (.one ⟨830740625, 1236405240, 15, [(13, 3), (11, 2), (5, 5)]⟩)
          (.one ⟨907878125, 1455113898, 13, [(11, 2), (7, 4), (5, 5)]⟩))
        (.split 1473828125
          (.one ⟨1268028125, 2002149198, 15, [(13, 2), (7, 4), (5, 5)]⟩)
          (.one ⟨1473828125, 2343748800, 13, [(11, 1), (7, 3), (5, 8)]⟩))))

def seedGroup12 : SeedTree :=
  .split 178574375
    (.split 5187875
      (.split 3301375
        (.one ⟨538265, 813960, 15, [(13, 3), (7, 2), (5, 1)]⟩)
        (.split 5102125
          (.one ⟨3301375, 5243472, 13, [(11, 1), (7, 4), (5, 3)]⟩)
          (.one ⟨5102125, 7865208, 19, [(17, 1), (7, 4), (5, 3)]⟩)))
      (.split 97540625
        (.split 39457495
          (.one ⟨5187875, 8299200, 13, [(11, 2), (7, 3), (5, 3)]⟩)
          (.one ⟨39457495, 60587352, 13, [(11, 5), (7, 2), (5, 1)]⟩))
        (.split 121430575
          (.one ⟨97540625, 153169884, 15, [(13, 1), (7, 4), (5, 5)]⟩)
          (.one ⟨121430575, 186609336, 19, [(17, 2), (7, 5), (5, 2)]⟩))))
    (.split 294765625
      (.split 203809375
        (.one ⟨178574375, 275649264, 19, [(17, 1), (7, 5), (5, 4)]⟩)
        (.split 221265625
          (.one ⟨203809375, 325947888, 13, [(11, 3), (7, 2), (5, 5)]⟩)
          (.one ⟨221265625, 341772969, 19, [(17, 2), (7, 2), (5, 6)]⟩)))
      (.split 704598125
        (.split 317064055
          (.one ⟨294765625, 468748800, 13, [(11, 1), (7, 3), (5, 7)]⟩)
          (.one ⟨317064055, 484243272, 13, [(11, 1), (7, 8), (5, 1)]⟩))
        (.split 5480678665
          (.one ⟨704598125, 1106870688, 13, [(11, 5), (7, 1), (5, 4)]⟩)
          (.one ⟨5480678665, 8439667200, 13, [(11, 3), (7, 7), (5, 1)]⟩))))

def seedGroup13 : SeedTree :=
  .split 184624895
    (.split 11413325
      (.split 7245875
        (.one ⟨21175, 32984, 13, [(11, 2), (7, 1), (5, 2)]⟩)
        (.split 10144225
          (.one ⟨7245875, 11419200, 15, [(13, 2), (7, 3), (5, 3)]⟩)
          (.one ⟨10144225, 15890073, 15, [(13, 2), (7, 4), (5, 2)]⟩)))
      (.split 127553125
        (.split 18221875
          (.one ⟨11413325, 18153600, 13, [(11, 3), (7, 3), (5, 2)]⟩)
          (.one ⟨18221875, 28123200, 19, [(17, 1), (7, 3), (5, 5)]⟩))
        (.split 175765205
          (.one ⟨127553125, 196932708, 19, [(17, 1), (7, 4), (5, 5)]⟩)
          (.one ⟨175765205, 270660630, 13, [(11, 4), (7, 4), (5, 1)]⟩))))
    (.split 497067025
      (.split 285333125
        (.one ⟨184624895, 280002240, 15, [(13, 3), (7, 5), (5, 1)]⟩)
        (.split 470981875
          (.one ⟨285333125, 457353600, 13, [(11, 3), (7, 3), (5, 4)]⟩)
          (.one ⟨470981875, 743512000, 15, [(13, 3), (7, 3), (5, 4)]⟩)))
      (.split 614453125
        (.split 498243515
          (.one ⟨497067025, 778658961, 15, [(13, 2), (7, 6), (5, 2)]⟩)
          (.one ⟨498243515, 766718400, 13, [(11, 2), (7, 7), (5, 1)]⟩))
        (.split 1682078125
          (.one ⟨614453125, 909179222, 15, [(13, 1), (11, 2), (5, 8)]⟩)
          (.one ⟨1682078125, 2649575460, 15, [(13, 3), (7, 2), (5, 6)]⟩))))

def seedGroup14 : SeedTree :=
  .split 253605625
    (.split 28117375
      (.split 5175625
        (.one ⟨1630475, 2586888, 13, [(11, 3), (7, 2), (5, 2)]⟩)
        (.split 5823125
          (.one ⟨5175625, 8146611, 15, [(13, 2), (7, 2), (5, 4)]⟩)
          (.one ⟨5823125, 9147072, 13, [(11, 3), (7, 1), (5, 4)]⟩)))
      (.split 118958125
        (.split 71177645
          (.one ⟨28117375, 41794272, 15, [(13, 2), (11, 3), (5, 3)]⟩)
          (.one ⟨71177645, 109531086, 13, [(11, 2), (7, 6), (5, 1)]⟩))
        (.split 124954375
          (.one ⟨118958125, 176092070, 15, [(13, 1), (11, 4), (5, 4)]⟩)
          (.one ⟨124954375, 193319368, 15, [(13, 4), (7, 1), (5, 4)]⟩))))
    (.split 682784375
      (.split 412671875
        (.one ⟨253605625, 400327323, 15, [(13, 2), (7, 4), (5, 4)]⟩)
        (.split 682050985
          (.one ⟨412671875, 656475972, 13, [(11, 1), (7, 4), (5, 6)]⟩)
          (.one ⟨682050985, 1028922624, 13, [(11, 7), (7, 1), (5, 1)]⟩)))
      (.split 3242421875
        (.split 1244140625
          (.one ⟨682784375, 1072243872, 15, [(13, 1), (7, 5), (5, 5)]⟩)
          (.one ⟨1244140625, 1948241988, 15, [(13, 1), (7, 2), (5, 9)]⟩))
        (.split 3759765625
          (.one ⟨3242421875, 5195299200, 13, [(11, 2), (7, 3), (5, 7)]⟩)
          (.one ⟨3759765625, 5859374976, 13, [(11, 1), (7, 1), (5, 11)]⟩))))

def seedGroup15 : SeedTree :=
  .split 50721125
    (.split 5636785
      (.split 240625
        (.one ⟨11375, 17472, 15, [(13, 1), (7, 1), (5, 3)]⟩)
        (.split 289835
          (.one ⟨240625, 374976, 13, [(11, 1), (7, 1), (5, 5)]⟩)
          (.one ⟨289835, 439200, 15, [(13, 2), (7, 3), (5, 1)]⟩)))
      (.split 23791625
        (.split 10814375
          (.one ⟨5636785, 8503488, 13, [(11, 5), (7, 1), (5, 1)]⟩)
          (.one ⟨10814375, 16007376, 15, [(13, 1), (11, 3), (5, 4)]⟩))
        (.split 29115625
          (.one ⟨23791625, 35173320, 15, [(13, 1), (11, 4), (5, 3)]⟩)
          (.one ⟨29115625, 45747072, 13, [(11, 3), (7, 1), (5, 5)]⟩))))
    (.split 454833925
      (.split 181146875
        (.one ⟨50721125, 79962948, 15, [(13, 2), (7, 4), (5, 3)]⟩)
        (.split 276202465
          (.one ⟨181146875, 285919200, 15, [(13, 2), (7, 3), (5, 5)]⟩)
          (.one ⟨276202465, 425174400, 13, [(11, 5), (7, 3), (5, 1)]⟩)))
      (.split 923124475
        (.split 463203125
          (.one ⟨454833925, 710747478, 15, [(13, 5), (7, 2), (5, 2)]⟩)
          (.one ⟨463203125, 740330136, 13, [(11, 2), (7, 2), (5, 7)]⟩))
        (.split 1741796875
          (.one ⟨923124475, 1446678240, 15, [(13, 3), (7, 5), (5, 2)]⟩)
          (.one ⟨1741796875, 2734373600, 15, [(13, 1), (7, 3), (5, 8)]⟩))))

def seedGroup16 : SeedTree :=
  .split 319515625
    (.split 25510625
      (.split 207025
        (.one ⟨148225, 235011, 13, [(11, 2), (7, 2), (5, 2)]⟩)
        (.split 2358125
          (.one ⟨207025, 323361, 15, [(13, 2), (7, 2), (5, 2)]⟩)
          (.one ⟨2358125, 3748800, 13, [(11, 1), (7, 3), (5, 4)]⟩)))
      (.split 94196375
        (.split 58953125
          (.one ⟨25510625, 39376458, 19, [(17, 1), (7, 4), (5, 4)]⟩)
          (.one ⟨58953125, 93748800, 13, [(11, 1), (7, 3), (5, 6)]⟩))
        (.split 140919625
          (.one ⟨94196375, 148512000, 15, [(13, 3), (7, 3), (5, 3)]⟩)
          (.one ⟨140919625, 221090688, 13, [(11, 5), (7, 1), (5, 3)]⟩))))
    (.split 1351796875
      (.split 320271875
        (.one ⟨319515625, 475365009, 15, [(13, 2), (11, 2), (5, 6)]⟩)
        (.split 355047875
          (.one ⟨320271875, 503249040, 13, [(11, 4), (7, 1), (5, 5)]⟩)
          (.one ⟨355047875, 559769184, 15, [(13, 2), (7, 5), (5, 3)]⟩)))
      (.split 4539390625
        (.split 1714374025
          (.one ⟨1351796875, 2001557376, 15, [(13, 1), (11, 3), (5, 7)]⟩)
          (.one ⟨1714374025, 2686637971, 15, [(13, 4), (7, 4), (5, 2)]⟩))
        (.split 7502560835
          (.one ⟨4539390625, 7275942023, 13, [(11, 2), (7, 4), (5, 6)]⟩)
          (.one ⟨7502560835, 11318148912, 13, [(11, 8), (7, 1), (5, 1)]⟩))))

def seedGroup17 : SeedTree :=
  .split 62004635
    (.split 1452605
      (.split 728875
        (.one ⟨384475, 590240, 15, [(13, 3), (7, 1), (5, 2)]⟩)
        (.split 1164625
          (.one ⟨728875, 1123200, 19, [(17, 1), (7, 3), (5, 3)]⟩)
          (.one ⟨1164625, 1827072, 13, [(11, 3), (7, 1), (5, 3)]⟩)))
      (.split 12810875
        (.split 1990625
          (.one ⟨1452605, 2235198, 13, [(11, 2), (7, 4), (5, 1)]⟩)
          (.one ⟨1990625, 3116988, 15, [(13, 1), (7, 2), (5, 5)]⟩))
        (.split 25878125
          (.one ⟨12810875, 20099040, 13, [(11, 4), (7, 1), (5, 3)]⟩)
          (.one ⟨25878125, 40743486, 15, [(13, 2), (7, 2), (5, 5)]⟩))))
    (.split 374712065
      (.split 240296875
        (.one ⟨62004635, 93538416, 13, [(11, 6), (7, 1), (5, 1)]⟩)
        (.split 325390625
          (.one ⟨240296875, 371870240, 15, [(13, 3), (7, 1), (5, 6)]⟩)
          (.one ⟨325390625, 500976306, 19, [(17, 1), (7, 2), (5, 8)]⟩)))
      (.split 955898125
        (.split 844691575
          (.one ⟨374712065, 564950484, 15, [(13, 1), (7, 8), (5, 1)]⟩)
          (.one ⟨844691575, 1296802664, 15, [(13, 6), (7, 1), (5, 2)]⟩))
        (.split 1381012325
          (.one ⟨955898125, 1500768038, 15, [(13, 1), (7, 6), (5, 4)]⟩)
          (.one ⟨1381012325, 2196734400, 13, [(11, 5), (7, 3), (5, 2)]⟩))))

def seedGroup18 : SeedTree :=
  .split 49765625
    (.split 19508125
      (.split 156065
        (.one ⟨48125, 74976, 13, [(11, 1), (7, 1), (5, 4)]⟩)
        (.split 13934375
          (.one ⟨156065, 235284, 15, [(13, 1), (7, 4), (5, 1)]⟩)
          (.one ⟨13934375, 21873600, 15, [(13, 1), (7, 3), (5, 5)]⟩)))
      (.split 30078125
        (.split 24578125
          (.one ⟨19508125, 30626134, 15, [(13, 1), (7, 4), (5, 4)]⟩)
          (.one ⟨24578125, 36366722, 15, [(13, 1), (11, 2), (5, 6)]⟩))
        (.split 40761875
          (.one ⟨30078125, 46874976, 13, [(11, 1), (7, 1), (5, 8)]⟩)
          (.one ⟨40761875, 65172888, 13, [(11, 3), (7, 2), (5, 4)]⟩))))
    (.split 168938315
      (.split 115548125
        (.one ⟨49765625, 77929488, 15, [(13, 1), (7, 2), (5, 7)]⟩)
        (.split 136556875
          (.one ⟨115548125, 183766176, 13, [(11, 1), (7, 5), (5, 4)]⟩)
          (.one ⟨136556875, 214393872, 15, [(13, 1), (7, 5), (5, 4)]⟩)))
      (.split 3138664375
        (.split 2219448385
          (.one ⟨168938315, 250994064, 15, [(13, 6), (7, 1), (5, 1)]⟩)
          (.one ⟨2219448385, 3389702976, 13, [(11, 1), (7, 9), (5, 1)]⟩))
        (.split 7369140625
          (.one ⟨3138664375, 5031202000, 13, [(11, 4), (7, 3), (5, 4)]⟩)
          (.one ⟨7369140625, 11718748800, 13, [(11, 1), (7, 3), (5, 9)]⟩))))

def seedGroup19 : SeedTree :=
  .split 111850585
    (.split 3901625
      (.split 1037575
        (.one ⟨326095, 500688, 13, [(11, 3), (7, 2), (5, 1)]⟩)
        (.split 3644375
          (.one ⟨1037575, 1649200, 13, [(11, 2), (7, 3), (5, 2)]⟩)
          (.one ⟨3644375, 5623200, 19, [(17, 1), (7, 3), (5, 4)]⟩)))
      (.split 36315125
        (.split 11790625
          (.one ⟨3901625, 6117384, 15, [(13, 1), (7, 4), (5, 3)]⟩)
          (.one ⟨11790625, 18748800, 13, [(11, 1), (7, 3), (5, 5)]⟩))
        (.split 69671875
          (.one ⟨36315125, 58115148, 13, [(11, 2), (7, 4), (5, 3)]⟩)
          (.one ⟨69671875, 109373600, 15, [(13, 1), (7, 3), (5, 6)]⟩))))
    (.split 455546875
      (.split 150460625
        (.one ⟨111850585, 172236672, 13, [(11, 3), (7, 5), (5, 1)]⟩)
        (.split 336415625
          (.one ⟨150460625, 232378740, 19, [(17, 3), (7, 2), (5, 4)]⟩)
          (.one ⟨336415625, 529887960, 15, [(13, 3), (7, 2), (5, 5)]⟩)))
      (.split 2196198095
        (.split 1997331875
          (.one ⟨455546875, 703123200, 19, [(17, 1), (7, 3), (5, 7)]⟩)
          (.one ⟨1997331875, 3202618584, 13, [(11, 3), (7, 4), (5, 4)]⟩))
        (.split 3639453125
          (.one ⟨2196198095, 3262922880, 15, [(13, 7), (7, 1), (5, 1)]⟩)
          (.one ⟨3639453125, 5718747072, 13, [(11, 3), (7, 1), (5, 8)]⟩))))

def seedGroup20 : SeedTree :=
  .split 12780625
    (.split 1922375
      (.split 471625
        (.one ⟨15925, 24738, 15, [(13, 1), (7, 2), (5, 2)]⟩)
        (.split 512435
          (.one ⟨471625, 748800, 13, [(11, 1), (7, 3), (5, 3)]⟩)
          (.one ⟨512435, 773040, 13, [(11, 4), (7, 1), (5, 1)]⟩)))
      (.split 3696875
        (.one ⟨1922375, 2970240, 15, [(13, 3), (7, 1), (5, 3)]⟩)
        (.split 10168235
          (.one ⟨3696875, 5718384, 15, [(13, 2), (7, 1), (5, 5)]⟩)
          (.one ⟨10168235, 15647184, 13, [(11, 2), (7, 5), (5, 1)]⟩))))
    (.split 210644875
      (.split 13456625
        (.one ⟨12780625, 19008759, 15, [(13, 2), (11, 2), (5, 4)]⟩)
        (.split 63903125
          (.one ⟨13456625, 21162960, 15, [(13, 3), (7, 2), (5, 3)]⟩)
          (.one ⟨63903125, 95068134, 15, [(13, 2), (11, 2), (5, 5)]⟩)))
      (.split 6905061625
        (.split 1224552875
          (.one ⟨210644875, 325728000, 19, [(17, 3), (7, 3), (5, 3)]⟩)
          (.one ⟨1224552875, 1930718400, 15, [(13, 4), (7, 3), (5, 3)]⟩))
        (.split 7133328125
          (.one ⟨6905061625, 11054534400, 13, [(11, 5), (7, 3), (5, 3)]⟩)
          (.one ⟨7133328125, 11437353600, 13, [(11, 3), (7, 3), (5, 6)]⟩))))

def seedGroup21 : SeedTree :=
  .split 122890625
    (.split 17935225
      (.split 336875
        (.one ⟨5915, 8784, 15, [(13, 2), (7, 1), (5, 1)]⟩)
        (.split 520625
          (.one ⟨336875, 534204, 13, [(11, 1), (7, 2), (5, 4)]⟩)
          (.one ⟨520625, 801306, 19, [(17, 1), (7, 2), (5, 4)]⟩)))
      (.split 92421875
        (.split 86736125
          (.one ⟨17935225, 28457535, 13, [(11, 4), (7, 2), (5, 2)]⟩)
          (.one ⟨86736125, 134145492, 19, [(17, 2), (7, 4), (5, 3)]⟩))
        (.split 92640625
          (.one ⟨92421875, 142968384, 15, [(13, 2), (7, 1), (5, 7)]⟩)
          (.one ⟨92640625, 148064511, 13, [(11, 2), (7, 2), (5, 6)]⟩))))
    (.split 511566125
      (.split 226474325
        (.one ⟨122890625, 181835472, 15, [(13, 1), (11, 2), (5, 7)]⟩)
        (.split 348359375
          (.one ⟨226474325, 357417600, 13, [(11, 1), (7, 7), (5, 2)]⟩)
          (.one ⟨348359375, 546873600, 15, [(13, 1), (7, 3), (5, 7)]⟩)))
      (.split 1585320275
        (.split 577740625
          (.one ⟨511566125, 789084972, 19, [(17, 4), (7, 2), (5, 3)]⟩)
          (.one ⟨577740625, 919066176, 13, [(11, 1), (7, 5), (5, 5)]⟩))
        (.split 1779441125
          (.one ⟨1585320275, 2501923572, 13, [(11, 1), (7, 8), (5, 2)]⟩)
          (.one ⟨1779441125, 2847808236, 13, [(11, 2), (7, 6), (5, 3)]⟩))))

def seedGroup22 : SeedTree :=
  .split 42109375
    (.split 2162875
      (.split 147875
        (.one ⟨94325, 148800, 13, [(11, 1), (7, 3), (5, 2)]⟩)
        (.split 207515
          (.one ⟨147875, 228384, 15, [(13, 2), (7, 1), (5, 3)]⟩)
          (.one ⟨207515, 319200, 13, [(11, 2), (7, 3), (5, 1)]⟩)))
      (.split 18839275
        (.one ⟨2162875, 3197376, 15, [(13, 1), (11, 3), (5, 3)]⟩)
        (.split 38235925
          (.one ⟨18839275, 29512000, 15, [(13, 3), (7, 3), (5, 2)]⟩)
          (.one ⟨38235925, 59569538, 15, [(13, 1), (7, 6), (5, 2)]⟩))))
    (.split 1338257375
      (.split 267651475
        (.one ⟨42109375, 66796704, 13, [(11, 1), (7, 2), (5, 7)]⟩)
        (.split 559252925
          (.one ⟨267651475, 416987200, 15, [(13, 1), (7, 7), (5, 2)]⟩)
          (.one ⟨559252925, 889889472, 13, [(11, 3), (7, 5), (5, 2)]⟩)))
      (.split 1933417255
        (.split 1426665625
          (.one ⟨1338257375, 2098387200, 15, [(13, 1), (7, 7), (5, 3)]⟩)
          (.one ⟨1426665625, 2287353600, 13, [(11, 3), (7, 3), (5, 5)]⟩))
        (.split 2796264625
          (.one ⟨1933417255, 2977283736, 13, [(11, 5), (7, 4), (5, 1)]⟩)
          (.one ⟨2796264625, 4478153472, 13, [(11, 3), (7, 5), (5, 3)]⟩))))

def seedGroup23 : SeedTree :=
  .split 25939375
    (.split 2691325
      (.split 741125
        (.one ⟨111475, 173600, 15, [(13, 1), (7, 3), (5, 2)]⟩)
        (.split 983125
          (.one ⟨741125, 1182636, 13, [(11, 2), (7, 2), (5, 3)]⟩)
          (.one ⟨983125, 1454222, 15, [(13, 1), (11, 2), (5, 4)]⟩)))
      (.split 17347225
        (.split 7647185
          (.one ⟨2691325, 4205460, 15, [(13, 3), (7, 2), (5, 2)]⟩)
          (.one ⟨7647185, 11529588, 15, [(13, 1), (7, 6), (5, 1)]⟩))
        (.split 18528125
          (.one ⟨17347225, 26657117, 19, [(17, 2), (7, 4), (5, 2)]⟩)
          (.one ⟨18528125, 29611386, 13, [(11, 2), (7, 2), (5, 5)]⟩))))
    (.split 53530295
      (.split 35714875
        (.one ⟨25939375, 41549200, 13, [(11, 2), (7, 3), (5, 4)]⟩)
        (.split 50841175
          (.one ⟨35714875, 55059264, 19, [(17, 1), (7, 5), (5, 3)]⟩)
          (.one ⟨50841175, 80843784, 13, [(11, 2), (7, 5), (5, 2)]⟩)))
      (.split 434032445
        (.split 250004125
          (.one ⟨53530295, 80707200, 15, [(13, 1), (7, 7), (5, 1)]⟩)
          (.one ⟨250004125, 385417656, 19, [(17, 1), (7, 6), (5, 3)]⟩))
        (.split 1597578125
          (.one ⟨434032445, 666461214, 13, [(11, 6), (7, 2), (5, 1)]⟩)
          (.one ⟨1597578125, 2376849384, 15, [(13, 2), (11, 2), (5, 7)]⟩))))

def seedGroup24 : SeedTree :=
  .split 36229375
    (.split 25109315
      (.split 924385
        (.one ⟨105875, 165984, 13, [(11, 2), (7, 1), (5, 3)]⟩)
        (.split 1421875
          (.one ⟨924385, 1411776, 13, [(11, 1), (7, 5), (5, 1)]⟩)
          (.one ⟨1421875, 2187472, 15, [(13, 1), (7, 1), (5, 6)]⟩)))
      (.split 27311375
        (.one ⟨25109315, 38652000, 13, [(11, 4), (7, 3), (5, 1)]⟩)
        (.split 33229625
          (.one ⟨27311375, 42823872, 15, [(13, 1), (7, 5), (5, 3)]⟩)
          (.one ⟨33229625, 49380240, 15, [(13, 3), (11, 2), (5, 3)]⟩))))
    (.split 646953125
      (.split 254205875
        (.one ⟨36229375, 57169200, 15, [(13, 2), (7, 3), (5, 4)]⟩)
        (.split 365525875
          (.one ⟨254205875, 406826784, 13, [(11, 2), (7, 5), (5, 3)]⟩)
          (.one ⟨365525875, 543553920, 15, [(13, 3), (11, 3), (5, 3)]⟩)))
      (.split 2274169625
        (.split 1132371625
          (.one ⟨646953125, 1018649736, 15, [(13, 2), (7, 2), (5, 7)]⟩)
          (.one ⟨1132371625, 1798617600, 13, [(11, 1), (7, 7), (5, 3)]⟩))
        (.split 3522990625
          (.one ⟨2274169625, 3576664728, 15, [(13, 5), (7, 2), (5, 3)]⟩)
          (.one ⟨3522990625, 5535770688, 13, [(11, 5), (7, 1), (5, 5)]⟩))))

def seedGroup25 : SeedTree :=
  .split 6015625
    (.split 2282665
      (.split 398125
        (.one ⟨104125, 160056, 19, [(17, 1), (7, 2), (5, 3)]⟩)
        (.split 2028845
          (.one ⟨398125, 623238, 15, [(13, 1), (7, 2), (5, 4)]⟩)
          (.one ⟨2028845, 3075498, 15, [(13, 2), (7, 4), (5, 1)]⟩)))
      (.split 2556125
        (.one ⟨2282665, 3513600, 13, [(11, 3), (7, 3), (5, 1)]⟩)
        (.split 5462275
          (.one ⟨2556125, 3796884, 15, [(13, 2), (11, 2), (5, 3)]⟩)
          (.one ⟨5462275, 8509872, 15, [(13, 1), (7, 5), (5, 2)]⟩))))
    (.split 702934375
      (.split 44253125
        (.one ⟨6015625, 9374976, 13, [(11, 1), (7, 1), (5, 7)]⟩)
        (.split 79893275
          (.one ⟨44253125, 68351094, 19, [(17, 2), (7, 2), (5, 5)]⟩)
          (.one ⟨79893275, 127120584, 13, [(11, 3), (7, 4), (5, 2)]⟩)))
      (.split 1654296875
        (.split 1052734375
          (.one ⟨702934375, 1046464272, 15, [(13, 2), (11, 3), (5, 5)]⟩)
          (.one ⟨1052734375, 1669921704, 13, [(11, 1), (7, 2), (5, 9)]⟩))
        (.split 2241903125
          (.one ⟨1654296875, 2597655984, 13, [(11, 2), (7, 1), (5, 9)]⟩)
          (.one ⟨2241903125, 3585649410, 13, [(11, 4), (7, 2), (5, 5)]⟩))))

def seedGroup26 : SeedTree :=
  .split 57066625
    (.split 4621925
      (.split 739375
        (.one ⟨3185, 4788, 15, [(13, 1), (7, 2), (5, 1)]⟩)
        (.split 3587045
          (.one ⟨739375, 1143384, 15, [(13, 2), (7, 1), (5, 4)]⟩)
          (.one ⟨3587045, 5507910, 13, [(11, 4), (7, 2), (5, 1)]⟩)))
      (.split 4998175
        (.one ⟨4621925, 7294176, 13, [(11, 1), (7, 5), (5, 2)]⟩)
        (.split 7109375
          (.one ⟨4998175, 7673368, 15, [(13, 4), (7, 1), (5, 2)]⟩)
          (.one ⟨7109375, 10937472, 15, [(13, 1), (7, 1), (5, 7)]⟩))))
    (.split 3038227115
      (.split 727890625
        (.one ⟨57066625, 91353600, 13, [(11, 3), (7, 3), (5, 3)]⟩)
        (.split 1271029375
          (.one ⟨727890625, 1143747072, 13, [(11, 3), (7, 1), (5, 7)]⟩)
          (.one ⟨1271029375, 2036741784, 13, [(11, 2), (7, 5), (5, 4)]⟩)))
      (.split 4044184375
        (.split 3410254925
          (.one ⟨3038227115, 4676920800, 13, [(11, 6), (7, 3), (5, 1)]⟩)
          (.one ⟨3410254925, 5316100224, 13, [(11, 7), (7, 1), (5, 2)]⟩))
        (.split 6355146875
          (.one ⟨4044184375, 6433510104, 13, [(11, 1), (7, 6), (5, 5)]⟩)
          (.one ⟨6355146875, 10186316784, 13, [(11, 2), (7, 5), (5, 5)]⟩))))

def seedGroup27 : SeedTree :=
  .split 32353475
    (.split 1684375
      (.split 557375
        (.one ⟨76895, 114240, 15, [(13, 3), (7, 1), (5, 1)]⟩)
        (.split 780325
          (.one ⟨557375, 873600, 15, [(13, 1), (7, 3), (5, 3)]⟩)
          (.one ⟨780325, 1215634, 15, [(13, 1), (7, 4), (5, 2)]⟩)))
      (.split 3705625
        (.one ⟨1684375, 2671704, 13, [(11, 1), (7, 2), (5, 5)]⟩)
        (.split 26374985
          (.one ⟨3705625, 5920761, 13, [(11, 2), (7, 2), (5, 4)]⟩)
          (.one ⟨26374985, 39998280, 15, [(13, 3), (7, 4), (5, 1)]⟩))))
    (.split 648484375
      (.split 174936125
        (.one ⟨32353475, 51059604, 13, [(11, 1), (7, 6), (5, 2)]⟩)
        (.split 181575625
          (.one ⟨174936125, 275127372, 15, [(13, 4), (7, 2), (5, 3)]⟩)
          (.one ⟨181575625, 290948273, 13, [(11, 2), (7, 4), (5, 4)]⟩)))
      (.split 3487704605
        (.split 1546455625
          (.one ⟨648484375, 1039049200, 13, [(11, 2), (7, 3), (5, 6)]⟩)
          (.one ⟨1546455625, 2301774915, 15, [(13, 2), (11, 4), (5, 4)]⟩))
        (.split 4932186875
          (.one ⟨3487704605, 5367029598, 13, [(11, 2), (7, 8), (5, 1)]⟩)
          (.one ⟨4932186875, 7886453652, 13, [(11, 5), (7, 2), (5, 4)]⟩))))

def seedGroup28 : SeedTree :=
  .split 310023175
    (.split 6470695
      (.split 29645
        (.one ⟨29575, 45384, 15, [(13, 2), (7, 1), (5, 2)]⟩)
        (.split 1449175
          (.one ⟨29645, 45486, 13, [(11, 2), (7, 2), (5, 1)]⟩)
          (.one ⟨1449175, 2269200, 15, [(13, 2), (7, 3), (5, 2)]⟩)))
      (.split 66171875
        (.one ⟨6470695, 9882504, 13, [(11, 1), (7, 6), (5, 1)]⟩)
        (.split 177734375
          (.one ⟨66171875, 103905984, 13, [(11, 2), (7, 1), (5, 7)]⟩)
          (.one ⟨177734375, 273437472, 15, [(13, 1), (7, 1), (5, 9)]⟩))))
    (.split 1230356435
      (.split 324881375
        (.one ⟨310023175, 483281816, 13, [(11, 6), (7, 1), (5, 2)]⟩)
        (.split 627732875
          (.one ⟨324881375, 501988032, 15, [(13, 5), (7, 1), (5, 3)]⟩)
          (.one ⟨627732875, 1004952000, 13, [(11, 4), (7, 3), (5, 3)]⟩)))
      (.split 2491217575
        (.split 1601359375
          (.one ⟨1230356435, 1894721040, 13, [(11, 4), (7, 5), (5, 1)]⟩)
          (.one ⟨1601359375, 2516374040, 13, [(11, 4), (7, 1), (5, 6)]⟩))
        (.split 5095234375
          (.one ⟨2491217575, 3961378400, 13, [(11, 2), (7, 7), (5, 2)]⟩)
          (.one ⟨5095234375, 8149197888, 13, [(11, 3), (7, 2), (5, 7)]⟩))))

def seedGroup29 : SeedTree :=
  .split 13234375
    (.split 2562175
      (.split 79625
        (.one ⟨2275, 3472, 15, [(13, 1), (7, 1), (5, 2)]⟩)
        (.split 529375
          (.one ⟨79625, 124488, 15, [(13, 1), (7, 2), (5, 3)]⟩)
          (.one ⟨529375, 830984, 13, [(11, 2), (7, 1), (5, 4)]⟩)))
      (.split 3767855
        (.one ⟨2562175, 3994040, 13, [(11, 4), (7, 1), (5, 2)]⟩)
        (.split 7263025
          (.one ⟨3767855, 5712000, 15, [(13, 3), (7, 3), (5, 1)]⟩)
          (.one ⟨7263025, 11548523, 13, [(11, 2), (7, 4), (5, 2)]⟩))))
    (.split 309771875
      (.split 131874925
        (.one ⟨13234375, 20780984, 13, [(11, 2), (7, 1), (5, 6)]⟩)
        (.split 244910575
          (.one ⟨131874925, 206657780, 15, [(13, 3), (7, 4), (5, 2)]⟩)
          (.one ⟨244910575, 383668400, 15, [(13, 4), (7, 3), (5, 2)]⟩)))
      (.split 1624406875
        (.split 905734375
          (.one ⟨309771875, 479656800, 19, [(17, 2), (7, 3), (5, 5)]⟩)
          (.one ⟨905734375, 1429669200, 15, [(13, 2), (7, 3), (5, 6)]⟩))
        (.split 3914770475
          (.one ⟨1624406875, 2513158032, 15, [(13, 5), (7, 1), (5, 4)]⟩)
          (.one ⟨3914770475, 6229271688, 13, [(11, 3), (7, 6), (5, 2)]⟩))))

def seedGroup30 : SeedTree :=
  .split 624771875
    (.split 8152375
      (.split 1035125
        (.one ⟨284375, 437472, 15, [(13, 1), (7, 1), (5, 5)]⟩)
        (.split 2646875
          (.one ⟨1035125, 1627236, 15, [(13, 2), (7, 2), (5, 3)]⟩)
          (.one ⟨2646875, 4155984, 13, [(11, 2), (7, 1), (5, 5)]⟩)))
      (.split 23109625
        (.one ⟨8152375, 13017888, 13, [(11, 3), (7, 2), (5, 3)]⟩)
        (.split 64054375
          (.one ⟨23109625, 36706176, 13, [(11, 1), (7, 5), (5, 3)]⟩)
          (.one ⟨64054375, 100624040, 13, [(11, 4), (7, 1), (5, 4)]⟩))))
    (.split 874680625
      (.split 782954095
        (.one ⟨624771875, 966844368, 15, [(13, 4), (7, 1), (5, 5)]⟩)
        (.split 808836875
          (.one ⟨782954095, 1205665488, 13, [(11, 3), (7, 6), (5, 1)]⟩)
          (.one ⟨808836875, 1286372604, 13, [(11, 1), (7, 6), (5, 4)]⟩)))
      (.split 2888703125
        (.split 1201484375
          (.one ⟨874680625, 1377400497, 15, [(13, 4), (7, 2), (5, 4)]⟩)
          (.one ⟨1201484375, 1859370240, 15, [(13, 3), (7, 1), (5, 7)]⟩))
        (.split 5661858125
          (.one ⟨2888703125, 4595566176, 13, [(11, 1), (7, 5), (5, 6)]⟩)
          (.one ⟨5661858125, 9004617600, 13, [(11, 1), (7, 7), (5, 4)]⟩))))

def seedGroup31 : SeedTree :=
  .split 48982115
    (.split 9611875
      (.split 22295
        (.one ⟨4235, 6384, 13, [(11, 2), (7, 1), (5, 1)]⟩)
        (.split 8421875
          (.one ⟨22295, 33600, 15, [(13, 1), (7, 3), (5, 1)]⟩)
          (.one ⟨8421875, 13359204, 13, [(11, 1), (7, 2), (5, 6)]⟩)))
      (.split 12995255
        (.one ⟨9611875, 14870240, 15, [(13, 3), (7, 1), (5, 4)]⟩)
        (.split 15978655
          (.one ⟨12995255, 19307232, 15, [(13, 5), (7, 1), (5, 1)]⟩)
          (.one ⟨15978655, 24603984, 13, [(11, 3), (7, 4), (5, 1)]⟩))))
    (.split 487703125
      (.split 129696875
        (.one ⟨48982115, 74258400, 15, [(13, 4), (7, 3), (5, 1)]⟩)
        (.split 197287475
          (.one ⟨129696875, 207799200, 13, [(11, 2), (7, 3), (5, 5)]⟩)
          (.one ⟨197287475, 313034652, 13, [(11, 5), (7, 2), (5, 2)]⟩)))
      (.split 1873560325
        (.split 1292374265
          (.one ⟨487703125, 765888634, 15, [(13, 1), (7, 4), (5, 6)]⟩)
          (.one ⟨1292374265, 1960029960, 15, [(13, 3), (7, 6), (5, 1)]⟩))
        (.split 2316015625
          (.one ⟨1873560325, 2918910834, 15, [(13, 1), (7, 8), (5, 2)]⟩)
          (.one ⟨2316015625, 3701658261, 13, [(11, 2), (7, 2), (5, 8)]⟩))))

def certifiedSeeds : List SeedTree :=
  [seedGroup00, seedGroup01, seedGroup02, seedGroup03, seedGroup04, seedGroup05, seedGroup06,
   seedGroup07, seedGroup08, seedGroup09, seedGroup10, seedGroup11, seedGroup12, seedGroup13,
   seedGroup14, seedGroup15, seedGroup16, seedGroup17, seedGroup18, seedGroup19, seedGroup20,
   seedGroup21, seedGroup22, seedGroup23, seedGroup24, seedGroup25, seedGroup26, seedGroup27,
   seedGroup28, seedGroup29, seedGroup30, seedGroup31]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedPrimeTable : primeChain 5 primeTable = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedFrontier :
    certifyPrefix certifiedSeeds 11 5 primeTable 1 1 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge00 : seedGroup00.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge01 : seedGroup01.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge02 : seedGroup02.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge03 : seedGroup03.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge04 : seedGroup04.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge05 : seedGroup05.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge06 : seedGroup06.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge07 : seedGroup07.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge08 : seedGroup08.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge09 : seedGroup09.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge10 : seedGroup10.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge11 : seedGroup11.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge12 : seedGroup12.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge13 : seedGroup13.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge14 : seedGroup14.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge15 : seedGroup15.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge16 : seedGroup16.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge17 : seedGroup17.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge18 : seedGroup18.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge19 : seedGroup19.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge20 : seedGroup20.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge21 : seedGroup21.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge22 : seedGroup22.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge23 : seedGroup23.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge24 : seedGroup24.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge25 : seedGroup25.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge26 : seedGroup26.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge27 : seedGroup27.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge28 : seedGroup28.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge29 : seedGroup29.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge30 : seedGroup30.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge31 : seedGroup31.rows.all verifiesSeedLarge = true :=
  by decide +kernel

theorem checkedLarge (row : Seed) (hrow : row ∈ certifiedSeeds.flatMap SeedTree.rows) :
    verifiesSeedLarge row = true := by
  obtain ⟨tree, htree, hr⟩ := List.mem_flatMap.mp hrow
  have h : certifiedSeeds.all (fun t ↦ t.rows.all verifiesSeedLarge) = true := by
    simp only [certifiedSeeds, List.all_cons, List.all_nil, Bool.true_and,
      checkedLarge00, checkedLarge01, checkedLarge02, checkedLarge03, checkedLarge04, checkedLarge05, checkedLarge06,
   checkedLarge07, checkedLarge08, checkedLarge09, checkedLarge10, checkedLarge11, checkedLarge12, checkedLarge13,
   checkedLarge14, checkedLarge15, checkedLarge16, checkedLarge17, checkedLarge18, checkedLarge19, checkedLarge20,
   checkedLarge21, checkedLarge22, checkedLarge23, checkedLarge24, checkedLarge25, checkedLarge26, checkedLarge27,
   checkedLarge28, checkedLarge29, checkedLarge30, checkedLarge31]
  exact List.all_eq_true.mp (List.all_eq_true.mp h tree htree) row hr

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall00 : seedGroup00.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall01 : seedGroup01.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall02 : seedGroup02.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall03 : seedGroup03.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall04 : seedGroup04.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall05 : seedGroup05.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall06 : seedGroup06.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall07 : seedGroup07.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall08 : seedGroup08.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall09 : seedGroup09.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall10 : seedGroup10.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall11 : seedGroup11.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall12 : seedGroup12.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall13 : seedGroup13.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall14 : seedGroup14.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall15 : seedGroup15.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall16 : seedGroup16.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall17 : seedGroup17.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall18 : seedGroup18.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall19 : seedGroup19.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall20 : seedGroup20.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall21 : seedGroup21.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall22 : seedGroup22.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall23 : seedGroup23.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall24 : seedGroup24.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall25 : seedGroup25.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall26 : seedGroup26.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall27 : seedGroup27.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall28 : seedGroup28.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall29 : seedGroup29.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall30 : seedGroup30.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall31 : seedGroup31.rows.all verifiesSeedSmall = true :=
  by decide +kernel

theorem checkedSmall (row : Seed) (hrow : row ∈ certifiedSeeds.flatMap SeedTree.rows) :
    verifiesSeedSmall row = true := by
  obtain ⟨tree, htree, hr⟩ := List.mem_flatMap.mp hrow
  have h : certifiedSeeds.all (fun t ↦ t.rows.all verifiesSeedSmall) = true := by
    simp only [certifiedSeeds, List.all_cons, List.all_nil, Bool.true_and,
      checkedSmall00, checkedSmall01, checkedSmall02, checkedSmall03, checkedSmall04, checkedSmall05, checkedSmall06,
   checkedSmall07, checkedSmall08, checkedSmall09, checkedSmall10, checkedSmall11, checkedSmall12, checkedSmall13,
   checkedSmall14, checkedSmall15, checkedSmall16, checkedSmall17, checkedSmall18, checkedSmall19, checkedSmall20,
   checkedSmall21, checkedSmall22, checkedSmall23, checkedSmall24, checkedSmall25, checkedSmall26, checkedSmall27,
   checkedSmall28, checkedSmall29, checkedSmall30, checkedSmall31]
  exact List.all_eq_true.mp (List.all_eq_true.mp h tree htree) row hr

end OddWeirdEleven

lemma step_H3 : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OddWeirdEleven.main_proof OddWeirdEleven.checkedFrontier OddWeirdEleven.checkedSmall
    OddWeirdEleven.checkedLarge OddWeirdEleven.checkedPrimeTable


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1.H3 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1.main step_H1 step_H2 step_H3
