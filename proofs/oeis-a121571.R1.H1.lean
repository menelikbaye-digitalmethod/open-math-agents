import OMAReductions.R_oeis_a121571_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

-- Credit: @maaaakks
-- The Noe boundary is absent from the sums of fourth powers of distinct primes.
-- The finite cases have 6, 71 or 87 primes above 5.

open Finset
open scoped BigOperators

namespace A121571H1

def small : Finset ℕ := {2, 3, 5}
def target : ℕ := 340250525752
def total (s : Finset ℕ) : ℕ := ∑ p ∈ s, p ^ 4

def trial (p : ℕ) : Bool :=
  (List.range 28).all (fun d => decide (d < 2 ∨ p ≤ d ∨ ¬ d ∣ p))

def admissible (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => 5 < p ∧ trial p = true)

theorem prime_passes_trial {p : ℕ} (hp : p.Prime) : trial p = true := by
  apply List.all_eq_true.mpr
  intro d _
  apply decide_eq_true
  by_cases hd : d < 2
  · exact Or.inl hd
  by_cases hdp : p ≤ d
  · exact Or.inr (Or.inl hdp)
  exact Or.inr (Or.inr fun h => hdp (le_of_eq
    ((Nat.dvd_prime_two_le hp (by omega)).mp h).symm))

theorem admissible_of_prime {p N : ℕ} (hsmall : 5 < p) (hbelow : p < N)
    (hprime : p.Prime) : p ∈ admissible N :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbelow, hsmall, prime_passes_trial hprime⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem admissible_counts :
    (admissible 764).card = 132 ∧ (admissible 300).card = 59 ∧
      (admissible 400).card = 75 := by decide

theorem special_prime_gt_five {p : ℕ} (hp : p.Prime) (hn : p ∉ small) : 5 < p := by
  have hlo := hp.two_le
  by_contra hnot
  have hhi : p ≤ 5 := Nat.le_of_not_gt hnot
  have cases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact hn (by decide)
  · exact hn (by decide)
  · exact (by decide : ¬ Nat.Prime 4) hp
  · exact hn (by decide)

set_option maxRecDepth 20000 in
theorem fourth_mod_240_aux :
    ∀ r : Fin 240, (¬ 2 ∣ (r : ℕ)) → (¬ 3 ∣ (r : ℕ)) → (¬ 5 ∣ (r : ℕ)) →
      ((r : ℕ) ^ 4) % 240 = 1 := by decide

theorem fourth_mod_240 {p : ℕ} (hp : p.Prime) (hlo : 5 < p) :
    p ^ 4 ≡ 1 [MOD 240] := by
  have h2 : ¬ 2 ∣ p := fun h => by have := (Nat.dvd_prime_two_le hp (by decide)).mp h; omega
  have h3 : ¬ 3 ∣ p := fun h => by have := (Nat.dvd_prime_two_le hp (by decide)).mp h; omega
  have h5 : ¬ 5 ∣ p := fun h => by have := (Nat.dvd_prime_two_le hp (by decide)).mp h; omega
  have hm := (Nat.mod_modEq p 240).symm.pow 4
  exact hm.trans (fourth_mod_240_aux ⟨p % 240, Nat.mod_lt _ (by decide)⟩
    (fun h => h2 ((Nat.dvd_mod_iff (by decide : 2 ∣ 240)).1 h))
    (fun h => h3 ((Nat.dvd_mod_iff (by decide : 3 ∣ 240)).1 h))
    (fun h => h5 ((Nat.dvd_mod_iff (by decide : 5 ∣ 240)).1 h)))

theorem total_mod_card (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime ∧ 5 < p) :
    total s ≡ s.card [MOD 240] := by
  induction s using Finset.induction_on with
  | empty => simp [total, Nat.ModEq]
  | @insert p s hpnot ih =>
    have hp' := hp p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime ∧ 5 < q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    simp only [total, Finset.sum_insert hpnot, Finset.card_insert_of_notMem hpnot]
    simpa [total, Nat.add_comm] using (fourth_mod_240 hp'.1 hp'.2).add (ih hs)

theorem small_total (s : Finset ℕ) :
    total (s ∩ small) =
      (if 2 ∈ s then 16 else 0) + (if 3 ∈ s then 81 else 0) +
        (if 5 ∈ s then 625 else 0) := by
  have heq : s ∩ small = small.filter (fun p => p ∈ s) := by
    ext p
    simp [and_comm]
  rw [total, heq, Finset.sum_filter]
  rw [small, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [add_assoc]

theorem prime_bound_of_total {s : Finset ℕ} (hsum : total s = target) {p : ℕ}
    (hp : p ∈ s) : p < 764 := by
  have hpow : p ^ 4 ≤ target := by
    rw [← hsum]
    exact Finset.single_le_sum (fun q _ => Nat.zero_le (q ^ 4)) hp
  by_contra! h
  have hh : 764 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left h 4
  simp only [target] at hpow
  norm_num at hh
  omega

theorem cardinality_reduction {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime)
    (hsum : total s = target) :
    ((s \ small).card = 6 ∧ total (s \ small) = 340250525046) ∨
    ((s \ small).card = 71 ∧ total (s \ small) = 340250525111) ∨
    ((s \ small).card = 87 ∧ total (s \ small) = 340250525127) := by
  have hmem : ∀ p ∈ s \ small, p.Prime ∧ 5 < p := by
    intro p h
    obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp h
    exact ⟨hp p hs, special_prime_gt_five (hp p hs) hn⟩
  have hsub : s \ small ⊆ admissible 764 := by
    intro p h
    exact admissible_of_prime (hmem p h).2 (prime_bound_of_total hsum (Finset.mem_sdiff.mp h).1)
      (hmem p h).1
  have hc : (s \ small).card ≤ 132 :=
    (Finset.card_le_card hsub).trans_eq admissible_counts.1
  have hin : total (s ∩ small) + total (s \ small) = target := by
    rw [← hsum]
    exact Finset.sum_inter_add_sum_sdiff s small (fun p => p ^ 4)
  have hcong := total_mod_card (s \ small) hmem
  have hlt : (s \ small).card < 240 := by omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hcong
  rw [small_total] at hin
  by_cases h2 : 2 ∈ s <;> by_cases h3 : 3 ∈ s <;> by_cases h5 : 5 ∈ s <;>
    simp only [h2, h3, h5, if_true, if_false, target] at hin <;> omega

theorem count_above {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime ∧ 5 < p)
    (N K : ℕ) (hK : (admissible N).card = K) :
    s.card ≤ K + (s.filter (fun p => N ≤ p)).card := by
  have hsub : s.filter (fun p => p < N) ⊆ admissible N := by
    intro p hp'
    obtain ⟨hps, hpl⟩ := Finset.mem_filter.mp hp'
    exact admissible_of_prime (hp p hps).2 hpl (hp p hps).1
  have hle := Finset.card_le_card hsub
  have heq := Finset.card_filter_add_card_filter_not (s := s) (fun p => p < N)
  simp only [not_lt] at heq
  omega

theorem not_87 {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime ∧ 5 < p)
    (hc : s.card = 87) : total s ≠ 340250525127 := by
  have h300 := count_above hp 300 59 admissible_counts.2.1
  have h400 := count_above hp 400 75 admissible_counts.2.2
  have hlow : 436800000000 ≤ total s := by
    calc
      _ ≤ (s.filter (fun p => 300 ≤ p)).card * 8100000000 +
          (s.filter (fun p => 400 ≤ p)).card * 17500000000 := by omega
      _ = ∑ p ∈ s, ((if 300 ≤ p then 8100000000 else 0) +
            (if 400 ≤ p then 17500000000 else 0)) := by
          simp [Finset.sum_add_distrib, Finset.sum_ite]
      _ ≤ _ := by
          unfold total
          apply Finset.sum_le_sum
          intro p _
          split_ifs with h h' h'
          · exact Nat.pow_le_pow_left h' 4
          · exact Nat.pow_le_pow_left h 4
          · omega
          · exact Nat.zero_le _
  omega

theorem remaining_cases {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime)
    (hsum : total s = target) :
    ((s \ small).card = 6 ∧ total (s \ small) = 340250525046) ∨
    ((s \ small).card = 71 ∧ total (s \ small) = 340250525111) := by
  rcases cardinality_reduction hp hsum with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · have ha : ∀ p ∈ s \ small, p.Prime ∧ 5 < p := by
      intro p hp'
      obtain ⟨hps, hpn⟩ := Finset.mem_sdiff.mp hp'
      exact ⟨hp p hps, special_prime_gt_five (hp p hps) hpn⟩
    exact False.elim (not_87 ha h.1 h.2)

def normWeight (p : ℕ) : ℕ := (p ^ 4 - 1) / 240

theorem normWeight_mono : Monotone normWeight := by
  intro p q h
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_left h 4) 1)

theorem weight_identity {p : ℕ} (hp : p.Prime) (hlo : 5 < p) :
    p ^ 4 = 240 * normWeight p + 1 := by
  have hmod := fourth_mod_240 hp hlo
  change p ^ 4 % 240 = 1 at hmod
  unfold normWeight
  omega

theorem total_eq_norm (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime ∧ 5 < p) :
    total s = 240 * (∑ p ∈ s, normWeight p) + s.card := by
  unfold total
  calc
    ∑ p ∈ s, p ^ 4 = ∑ p ∈ s, (240 * normWeight p + 1) := by
      apply Finset.sum_congr rfl
      intro p h
      exact weight_identity (hp p h).1 (hp p h).2
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]

def baseline : Finset ℕ := admissible 374

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem baseline_check : baseline.card = 71 ∧
    (∑ p ∈ baseline, normWeight p) = 1021192007 ∧ normWeight 373 = 80653661 := by decide

theorem normalize_71 {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime ∧ 5 < p)
    (hc : s.card = 71) (htot : total s = 340250525111) :
    (baseline \ s).card = (s \ baseline).card ∧
    (∑ p ∈ baseline \ s, (normWeight 373 - normWeight p)) +
      (∑ p ∈ s \ baseline, (normWeight p - normWeight 373)) = 396518514 := by
  have cardB := Finset.card_inter_add_card_sdiff baseline s
  have cardS := Finset.card_inter_add_card_sdiff s baseline
  rw [Finset.inter_comm s baseline, hc] at cardS
  rw [baseline_check.1] at cardB
  have hcard : (baseline \ s).card = (s \ baseline).card := by omega
  refine ⟨hcard, ?_⟩
  have hnorm := total_eq_norm s hp
  rw [htot, hc] at hnorm
  have sumS := Finset.sum_inter_add_sum_sdiff s baseline normWeight
  have sumB := Finset.sum_inter_add_sum_sdiff baseline s normWeight
  rw [Finset.inter_comm s baseline] at sumS
  rw [baseline_check.2.1] at sumB
  have hloss :
      (∑ p ∈ baseline \ s, (normWeight 373 - normWeight p)) +
        (∑ p ∈ baseline \ s, normWeight p) =
          (baseline \ s).card * normWeight 373 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _p ∈ baseline \ s, normWeight 373 := by
        apply Finset.sum_congr rfl
        intro p h
        have hb := (Finset.mem_sdiff.mp h).1
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        exact Nat.sub_add_cancel (normWeight_mono (by omega))
      _ = _ := by simp
  have hgain :
      (∑ p ∈ s \ baseline, (normWeight p - normWeight 373)) +
        (s \ baseline).card * normWeight 373 =
          ∑ p ∈ s \ baseline, normWeight p := by
    have heq : ((s \ baseline).card * normWeight 373) =
        ∑ _p ∈ s \ baseline, normWeight 373 := by simp
    rw [heq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p h
    obtain ⟨hs, hb⟩ := Finset.mem_sdiff.mp h
    have hnot : ¬ p < 374 :=
      fun hlt => hb (admissible_of_prime (hp p hs).2 hlt (hp p hs).1)
    exact Nat.sub_add_cancel (normWeight_mono (by omega))
  rw [hcard] at hloss
  omega

theorem sum_smallest_of_cutoff (L S : Finset ℕ) (w : ℕ → ℕ) (c : ℕ)
    (hc : L.card ≤ S.card) (hl : ∀ p ∈ L, w p ≤ c)
    (hs : ∀ p ∈ S \ L, c ≤ w p) :
    (∑ p ∈ L, w p) ≤ ∑ p ∈ S, w p := by
  have hcl := Finset.card_inter_add_card_sdiff L S
  have hcs := Finset.card_inter_add_card_sdiff S L
  rw [Finset.inter_comm S L] at hcs
  have hcard : (L \ S).card ≤ (S \ L).card := by omega
  have hsum : (∑ p ∈ L \ S, w p) ≤ ∑ p ∈ S \ L, w p := by
    calc
      _ ≤ ∑ _p ∈ L \ S, c :=
        Finset.sum_le_sum fun p hp => hl p (Finset.mem_sdiff.mp hp).1
      _ ≤ ∑ _p ∈ S \ L, c := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact Nat.mul_le_mul_right c hcard
      _ ≤ _ := Finset.sum_le_sum hs
  have hsl := Finset.sum_inter_add_sum_sdiff L S w
  have hss := Finset.sum_inter_add_sum_sdiff S L w
  rw [Finset.inter_comm S L] at hss
  omega

def nearLoss : Finset ℕ := baseline.filter (fun p => 317 ≤ p)
def nearGain : Finset ℕ := admissible 432 \ baseline

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem near_sets_check : nearLoss.card = 9 ∧ nearGain.card = 9 ∧
    (∑ p ∈ nearLoss, (normWeight 373 - normWeight p)) = 167678362 ∧
    (∑ p ∈ nearGain, (normWeight p - normWeight 373)) = 276084226 := by decide

theorem swaps_71_le_eight {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime ∧ 5 < p)
    (hc : s.card = 71) (htot : total s = 340250525111) :
    (s \ baseline).card ≤ 8 := by
  obtain ⟨hcop, hsum⟩ := normalize_71 hp hc htot
  by_contra! h
  have hd : nearLoss.card ≤ (baseline \ s).card := by
    rw [near_sets_check.1]
    omega
  have he : nearGain.card ≤ (s \ baseline).card := by
    rw [near_sets_check.2.1]
    omega
  have hlo := sum_smallest_of_cutoff nearLoss (baseline \ s)
    (fun p => normWeight 373 - normWeight p) (normWeight 373 - normWeight 317)
    hd (by
      intro p hps
      exact Nat.sub_le_sub_left (normWeight_mono (Finset.mem_filter.mp hps).2) _) (by
      intro p hps
      obtain ⟨hps, hn⟩ := Finset.mem_sdiff.mp hps
      have hlt : p ≤ 317 := by
        by_contra! hgt
        exact hn (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hps).1, hgt.le⟩)
      exact Nat.sub_le_sub_left (normWeight_mono hlt) _)
  have hhi := sum_smallest_of_cutoff nearGain (s \ baseline)
    (fun p => normWeight p - normWeight 373) (normWeight 431 - normWeight 373)
    he (by
      intro p hps
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hps).1).1
      exact Nat.sub_le_sub_right (normWeight_mono (by omega)) _) (by
      intro p hps
      obtain ⟨hps, hn⟩ := Finset.mem_sdiff.mp hps
      obtain ⟨hm, hb⟩ := Finset.mem_sdiff.mp hps
      have hlt : 431 ≤ p := by
        by_contra! hgt
        exact hn (Finset.mem_sdiff.mpr ⟨admissible_of_prime (hp p hm).2
          (by omega) (hp p hm).1, hb⟩)
      exact Nat.sub_le_sub_right (normWeight_mono hlt) _)
  rw [near_sets_check.2.2.1] at hlo
  rw [near_sets_check.2.2.2] at hhi
  omega

set_option maxRecDepth 20000 in
theorem cutoff_gap : ∀ n : Fin 9, trial (578 + (n : ℕ)) = false := by decide

theorem prime_71_le_577 {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime ∧ 5 < p)
    (hc : s.card = 71) (htot : total s = 340250525111) {p : ℕ} (hpS : p ∈ s) :
    p ≤ 577 := by
  obtain ⟨_, hsum⟩ := normalize_71 hp hc htot
  by_contra! h
  have hpLarge : 587 ≤ p := by
    by_contra! h'
    have hsub : p - 578 < 9 := by omega
    have htrial := cutoff_gap ⟨p - 578, hsub⟩
    have heq : 578 + (p - 578) = p := by omega
    change trial (578 + (p - 578)) = false at htrial
    rw [heq, prime_passes_trial (hp p hpS).1] at htrial
    nomatch htrial
  have hpBase : p ∉ baseline := by
    intro hh
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
    omega
  have hpDiff : p ∈ s \ baseline := Finset.mem_sdiff.mpr ⟨hpS, hpBase⟩
  have hterm : normWeight p - normWeight 373 ≤
      ∑ x ∈ s \ baseline, (normWeight x - normWeight 373) :=
    Finset.single_le_sum (fun x _ => Nat.zero_le (normWeight x - normWeight 373)) hpDiff
  have hmono := Nat.sub_le_sub_right (normWeight_mono hpLarge) (normWeight 373)
  have hminimum : 396518514 < normWeight 587 - normWeight 373 := by decide
  omega

end A121571H1

open scoped List

namespace A121571Search

/-- The initial segment of a sorted list is a lower bound for any equal-length sublist. -/
theorem take_sum_le_of_sublist {xs ys : List ℕ} (hx : xs.Pairwise (· ≤ ·))
    (hsub : ys <+ xs) : (xs.take ys.length).sum ≤ ys.sum := by
  induction hsub with
  | slnil => simp
  | @cons l₁ l₂ a hsub ih =>
    have hpair := List.pairwise_cons.mp hx
    have htake : ((a :: l₂).take l₁.length).sum ≤ (l₂.take l₁.length).sum := by
      cases l₁ with
      | nil => simp
      | cons y rest =>
        have hlen : rest.length < l₂.length := by
          have hh := hsub.length_le
          simp only [List.length_cons] at hh
          omega
        have ha := hpair.1 _ (List.getElem_mem hlen)
        rw [List.length_cons, List.take_succ_eq_append_getElem hlen]
        simp only [List.take_succ_cons, List.sum_cons, List.sum_append, List.sum_nil, add_zero]
        omega
    exact htake.trans (ih hpair.2)
  | @cons_cons l₁ l₂ a hsub ih =>
    simp only [List.length_cons, List.take_succ_cons, List.sum_cons]
    exact Nat.add_le_add_left (ih (List.pairwise_cons.mp hx).2) _

/-- A finite branch-and-bound checker over the sorted search list. -/
def checkAbsent (allowed : ℕ → Bool) : List ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, _, current => !allowed current
  | [], _ + 1, _, _ => true
  | a :: xs, k+1, limit, current =>
    if limit < ((a :: xs).take (k+1)).sum then true
    else checkAbsent allowed xs (k+1) limit current &&
      (if limit < a then true else checkAbsent allowed xs k (limit - a) (current + a))

theorem checkAbsent_sound {allowed : ℕ → Bool} {xs ys : List ℕ}
    {k limit current : ℕ} (hx : xs.Pairwise (· ≤ ·))
    (hsub : ys <+ xs) (hlen : ys.length = k) (hc : ys.sum ≤ limit)
    (hcheck : checkAbsent allowed xs k limit current = true) :
    allowed (current + ys.sum) = false := by
  induction xs generalizing ys k limit current with
  | nil =>
    have h := hsub.length_le
    have hys : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst ys
    have hk : k = 0 := hlen.symm
    subst k
    simpa [checkAbsent] using hcheck
  | cons a xs ih =>
    have hpair := List.pairwise_cons.mp hx
    cases k with
    | zero =>
      have hys : ys = [] := List.eq_nil_of_length_eq_zero hlen
      subst ys
      simpa [checkAbsent] using hcheck
    | succ k =>
      have hmin : ((a :: xs).take (k+1)).sum ≤ limit := by
        rw [← hlen]
        exact (take_sum_le_of_sublist hx hsub).trans hc
      simp only [checkAbsent, if_neg (Nat.not_lt_of_ge hmin), Bool.and_eq_true] at hcheck
      rcases List.sublist_cons_iff.mp hsub with hskip | ⟨ys', rfl, htake⟩
      · exact ih hpair.2 hskip hlen hc hcheck.1
      · simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.sum_cons] at hc
        have hl : a ≤ limit := by omega
        have hs : ys'.sum ≤ limit - a := by omega
        have htail : checkAbsent allowed xs k (limit-a) (current+a) = true := by
          simpa only [if_neg (Nat.not_lt_of_ge hl)] using hcheck.2
        rw [List.sum_cons, ← Nat.add_assoc]
        exact ih hpair.2 htake hlen hs htail

/-- Validate both sides against one common Boolean lookup, independently of its implementation. -/
theorem no_complementary_pair {lookup : ℕ → Bool} {D E d e : List ℕ}
    {r limitD limitE target : ℕ} (hD : D.Pairwise (· ≤ ·)) (hE : E.Pairwise (· ≤ ·))
    (sd : d <+ D) (se : e <+ E) (ld : d.length = r) (le : e.length = r)
    (cd : d.sum ≤ limitD) (ce : e.sum ≤ limitE)
    (lookupD : checkAbsent lookup D r limitD 0 = true)
    (lookupE : checkAbsent (fun x => ! lookup (target - x)) E r limitE 0 = true) :
    d.sum + e.sum ≠ target := by
  intro h
  have dFalse : lookup d.sum = false := by
    simpa only [Nat.zero_add] using checkAbsent_sound hD sd ld cd lookupD
  have eTrue : (!lookup (target - e.sum)) = false := by
    simpa only [Nat.zero_add] using checkAbsent_sound hE se le ce lookupE
  have hs : target - e.sum = d.sum := by omega
  rw [hs, dFalse] at eTrue
  nomatch eTrue

/-- Express the cap using the least possible contribution from the opposite side. -/
theorem no_complementary_pair_minimum {lookup : ℕ → Bool} {D E d e : List ℕ}
    {r target : ℕ} (hD : D.Pairwise (· ≤ ·)) (hE : E.Pairwise (· ≤ ·))
    (sd : d <+ D) (se : e <+ E) (ld : d.length = r) (le : e.length = r)
    (lookupD : checkAbsent lookup D r (target - (E.take r).sum) 0 = true)
    (lookupE : checkAbsent (fun x => ! lookup (target - x)) E r
      (target - (D.take r).sum) 0 = true) :
    d.sum + e.sum ≠ target := by
  intro h
  have dmin := take_sum_le_of_sublist hD sd
  have emin := take_sum_le_of_sublist hE se
  rw [ld] at dmin
  rw [le] at emin
  exact no_complementary_pair hD hE sd se ld le (by omega) (by omega) lookupD lookupE h

private theorem sum_map_toFinset (w : ℕ → ℕ) (xs : List ℕ) (hn : xs.Nodup) :
    (xs.map w).sum = ∑ p ∈ xs.toFinset, w p := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hnd := List.nodup_cons.mp hn
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

/-- Each finite subset of a duplicate-free candidate list has a matching sublist of weights. -/
theorem finset_weights_as_sublist (w : ℕ → ℕ) (pool : List ℕ) (s : Finset ℕ)
    (hn : pool.Nodup) (hs : s ⊆ pool.toFinset) :
    ∃ ys : List ℕ, ys <+ pool.map w ∧ ys.length = s.card ∧
      ys.sum = ∑ p ∈ s, w p := by
  let xs := pool.filter (fun p => decide (p ∈ s))
  have hsub : xs <+ pool := List.filter_sublist
  have hnd := hsub.nodup hn
  have hset : xs.toFinset = s := by
    ext p
    simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hs h), h⟩⟩
  refine ⟨xs.map w, hsub.map _, ?_, ?_⟩
  · rw [List.length_map, ← List.toFinset_card_of_nodup hnd, hset]
  · rw [sum_map_toFinset w xs hnd, hset]

end A121571Search

namespace A121571Search

inductive LookupTree
  | leaf (value : ℕ)
  | branch (pivot : ℕ) (left right : LookupTree)

def LookupTree.has : LookupTree → ℕ → Bool
  | .leaf value, n => n == value
  | .branch pivot left right, n => if n < pivot then left.has n else right.has n

def losses : List ℕ := [0, 5065633, 11444027, 15956149, 18839146, 20243964, 26912337, 30638608, 38578498, 40662307, 41674695, 43641686, 49945116, 53927628, 54675163, 56123080, 58180409, 58836518, 60718867, 62476701, 64115636, 66597817, 67058625, 68373263, 69195084, 69590170, 70349605, 72394830, 74119331, 74378084, 74872461, 75108397, 76181648, 76376054, 76921390, 77412843, 77712362, 78122106, 78487471, 78599976, 79098240, 79185847, 79426578, 79569725, 79974297, 80065502, 80107496, 80184699, 80220076, 80284789, 80392235, 80455918, 80491369, 80535335, 80547779, 80569698, 80595970, 80603172, 80620784, 80633329, 80639416, 80641887, 80645852, 80649813, 80650714, 80652495, 80653118, 80653313, 80653542, 80653600, 80653651]
def gains : List ℕ := [5316076, 9003267, 14754860, 22848826, 27083679, 35941893, 47769942, 50239556, 63126127, 65813527, 74102105, 79819964, 88692019, 101087609, 107534570, 110821623, 117524722, 138692891, 153717733, 161513208, 177685914, 186069481, 199025358, 226347241, 231088480, 276272038, 292371446, 320406514, 337968618, 356101277, 362274396, 381186835]

private def entry1 : LookupTree := .branch 285696891 (.branch 170171273 (.branch 76112000 (.branch 40417237 (.branch 34244118 (.leaf 15331679) (.leaf 34244118)) (.branch 58549896 (.leaf 40417237) (.leaf 58549896))) (.branch 120246476 (.branch 104147068 (.leaf 76112000) (.leaf 104147068)) (.branch 165430034 (.leaf 120246476) (.leaf 165430034)))) (.branch 235005306 (.branch 210449033 (.branch 197493156 (.leaf 170171273) (.leaf 197493156)) (.branch 218832600 (.leaf 210449033) (.leaf 218832600))) (.branch 257825623 (.branch 242800781 (.leaf 235005306) (.leaf 242800781)) (.branch 278993792 (.leaf 257825623) (.leaf 278993792))))) (.branch 346278958 (.branch 316698550 (.branch 295430905 (.branch 288983944 (.leaf 285696891) (.leaf 288983944)) (.branch 307826495 (.leaf 295430905) (.leaf 307826495))) (.branch 330704987 (.branch 322416409 (.leaf 316698550) (.leaf 322416409)) (.branch 333392387 (.leaf 330704987) (.leaf 333392387)))) (.branch 373669688 (.branch 360576621 (.branch 348748572 (.leaf 346278958) (.leaf 348748572)) (.branch 369434835 (.leaf 360576621) (.leaf 369434835))) (.branch 387515247 (.branch 381763654 (.leaf 373669688) (.leaf 381763654)) (.branch 391202438 (.leaf 387515247) (.leaf 391202438)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checks1 :
    checkAbsent entry1.has losses 1 391202438 0 = true ∧
    checkAbsent (fun x => ! entry1.has (396518514 - x)) gains 1 396518514 0 = true :=
  by decide

private def entry2 : LookupTree := .branch 178005659 (.branch 93162797 (.branch 46144371 (.branch 24327104 (.branch 11712301 (.branch 10015603 (.branch 8310340 (.branch 7160439 (.leaf 6328412) (.leaf 7160439)) (.branch 8658065 (.leaf 8310340) (.branch 9424853 (.leaf 8658065) (.leaf 9424853)))) (.branch 10779954 (.branch 10298473 (.leaf 10015603) (.leaf 10298473)) (.branch 11395292 (.leaf 10779954) (.branch 11423675 (.leaf 11395292) (.leaf 11423675))))) (.branch 16453540 (.branch 12985873 (.branch 12711906 (.leaf 11712301) (.leaf 12711906)) (.branch 13333558 (.leaf 12985873) (.branch 15455049 (.leaf 13333558) (.leaf 15455049)))) (.branch 19489258 (.branch 17568411 (.leaf 16453540) (.branch 19158867 (.leaf 17568411) (.leaf 19158867))) (.branch 19807242 (.leaf 19489258) (.branch 22608003 (.leaf 19807242) (.leaf 22608003)))))) (.branch 31554457 (.branch 28342058 (.branch 25662377 (.branch 25240851 (.leaf 24327104) (.leaf 25240851)) (.branch 25872444 (.leaf 25662377) (.branch 26737143 (.leaf 25872444) (.leaf 26737143)))) (.branch 31413970 (.branch 28928042 (.leaf 28342058) (.branch 30044963 (.leaf 28928042) (.leaf 30044963))) (.branch 31466217 (.leaf 31413970) (.branch 31478382 (.leaf 31466217) (.leaf 31478382))))) (.branch 38333541 (.branch 35101161 (.branch 32763119 (.leaf 31554457) (.leaf 32763119)) (.branch 35701070 (.leaf 35101161) (.branch 35979948 (.leaf 35701070) (.leaf 35979948)))) (.branch 41020941 (.branch 40170107 (.leaf 38333541) (.branch 40426512 (.leaf 40170107) (.leaf 40426512))) (.branch 43775423 (.leaf 41020941) (.branch 43795036 (.leaf 43775423) (.leaf 43795036))))))) (.branch 67108733 (.branch 56377126 (.branch 52646551 (.branch 48935825 (.branch 47905312 (.leaf 46144371) (.leaf 47905312)) (.branch 49028321 (.leaf 48935825) (.branch 49546629 (.leaf 49028321) (.leaf 49546629)))) (.branch 53907512 (.branch 53233820 (.leaf 52646551) (.branch 53263174 (.leaf 53233820) (.leaf 53263174))) (.branch 54432949 (.leaf 53907512) (.branch 54608411 (.leaf 54432949) (.leaf 54608411))))) (.branch 58800265 (.branch 57120349 (.branch 56731300 (.leaf 56377126) (.leaf 56731300)) (.branch 57319392 (.leaf 57120349) (.branch 57895464 (.leaf 57319392) (.leaf 57895464)))) (.branch 62636703 (.branch 59349650 (.leaf 58800265) (.branch 61357140 (.leaf 59349650) (.leaf 61357140))) (.branch 64342425 (.leaf 62636703) (.branch 65114867 (.leaf 64342425) (.leaf 65114867)))))) (.branch 81287573 (.branch 71756142 (.branch 69083664 (.branch 68205175 (.leaf 67108733) (.leaf 68205175)) (.branch 70006920 (.leaf 69083664) (.branch 70795924 (.leaf 70006920) (.leaf 70795924)))) (.branch 77063389 (.branch 72476534 (.leaf 71756142) (.branch 76738015 (.leaf 72476534) (.leaf 76738015))) (.branch 79968434 (.leaf 77063389) (.branch 80139709 (.leaf 79968434) (.leaf 80139709))))) (.branch 86671533 (.branch 81479254 (.branch 81298242 (.leaf 81287573) (.leaf 81298242)) (.branch 84304583 (.leaf 81479254) (.branch 85610070 (.leaf 84304583) (.leaf 85610070)))) (.branch 90351309 (.branch 89392208 (.leaf 86671533) (.branch 89958586 (.leaf 89392208) (.leaf 89958586))) (.branch 91327929 (.leaf 90351309) (.branch 92924311 (.leaf 91327929) (.leaf 92924311)))))))) (.branch 138346355 (.branch 115190478 (.branch 102914463 (.branch 97397650 (.branch 96069168 (.branch 95143801 (.leaf 93162797) (.leaf 95143801)) (.branch 96312415 (.leaf 96069168) (.branch 96405547 (.leaf 96312415) (.leaf 96405547)))) (.branch 99627410 (.branch 98830992 (.leaf 97397650) (.branch 99616507 (.leaf 98830992) (.leaf 99616507))) (.branch 101307878 (.leaf 99627410) (.branch 102303907 (.leaf 101307878) (.leaf 102303907))))) (.branch 108010977 (.branch 104357746 (.branch 104107890 (.leaf 102914463) (.leaf 104107890)) (.branch 105491616 (.leaf 104357746) (.branch 107045146 (.leaf 105491616) (.leaf 107045146)))) (.branch 111243209 (.branch 108801137 (.leaf 108010977) (.branch 109361424 (.leaf 108801137) (.leaf 109361424))) (.branch 111298030 (.leaf 111243209) (.branch 114930400 (.leaf 111298030) (.leaf 114930400)))))) (.branch 127470736 (.branch 119931717 (.branch 117660092 (.branch 117480584 (.leaf 115190478) (.leaf 117480584)) (.branch 117673192 (.leaf 117660092) (.branch 117744991 (.leaf 117673192) (.leaf 117744991)))) (.branch 123391051 (.branch 121757014 (.leaf 119931717) (.branch 122401331 (.leaf 121757014) (.leaf 122401331))) (.branch 124183683 (.leaf 123391051) (.branch 125276059 (.leaf 124183683) (.leaf 125276059))))) (.branch 131979158 (.branch 130140581 (.branch 129488141 (.leaf 127470736) (.leaf 129488141)) (.branch 130629069 (.leaf 130140581) (.branch 131679629 (.leaf 130629069) (.leaf 131679629)))) (.branch 134367029 (.branch 133917697 (.leaf 131979158) (.branch 134229380 (.leaf 133917697) (.leaf 134229380))) (.branch 135266211 (.leaf 134367029) (.branch 136346928 (.leaf 135266211) (.leaf 136346928))))))) (.branch 156738014 (.branch 147322447 (.branch 143087594 (.branch 140300901 (.branch 139012636 (.leaf 138346355) (.leaf 139012636)) (.branch 141713172 (.leaf 140300901) (.branch 142581208 (.leaf 141713172) (.leaf 142581208)))) (.branch 146313287 (.branch 144635506 (.leaf 143087594) (.branch 144730495 (.leaf 144635506) (.leaf 144730495))) (.branch 147004000 (.leaf 146313287) (.branch 147253600 (.leaf 147004000) (.leaf 147253600))))) (.branch 153019073 (.branch 149723214 (.branch 147322906 (.leaf 147322447) (.leaf 147322906)) (.branch 150291053 (.leaf 149723214) (.branch 150675174 (.leaf 150291053) (.leaf 150675174)))) (.branch 155416413 (.branch 154108762 (.leaf 153019073) (.branch 155185342 (.leaf 154108762) (.leaf 155185342))) (.branch 155706473 (.leaf 155416413) (.branch 156426767 (.leaf 155706473) (.leaf 156426767)))))) (.branch 168698676 (.branch 161551263 (.branch 160209477 (.branch 160113958 (.leaf 156738014) (.leaf 160113958)) (.branch 160903201 (.leaf 160209477) (.branch 161168006 (.leaf 160903201) (.leaf 161168006)))) (.branch 164855197 (.branch 162679091 (.leaf 161551263) (.branch 162980817 (.leaf 162679091) (.leaf 162980817))) (.branch 168172169 (.leaf 164855197) (.branch 168593044 (.leaf 168172169) (.leaf 168593044))))) (.branch 171459222 (.branch 169191779 (.branch 169133604 (.leaf 168698676) (.leaf 169133604)) (.branch 170409477 (.leaf 169191779) (.branch 171062658 (.leaf 170409477) (.leaf 171062658)))) (.branch 174644330 (.branch 171879179 (.leaf 171459222) (.branch 174507140 (.leaf 171879179) (.leaf 174507140))) (.branch 176987254 (.leaf 174644330) (.branch 177906183 (.leaf 176987254) (.leaf 177906183))))))))) (.branch 258613212 (.branch 215717102 (.branch 197004872 (.branch 187896335 (.branch 183365354 (.branch 179674654 (.branch 178162321 (.leaf 178005659) (.leaf 178162321)) (.branch 182738296 (.leaf 179674654) (.branch 182890707 (.leaf 182738296) (.leaf 182890707)))) (.branch 184765750 (.branch 183723518 (.leaf 183365354) (.branch 184609282 (.leaf 183723518) (.leaf 184609282))) (.branch 187235364 (.leaf 184765750) (.branch 187600207 (.leaf 187235364) (.leaf 187600207))))) (.branch 192177080 (.branch 190301773 (.branch 188489889 (.leaf 187896335) (.leaf 188489889)) (.branch 191748921 (.leaf 190301773) (.branch 192012096 (.leaf 191748921) (.leaf 192012096)))) (.branch 195030839 (.branch 192561225 (.leaf 192177080) (.branch 194699496 (.leaf 192561225) (.leaf 194699496))) (.branch 195694173 (.leaf 195030839) (.branch 195983774 (.leaf 195694173) (.leaf 195983774)))))) (.branch 207586067 (.branch 204077740 (.branch 199173828 (.branch 199063413 (.leaf 197004872) (.leaf 199063413)) (.branch 200291925 (.leaf 199173828) (.branch 201445766 (.leaf 200291925) (.leaf 201445766)))) (.branch 205876927 (.branch 204891687 (.leaf 204077740) (.branch 205132957 (.leaf 204891687) (.leaf 205132957))) (.branch 206738886 (.leaf 205876927) (.branch 206858888 (.leaf 206738886) (.leaf 206858888))))) (.branch 211594786 (.branch 209163980 (.branch 207921627 (.leaf 207586067) (.leaf 207921627)) (.branch 209829333 (.leaf 209163980) (.branch 210055681 (.leaf 209829333) (.leaf 210055681)))) (.branch 213516524 (.branch 212156480 (.leaf 211594786) (.branch 213180265 (.leaf 212156480) (.leaf 213180265))) (.branch 214881839 (.leaf 213516524) (.branch 215610941 (.leaf 214881839) (.leaf 215610941))))))) (.branch 235457335 (.branch 228006531 (.branch 221328800 (.branch 219883364 (.branch 215867665 (.leaf 215717102) (.leaf 215867665)) (.branch 219951955 (.leaf 219883364) (.branch 220250446 (.leaf 219951955) (.leaf 220250446)))) (.branch 223170417 (.branch 221883730 (.leaf 221328800) (.branch 222570764 (.leaf 221883730) (.leaf 222570764))) (.branch 225857817 (.leaf 223170417) (.branch 226002039 (.leaf 225857817) (.leaf 226002039))))) (.branch 230741944 (.branch 228754236 (.branch 228045921 (.leaf 228006531) (.leaf 228045921)) (.branch 229617378 (.leaf 228754236) (.branch 229689230 (.leaf 229617378) (.leaf 229689230)))) (.branch 233724390 (.branch 231223850 (.leaf 230741944) (.branch 232304778 (.leaf 231223850) (.leaf 232304778))) (.branch 233797514 (.leaf 233724390) (.branch 234976797 (.leaf 233797514) (.leaf 234976797)))))) (.branch 247660963 (.branch 242012968 (.branch 237926949 (.branch 237484705 (.leaf 235457335) (.leaf 237484705)) (.branch 238744388 (.leaf 237926949) (.branch 241214002 (.leaf 238744388) (.leaf 241214002)))) (.branch 243070763 (.branch 242596445 (.leaf 242012968) (.branch 243051899 (.leaf 242596445) (.leaf 243051899))) (.branch 244700368 (.leaf 243070763) (.branch 245191349 (.leaf 244700368) (.leaf 245191349))))) (.branch 252509547 (.branch 249754998 (.branch 248822356 (.leaf 247660963) (.leaf 248822356)) (.branch 250885023 (.leaf 249754998) (.branch 251910113 (.leaf 250885023) (.leaf 251910113)))) (.branch 256144966 (.branch 253042051 (.leaf 252509547) (.branch 253572423 (.leaf 253042051) (.leaf 253572423))) (.branch 256602882 (.leaf 256144966) (.branch 257586939 (.leaf 256602882) (.leaf 257586939)))))))) (.branch 301943690 (.branch 280380815 (.branch 268928608 (.branch 262848065 (.branch 259489012 (.branch 259290282 (.leaf 258613212) (.leaf 259290282)) (.branch 260056553 (.leaf 259489012) (.branch 261900265 (.leaf 260056553) (.leaf 261900265)))) (.branch 266458994 (.branch 264238932 (.leaf 262848065) (.branch 266135118 (.leaf 264238932) (.leaf 266135118))) (.branch 267578860 (.leaf 266458994) (.branch 268347226 (.leaf 267578860) (.leaf 268347226))))) (.branch 272582079 (.branch 270942031 (.branch 269990525 (.leaf 268928608) (.leaf 269990525)) (.branch 271884602 (.leaf 270942031) (.branch 272176853 (.leaf 271884602) (.leaf 272176853)))) (.branch 274646467 (.branch 273677716 (.leaf 272582079) (.branch 274229084 (.leaf 273677716) (.leaf 274229084))) (.branch 276693624 (.leaf 274646467) (.branch 279980677 (.leaf 276693624) (.leaf 279980677)))))) (.branch 286474516 (.branch 282935045 (.branch 280676045 (.branch 280465431 (.leaf 280380815) (.leaf 280465431)) (.branch 280742816 (.leaf 280676045) (.branch 280756657 (.leaf 280742816) (.leaf 280756657)))) (.branch 284977669 (.branch 283152831 (.leaf 282935045) (.branch 283667868 (.leaf 283152831) (.leaf 283667868))) (.branch 285622445 (.leaf 284977669) (.branch 286427638 (.leaf 285622445) (.leaf 286427638))))) (.branch 294763094 (.branch 290114829 (.branch 289614871 (.leaf 286474516) (.leaf 289614871)) (.branch 293071635 (.leaf 290114829) (.branch 293849724 (.leaf 293071635) (.leaf 293849724)))) (.branch 298509016 (.branch 295332730 (.leaf 294763094) (.branch 297450494 (.leaf 295332730) (.leaf 297450494))) (.branch 298823228 (.leaf 298509016) (.branch 299567583 (.leaf 298823228) (.leaf 299567583))))))) (.branch 328076311 (.branch 313413142 (.branch 307695283 (.branch 303621308 (.branch 302510419 (.leaf 301943690) (.leaf 302510419)) (.branch 306308708 (.leaf 303621308) (.branch 307661549 (.leaf 306308708) (.leaf 307661549)))) (.branch 310543561 (.branch 307856161 (.leaf 307695283) (.branch 310337065 (.leaf 307856161) (.leaf 310337065))) (.branch 311382474 (.leaf 310543561) (.branch 312806679 (.leaf 311382474) (.leaf 312806679))))) (.branch 321664893 (.branch 317100333 (.branch 315950127 (.leaf 313413142) (.leaf 315950127)) (.branch 318637527 (.leaf 317100333) (.branch 319195279 (.leaf 318637527) (.leaf 319195279)))) (.branch 324389120 (.branch 321701720 (.leaf 321664893) (.branch 323430132 (.leaf 321701720) (.leaf 323430132))) (.branch 325388911 (.leaf 324389120) (.branch 325899746 (.leaf 325388911) (.leaf 325899746)))))) (.branch 351573354 (.branch 337727795 (.branch 333492942 (.branch 331524098 (.leaf 328076311) (.leaf 331524098)) (.branch 333993712 (.leaf 333492942) (.branch 337275691 (.leaf 333993712) (.leaf 337275691)))) (.branch 343432496 (.branch 339745305 (.leaf 337727795) (.branch 340962882 (.leaf 339745305) (.leaf 340962882))) (.branch 345821761 (.leaf 343432496) (.branch 346586009 (.leaf 345821761) (.leaf 346586009))))) (.branch 364118759 (.branch 355260545 (.branch 354679975 (.leaf 351573354) (.leaf 354679975)) (.branch 358914828 (.leaf 355260545) (.branch 360431568 (.leaf 358914828) (.leaf 360431568)))) (.branch 372760387 (.branch 364666421 (.leaf 364118759) (.branch 368353612 (.leaf 364666421) (.leaf 368353612))) (.branch 376447578 (.leaf 372760387) (.branch 382199171 (.leaf 376447578) (.leaf 382199171)))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checks2 :
    checkAbsent entry2.has losses 2 382199171 0 = true ∧
    checkAbsent (fun x => ! entry2.has (396518514 - x)) gains 2 391452881 0 = true :=
  by decide

private def entry8 : LookupTree := .branch 140802210 (.branch 132501748 (.branch 130242748 (.branch 129751767 (.branch 129474382 (.leaf 129437555) (.leaf 129474382)) (.branch 129826232 (.leaf 129751767) (.branch 130044018 (.leaf 129826232) (.leaf 130044018)))) (.branch 130824130 (.branch 130810289 (.leaf 130242748) (.leaf 130810289)) (.branch 131943996 (.leaf 130824130) (.branch 132307136 (.leaf 131943996) (.leaf 132307136))))) (.branch 136541989 (.branch 132712362 (.branch 132513632 (.leaf 132501748) (.leaf 132513632)) (.branch 135189148 (.leaf 132712362) (.branch 135936422 (.leaf 135189148) (.leaf 135936422)))) (.branch 138623822 (.branch 138332596 (.leaf 136541989) (.leaf 138332596)) (.branch 139682344 (.leaf 138623822) (.branch 140595714 (.leaf 139682344) (.leaf 140595714)))))) (.branch 152630259 (.branch 144830567 (.branch 142638338 (.branch 141654281 (.leaf 140802210) (.leaf 141654281)) (.branch 143283114 (.leaf 142638338) (.branch 144341681 (.leaf 143283114) (.leaf 144341681)))) (.branch 145400203 (.branch 145107952 (.leaf 144830567) (.leaf 145107952)) (.branch 147517967 (.leaf 145400203) (.branch 151510393 (.leaf 147517967) (.leaf 151510393))))) (.branch 159697866 (.branch 153980007 (.branch 153688781 (.leaf 152630259) (.leaf 153688781)) (.branch 156376181 (.leaf 153980007) (.branch 157228252 (.leaf 156376181) (.leaf 157228252)))) (.branch 168204230 (.branch 165516830 (.leaf 159697866) (.branch 167986444 (.leaf 165516830) (.leaf 167986444))) (.branch 170673844 (.leaf 168204230) (.branch 183560415 (.leaf 170673844) (.leaf 183560415))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checks8 :
    checkAbsent entry8.has losses 8 183560415 0 = true ∧
    checkAbsent (fun x => ! entry8.has (396518514 - x)) gains 8 267418650 0 = true :=
  by decide

end A121571Search

open Finset
open scoped List BigOperators

namespace A121571Search

open A121571H1

def lossPool : List ℕ :=
  ((List.range 374).filter (fun p => decide (5 < p) && trial p)).reverse

def gainPool : List ℕ :=
  (List.range 578).filter (fun p => decide (373 < p) && trial p)

def lossWeight (p : ℕ) := normWeight 373 - normWeight p
def gainWeight (p : ℕ) := normWeight p - normWeight 373

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem search_input_correct :
    lossPool.map lossWeight = losses ∧ gainPool.map gainWeight = gains ∧
    lossPool.Nodup ∧ gainPool.Nodup ∧
    losses.Pairwise (· ≤ ·) ∧ gains.Pairwise (· ≤ ·) := by decide

def RowCheck (r : ℕ) : Prop :=
  ∃ lookup : ℕ → Bool,
    checkAbsent lookup losses r (396518514 - (gains.take r).sum) 0 = true ∧
    checkAbsent (fun x => ! lookup (396518514 - x)) gains r
      (396518514 - (losses.take r).sum) 0 = true

theorem not_71_from_noMatch
    (noMatch : ∀ (r : ℕ) {d e : List ℕ}, 1 ≤ r → r ≤ 8 →
      d <+ losses → e <+ gains → d.length = r → e.length = r →
      d.sum + e.sum ≠ 396518514)
    {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime ∧ 5 < p) (hc : s.card = 71) :
    total s ≠ 340250525111 := by
  intro htot
  obtain ⟨hcard, hweights⟩ := normalize_71 hp hc htot
  obtain ⟨heqD, heqE, hndD, hndE, _, _⟩ := search_input_correct
  have hpoolD : baseline \ s ⊆ lossPool.toFinset := by
    intro p hps
    have hb : p ∈ admissible 374 := (Finset.mem_sdiff.mp hps).1
    obtain ⟨hlt, hgt, ht⟩ := Finset.mem_filter.mp hb
    simp [lossPool, Finset.mem_range.mp hlt, hgt, ht]
  have hpoolE : s \ baseline ⊆ gainPool.toFinset := by
    intro p hps
    obtain ⟨hs, hb⟩ := Finset.mem_sdiff.mp hps
    have hgt : 373 < p := by
      by_contra! hle
      exact hb (admissible_of_prime (hp p hs).2 (by omega) (hp p hs).1)
    have hlt : p < 578 := by have := prime_71_le_577 hp hc htot hs; omega
    simp [gainPool, hlt, hgt, prime_passes_trial (hp p hs).1]
  obtain ⟨D, hD, hdlen, hDsum⟩ :=
    finset_weights_as_sublist lossWeight lossPool (baseline \ s) hndD hpoolD
  obtain ⟨E, hE, helen, hEsum⟩ :=
    finset_weights_as_sublist gainWeight gainPool (s \ baseline) hndE hpoolE
  rw [heqD] at hD
  rw [heqE] at hE
  rw [hcard] at hdlen
  have hSum : D.sum + E.sum = 396518514 := by
    rw [hDsum, hEsum]
    exact hweights
  let r := (s \ baseline).card
  have rpos : 1 ≤ r := by
    by_contra! h0
    have hd0 : D.length = 0 := by omega
    have he0 : E.length = 0 := by omega
    rw [List.eq_nil_of_length_eq_zero hd0, List.eq_nil_of_length_eq_zero he0] at hSum
    simp at hSum
  exact noMatch r rpos (swaps_71_le_eight hp hc htot) hD hE hdlen helen hSum

theorem not_71_from_rows (hrows : ∀ r, 1 ≤ r → r ≤ 8 → RowCheck r)
    {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime ∧ 5 < p) (hc : s.card = 71) :
    total s ≠ 340250525111 := by
  refine not_71_from_noMatch (fun r d e hl hu hd he hdl hel => ?_) hp hc
  obtain ⟨lookup, hDcheck, hEcheck⟩ := hrows r hl hu
  obtain ⟨_, _, _, _, hsortD, hsortE⟩ := search_input_correct
  exact no_complementary_pair_minimum hsortD hsortE hd he hdl hel hDcheck hEcheck

theorem row1 : RowCheck 1 := ⟨_, checks1.1, checks1.2⟩
theorem row2 : RowCheck 2 := ⟨_, checks2.1, checks2.2⟩
theorem row8 : RowCheck 8 := ⟨_, checks8.1, checks8.2⟩

end A121571Search

open scoped List

namespace A121571Search

/-- Update all exact-cardinality rows simultaneously using their previous values. -/
def updateRows (move : ℕ → ℕ → ℕ) (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | head :: tail => head :: tail.zipWith (fun current prev => current ||| move a prev) (head::tail)

@[simp] theorem updateRows_length (move : ℕ → ℕ → ℕ) (a : ℕ) (rows : List ℕ) :
    (updateRows move a rows).length = rows.length := by
  cases rows with
  | nil => rfl
  | cons head tail => simp [updateRows]

@[simp] theorem updateRows_zero (move : ℕ → ℕ → ℕ) (a : ℕ) (rows : List ℕ) :
    (updateRows move a rows).getD 0 0 = rows.getD 0 0 := by
  cases rows <;> rfl

theorem updateRows_succ (move : ℕ → ℕ → ℕ) (a : ℕ) (rows : List ℕ) (k : ℕ)
    (hk : k+1 < rows.length) :
    (updateRows move a rows).getD (k+1) 0 =
      rows.getD (k+1) 0 ||| move a (rows.getD k 0) := by
  cases rows with
  | nil => simp at hk
  | cons head tail =>
    have ht : k < tail.length := by simp at hk; omega
    have hh : k < (head::tail).length := by simp; omega
    simp [updateRows, List.getElem_zipWith, ht, List.getElem?_eq_getElem hh]

/-- Bit rows for exact-cardinality subset sums up to the requested cardinality. -/
def bitRows (move : ℕ → ℕ → ℕ) (cardCap base : ℕ) : List ℕ → List ℕ
  | [] => base :: List.replicate cardCap 0
  | a :: xs => updateRows move a (bitRows move cardCap base xs)

@[simp] theorem bitRows_length (move : ℕ → ℕ → ℕ) (cardCap base : ℕ) (xs : List ℕ) :
    (bitRows move cardCap base xs).length = cardCap + 1 := by
  induction xs with
  | nil => simp [bitRows]
  | cons a xs ih => simp [bitRows, ih]

theorem bitRows_sound {move : ℕ → ℕ → ℕ} {position : ℕ → ℕ}
    {cap cardCap base : ℕ} {xs ys : List ℕ}
    (hbase : base.testBit (position 0) = true)
    (hmove : ∀ a b row, a+b ≤ cap → row.testBit (position b) = true →
      (move a row).testBit (position (a+b)) = true)
    (hsub : ys <+ xs) (hlen : ys.length ≤ cardCap) (hsum : ys.sum ≤ cap) :
    ((bitRows move cardCap base xs).getD ys.length 0).testBit (position ys.sum) = true := by
  induction hsub with
  | slnil => simpa [bitRows] using hbase
  | @cons ys xs a hsub ih =>
    have hold := ih hlen hsum
    cases hk : ys.length with
    | zero => simpa only [bitRows, hk, updateRows_zero] using hold
    | succ k =>
      simp only [hk] at hold hlen ⊢
      rw [bitRows, updateRows_succ _ _ _ _ (by simp; omega), Nat.testBit_lor, hold]
      rfl
  | @cons_cons ys xs a hsub ih =>
    simp only [List.length_cons, List.sum_cons] at hlen hsum ⊢
    have hold := ih (by omega) (by omega)
    have hshift := hmove a ys.sum _ hsum hold
    rw [bitRows, updateRows_succ _ _ _ _ (by simp; omega), Nat.testBit_lor, hshift]
    cases ((bitRows move cardCap base xs).getD (ys.length + 1) 0).testBit (position (a+ys.sum)) <;> rfl

def omissionMove (cap a row : ℕ) : ℕ := (row <<< a) % 2^(cap+1)
def additionMove (a row : ℕ) : ℕ := row >>> a

theorem omissions_bit {xs ys : List ℕ} {cap cardCap : ℕ}
    (hsub : ys <+ xs) (hlen : ys.length ≤ cardCap) (hsum : ys.sum ≤ cap) :
    ((bitRows (omissionMove cap) cardCap 1 xs).getD ys.length 0).testBit ys.sum = true := by
  apply bitRows_sound (position := id) (cap := cap) (by decide) _ hsub hlen hsum
  intro a b row hc hbit
  have hab : a ≤ a+b := by omega
  have hbb : a+b < cap+1 := by omega
  simpa [omissionMove, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hab, hbb, hbit, true_and,
    show a+b-a=b by omega] using hbit

theorem additions_bit {xs ys : List ℕ} {cap cardCap : ℕ}
    (hsub : ys <+ xs) (hlen : ys.length ≤ cardCap) (hsum : ys.sum ≤ cap) :
    ((bitRows additionMove cardCap (2^cap) xs).getD ys.length 0).testBit (cap-ys.sum) = true := by
  apply bitRows_sound (position := fun x => cap-x) (cap := cap) (by simp [Nat.testBit_two_pow_self])
    _ hsub hlen hsum
  intro a b row hcap hbit
  simpa [additionMove, Nat.testBit_shiftRight, show a+(cap-(a+b))=cap-b by omega] using hbit

theorem no_match_of_bitRows {D E d e : List ℕ} {cap cardCap r : ℕ}
    (hd : d <+ D) (he : e <+ E) (hdlen : d.length = r) (helen : e.length = r)
    (hc : r ≤ cardCap)
    (hdisjoint : (bitRows (omissionMove cap) cardCap 1 D).getD r 0 &&&
      (bitRows additionMove cardCap (2^cap) E).getD r 0 = 0) :
    d.sum + e.sum ≠ cap := by
  intro h
  have hbD := omissions_bit (cap := cap) (cardCap := cardCap) hd (by omega) (by omega)
  have hbE := additions_bit (cap := cap) (cardCap := cardCap) he (by omega) (by omega)
  rw [hdlen] at hbD
  rw [helen, show cap-e.sum=d.sum by omega] at hbE
  have hbit := congrArg (fun x : ℕ => x.testBit d.sum) hdisjoint
  simp only [Nat.testBit_land, hbD, hbE, Bool.true_and, Nat.zero_testBit] at hbit
  nomatch hbit

end A121571Search

namespace A121571Search

theorem checkAbsent_cons {allowed : ℕ → Bool} {a : ℕ} {xs : List ℕ}
    {k limit current : ℕ}
    (hskip : checkAbsent allowed xs (k+1) limit current = true)
    (htake : checkAbsent allowed xs k (limit-a) (current+a) = true) :
    checkAbsent allowed (a::xs) (k+1) limit current = true := by
  simp [checkAbsent, hskip, htake]

/-- A positive demand cannot be met by a shorter suffix. -/
theorem checkAbsent_too_short {allowed : ℕ → Bool} {xs : List ℕ}
    {k limit current : ℕ} (h : xs.length < k) :
    checkAbsent allowed xs k limit current = true := by
  induction xs generalizing k limit current with
  | nil =>
    cases k with
    | zero => omega
    | succ k => rfl
  | cons a xs ih =>
    simp only [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k =>
      apply checkAbsent_cons
      · exact ih (k := k+1) (limit := limit) (current := current) (by omega)
      · exact ih (k := k) (limit := limit-a) (current := current+a) (by omega)

/-- A node whose minimum already exceeds its budget is closed without exploring either child. -/
theorem checkAbsent_over_minimum {allowed : ℕ → Bool} {a : ℕ} {xs : List ℕ}
    {k limit current : ℕ} (h : limit < ((a::xs).take (k+1)).sum) :
    checkAbsent allowed (a::xs) (k+1) limit current = true := by
  rw [checkAbsent, if_pos h]

end A121571Search

open scoped List

namespace A121571Search

/-- A subtree can also be closed by excluding all of its potentially admissible sums. -/
theorem checkAbsent_of_exclusion {allowed : ℕ → Bool} {xs : List ℕ}
    {k limit current : ℕ}
    (outside : ∀ ⦃ys : List ℕ⦄, ys <+ xs → ys.length = k → ys.sum ≤ limit →
      allowed (current + ys.sum) = false) :
    checkAbsent allowed xs k limit current = true := by
  induction xs generalizing k limit current with
  | nil =>
    cases k with
    | zero =>
      have h := outside (ys := []) .slnil rfl (by simp)
      simpa [checkAbsent] using h
    | succ k => rfl
  | cons a xs ih =>
    cases k with
    | zero =>
      have h := outside (ys := []) (List.nil_sublist _) rfl (by simp)
      simpa [checkAbsent] using h
    | succ k =>
      by_cases hmin : limit < ((a::xs).take (k+1)).sum
      · exact checkAbsent_over_minimum hmin
      · simp only [checkAbsent, if_neg hmin, Bool.and_eq_true]
        constructor
        · apply ih
          intro ys hys hlen hsum
          exact outside (hys.cons a) hlen hsum
        · by_cases ha : limit < a
          · simp [ha]
          · simp only [if_neg ha]
            apply ih
            intro ys hys hlen hsum
            have hlen' : (a::ys).length = k+1 := by simp [hlen]
            have hsum' : (a::ys).sum ≤ limit := by
              simp only [List.sum_cons]
              omega
            simpa only [List.sum_cons, Nat.add_assoc] using
              outside (hys.cons_cons a) hlen' hsum'

private theorem take_sum_ge_of_sublist {xs ys : List ℕ} (hx : xs.Pairwise (· ≥ ·))
    (hsub : ys <+ xs) : ys.sum ≤ (xs.take ys.length).sum := by
  induction hsub with
  | slnil => simp
  | @cons l₁ l₂ a hsub ih =>
    have hpair := List.pairwise_cons.mp hx
    have htake : (l₂.take l₁.length).sum ≤ ((a::l₂).take l₁.length).sum := by
      cases l₁ with
      | nil => simp
      | cons y rest =>
        have hlen : rest.length < l₂.length := by
          have h := hsub.length_le
          simp only [List.length_cons] at h
          omega
        have ha := hpair.1 _ (List.getElem_mem hlen)
        rw [List.length_cons, List.take_succ_eq_append_getElem hlen]
        simp only [List.take_succ_cons, List.sum_cons, List.sum_append,
          List.sum_nil, add_zero]
        omega
    exact (ih hpair.2).trans htake
  | @cons_cons l₁ l₂ a hsub ih =>
    simp only [List.length_cons, List.take_succ_cons, List.sum_cons]
    exact Nat.add_le_add_left (ih (List.pairwise_cons.mp hx).2) _

/-- An inclusive interval test with the same branch rules as the single-value lookup. -/
def LookupTree.hasBetween : LookupTree → ℕ → ℕ → Bool
  | .leaf v, lo, hi => decide (lo ≤ v) && decide (v ≤ hi)
  | .branch pivot left right, lo, hi =>
    (decide (lo < pivot) && left.hasBetween lo hi) ||
    (decide (pivot ≤ hi) && right.hasBetween lo hi)

private theorem LookupTree.hasBetween_of_has {tree : LookupTree} {n lo hi : ℕ}
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hh : tree.has n = true) :
    tree.hasBetween lo hi = true := by
  induction tree with
  | leaf v =>
    have hnv : n = v := by simpa [LookupTree.has] using hh
    subst v
    simp [LookupTree.hasBetween, hlo, hhi]
  | branch pivot left right ihl ihr =>
    by_cases hp : n < pivot
    · have hh' : left.has n = true := by simpa [LookupTree.has, hp] using hh
      simp [LookupTree.hasBetween, show lo < pivot by omega, ihl hh']
    · have hh' : right.has n = true := by simpa [LookupTree.has, hp] using hh
      simp [LookupTree.hasBetween, show pivot ≤ hi by omega, ihr hh']

/-- Close a proof block with one interval check rather than checking its individual subsets. -/
theorem checkAbsent_of_interval {lookup : LookupTree} {xs : List ℕ}
    {k limit current : ℕ} (hsort : xs.Pairwise (· ≤ ·))
    (hwindow : lookup.hasBetween (current + (xs.take k).sum)
      (current + min limit (xs.reverse.take k).sum) = false) :
    checkAbsent lookup.has xs k limit current = true := by
  apply checkAbsent_of_exclusion
  intro ys hys hlen hsum
  have hlo := take_sum_le_of_sublist hsort hys
  rw [hlen] at hlo
  have hdecr : xs.reverse.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr hsort
  have hhi := take_sum_ge_of_sublist hdecr hys.reverse
  rw [List.length_reverse, hlen, List.sum_reverse] at hhi
  have hmax : ys.sum ≤ min limit (xs.reverse.take k).sum := le_min hsum hhi
  cases hh : lookup.has (current+ys.sum) with
  | false => rfl
  | true =>
    have hb := LookupTree.hasBetween_of_has
      (Nat.add_le_add_left hlo current) (Nat.add_le_add_left hmax current) hh
    rw [hwindow] at hb
    nomatch hb

theorem losses_drop_sorted (start : ℕ) : (losses.drop start).Pairwise (· ≤ ·) := by
  obtain ⟨_, _, _, _, sorted, _⟩ := search_input_correct
  exact List.Pairwise.sublist (List.drop_sublist _ _) sorted

end A121571Search

open scoped List

namespace A121571Search

/-- A contiguous loss bucket and its prescribed number of selected entries. -/
abbrev CountedBucket := List ℕ × ℕ

/-- The exact sums obtained by picking the prescribed number from every bucket. -/
inductive BucketSums : List CountedBucket → ℕ → Prop
  | nil : BucketSums [] 0
  | cons {xs ys : List ℕ} {k rest : ℕ} {tail : List CountedBucket}
      (hsub : ys <+ xs) (hcard : ys.length = k) (htail : BucketSums tail rest) :
      BucketSums ((xs, k) :: tail) (ys.sum + rest)

private def moveUp (a row : ℕ) : ℕ := row <<< a

private theorem bitRows_from_bit {xs ys : List ℕ} {cardCap origin base : ℕ}
    (hbase : base.testBit origin = true) (hsub : ys <+ xs) (hlen : ys.length ≤ cardCap) :
    ((bitRows moveUp cardCap base xs).getD ys.length 0).testBit (origin + ys.sum) = true := by
  apply bitRows_sound (position := fun n => origin + n) (cap := ys.sum) _ _ hsub hlen le_rfl
  · simpa using hbase
  · intro a b row _ hb
    have hle : a ≤ origin + (a + b) := by omega
    have hsub : origin + (a + b) - a = origin + b := by omega
    simpa [moveUp, Nat.testBit_shiftLeft, hle, hsub] using hb

/-- Subtract the minimum of each bucket before constructing its exact-cardinality rows.
The rightmost bucket is evaluated first, and each bucket's weights are processed
from lowest to highest. -/
def packedBuckets : List CountedBucket → ℕ
  | [] => 1
  | (xs, k) :: tail =>
    (bitRows moveUp k (packedBuckets tail)
      (xs.map (fun x => x - xs.headD 0)).reverse).getD k 0

def bucketsOffset : List CountedBucket → ℕ
  | [] => 0
  | (xs, k) :: tail => k * xs.headD 0 + bucketsOffset tail

def bucketsCeiling : List CountedBucket → ℕ
  | [] => 0
  | (xs, k) :: tail => k * xs.max?.getD 0 + bucketsCeiling tail

private theorem headD_le_of_sorted_mem {xs : List ℕ} (hsort : xs.Pairwise (· ≤ ·))
    {x : ℕ} (hx : x ∈ xs) : xs.headD 0 ≤ x := by
  cases xs with
  | nil => simp at hx
  | cons a xs =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact (List.pairwise_cons.mp hsort).1 _ hx

private theorem sum_after_rebase (xs : List ℕ) (base : ℕ) (h : ∀ x ∈ xs, base ≤ x) :
    (xs.map (fun x => x - base)).sum + xs.length * base = xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_le_count_mul (xs : List ℕ) (bound : ℕ) (h : ∀ x ∈ xs, x ≤ bound) :
    xs.sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem packedBuckets_sound {groups : List CountedBucket} {total : ℕ}
    (h : BucketSums groups total) (hsort : ∀ g ∈ groups, g.1.Pairwise (· ≤ ·)) :
    bucketsOffset groups ≤ total ∧
      (packedBuckets groups).testBit (total - bucketsOffset groups) = true := by
  induction h with
  | nil => exact ⟨by decide, by decide⟩
  | @cons xs ys k rest tail hsub hcard htail ih =>
    obtain ⟨hlo, hbit⟩ := ih (fun g hg => hsort g (List.mem_cons_of_mem _ hg))
    have hxs := hsort (xs, k) (by simp)
    let z := fun x : ℕ => x - xs.headD 0
    have hs : (ys.map z).sum + k * xs.headD 0 = ys.sum := by
      simpa only [hcard] using sum_after_rebase ys (xs.headD 0)
        (fun y hy => headD_le_of_sorted_mem hxs (hsub.subset hy))
    have hrev : (ys.map z).reverse <+ (xs.map z).reverse := (hsub.map z).reverse
    have hlen : (ys.map z).reverse.length = k := by simpa only [List.length_reverse, List.length_map]
    have hnew := bitRows_from_bit (cardCap := k) hbit hrev hlen.le
    rw [hlen, List.sum_reverse] at hnew
    have hi : ys.sum + rest - (k * xs.headD 0 + bucketsOffset tail) =
        rest - bucketsOffset tail + (ys.map z).sum := by omega
    constructor
    · change k * xs.headD 0 + bucketsOffset tail ≤ ys.sum + rest
      omega
    · change ((bitRows moveUp k (packedBuckets tail) (xs.map z).reverse).getD k 0).testBit
        (ys.sum + rest - (k * xs.headD 0 + bucketsOffset tail)) = true
      rw [hi]
      exact hnew

theorem bucketsCeiling_sound {groups : List CountedBucket} {total : ℕ}
    (h : BucketSums groups total) : total ≤ bucketsCeiling groups := by
  induction h with
  | nil => exact le_rfl
  | @cons xs ys k rest tail hsub hcard htail ih =>
    have hbound : ∀ x ∈ ys, x ≤ xs.max?.getD 0 := by
      intro x hx
      have hm := hsub.subset hx
      simpa only [List.max?_eq_some_max (List.ne_nil_of_mem hm), Option.getD_some] using
        (List.le_max_of_mem hm)
    have hsum := sum_le_count_mul ys _ hbound
    rw [hcard] at hsum
    exact Nat.add_le_add hsum ih

/-- Pack just the requested inclusive range. Because each branch uses a local
origin, an entire tree level takes linear space in the window width. -/
def LookupTree.bitWindow : LookupTree → ℕ → ℕ → ℕ
  | .leaf value, lo, hi =>
    if lo ≤ value ∧ value ≤ hi then (1 : ℕ) <<< (value - lo) else 0
  | .branch pivot left right, lo, hi =>
    if pivot ≤ lo then right.bitWindow lo hi
    else if hi < pivot then left.bitWindow lo hi
    else left.bitWindow lo (pivot - 1) ||| (right.bitWindow pivot hi <<< (pivot - lo))

theorem LookupTree.bitWindow_sound {tree : LookupTree} {n lo hi : ℕ}
    (hlo : lo ≤ n) (hhi : n ≤ hi) (hh : tree.has n = true) :
    (tree.bitWindow lo hi).testBit (n - lo) = true := by
  induction tree generalizing lo hi with
  | leaf v =>
    have hv : n = v := by simpa [LookupTree.has] using hh
    subst v
    simp [LookupTree.bitWindow, hlo, hhi, Nat.one_shiftLeft, Nat.testBit_two_pow_self]
  | branch pivot left right ihl ihr =>
    by_cases hleft : pivot ≤ lo
    · have hn : ¬ n < pivot := by omega
      have hr : right.has n = true := by simpa [LookupTree.has, hn] using hh
      simpa only [LookupTree.bitWindow, if_pos hleft] using ihr hlo hhi hr
    · by_cases hright : hi < pivot
      · have hn : n < pivot := by omega
        have hl : left.has n = true := by simpa [LookupTree.has, hn] using hh
        simpa only [LookupTree.bitWindow, if_neg hleft, if_pos hright] using ihl hlo hhi hl
      · simp only [LookupTree.bitWindow, if_neg hleft, if_neg hright, Nat.testBit_lor]
        by_cases hn : n < pivot
        · have hl : left.has n = true := by simpa [LookupTree.has, hn] using hh
          rw [ihl hlo (show n ≤ pivot - 1 by omega) hl]
          rfl
        · have hr : right.has n = true := by simpa [LookupTree.has, hn] using hh
          have hb := ihr (show pivot ≤ n by omega) hhi hr
          have hle : pivot - lo ≤ n - lo := by omega
          have hadjust : (n - lo) - (pivot - lo) = n - pivot := by omega
          simp [Nat.testBit_shiftLeft, hle, hadjust, hb]

/-- Only the window occupied by this bucket-count pattern is compared. -/
def bucketCheck (lookup : LookupTree) (cap : ℕ) (groups : List CountedBucket) : Prop :=
  packedBuckets groups &&& lookup.bitWindow (bucketsOffset groups)
    (min cap (bucketsCeiling groups)) = 0

theorem bucketCheck_sound {lookup : LookupTree} {cap total : ℕ} {groups : List CountedBucket}
    (hs : BucketSums groups total) (hsort : ∀ g ∈ groups, g.1.Pairwise (· ≤ ·))
    (htotal : total ≤ cap) (hcheck : bucketCheck lookup cap groups) : lookup.has total = false := by
  cases hh : lookup.has total with
  | false => rfl
  | true =>
    obtain ⟨hlo, hbits⟩ := packedBuckets_sound hs hsort
    have hhi : total ≤ min cap (bucketsCeiling groups) :=
      le_min htotal (bucketsCeiling_sound hs)
    have hwindow := LookupTree.bitWindow_sound hlo hhi hh
    have hb := congrArg (fun x : ℕ => x.testBit (total - bucketsOffset groups)) hcheck
    change Nat.testBit (_ &&& _) _ = Nat.testBit 0 _ at hb
    simp only [Nat.testBit_land, hbits, hwindow, Bool.true_and, Nat.zero_testBit] at hb
    nomatch hb

end A121571Search

open scoped List

namespace A121571Search

def countedBuckets : List (List ℕ) → List ℕ → List CountedBucket
  | xs :: xss, k :: ks => (xs, k) :: countedBuckets xss ks
  | _, _ => []

/-- Enumerate the count vectors which fit the cardinality and pass the
minimum-sum test in each bucket. -/
def bucketCountCases : List (List ℕ) → ℕ → ℕ → List (List ℕ)
  | [], r, _ => if r = 0 then [[]] else []
  | xs :: xss, r, cap => (List.range (min xs.length r + 1)).flatMap fun k =>
    let minimum := (xs.take k).sum
    if minimum ≤ cap then (bucketCountCases xss (r-k) (cap-minimum)).map (k :: ·)
    else []

private theorem countedBuckets_sorted {buckets : List (List ℕ)} {counts : List ℕ}
    (hsort : ∀ xs ∈ buckets, xs.Pairwise (· ≤ ·)) :
    ∀ g ∈ countedBuckets buckets counts, g.1.Pairwise (· ≤ ·) := by
  induction buckets generalizing counts with
  | nil => simp [countedBuckets]
  | cons xs xss ih =>
    cases counts with
    | nil => simp [countedBuckets]
    | cons k ks =>
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hsort xs (by simp)
      · exact ih (fun ys hy => hsort ys (List.mem_cons_of_mem _ hy)) g hg

theorem bucketCountCases_complete {buckets : List (List ℕ)} {xs : List ℕ} {r cap : ℕ}
    (hsort : ∀ ys ∈ buckets, ys.Pairwise (· ≤ ·)) (hsub : xs <+ buckets.flatten)
    (hcard : xs.length = r) (hcap : xs.sum ≤ cap) :
    ∃ counts ∈ bucketCountCases buckets r cap,
      BucketSums (countedBuckets buckets counts) xs.sum := by
  induction buckets generalizing xs r cap with
  | nil =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hsub.length_le)
    subst xs
    have hr : r = 0 := by simpa using hcard.symm
    subst r
    exact ⟨[], by simp [bucketCountCases], BucketSums.nil⟩
  | cons ys yss ih =>
    change xs <+ ys ++ yss.flatten at hsub
    obtain ⟨ds, es, rfl, hd, he⟩ := List.sublist_append_iff.mp hsub
    simp only [List.length_append] at hcard
    simp only [List.sum_append] at hcap ⊢
    have hmind := take_sum_le_of_sublist (hsort ys (by simp)) hd
    have hk : ds.length ≤ r := by omega
    have hm : (ys.take ds.length).sum ≤ cap := by omega
    have hrc : es.length = r - ds.length := by omega
    have hrb : es.sum ≤ cap - (ys.take ds.length).sum := by omega
    obtain ⟨cs, hcs, hsum⟩ := ih (fun zs hz => hsort zs (List.mem_cons_of_mem _ hz))
      he hrc hrb
    refine ⟨ds.length :: cs, ?_, BucketSums.cons hd rfl hsum⟩
    rw [bucketCountCases, List.mem_flatMap]
    refine ⟨ds.length, List.mem_range.mpr (Nat.lt_succ_of_le (le_min hd.length_le hk)), ?_⟩
    simp only [if_pos hm, List.mem_map]
    exact ⟨cs, hcs, rfl⟩

/-- A table of independent numerical checks, linked using opaque theorem names. -/
def AllBucketChecks (lookup : LookupTree) (cap : ℕ) (buckets : List (List ℕ))
    (countVectors : List (List ℕ)) : Prop :=
  ∀ counts ∈ countVectors, bucketCheck lookup cap (countedBuckets buckets counts)

theorem allBucketChecks_nil (lookup : LookupTree) (cap : ℕ) (buckets : List (List ℕ)) :
    AllBucketChecks lookup cap buckets [] := by
  intro v hv
  simp at hv

theorem allBucketChecks_cons {lookup : LookupTree} {cap : ℕ} {buckets : List (List ℕ)}
    {v : List ℕ} {vs : List (List ℕ)}
    (hhead : bucketCheck lookup cap (countedBuckets buckets v))
    (htail : AllBucketChecks lookup cap buckets vs) :
    AllBucketChecks lookup cap buckets (v :: vs) := by
  intro counts hcounts
  rcases List.mem_cons.mp hcounts with rfl | hcounts
  · exact hhead
  · exact htail counts hcounts

theorem checkAbsent_of_buckets {lookup : LookupTree} {buckets : List (List ℕ)} {r cap : ℕ}
    (hsort : ∀ ys ∈ buckets, ys.Pairwise (· ≤ ·))
    (hchecks : AllBucketChecks lookup cap buckets (bucketCountCases buckets r cap)) :
    checkAbsent lookup.has buckets.flatten r cap 0 = true := by
  apply checkAbsent_of_exclusion
  intro xs hsub hcard hcap
  obtain ⟨v, hv, hsum⟩ := bucketCountCases_complete hsort hsub hcard hcap
  have hsorted : ∀ g ∈ countedBuckets buckets v, g.1.Pairwise (· ≤ ·) :=
    countedBuckets_sorted hsort
  simpa only [Nat.zero_add] using bucketCheck_sound hsum hsorted hcap (hchecks v hv)

end A121571Search

open scoped List

namespace A121571Search.Compact

/-- A nonempty run of sorted keys. Repeated fixed-width fields hold the
successive gaps, starting from the least significant field. -/
structure KeyBlock where
  first : ℕ
  gaps : ℕ
  width : ℕ
  word : ℕ

private def lowField (word width : ℕ) : ℕ :=
  word &&& (((1 : ℕ) <<< width) - 1)

private def unpackGaps (width : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, previous, word =>
    let next := previous + lowField word width
    next :: unpackGaps width n next (word >>> width)

private def keyTree : ℕ → List ℕ → LookupTree
  | _, [] => .leaf 0
  | _, [x] => .leaf x
  | 0, x :: _ => .leaf x
  | fuel+1, xs =>
    let half := xs.length / 2
    let left := xs.take half
    let right := xs.drop half
    .branch (right.headD 0) (keyTree fuel left) (keyTree fuel right)

private def blockTree (b : KeyBlock) : LookupTree :=
  keyTree 5 (b.first :: unpackGaps b.width b.gaps b.first b.word)

/-- The checkers use this same tree on both sides. The data parser need not be
trusted: the gain check proves that it contains every relevant target, and the
loss checks exclude every returned target. -/
def packedTree : ℕ → List KeyBlock → LookupTree
  | _, [] => .leaf 0
  | _, [b] => blockTree b
  | 0, b :: _ => blockTree b
  | fuel+1, bs =>
    let half := bs.length / 2
    let left := bs.take half
    let right := bs.drop half
    let pivot := (right.headD ⟨0, 0, 0, 0⟩).first
    .branch pivot (packedTree fuel left) (packedTree fuel right)

/-- Each of the seven bucket counts is at most seven, so it fits in three bits. -/
private def unpackCounts : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, word => lowField word 3 :: unpackCounts n (word >>> 3)

def vectorAt (buckets : ℕ) (word index : ℕ) : List ℕ :=
  unpackCounts buckets (word >>> (3 * buckets * index))

def vectorTable (buckets size word : ℕ) : List (List ℕ) :=
  (List.range size).map (vectorAt buckets word)

def lossCap (r : ℕ) : ℕ :=
  396518514 - (gains.take r).sum

/-- This is precisely the existing bucket check, with the small count vector
obtained by indexing the packed table. -/
def caseAt (lookup : LookupTree) (r : ℕ) (buckets : List (List ℕ)) (word index : ℕ) : Bool :=
  @decide (bucketCheck lookup (lossCap r)
    (countedBuckets buckets (vectorAt buckets.length word index)))
    (by unfold bucketCheck; infer_instance)

def CheckedRange (p : ℕ → Bool) (start length : ℕ) : Prop :=
  ∀ i < length, p (start+i) = true

theorem checkedNil {p : ℕ → Bool} {start : ℕ} : CheckedRange p start 0 := by
  intro i hi
  omega

theorem checkedCons {p : ℕ → Bool} {start length : ℕ}
    (first : p start = true) (tail : CheckedRange p (start+1) length) :
    CheckedRange p start (length+1) := by
  intro i hi
  cases i with
  | zero => simpa only [Nat.add_zero] using first
  | succ j =>
    have hj : j < length := by omega
    have hindex : start+1+j = start+(j+1) := by omega
    simpa only [hindex] using tail j hj

theorem checkedAppend {p : ℕ → Bool} {start n m : ℕ}
    (first : CheckedRange p start n) (tail : CheckedRange p (start+n) m) :
    CheckedRange p start (n+m) := by
  intro i hi
  by_cases hb : i < n
  · exact first i hb
  · have hj : i-n < m := by omega
    have hindex : start+n+(i-n) = start+i := by omega
    simpa only [hindex] using tail (i-n) hj

private theorem tableChecks {lookup : LookupTree} {r size word : ℕ} {buckets : List (List ℕ)}
    (h : CheckedRange (caseAt lookup r buckets word) 0 size) :
    AllBucketChecks lookup (lossCap r) buckets (vectorTable buckets.length size word) := by
  intro counts hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  have hb : caseAt lookup r buckets word i = true := by
    simpa only [Nat.zero_add] using h i (List.mem_range.mp hi)
  unfold caseAt at hb
  unfold bucketCheck at hb ⊢
  exact of_decide_eq_true hb

theorem rowOfPackedChecks (lookup : LookupTree) (r size word : ℕ) (buckets : List (List ℕ))
    (hflat : buckets.flatten = losses)
    (hsort : ∀ xs ∈ buckets, xs.Pairwise (· ≤ ·))
    (hdata : bucketCountCases buckets r (lossCap r) = vectorTable buckets.length size word)
    (hcases : CheckedRange (caseAt lookup r buckets word) 0 size)
    (hgain : checkAbsent (fun x => ! lookup.has (396518514-x)) gains r
        (396518514 - (losses.take r).sum) 0 = true) : RowCheck r := by
  refine ⟨lookup.has, ?_, hgain⟩
  change checkAbsent lookup.has losses r (lossCap r) 0 = true
  rw [← hflat]
  apply checkAbsent_of_buckets hsort
  rw [hdata]
  exact tableChecks hcases

/-- The contiguous loss buckets are shared by all five checked cardinalities. -/
def lossGroups : List (List ℕ) := [[0,5065633],[11444027,15956149,18839146,20243964],[26912337,30638608],[38578498,40662307,41674695,43641686],[49945116,53927628,54675163,56123080,58180409,58836518],[60718867,62476701,64115636,66597817,67058625,68373263,69195084,69590170,70349605],[72394830,74119331,74378084,74872461,75108397,76181648,76376054,76921390,77412843,77712362,78122106,78487471,78599976,79098240,79185847,79426578,79569725,79974297,80065502,80107496,80184699,80220076,80284789,80392235,80455918,80491369,80535335,80547779,80569698,80595970,80603172,80620784,80633329,80639416,80641887,80645852,80649813,80650714,80652495,80653118,80653313,80653542,80653600,80653651]]

theorem groups_flatten : lossGroups.flatten = losses := by decide +kernel

theorem groups_sorted : ∀ xs ∈ lossGroups, xs.Pairwise (· ≤ ·) := by decide +kernel

end A121571Search.Compact

namespace A121571Search.Compact

/-- Packed gain keys for row 3. -/
private def tree3 : LookupTree := packedTree 6 [
  ⟨16572483, 28, 19, 0x18400a30202ac72602855acc86b25618a029ad4acc629a41b5c101dbd4c43ce34e42e2e072aa87e928d054347b0a6d6252560be140d15832720fef409c347c150332c⟩,
  ⟨19318958, 28, 19, 0x5f0a9bc5081d00682c7d5c6630c68f640700020a3e2a8c07c9095a3a16c50858e0ba7f04c9d217de238543ef11d4c23731a764bcadb266e96394a20aa5f7e0c04d79⟩,
  ⟨22483943, 28, 19, 0x5f0a3305c1547e5673351d824afc154b98353af2d33febd754096c0a4c7ec6125054bfa6c8b6e858b0ecc40fda19b136ca8c2cbc031390ba551d74f67246b12906af⟩,
  ⟨26179495, 28, 20, 0x2460c08fdb1d6991d4c207e99099de0332c2604305cf15ebc13084a02a25a2aa912f7917ded1e4b804bd11730d20bd72335e021b21ec4e00bb12feff1c2841c93606c340e606⟩,
  ⟨29541460, 28, 18, 0x41e5ec252fc0a4a7f7815bd9e493589483c6924d51c9a699e829ad98cd137949072518ac5af31bce67e5244dd8c260c78a5672818e510072d0cef4f5a59eb1⟩,
  ⟨32369767, 28, 19, 0x3b27c6c96d22c98f9365e0be3ccd8264e91da46f8e4c07c403c9161be012766ee9d30fd8671e217de661ed618a029ad745065af3045fe021e93cb2448ae1592360d14⟩,
  ⟨35494351, 28, 19, 0x7a5de00718effd420430e55413275423c1b7e44984667ac4411c0c96b57a69887487ab28d625139d1f8c80607b8824e003960a3307211f551a42fcc6ad2128908e531⟩,
  ⟨39213292, 29, 20, 0x3a3961751f01ebd041c3309831847810bef022662e0f305bf9099de4cda01f69b3ff5c1ae2b081631a0722577c07dada7151152ab169501349f0febf001cb10cef09fed32f133e88a⟩,
  ⟨42987610, 28, 19, 0xddf019cb447ed88e9a0535a753088b46bd10c09786cf68c97b4b869f32b081caa83ff0a535b0936132ee086b08018e0b4c22f85819960276a52b94593311e33a55a2⟩,
  ⟨45537361, 28, 20, 0x1522b3329503b0f3ea500ac890bf433742c042031f15b0d625298000fee7258d211da401029439b10a9782a15d8e8de52bcf001cb10cef16bcc26334152fb25bea110ea108c7⟩,
  ⟨49292335, 28, 19, 0x6e1d6be1dcb93d8ee6b23158461dc044a82a9714a6886000719faf47a75cec672800e3450e92b47c20d4e032533a5bf8af487dcd41b08868041399ec307c154b94a88⟩,
  ⟨52674907, 29, 20, 0x796580eb330b71e1543a1a41380559118770332c1e685036110a09e064351be41029ad14ec804fe90fa9f041f11f21005177395921750c0d1f30845213f144c5190883d214ce333b8⟩,
  ⟨56038476, 28, 19, 0x5b780479409c541751fc118c0072c8677889762acb842fbc719fea2f0339403094d198b3eb810e8604456cc5d81ce3609360acaf1a95d0eda85c4b0dd0b089c400a1c⟩,
  ⟨59587854, 28, 19, 0x6ee06effc1058ec7ba4d70aa2de4afad988c74223038cfc0ec02122d8e6866728001cb066f90d72d6579931fb043832d798671f82ea89bc6016e3d0299420d0b37f9⟩,
  ⟨63267630, 28, 19, 0xc4e04476851ce3c970586280a6b44cef0d009261c89f64840c6cf587de8ce126c129adc9fc32e61a79c6aa43d84493286e99ba9c6ba7940970552e8f1786b12b2345⟩,
  ⟨67160458, 29, 19, 0x184941c254e8e58c42a118775e0c09d25cbd879ff002d798ed8bd02b5492092453e3dc49e8000f183158200dcbe5fe79e32133940026f400e590cef06658af4d06f5005c1a⟩,
  ⟨70533401, 28, 19, 0xbd29c5af30560d3084a0039614bc45cff3cf0014d37341e4154b8de09586280a6b48ed20c0ff0a9764556129ada9590703be5d47e2d9c881a5436cc6b6147c4c3f079⟩,
  ⟨73987072, 28, 18, 0x61b78c54567ac620ca0aa5e746e20f1a6e60db86464aab0c5029ad462b03350366b7330b18153aab8358953cc0101da8d37cfe1a9d0ba11e307b03f15f9e47⟩,
  ⟨77231180, 28, 19, 0x1078c35f3085f79a2e43e75c1b5d743091aea7004785cb8dbe028e6641610c3b0698713b5de40c3dac9a81fbf711773a11867cfe463d5ba396f4b829e595c5390a787⟩,
  ⟨81355457, 29, 19, 0x8fb60fa7232234a89210cac058ba1f119861a77de5a02c259c50f2fe81ae18186c2ce645ba2f3e171f010081bc1996002e5209a62d3bc5b6e849b00e5000072c867794a88⟩,
  ⟨84209216, 28, 20, 0xce443f7ee3a3960e7340ce2a0b8070b71e16bcc2335e182d17274e0ac2509de40cfa84c18309dbf1751f0e896217e69f6aa1efc602182259f902a973580128478404070140f⟩,
  ⟨88241790, 28, 19, 0x2d7980d620719229d832cd08244c4154b85caf06658af4d28f64291cf1fd8adb91d02f4180b7092c2126c0281718494a3cb8672817eff1f3261ac4a293086f450d0c5⟩,
  ⟨91242694, 28, 19, 0x6658792e81b088a2690c4d470ea4b98694a880552e635bcfb3805ceb3250e1f48a4896cbfcf15bd78e83e6b4bae37b121620dfd597a405757cd0ea6bd3c6bddb860a⟩,
  ⟨94896165, 29, 19, 0x249d933d622b4d0810db084a573feeb9d972c1906d60821c0072cb9aa06a8e2e61a62c01b02d0d625585e2e42a447390b19724656af51eec8c88fdb6804a0e994719fa10a6⟩,
  ⟨98425136, 28, 20, 0x2a6de16eb6058f30b2fc0f9878a1bd603e5c18381a06f077770463a070e42c9591e48b300c70ddf43bcaa001cb10cef26e6c160940742e27b56084a8184c21c6963ca951cdc1⟩,
  ⟨102725724, 28, 19, 0x3d520476e8ce50352ba234a47fbfcc3d00c48333d62a37c032b439d8e91e500e85114f10862c1fcd0fca0075d4a847879bec0d84482699187706658139ccce500d221⟩,
  ⟨105927133, 28, 18, 0x860d4a4d92dc78bbef17220332c1426a6c9a8cd7a4c2367ac6224098a020a8ce1a7de2fd0835619b18c2ee90c8be23e26399be5a503976b5ce33f18eccd625⟩,
  ⟨109130332, 29, 19, 0x5ca780618c18ca61bba8297c05a143adb41041012aa4a2981afa08c5627f73c890485f9800e590cef76928069b1050cc0a65458dc0db18318c1af4ff2ac1b322d436320735⟩,
  ⟨113217222, 28, 19, 0x6f38226778c2a281f8b4a6b7d87dd486911da4118251ad06dfb41b4c0555fc1dbed19af263f6309282dadccab60361c6f42225b83b93090551064db1494cc3632c26a⟩,
  ⟨117551827, 28, 19, 0x2a03019db41938910664f9700072c8677b3412135dc9817529ada19b170d3e0d8448269b36b61c67e19d24065e90befa04bc082763acd966f6458341617a02039730d⟩,
  ⟨120796121, 28, 19, 0x42fcc09940a767841fb166e39a1d4befc9f03a7d87ee20ec8ed23746511fb7d982c8c56311b32e61a8f9c41afe883c6352e23be18719fa327c28360cbb10ce5006965⟩,
  ⟨124474080, 29, 19, 0x178a11d6aa61251b648181065209e858481b08904d3133bc2b7d8f771029042430924824c48091da47c3b57c3a564038c6512a6c096c58d7a78b71e2be8a3506626b503756⟩,
  ⟨128101663, 28, 20, 0x15550049b04f7bc1fb6234d4b3fab90934210bef272ed9be09263f60ffbe084d61ef98083c60639c10f7137407358651676a1eb50289d7219b106ac740407052b541a573869f⟩,
  ⟨132498740, 28, 19, 0x936183450730512cfa080afde790151f17e428b5aebe90c14658e7573c0a473d6cb78d9e30d35e9e38cfc80bc9751f544b0628005b8f0e58207044431fc00e590cef⟩,
  ⟨135595412, 28, 19, 0x71421961987632886a875ced6eeaeeba7001cb1ad6e0d8e17ebb0d18a6febe700ce42600c5c715eb0610194c0326334d7f095534cb7d683fa2139a8a5ed8b98688fdb⟩,
  ⟨140063400, 29, 20, 0x92665357594c06b1b6c80ad2e036110a857001cb05ab1049b00688e2847801b4412f4403e910de4e19ca00021135f7a30a800a8790bc160b21e0668e3226446ab948dfb015de0f611⟩,
  ⟨143612759, 28, 19, 0xf12a68207c3cb78f29e8da18448c4719f9912f1078c6be616f3190bef121631ad04ba8f88bab6a5f07f7595e8a81079a1c9e339083db5a090d6e85823f6de0e51d4c2⟩,
  ⟨147560651, 28, 20, 0x154dd1751f07d31263f618494697eb46d0c0b477006e92453a08605118ac8953428ada09447177511af4f079c31e9710dea1229a93b40e02f5d46b4122d0e0b71e07c0622c0a⟩,
  ⟨151403886, 28, 20, 0x435e0c446118ac31432263f618494280743ae76348ac0e33f049b03610c2746e083c6099de102c227a383f1d3c9bde0a7e30659d09131817c40d4ec2335e17c7639b5804684⟩,
  ⟨155807028, 29, 20, 0x2535b11e810f9650de2719ca066c0b138541d4c20ade828ba5877b2175c867bd2043b221f8227b1c3a46800a0e483ed10bef0ce8b0fc0b0501b1d4c22ec2c11ba328478354a10af66⟩,
  ⟨160044290, 28, 19, 0x39299074c308e99ca00cc72126c01b08904d366d6c3f47426b5e1b0a6d2922677904f6a2c834c66959f1817c6097988eb36b7dfc792a484c0a02a023f6c29b21501f⟩,
  ⟨163875703, 28, 20, 0x73e17094ec1bc4808fdb08dc9110e836f9e27c365343a85fba118ac54fc960d1419c2f0329a1e54c066d7106970981a43de00b3441d134021af099de3a2293e70108e9a73cd9⟩,
  ⟨168900095, 28, 20, 0x1ac2324730246cb10bef05ae91af4f1f8282bd240697c877b24759b1eaa611da48f66d1285003611104d322ac710bef4d0a2217e606c9201078263f6083c6049b00b71e00b05⟩,
  ⟨172689583, 29, 20, 0x518f28478049b03ba57338c76fcbc1af4f6e6081ac160874802fd60e6de23c069266513abb5771400db5317240a5123742c2535b2b02b5238303611104d3336b614a880038226074⟩,
  ⟨177574631, 28, 20, 0x8604210fd83bb8c75a7237469099de47471049b024c2319eb1036112d239050a4118ac14a88563ec0b71e0185316d992fed42e43a2acf12335e096c53ae760066b099de2ef58⟩,
  ⟨181919288, 28, 19, 0x23b48fc2ad36de24a8e995f455101e544316a50b96259facd7a7c8dfb217de3234e88a311da497dda8e4c025a408fdb6e858a184e42600854752dde0eb9c2bac9e2b5⟩,
  ⟨186096586, 28, 20, 0x28abf240a54ae3c46b410b6422746e083c612b892335e311c950e4f9258a0948a3564a8055931ab5099601174f6bf84040f1054a53742c45747013fa0f2532fdba1cbbb355c8⟩,
  ⟨191688796, 29, 19, 0x61fb75af30126c1953e1814048ec419d5296938c9ec5013e020bef07d1af4f23158c212a5d72241d8498462433424d803172125858bba9edde899de0f7122fd6d9b5b14a88⟩,
  ⟨196086738, 28, 20, 0x104d3336b614a883a69c2746e083c662e3123b970eb097551a1c7402335e030ba2bab0191aa0d5298b1b811da40b71e4cb6404d4b599ea196b00ddbe083c67477138eeb0a7c8⟩,
  ⟨200962242, 28, 20, 0x68d61293b817c40c74205dc4099de072115ef233742c5218308fdb475ab7dbdd2bdc6094f419e6a326a030150036d00e1dc4061c459074cc831f3011d4c24baf50ebe71603c⟩,
  ⟨206071075, 28, 20, 0x4736124c2319eb174aac3d5621acf3326a03084a352ba122e153b8609e55005587551a071010bc9da7bba4091805dba118ac0d5bd0e793036110810d083c6336b614a8832b13⟩,
  ⟨210875564, 29, 20, 0x181686f64a06428049b011bd25d74c6a1d320f5102238013d9104d33754f10bef61b0a08fdb1ff83697074d1b25aa084265245160940ff0e3f92245142b092335e25a9d10bef011b5⟩,
  ⟨216854550, 28, 20, 0x5a1911b8e116dbfe61eb040800618e0b71e08fdb08ad74e13c049b0603ab0e25d00d168e7351da90099de083c64479e4f1243ede23dd9136a4303611104d3336b614a8861b0a⟩,
  ⟨222342523, 28, 20, 0x1b2ab3faea2f8348e73541c5e1426265e94073a2013d27551a03b360c5a675a7295d63163864cb6419c892d9121e8cc2df1858ab015eab0b71e1f98e6bf84099de04ac05045c⟩,
  ⟨228481438, 28, 20, 0xa3b99049b047eb02746e2840266333059ca03611104d3336b614a88322e42f826010248b124defda326a003611104d33b6400cafe2fca731e6313a10228ce6fcbc219856bf84⟩,
  ⟨235000138, 29, 20, 0x83c600c156f0a79bda73ea269758477de5023114f124391941b95d0b71e5a74982018049b06f31e11bc20ccfa6fe790dd823084a326a00b71e0e23f38b2d209a4106d54cb645d71f⟩,
  ⟨242344887, 28, 20, 0x27d4659a7e1ed9808fdb55e6a0fffd00e7a244436170b7d8cf7cb73113933006332e874759b104d3010162746e083c602e6c14a8861b0a2c0d03c978195d09258a1240f76f18⟩,
  ⟨248583672, 28, 20, 0x7dbdd352ba9651578e548a5c90032c3084a1f98029f2c13ae4336b614a8861b0a11d26870b17388616d434f12416d0c3903036c8c53c693084a940ff113cf44d3e4759b6e608⟩,
  ⟨257129742, 28, 20, 0x83b862eea22c64249371a4c4326a04a4d34f1b4c24c64f1247dbdd352ba2746e083c67a4220b71e66cef54c7f08fdb9a09703611104d3336b614a88129e6083c646d5e0083d⟩,
  ⟨263625690, 29, 21, 0x1617c24589209d1b806c2204db505b8f0cdad811fb60baad3e4059e90884650cd9e0232f339f6f746a5747a4223277218bba82e4183038f452e480d844877121072b021ae986c290d391000b7⟩,
  ⟨274149564, 28, 21, 0x1c20d932d908fb04326a04415c5dd2a816e3c52c8813a37020f188491a48c972a508a29726664fa352ba1208434019d3ad504cb641acec80d844209a6336b6235200bed481ebaa6e608⟩,
  ⟨284812723, 28, 21, 0x5b1c5295f0c89492882b8193503ad910b2f8cb5ba3265b20597dc4e8dcc4c7546ded3c65710b69c0e5b1373040395ad1b7b4514000a8caaa3750828711ae7845892023f6dabffe083c6⟩,
  ⟨298305232, 28, 22, 0x754e8085b4e220ae0a11715c93107a422009d446beb7220ae0ea20c234a78940ff212ffc08fdb66b1d0326a0236f689b84f4d1b7c2746e020f18c493b0c9a80534ae82996808fdb09a1645631a⟩,
  ⟨316385644, 29, 23, 0x7b810e813cca5c9311c218b885b4e5ece7a236f6a19efb8ba95859337e2ea56123a889ec8e60dcc1007d7497b39e80b72c0f4844782b3094a1487a4222e49881b9820ec784970ce20a38e426166894a1487cb73⟩
]

/-- Seven three-bit counts per case, ordered as in bucketCountCases. -/
private def counts3 : ℕ := 0x140004200101004008100044000200008800124004120100904004900024001020024100820820104800820040100900820804804020200104800904004200024800140000800060000a00021000808020040800200008800124004120100904004800204004820104104020801004024020820101000824004200020005000108004040100200008800124004120100900040800904020820040100900808004000300005000108004040001100024800824001020024100200800060000a0002100004400092000810000c00014000110000c0000
private def Case3 := caseAt tree3 3 lossGroups counts3

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem data3 : bucketCountCases lossGroups 3 (lossCap 3) =
    vectorTable lossGroups.length 82 counts3 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem gain3 : checkAbsent (fun x => ! tree3.has (396518514-x)) gains 3
    (396518514 - (losses.take 3).sum) 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_0 : Case3 0 = true := by decide +kernel
  private theorem c3_1 : Case3 1 = true := by decide +kernel
  private theorem c3_2 : Case3 2 = true := by decide +kernel
  private theorem c3_3 : Case3 3 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_4 : Case3 4 = true := by decide +kernel
  private theorem c3_5 : Case3 5 = true := by decide +kernel
  private theorem c3_6 : Case3 6 = true := by decide +kernel
  private theorem c3_7 : Case3 7 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_8 : Case3 8 = true := by decide +kernel
  private theorem c3_9 : Case3 9 = true := by decide +kernel
  private theorem c3_10 : Case3 10 = true := by decide +kernel
  private theorem c3_11 : Case3 11 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_12 : Case3 12 = true := by decide +kernel
  private theorem c3_13 : Case3 13 = true := by decide +kernel
  private theorem c3_14 : Case3 14 = true := by decide +kernel
  private theorem c3_15 : Case3 15 = true := by decide +kernel
end

private theorem part3_0 : CheckedRange Case3 0 16 :=
  checkedCons c3_0 ( checkedCons c3_1 ( checkedCons c3_2 ( checkedCons c3_3 (
  checkedCons c3_4 ( checkedCons c3_5 ( checkedCons c3_6 ( checkedCons c3_7 (
  checkedCons c3_8 ( checkedCons c3_9 ( checkedCons c3_10 ( checkedCons c3_11 (
  checkedCons c3_12 ( checkedCons c3_13 ( checkedCons c3_14 ( checkedCons c3_15 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_16 : Case3 16 = true := by decide +kernel
  private theorem c3_17 : Case3 17 = true := by decide +kernel
  private theorem c3_18 : Case3 18 = true := by decide +kernel
  private theorem c3_19 : Case3 19 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_20 : Case3 20 = true := by decide +kernel
  private theorem c3_21 : Case3 21 = true := by decide +kernel
  private theorem c3_22 : Case3 22 = true := by decide +kernel
  private theorem c3_23 : Case3 23 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_24 : Case3 24 = true := by decide +kernel
  private theorem c3_25 : Case3 25 = true := by decide +kernel
  private theorem c3_26 : Case3 26 = true := by decide +kernel
  private theorem c3_27 : Case3 27 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_28 : Case3 28 = true := by decide +kernel
  private theorem c3_29 : Case3 29 = true := by decide +kernel
  private theorem c3_30 : Case3 30 = true := by decide +kernel
  private theorem c3_31 : Case3 31 = true := by decide +kernel
end

private theorem part3_1 : CheckedRange Case3 16 16 :=
  checkedCons c3_16 ( checkedCons c3_17 ( checkedCons c3_18 ( checkedCons c3_19 (
  checkedCons c3_20 ( checkedCons c3_21 ( checkedCons c3_22 ( checkedCons c3_23 (
  checkedCons c3_24 ( checkedCons c3_25 ( checkedCons c3_26 ( checkedCons c3_27 (
  checkedCons c3_28 ( checkedCons c3_29 ( checkedCons c3_30 ( checkedCons c3_31 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_32 : Case3 32 = true := by decide +kernel
  private theorem c3_33 : Case3 33 = true := by decide +kernel
  private theorem c3_34 : Case3 34 = true := by decide +kernel
  private theorem c3_35 : Case3 35 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_36 : Case3 36 = true := by decide +kernel
  private theorem c3_37 : Case3 37 = true := by decide +kernel
  private theorem c3_38 : Case3 38 = true := by decide +kernel
  private theorem c3_39 : Case3 39 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_40 : Case3 40 = true := by decide +kernel
  private theorem c3_41 : Case3 41 = true := by decide +kernel
  private theorem c3_42 : Case3 42 = true := by decide +kernel
  private theorem c3_43 : Case3 43 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_44 : Case3 44 = true := by decide +kernel
  private theorem c3_45 : Case3 45 = true := by decide +kernel
  private theorem c3_46 : Case3 46 = true := by decide +kernel
  private theorem c3_47 : Case3 47 = true := by decide +kernel
end

private theorem part3_2 : CheckedRange Case3 32 16 :=
  checkedCons c3_32 ( checkedCons c3_33 ( checkedCons c3_34 ( checkedCons c3_35 (
  checkedCons c3_36 ( checkedCons c3_37 ( checkedCons c3_38 ( checkedCons c3_39 (
  checkedCons c3_40 ( checkedCons c3_41 ( checkedCons c3_42 ( checkedCons c3_43 (
  checkedCons c3_44 ( checkedCons c3_45 ( checkedCons c3_46 ( checkedCons c3_47 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_48 : Case3 48 = true := by decide +kernel
  private theorem c3_49 : Case3 49 = true := by decide +kernel
  private theorem c3_50 : Case3 50 = true := by decide +kernel
  private theorem c3_51 : Case3 51 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_52 : Case3 52 = true := by decide +kernel
  private theorem c3_53 : Case3 53 = true := by decide +kernel
  private theorem c3_54 : Case3 54 = true := by decide +kernel
  private theorem c3_55 : Case3 55 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_56 : Case3 56 = true := by decide +kernel
  private theorem c3_57 : Case3 57 = true := by decide +kernel
  private theorem c3_58 : Case3 58 = true := by decide +kernel
  private theorem c3_59 : Case3 59 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_60 : Case3 60 = true := by decide +kernel
  private theorem c3_61 : Case3 61 = true := by decide +kernel
  private theorem c3_62 : Case3 62 = true := by decide +kernel
  private theorem c3_63 : Case3 63 = true := by decide +kernel
end

private theorem part3_3 : CheckedRange Case3 48 16 :=
  checkedCons c3_48 ( checkedCons c3_49 ( checkedCons c3_50 ( checkedCons c3_51 (
  checkedCons c3_52 ( checkedCons c3_53 ( checkedCons c3_54 ( checkedCons c3_55 (
  checkedCons c3_56 ( checkedCons c3_57 ( checkedCons c3_58 ( checkedCons c3_59 (
  checkedCons c3_60 ( checkedCons c3_61 ( checkedCons c3_62 ( checkedCons c3_63 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_64 : Case3 64 = true := by decide +kernel
  private theorem c3_65 : Case3 65 = true := by decide +kernel
  private theorem c3_66 : Case3 66 = true := by decide +kernel
  private theorem c3_67 : Case3 67 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_68 : Case3 68 = true := by decide +kernel
  private theorem c3_69 : Case3 69 = true := by decide +kernel
  private theorem c3_70 : Case3 70 = true := by decide +kernel
  private theorem c3_71 : Case3 71 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_72 : Case3 72 = true := by decide +kernel
  private theorem c3_73 : Case3 73 = true := by decide +kernel
  private theorem c3_74 : Case3 74 = true := by decide +kernel
  private theorem c3_75 : Case3 75 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_76 : Case3 76 = true := by decide +kernel
  private theorem c3_77 : Case3 77 = true := by decide +kernel
  private theorem c3_78 : Case3 78 = true := by decide +kernel
  private theorem c3_79 : Case3 79 = true := by decide +kernel
end

private theorem part3_4 : CheckedRange Case3 64 16 :=
  checkedCons c3_64 ( checkedCons c3_65 ( checkedCons c3_66 ( checkedCons c3_67 (
  checkedCons c3_68 ( checkedCons c3_69 ( checkedCons c3_70 ( checkedCons c3_71 (
  checkedCons c3_72 ( checkedCons c3_73 ( checkedCons c3_74 ( checkedCons c3_75 (
  checkedCons c3_76 ( checkedCons c3_77 ( checkedCons c3_78 ( checkedCons c3_79 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c3_80 : Case3 80 = true := by decide +kernel
  private theorem c3_81 : Case3 81 = true := by decide +kernel
end

private theorem part3_5 : CheckedRange Case3 80 2 :=
  checkedCons c3_80 ( checkedCons c3_81 (
  checkedNil))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem cases3 : CheckedRange Case3 0 82 :=
  checkedAppend part3_0 ( checkedAppend part3_1 ( checkedAppend part3_2 ( checkedAppend part3_3 (
  checkedAppend part3_4 ( checkedAppend part3_5 (
  checkedNil))))))

theorem compactRow3 : RowCheck 3 :=
  rowOfPackedChecks tree3 3 82 counts3 lossGroups groups_flatten groups_sorted data3 cases3 gain3

/-- Packed gain keys for row 4. -/
private def tree4 : LookupTree := packedTree 8 [
  ⟨32490332, 19, 17, 0x161d456a210293b0ec8cadceae082f1cb95d4d404781cde05310b428aa5c9605105e0127c1c1683b8⟩,
  ⟨32947604, 19, 17, 0x13524328a2a3e22acafc7ccea85e0585f781e64143810b1081217545e9cec7795b8f11ffc27f463e1⟩,
  ⟨33420531, 19, 16, 0x866b6dd49b0728001cbe0920d161f477c46cc7c01c61cf741c31cb12552832754a56771a47e⟩,
  ⟨33880745, 19, 17, 0x6d125e8803821d8783a859f5a99600fa3afab44a98021100c2841e440de11f112101ae58b1cc4057⟩,
  ⟨34283872, 19, 17, 0x57a4c31c463a0b270ccb04ed41bf3102b8d8443b008ad700e596ac49360688e362f030f84ea3313d⟩,
  ⟨34632994, 19, 17, 0x152c7ea505e331b2b84d64cb3a9131493c890f86c2268040d708fe8939a8361c82d1934221dde19e1⟩,
  ⟨35326718, 19, 17, 0x39d94396067f894c196cfc4c48e89644bb082c41b6b21b41f2b099415b16a14420fdacdc5bb7c83c6⟩,
  ⟨36078189, 20, 16, 0x6ef820e3466f1c747342269c569d116129ad71171c68817c0ea9b71e09e154bb50bc6735a8a3742e⟩,
  ⟨36534094, 19, 17, 0x69b04e6a601317eb00e7cf0ce226624391b076aa2a7ad42e3d8be1858e699de0e320b970552ede09⟩,
  ⟨37049413, 19, 16, 0xe734777701cb336611090e8201f7204113d92c5101cb55d180e63638e23f08952a9756614ed3⟩,
  ⟨37392209, 19, 17, 0x69105208a7c116d1930818e916c0b048a22eadbc9ceba94cff90e0c3bde8d906026e71f85be82f5d⟩,
  ⟨38090027, 20, 18, 0x42b0b07b00940c27ee006382d0a0dc7849b00fa342c120820812aa09da8569d00e5866f91ae58616410d78585e⟩,
  ⟨38639156, 19, 17, 0x126c062e41ebc33a4832f617de049f3c1cbca2c18b91231316da01903b00340f24d83971c2052209d⟩,
  ⟨39115117, 19, 17, 0x1ce026d1e29ad4cef0e510f74c1b1f1a6528c9c2836435d00bd901d8e50c06e9794f2180c102c42f6⟩,
  ⟨39588169, 19, 17, 0x189c150f233501b0894ad42b623b36309b991bd6810332c2739cdef8c0a8048e18c1882e4ffca2ca4⟩,
  ⟨40029604, 20, 16, 0x1cb71d713d22a97399e2311332cbaada41d64aa5274185363b32b4643b2672d33c15c1a8e9a29ad⟩,
  ⟨40421756, 19, 16, 0xbce950a43588c9ec19381625051f32f136114db51a4f5e3e3e9107f3d65b082f2deda2d8c3ac⟩,
  ⟨40836691, 19, 17, 0xe7a0db3e162731ce18a4d59bcda002ef899d501f4ee1dc21e49a5946c226e431d0a0072e19de33a8⟩,
  ⟨41356740, 19, 17, 0x79c6846e433e55ce182b014fc6659d4898bbe1892c249b028172ecac892620d53200ab7a0216c971c⟩,
  ⟨42050730, 20, 16, 0x53649ba8743040470969c7abd347a7c810a1653b1029a91d6f8f89d6de27ba43e25d0d160f521b8d⟩,
  ⟨42645152, 19, 18, 0x7e602677854d72b7ac4080080cc21d007e2cb71e23f6c889c008ec065a0aa5c509a0305448858600048ce⟩,
  ⟨43155927, 19, 16, 0x4d4b2fd76a0772115df83b0f4a3849b061edf7eaf3683ae7575976e90aa470c7f0613588ddbe⟩,
  ⟨43707891, 19, 17, 0x447694738cafe0db303cc43f6081a5034c3960a30a816f80aaa8072c30d897982e75a25d862acc742⟩,
  ⟨44271489, 20, 17, 0x16cc826f61d74332c1b0996a786fea99fe410b008f067aaa2693135019b0679e361105f517068aeae4578⟩,
  ⟨44693650, 19, 16, 0x4fe93ff243d410e730ba353841f122b54ac08959fb4251773a6542e4a05b67490cbdd52936c6⟩,
  ⟨45127503, 19, 17, 0x16af46658509a17360bb9637461cf71b08936d4a5d2643510573c60c34d891a414d683609b4223611⟩,
  ⟨45567486, 19, 17, 0x72ca5e2b9fe7c3df69e8c23a3e3d2e589406cad005b17331c90e0c202c69591dc02db740082bbef⟩,
  ⟨46141254, 20, 17, 0x16853adb4112a2a9770339d5b86f344c2c33b682cac4e8c49bb1d8c9f7b8072c0a0e0e4a1015cd72da413⟩,
  ⟨46626008, 19, 17, 0x3da8481e60a1cb9868c31852083611020a279540ab03f9202100658058612ceb354713a1035c309a8⟩,
  ⟨47126223, 19, 17, 0x14059e6d0935e1ef91e6e46bfa038ee89a086bc6d8c56cb06269482474cae33f1fd12735209a62f5d⟩,
  ⟨47736248, 19, 17, 0x1f4e52ae6331a1bb8039e869c8c4465a2d882c487400610162e8e9e84ec01a6cae72ab4d1e7420e7a⟩,
  ⟨48221860, 20, 18, 0xb304fe9083b413d23094c457e1f3c570a7011e051770e7b007051653efb520d40c3f2d0ecd8140f0c9807f37⟩,
  ⟨48815966, 19, 17, 0x25a41283b7ec174c88608291e2d8403991afa0c86a473236a281ba50a6e2a9729898a6b46da0e1dc⟩,
  ⟨49230989, 19, 16, 0x1cb2efb63290a0e3a853638897683c6d29694f476fb11b57e26410e01cb108b17262d0aeb6d⟩,
  ⟨49684002, 19, 18, 0x1021b276fc265007fa843b20b4c86b7214a3c243e076f475230c5e00cd60fb8cd709633b41726826902a97⟩,
  ⟨50302669, 20, 18, 0x1c08c25393e673328b106851da435064326d1b21c3f9e19ea82f8c01ab9b35023f6c8dc90dd5854bc213583528⟩,
  ⟨51138246, 19, 17, 0x1a8a99c54c7421b0e0b9108706404307be05778b8668a4607cc0407aea4e27572ea88e63c5ee31bc2⟩,
  ⟨51638548, 19, 17, 0x13a2c0e7ca39c3aa8963cc1fc6a31943111cd94072c66f967c0c456e2ee6743d7f16b402493606c92⟩,
  ⟨52329700, 19, 16, 0x2dd6209d2904463a53641d806a66d1a2529778670b275b1249b0126a23a761ed407606165c5a⟩,
  ⟨52678776, 20, 17, 0x525306d10980a0cbd19a828cc86cf60816541e8d845021a83c630de0d8440422adf62a66026f403970cef⟩,
  ⟨53146665, 19, 17, 0x2ef6ee9c01894688e02dc6c2213504cef15e9447c862df00e5885180478372f24d81a23912ecf8a2⟩,
  ⟨53724243, 19, 16, 0x83c61287c5457101697c317221af711328cbe7579dee1f8bfec53770c7243a141bee9ed983c6⟩,
  ⟨54271778, 19, 16, 0x327104770558206f332cb2fc54bc435e616d102452b5642849b0728001cba787656876eed39a⟩,
  ⟨54682250, 20, 17, 0x289d3608080ae032c3f39bb5646b1079bf34b29a2f0362c5d51ce17880c424d2585e262babd98a8b63cd6⟩,
  ⟨55286960, 19, 17, 0x1579808ac455a131e03f546c90ce8b709506b84105e47ecf5483f474413a23f6046c00e089ae03611⟩,
  ⟨55741480, 19, 17, 0x7601fc9713e20bda8fe886c2210793cc91eb20141def9873b1156b86bfa83c6060a8759cc7660396⟩,
  ⟨56290274, 19, 18, 0x692b54490d3a10e42c0db507aa07c461edb1751f22eac8ffe054502e9ead3744701126c037f507170c6ab⟩,
  ⟨57043794, 20, 17, 0x4cef20f18572420b13a5e0cc30435e676d19389ede929d93abb26728d2a0236a7e26193016da5216220d5⟩,
  ⟨57540115, 19, 17, 0xbf58160b06d5133d1f4888aaa2182834ba60690b4035a8154bb7824bcb06965253a59f1c8dc0023c⟩,
  ⟨58104384, 19, 16, 0x2ca126503638332c509a6a3a2a9741fbb371e25d00e20c34577f7a0b5c1a27ac49b054ae083d⟩,
  ⟨58465941, 19, 17, 0x81bc665802e58269ad3bcbc480b6e26a5926c0c4d410166708902a549b2a5af08b7826f4039681fb⟩,
  ⟨58928174, 20, 17, 0x2e27065853bc83fcd47edf2ceccb00a7c133d48e9956e3c2c2131dd14d906ee612e818d5b506412d265f2⟩,
  ⟨59513408, 19, 18, 0x41905b6fcc59f0c2e849b026ae06daf06b10dea11463cba763d36428cb2b17a1b4b2b2f03fa90bd7420d5⟩,
  ⟨60267621, 19, 17, 0x1015c826c4f100d36707a33ce494ec209c95631ce683e4f47eda3724547c6a09268a8be30c1a436c6⟩,
  ⟨60899983, 19, 16, 0x775223813d986054ac0340e0d0001cb2485668e731f0e7a2c5d3a4b41fb2893b71ebbef5c88⟩,
  ⟨61268526, 20, 17, 0xa82935ae23b423113b9c0254cd925810647ed98e35078c49b00d7d27090160a0d4e0360b0858fa722789⟩,
  ⟨61795033, 19, 17, 0x72c4304392f24d80d84464fa20820955045ea53cc2a9775aa86d10a148dea01d060121482f49cd4⟩,
  ⟨62189359, 19, 17, 0x70ac35361c9423426bd3e828a139849f7b715809b447201b08c134cc23a1ac724b0926c0a05c9e9a⟩,
  ⟨62788094, 19, 18, 0x384e8069b0742e03c9452801cd1caf580469c54bb242c084a802131500b0b1acce99133dcab0627b3852b5⟩,
  ⟨63536955, 20, 17, 0x34be65612d68600891ac4005214d363b4110d7a67795becac2543edaeb88520801cb6d410c9b40a2a0db5⟩,
  ⟨64148228, 19, 17, 0x16ba4109a329a5b5ba09ec766c59be0b9315308242b06970ceb508547de201cb2978a0f18182a2a23⟩,
  ⟨64587174, 19, 18, 0x29de32628229058810e12a0dc28204d041e4632904f4a335e245b48547187b4a1200b4281d2b26b703366⟩,
  ⟨65220932, 19, 17, 0x2304b2ba081a552929059269ba3866ba8fa2eac969021a5371b00d9da18b410b314f1ae9830407891⟩,
  ⟨65961295, 20, 17, 0x1b4631d0828c6496124d8140b8e42249b064698c2d0bf5bb3381e6d80e6cdaeb3d65712e834582bbcf611⟩,
  ⟨66600597, 19, 17, 0x20c16e3c04f8172c1722c4e760ee10fc589dec1b6a02f24cff9ca000396041c8469be3e41c64435d⟩,
  ⟨66962598, 19, 17, 0x405e5678696c5154b84224d1ac64aa57b3054addf501016426b172c40cd616d304ce08044263602e5⟩,
  ⟨67407260, 19, 17, 0x14bc40f8049b034471665522622a972e578ccb1be80d58017fd114387d2254db099793cef6e360c8e⟩,
  ⟨67904725, 19, 16, 0x75cb31bcdc565dba35883c7e36e8032c6c9210781853acf2219918ccad2e3611501b30f2274a⟩,
  ⟨68393868, 19, 17, 0xd84487644ac03b308ecd9da34361154486bd3c467a422b0a7914290197b0bef6832c4e58141c8c12⟩,
  ⟨69104149, 19, 16, 0xb71ee5823822c7db0e7a05953260677e28387d39ff5fe60a34485fff98b313fa2c5d7c4649b0⟩,
  ⟨69680765, 19, 17, 0x44198b0bc3fa24e6a119acc7669dc600e58da522ee6254d203b0a862e61ae753045f903c4a94a0558⟩,
  ⟨70234174, 20, 17, 0x259aeb3cdfffc1024083ce722466a0362c51c0a4f04c3daadeb143e262d19c8460540d8b819acceda2b88⟩,
  ⟨70897758, 19, 16, 0x96920d5c62a7d310695345257595ceb3b42e33f67490cbd7d22083d869057970352ad34ec1a⟩,
  ⟨71352512, 19, 17, 0xf15808020f251b08c05440704c1c306f2bd0053996d64262e39672855ee0b1a0fbeb955833f283c6⟩,
  ⟨71915104, 19, 17, 0x9d9c44929864505eb5f3074ca00d162d302c4c236a7e261f0e8d8453db74d54479395b8c5b8a22df⟩,
  ⟨72436806, 20, 16, 0x65466be2709473a213d2206f332c02e52f8c1e29796f3dafb4efb6dd49b0728001cb8e1001cb7d14⟩,
  ⟨72888910, 19, 17, 0x1f0181bb6de8a68629bb8044ed41b01e249dddd6e3c0db559f8239c9632ec7ab2dc029449c7f3343c⟩,
  ⟨73639523, 19, 17, 0x3c3e01370375662e3935acc3da3b3117aedb50c0b95490520fdacdc46bfa83c671a73188c936ad625⟩,
  ⟨74318464, 19, 17, 0x1f1194b8f42ae365086298c23a3d5b39959bc50fa0c160b1b63065a0936024302bacafd6e46b502ce⟩,
  ⟨74928248, 20, 17, 0x443050d6c96908fdbb75b24334f64492c233628503c64c02499590f052342dae0ad46328808f2a248e3c5⟩,
  ⟨75639243, 19, 17, 0x8608c4882ba0446b81ba438d88eb83e9b84fe8552e5caf1996139cd0c0b169b010880c5999f40af2⟩,
  ⟨76123997, 19, 16, 0x206f208212aa02e53f16742e518fb4ef94a5223813d921af1428728001cb5ab129f71fb9688e⟩,
  ⟨76475492, 19, 18, 0x31510b7ec049f327b0fc0b07d5430c60d8442d1834540066b00710375618310adf685f98265000cb02d0a⟩,
  ⟨76976537, 20, 17, 0xc9d068b025a870e467d404ed3cbfa1ae11e3b02838cea91bd21614adc793b7ec18659cc82a882bbc5cb1⟩,
  ⟨77586792, 19, 18, 0x102429f8c659d23c80021114293000503b450b817fbfca8792f0582311098a8cf7116975133c6d32c1b74⟩,
  ⟨78545780, 19, 17, 0x6db2020f29cb51b0898ecc281e32602d588d4142956688ef1ca8d870d58ea1e5162e9edac01b63e91⟩,
  ⟨79103532, 19, 16, 0x435d034627518babf987083d71792373ddbe83c65ac459ca361140eac3e9692813fa1cbcb188⟩,
  ⟨79641090, 20, 17, 0x158602c15afaa2cfe8c3b8ccb09ce69ce27cb2819645f70551e26a5816b4e57529e641e318e712b2c79db⟩,
  ⟨80224326, 19, 17, 0x23f6ca56a9dbfb9063aea51e108fdb7c819b24820f180b724b08e994182a0336281720f18936082a9⟩,
  ⟨80951789, 19, 17, 0x71d02481e8e7202b91edac320217b931e80e8510a8e4a613563b89741a2c862c361409960d7d00d87⟩,
  ⟨81535266, 19, 17, 0x2433481000930162c0b018d7ac4b4847eda2b5f05a20a8d526ca6d5c378ebbef2e440ccb0a134435e⟩,
  ⟨82086204, 20, 17, 0x22f60f76a5712209d5b8f388fc5eba0c0865b89043803975a1c0c9c1aa38423a427f5c0395da86b602a04⟩,
  ⟨82655132, 19, 17, 0x4059c67e63b3182fa9718aeae4d6b1b2d8b9b0f386697c33a4832f617de285f5b210600a0b710bef⟩,
  ⟨83260910, 19, 17, 0x36f7b9b8250a41465b27b03ad643b2444024d0901bc4c1c1b63020bcb5d2e9610db92a9f0057065fd⟩,
  ⟨83898088, 19, 18, 0x49b00a9f83a5485f9801cb09d4484a80dae02a3e4812803825f4d44961126c0339a072503054069b139d4⟩,
  ⟨84530068, 20, 17, 0x17ae86b706da05ceb4278959e16e3ce5821c112b7a0bd2e01cb664c1015e3ca8b71e3e03073d016888e9a⟩,
  ⟨85108453, 19, 17, 0x2ff25a2ac0d4b0872b8cfce33c8fdb14be0b428c84e2a970107926c021e02082095520060faf953b8⟩,
  ⟨85603297, 19, 17, 0x25a466cc83b85df79722065340092284d47a047f4435fd1b08836d446221cef231d039e89ce013fa⟩,
  ⟨86028232, 19, 18, 0x8605087785d6e020bc2a3e19bcd174f1352e86c6591a4225d633c8d7bb103c454a50a32c577c23f6c5364⟩,
  ⟨86913996, 20, 18, 0x1771036c6088b440eb1c844f98707c1424b2d557c2f8c19d50c5a68d08c8e720839890b10dfd4341821d202fd6⟩,
  ⟨87747387, 19, 17, 0x2cdc419f283c6060a9dbec2d9c2a4000e5b5add393a6a8e09518c2ea5f60b976250b1ce8827a435de⟩,
  ⟨88277759, 19, 17, 0x4ae26be8aabe81418a4e6482a64d6b2e75e4a1cfa4474cf24d80dd5a1d75a9e74a278d84430ae4684⟩,
  ⟨89079874, 19, 17, 0x479a4cb3a60b41b088da0420f05b70142b0e8516c84d5bd1bd5198e49360361103359ea88160a0101⟩,
  ⟨89499968, 20, 17, 0x4cef3d5a81ed280720fc5d6810618c15de26a5995a086bc89e11d32b8cff6556347f14be2712cf8582082⟩,
  ⟨90190926, 19, 17, 0x1adc8a1488e7211d619a3a9510c92200e5b5adc6c70e56b68082e3c4e95a1a5d474d10bc0e85c278b⟩,
  ⟨90817689, 19, 17, 0x28393034411724d80680dac4b5bfb44481f10c202c520d1bdd9ee2464daa2bc4cfa026e4b0bc21af⟩,
  ⟨91375441, 19, 17, 0xd844ce920cbd1a288072cb56249b018b94203dd8ca86a814910ca68c88ccafe1f489dddc8c74209d⟩,
  ⟨91851214, 20, 17, 0xefe88835486bcc446890681a7cd3b276fb4a7a0127f33966bce9d722539450bec2aa60f52dadc7c4e43b2⟩,
  ⟨92660540, 19, 17, 0xeb9c8b4811b5394982e4d50f2bc16590f19a395bd0072da1ad80e0a7b3708bccf58ab4d15ecc4f89⟩,
  ⟨93401195, 19, 17, 0x2d946658359d0c6b23f6e198a8fdb0108900d44e3e5148c2610d8d5d7ce1024280dbfff41cf458f3⟩,
  ⟨93938753, 19, 16, 0x4b4859ca3611a85701cb1f8b3b2649b0688e7b6bea8c211336114db5639c160c1b442232bbef⟩,
  ⟨94338158, 20, 18, 0x996010780e850a7c811d7d3abb218b0fe6802c14f4691fa923e710d7f40db51d84467e31e930c7421771091c2⟩,
  ⟨95083787, 19, 18, 0x26a00d84451370bf5883c618c61a712020f418601132c2f8c25e62d66a24d090bef16c1da06f1dddc1434⟩,
  ⟨95892212, 19, 17, 0x139f51bbe3093b606c368c6c2304d30d363bf1e34a51231719f8263cbb74da9a1f09044e9078c40bd⟩,
  ⟨96626153, 19, 18, 0x387a71570528a09940f5dc163cc41fb08e584d6b109c0536418eccf5d590478123d42d9c131a2e7483f93⟩,
  ⟨97337796, 20, 16, 0xd419073e297c2d0a676d3271518f208212aa4e733d382c44b71e7c06663949b0223813d93756cd7d⟩,
  ⟨97748565, 19, 17, 0x506c041aa2f8c4b628034ea51af43e85f78725027f42a5b03358bd74d2ca28cb73abadc7a526817d6⟩,
  ⟨98378399, 19, 17, 0x1e5bde53d983c4a238d7f500880382c36308aad6e06388326d4903c4a94a68d2321421b847aa883c6⟩,
  ⟨99039370, 19, 18, 0x2904141cc0c8e229483a31150a54a888c0d85dba195a0b344356f4e7930d64c007e204341853176240dea⟩,
  ⟨99690346, 20, 17, 0xce501738012b249b01b08a5228e09234c95b8f09560ad5ce4361b0e18f083c36329a2ea0853f9b0929ac4⟩,
  ⟨100259982, 19, 17, 0x6bd3cf387e97133641df640ab15da60d7daaec039282311c24a7bf54065873cf82e01c405793a5368⟩,
  ⟨101182382, 19, 17, 0x1ab1eaad8708832321477bb50c000a03780bf58c63083c632e1099413eeeaf583092a511d1d34a233⟩,
  ⟨101921382, 19, 17, 0x331380396650c291007e2c6c705eb40374a44c4aeb35cb0294f8cd9907701a6c3d443294441aab344⟩,
  ⟨102464167, 20, 17, 0x164bf506c56d040800bef030547b36b71e0582a135915af64c141e318e721ee28f407b344af63385ec651⟩,
  ⟨103340749, 19, 18, 0xbcad0a41121844a79863290827499de0c92a1835293648da20a5f02d0a020f486a8172202082046d400f5⟩,
  ⟨103985770, 19, 18, 0x2fed406198361190761b8e1103401c610577820332433423ec08494049f076640cbd01c7092c21c844d755⟩,
  ⟨104714872, 19, 17, 0x44880b2c0ba621b6318c60022049b08de9122f5643c668e8146ba0651fb60ca0346b0614c3434f6ce⟩,
  ⟨105347569, 20, 17, 0x41e30b9b03688b71e058294ad434d83e911938aaf74c91252951b0e2bd9804223611863f8072e19df07a4⟩,
  ⟨105995631, 19, 17, 0x16dece620fc0b22d28da42cdb10d960ab49b9743be67beb33aa26db819d201cb2d588405820f091b0⟩,
  ⟨106586272, 19, 18, 0x83c603458568642fbc03828f9c40a0e05fd413fa3c94c0d460a32c48362f274ef8634d400fef126c00e52⟩,
  ⟨107196401, 19, 17, 0xeb9d451e4f84202b90d79888d18ac9170fc5473b3430c62078888e027b21e94731fa79540ab15e2e⟩,
  ⟨108037086, 19, 17, 0x1352e0409730d06da9a5f137aa326d18dd839e8766d63fb52894d5f930ba018141e3405fc3f168fdb⟩,
  ⟨108849390, 19, 18, 0x1fbf25be041fb126c069c128002493759bd83dce16448b2dd16ba473a204f480d1612d208fdb0fe881079⟩,
  ⟨109512724, 19, 17, 0x40d611fb6104c19b303ec8ce920cbd2a68a1d2012d2266d08da9f898ae0633d401c143aeaa374c62c⟩,
  ⟨110069645, 19, 17, 0x7b384ccf48bda1d3bad9093a3c967a3ddbb8cfccb4c9bd347db0d8449b6a61a32abdbe1e86c2230ba⟩,
  ⟨110823423, 20, 18, 0x9d4438e94782032102677883c6232827cb80072cd6b70d8e02f8c79a4ca51210914369c26bb882b6230485ef7⟩,
  ⟨111629572, 19, 18, 0x96901ad086a812e600d162fd6c6d9f1015de877019ac29041c3686d4d10d7499de2fd9469651f01a01cc⟩,
  ⟨112284064, 19, 17, 0x127e09a6825535ecc1cd11fb6e75324d81f64c9ad6585e09fd3c94d6e3ce6de045438cfce7aeb654⟩,
  ⟨112992379, 19, 18, 0x7931aac1c941d0190bef81c30d2065bf4878fa10200209d103c454a50fe8822d71e7f415de1ebbc49b0⟩,
  ⟨113656791, 20, 18, 0x16ccc082f679a8518f59d48b25f0b3183e01126c006e97526870a02181436110db407b4e0c1f4223804f66d239⟩,
  ⟨114461194, 19, 17, 0xecd8f0764d6bcf28379a003965ab124d81a2396689d1340590040900cd699de477d8fa47d6a004ea⟩,
  ⟨115155885, 19, 17, 0x1ce88c23b9ca02b0f8406806582410113a0d844fffa3638274f61b8884cc265073b117ef00f623271⟩,
  ⟨115766941, 19, 17, 0xd5f8bb8886a842a3ee4a86bfa83c612010eb9caeb2f32f77c3246e4a30d5dc96a59d06c039f6b71e⟩,
  ⟨116542921, 20, 17, 0x9d5e7c0306a63e6747edacd11ec22049f346b1b6b8435e99deb0c255c6dd3159c89e5c94360071425890⟩,
  ⟨117601443, 19, 17, 0x2c878cd1c9fac1b08936d533bc1d404cef12e90270224a115180ca6b78902904336ba372459c8e404⟩,
  ⟨118172379, 19, 17, 0x1a5b81a0e83c60f388acfc62e485ac058280845aa53af4f6d81020f5f13e08daba8fa2ead50f25e5c⟩,
  ⟨118823081, 19, 17, 0x448c55a5c361138808dd58b8f828cb107290ab04bc45de4d7cc029a84ca04642083c02b325e883e91⟩,
  ⟨119371602, 20, 18, 0xf8c11da45b0ce19b107dfc4b4823f6d60741f5b42a3e10d7830b9015608e35191a4123510200618e747414262⟩,
  ⟨120307015, 19, 18, 0xb059a164639c3d754199c038cc81a8189e0c8d3016e0fc0b2dc787c063c6e4da0244291018607078c9ec⟩,
  ⟨121142278, 19, 17, 0xd84609a67992102612b00c66c7b6bb9bb8a410d9241078081259fadd7ce83c61fd1028386490607e⟩,
  ⟨121740178, 19, 17, 0x3ad553162ebe3af558403c7ad2ce862ce50d844c418a2c76f1fa9f21288e107985f78df604623af4f⟩,
  ⟨122555160, 20, 18, 0xc4a01c233462849b02517a78b80a264854f0bca006e9236847732007691da429bb836d038771a22600e08c5c7⟩,
  ⟨123333249, 19, 18, 0x5364405e40db5103c454a534751364b1e5bc3b961a5f04d8c628019ca00e088f88504fe801cb433be79b0⟩,
  ⟨124246619, 19, 17, 0xcd99077028cb09359034109ac0f46f02914c3061754bbc13a8833a27577e30d24ab8e9bc182b1f74⟩,
  ⟨125075405, 19, 18, 0x26d814bad0bef3760b084a8d4f82a3e0be3036111861c2faa1771015de04f48e23f0127e3c0652a200382⟩,
  ⟨125981558, 20, 18, 0x2677902c2008467827036d4b0da0a31049b0360511bc2333e8a87926778223816544bf5b33c247d341a3592cfa⟩,
  ⟨126893871, 19, 17, 0x126c0bd4e01cb5230840580dd2518ff9d58a12cbb740ac80da20b9b17af606b91c7480eec93604f69⟩,
  ⟨127308906, 19, 18, 0xbc9d0351c49af26ef0c6ab072506ab40bf5866ef1ffbf2e871a40528e318474b71e27a3446f50e0882e17⟩,
  ⟨128073154, 19, 17, 0x2fd6ebc6109155b8f0614d93d857d11465876e40ab0c44672d88cbee43c5751f3e98bc7a829d75d21⟩,
  ⟨128938511, 20, 18, 0x1463c3fa20ef254c262f39c49b02606836119714475e8067ccf1650a8f8b34432bf809ee253d06754086bc99de⟩,
  ⟨129673558, 19, 18, 0x4ab586f78ec6521aa08fdb39d4c49b07b66085cd02838066b2677aef58398280e422433417160ca683172⟩,
  ⟨130581062, 19, 18, 0x1477f8cd79b95d2850015de04090082f1565488290127c0d161c8440c15212727a385d2356fad0fe889cd4⟩,
  ⟨131523264, 19, 17, 0x26c4f72c1445161d98638a120668e2ce50d84515ae2311492064844a14816b080fe1352dc67e19fe⟩,
  ⟨132085223, 20, 18, 0x670096909d4436387d748435e12d201b44176e816dd2eab43eb8021a8d5bd672800211a100a8879126c113cf⟩,
  ⟨132979887, 19, 18, 0xfc0b1406c20e60e35c83c60b9b0c8d3771510fd846e8e8478041e1b6c82b4b83611136d45aa20072c5ab1⟩,
  ⟨133908411, 19, 18, 0x4107337b44fb72dc7974472151e071420f180c150eb9c4d4b02838055859fadaf4f1e70ce49e4134c1016⟩,
  ⟨134747324, 19, 18, 0x668e95088ce421edac47fd354a406e9266d84b48580f00554202c413d94134d051a8b20c43b205778f611⟩,
  ⟨135714892, 20, 17, 0x3e98839e8a546e5b15b7780844a5de113924d81b7a95bd01f12bb5f3d7559446fd1d083c8f3c950f23839⟩,
  ⟨136389315, 19, 17, 0xb9b0a94af5e301c13789daa3e36d03b2f065f401ac1bbe826991a100659ac23a07184fe80e94eb09⟩,
  ⟨137034586, 19, 17, 0x580f133bc0e0532ce84f48fabfb95d71fca65829511733e47ed94d90766cc5a61f968405989adaf98⟩,
  ⟨137963830, 19, 18, 0x149ad8243413fa3c94d3abb4cc908fdb670bc2f8c00c38948a543080db557ee4750908c451f51af9011393⟩,
  ⟨139149566, 20, 17, 0x26b591e25c4ba83c695c49e70f73362fd66f50820f7d5381079132b86a698e845dc44cef76a405ebaee47⟩,
  ⟨140028218, 19, 18, 0x223804f64810d20f180c1522b5e7d46184750bef242c46639126c036114134d14b25af08b6421a3588fdb⟩,
  ⟨140865999, 19, 18, 0x64b42fd6dffb06da40518f1e5bcf29e461af54a12bd98051101ba456d10c884948a072510b2a116144080⟩,
  ⟨141825082, 19, 17, 0x24b09bd64b71e234220f1a5712b23dc090a5b14d9241078089ba6778e42346d041e3126c00cd699de⟩,
  ⟨142561497, 20, 18, 0x20f182e6c51d70032c37a84df2152a2312c00614c454910ec82f5d2d505198808570477a5f1d866d714154b642⟩,
  ⟨143507781, 19, 18, 0x13854267787b892fd6cade8a027c082f00b5d47b1a2b68944700f0d14e917a94771839e4c25ed040901a93⟩,
  ⟨144481338, 19, 18, 0x94ec01561b6f023f6c8dc900c1049b00c5c892c2326a099de40b0909561c40406e9914e8022819d513535⟩,
  ⟨145289430, 19, 17, 0x126c066cc753e073d4ae5e31583c3153e452a200704d647712ea9f4309291c4847ed94d909361066f⟩,
  ⟨146123329, 20, 18, 0x23f6c5fc1c51ac224b65ac09a600be30032c0429883c61020118ac23f6c8ad75f1d87d0a020f65bb90ecd83ae7⟩,
  ⟨147072367, 19, 18, 0x255ea7aa990bef046d47e260fac0fc0b1406d1da42dc78e23f827b473c029f8c659d244c41a124a1403611⟩,
  ⟨148118478, 19, 18, 0x3610c1a5f1c74010ec883c621fb411f112b0087480bf5800e42bfa43611650f8a7c84a968d5293f4740a0e⟩,
  ⟨149062668, 19, 18, 0x7bfe2b7a083c62d92951950cbfca43a41fa48e9a6e25a3b9745c8c5ae928ef50b9209d4442e520f181c94⟩,
  ⟨150012555, 20, 17, 0x72b584fe8cdae316e34381b2e53035ea85e5dd8d844a31e435e37f35b430c85049b038eea6ee41c790f68⟩,
  ⟨150873249, 19, 18, 0xa0e0272ce13e08e57679a036d50bef33a2cfc0b1406c95964fcb0881468e0c0969219c830ba670bc329a⟩,
  ⟨151809389, 19, 18, 0x336614f882fd639b79b84e20ee2746e0409050a408bf813d2387714a88924dda4c44eaec3b36265801dbe⟩,
  ⟨152842093, 19, 18, 0xd1620b14baad4e151d4c22b7a28ba5605a1bc4823f6c0a0320f180c154134ea1c21a6d02b400e3a049b0⟩,
  ⟨154145235, 20, 18, 0x23f6c36d007250c54822b5c096994d6d1e813e5946c92041e0393809f959ca0198e449b00d8444db52dc780b05⟩,
  ⟨154888948, 19, 18, 0x83c60b9b14a88695bd293b04354f2546ea748e9a6931096c513cd8361182a50c74215d64066b267787211⟩,
  ⟨155916527, 19, 18, 0x50a4462b0d5bd1d32c72c807c10170d2043483c6ed90003da0be3083b8020f40ba3011cd6d9912d2021af⟩,
  ⟨156624842, 19, 18, 0xb71e23f6c5dc426778721116ba5af4f5300cac25126c24c2309d44697c0c1884ac024b0836113d969cec9⟩,
  ⟨157559836, 20, 18, 0x12b7922e109e9ca2450d8440e7a8f050082f7a3309e551a358435d98fd849b00d84504d3b16d471012f2744080⟩,
  ⟨158803998, 19, 18, 0xdb5267784ac08ca18a5121ff45720c0eb9d4768253b05dba23a688a12356f48dc91672836112043483c6⟩,
  ⟨159612341, 19, 19, 0x1ce8809e9011b50fc4d1031c194d1e54c0cdae016ec1d9b054a50e20226068124193abb093603088d43099d134⟩,
  ⟨160709132, 19, 18, 0x38b2d020bda4c4172c506d51845962041352ebaff672254262530784a92376f83611136d487480bf5a2ac7⟩,
  ⟨162085977, 19, 18, 0x493420f18a04922d01f8280ecd830ba253b16ce013da0697c0997c8dc93760833662870ecddb9f0d8c6ce⟩,
  ⟨163110155, 19, 18, 0x16d996c3288fdb2a8d4107800e08f2535b88483c6126c0b71e02c15a11e8cd7813d220bccb642436590bef⟩,
  ⟨164138208, 19, 18, 0x1016097ecf154783942e6c088e013d94134c0fa40d844c17610d762ac7103c4cafe6a5c03611136d4b71e⟩,
  ⟨164949334, 19, 19, 0x3f748c0b447d824330a17d0c3214049b018868c018c01961eaa623b4808c44c7cd046d514a24580f04cef07b89⟩,
  ⟨166397208, 20, 18, 0x39e82c6d15d652b89253d0223804f6504d318e18cafe91b2d0bef16ba5af4f0db40874816a50bc2008d7218aa⟩,
  ⟨167377133, 19, 18, 0x201cc1463e393012d202bb3077f4462b126c11bd283aa94b2f0d84504d32cad08fdb7d09d4e0a870e43611⟩,
  ⟨168729974, 19, 18, 0x5cb1b6814ef7316c553abb7a0a45dc42677872113234cc5a025b15da5152a20899d019ac150a2135083c6⟩,
  ⟨169789981, 19, 18, 0x2746e14290618e2dc788fdb00e3c49bc0f6302fd639b7a3c0663a0849b00c5c8376433dc459ca0d844ddbe⟩,
  ⟨170632047, 20, 18, 0x4073cc9ec3bbd47e1744e4c082f333e90d962677883c6ba31907e5126c05dba462b0d5bd47690810d0d8444db5⟩,
  ⟨171874011, 19, 18, 0x618e2dc791ab2826923b97019ac40f1152940448115a00558c949181408e9300d1619d502751126c0bc9d⟩,
  ⟨172932533, 19, 18, 0x575d5b6fd912e910d0b71e0614c23112e9c49017bfb50854708a05f8371f0dc3ae71237c0e7a22b99174f⟩,
  ⟨174024834, 19, 18, 0x25a9d2dcb054c3046d4336612b0038f8fc2e449b0243ed638615e899eb10d846d23946f084d8e1fdb010c4⟩,
  ⟨175186312, 20, 18, 0x81b480986904220d341ce8a4a24253d0bf4c37c7830baaeac03b36316995eab01d30afd2172c567eb6bd3dd0be⟩,
  ⟨176726785, 19, 18, 0x317224b0b36b652a204b4823f6c76721705ea1a372eec083d1ee26d2024903d072b10d7696ef0eb9c5759⟩,
  ⟨178074026, 19, 19, 0x4f6482699824e0d1ac2658041e300c150c1e009a1072b58c8d3975ea159442078854a50766c133606c17099de⟩,
  ⟨179102892, 19, 18, 0x2476200cb064285960aa396176e836d023e1452576f540b71e20f18082f416e628ce3b75c5cb1396c4823a⟩,
  ⟨180266255, 20, 18, 0x48b84287d3715b36b6160d4a7c8039e83c1114f2a6859835495195810ccbc9d143e51da46caaca83065741bcea⟩,
  ⟨181890779, 19, 18, 0x69e0b335859ca0d844baad1289ad08f265804c5131d0803bc597dd96b0098f4b7819029410243551c54a5⟩,
  ⟨183027637, 19, 18, 0x2444301f8090cd126c00d160917011b52043483c6cdad8b5fe2522929e6804b42b376bd6499de1ee24083d⟩,
  ⟨184019278, 19, 18, 0xa3ad41b54c9eca027c082fdb230bc9d6df4483c63ac244080462b08fdb22b5ded9823f6e63c971d02335e⟩,
  ⟨185658370, 20, 18, 0x333e9f301267787b892fd6ecf4419dc8dd8264a9049b04afd88474b39182d0c3d7544a6241cac435d08fde1cae⟩,
  ⟨187040813, 19, 18, 0x16d0c6e6503fec23f6d06d5421f022380db40e1dc4a4b24c232433449b00c5c892c254655f98e8f494a6a2⟩,
  ⟨188359409, 19, 18, 0x3c8a219d501c64354a48fdbeaefcc9eca027c082f37608e3f91fe35a4c45b50db95d2dc784d4b253d0032c⟩,
  ⟨189770871, 19, 19, 0x21e78ffc1868d62527600cb21b598cb174772e18e5439d1013d2166e03de891f8a14a88440d82dcb024d82f9c2⟩,
  ⟨191318324, 20, 19, 0x16e3d2ebd4083782b130447004f6482698d5bd133bc136d41b088810d419a04a7983665016fc0182a2eab441e3322d6⟩,
  ⟨192539545, 19, 18, 0x83dc798d3a10605a0055810200618e2dc791ab2bada991aa190a049b009d45f234fa898e25d03459e5eb⟩,
  ⟨194078080, 19, 18, 0x336b644e4ddc544903cdd2e9d1b883c61c83c36114134e21cd4134c101652a2129e620f1978f45580083c6⟩,
  ⟨195606776, 19, 19, 0x39e8c908883c605cd852a22664194e87020482dc782ee2099de0e422046d43f133c978153d23af9cb01e099de⟩,
  ⟨196960092, 20, 18, 0x6a4327d4610200618e0cd9883b823f6c8ad728a7836114134d491e7b6608fdb2eab4e1dc924dc8fdb4134c1016⟩,
  ⟨198796220, 19, 19, 0x7bfe8b2910c7420bb8826778175a01c0c04ea237e1265b20702211fb6039e802ac7551a0e20223f6c166104021⟩,
  ⟨200188270, 19, 18, 0x36112043464a407c88add846f496d0c5c8321e24368400b5ba1c8468d63d754336620ee1f98e4b448e23f⟩,
  ⟨201397759, 19, 19, 0x9d444f2a8055858d2c0d8451d350e3f923a4c073a875208435dc3614de1043f1306a497c5ea0988cbb330d5bd⟩,
  ⟨203352810, 20, 19, 0x2690b39a148e930e25d01a2dad2bc6647965f74e8dc69fc191ba0032c610945c83039d1013d22b27448b84118893ae4⟩,
  ⟨205559488, 19, 18, 0x83dd6a86746e68024e3f989145f98083d44223804f644db503054ab0923f6c8ad796a7451422eab411b5⟩,
  ⟨206964953, 19, 19, 0x36b941b0884db516e3ccdad847ed8baad9a36412b01e4bc03611209a616bb0c0b42a4ea5f94e552e43214049b0⟩,
  ⟨208788141, 19, 18, 0x104d358e19d33052a2129e620f1861a50d844dd8209d46d0d5020f407e7c9a80b71e388fefb5223f6c65fa⟩,
  ⟨210137889, 20, 19, 0x284c47d1523520087741441c23f6c5b8f08ad79c2780ecd8073d0b72ca98fe3bdcc8f40049b0237a575d3045f3859ca⟩,
  ⟨212300613, 19, 19, 0x546544b93a19859c9e876a404cef04ac00720d050e019b3083b81c47ee2cb5883c8dd694926e69311acec83611⟩,
  ⟨214434893, 19, 19, 0x15fca4dcae8b71e16c4a0d8465d89887a1086ba288385b8f08fdb4926e7a3309d08049b02b6b020f1a12468e25d⟩,
  ⟨216422601, 19, 19, 0xb55945b8f0af06126b82dcb19172010164e8dc1ce88081202e6c29511411708b570c5a60af01528441188995d0⟩,
  ⟨218231855, 20, 19, 0x766c0deecdaeedee4521cee4903c901a64ee42c70c6caad8c5c8e2311078c03055342c89b363d198b7c61c20d859ca⟩,
  ⟨220942241, 19, 19, 0x46f099743c759b04ea2376094242083c605cd852a2094f30361109b6a2dc79db200438a0e74404f48fae9106d5⟩,
  ⟨222596873, 19, 18, 0x2311bed48f5d53fff56d0c396c6746e0d8444db52dc7a67b933bf54a88c8b93084ad9297faea546548fdb⟩,
  ⟨224713962, 19, 19, 0x6657447ed8032c5f04c0409072d8913cfba472395ae78da3ea2602ac73fa75935003611209a6ed900f6cc08fdb⟩,
  ⟨227379413, 20, 19, 0x4e8dc2c8c883958435d7ff1286e074524195d0093611fac13a3711bc2199f5bf9e42ce50361109b4e2dcb1288f0e598⟩,
  ⟨230046063, 19, 19, 0x152844667d54c7f518a000cb18425326a016e3c2ebb813a89139366d6c52a20836a823111078d0923424688083d⟩,
  ⟨232386839, 19, 19, 0xf779489e7bc9781078d1d66db0f6b841b2da12e4650dcae8b71e3b39cd4ae83d609ed980182a20f1aaf3510e77⟩,
  ⟨235435655, 19, 19, 0x4903f5a60083c6e8f5a171d413a880c1510770c018d974383e0586f2c4134c080b08fdb4d0b20b9b047ed8baad⟩,
  ⟨237989885, 20, 18, 0x924dcb72ccba1ce5b1e3fa904d30405a746e20f182e6c72c529f2cbed49764841cac435df25e151953fff652bd⟩,
  ⟨240324760, 19, 19, 0x1b9820dfe0836118771241cac21ae929e69e2485b43047edd5e6a1fffa039e92221d89206a57545000a8cad610d⟩,
  ⟨243783906, 19, 19, 0x165f18b6a1cf1249fa78b7a85a95d2746e00658c2129121f2746e1078c2dc799b5b036b92279f134f9757908fdb⟩,
  ⟨247065885, 19, 20, 0x9a0970361104db503366083b8336b608fdb0baad1adac0f18013ae4249370ed7f0b745326a0387ad0f5d5027516beb7⟩,
  ⟨249919589, 20, 19, 0x64d412934c47edc8c97a28000d8448269b36b64e8dc20f18b9062fb520107bf4e81a95d2f834420c0d4ae920847240d⟩,
  ⟨254027883, 19, 20, 0x1720c083c627fc91a4c4326a0165f72746e0361143b8908fdb0baadf6c2d9859a352ba2410803366083c67a4220b71e⟩,
  ⟨258262736, 19, 19, 0x11f6bc72b5f9d4dca51a5465519434cb646b3b20d8460a1c0275120e579799c7aeaee6086a575e908acbe30b71e⟩,
  ⟨262864109, 19, 21, 0x1f2ee41cad62746e01b088136d416e3c336b6047ed8597dc4e8dc3f12705b961e90884650d5c2b030acb0a6e3811fb602751⟩,
  ⟨268498526, 20, 20, 0x39817326a07312315195ea20c8d29e5e3a62f8344248d48c9708fdb4ba364cb643da6585b4e3f1276e6081f5d215ce81c9b8⟩,
  ⟨274750889, 19, 20, 0xe5b17cb7308fdb84bff51400083c6b5ba3414380b72c47d82326a0882b8a1171de3c55631a2746e083c60e5b16e608⟩,
  ⟨281591593, 19, 21, 0x1bab44f96e63dde59a36f89d1b889492882b81935014d2b9e32b8940ff373040597dc11fb67cb73332caa36f68b8c648dbda⟩,
  ⟨290472625, 19, 21, 0x4a50a4f484402751047edf54e810b69c9b84f46ded66b1d064d401f5d23730473fcb811fb6268594a07fad8e29d4418882b8⟩,
  ⟨304318184, 20, 23, 0x813ccbee04385d4ac4c19d15ece7a236f6980f3487a4222e49881b98218ae87885b4e38338670a5504c2cd1aef772e49881e9088373040882b8⟩
]

/-- Seven three-bit counts per case, ordered as in bucketCountCases. -/
private def counts4 : ℕ := 0x9000128004140100a04005100028001040024200821020108800840040200901020808804040200204801104008200044800240001000064000a20021100808820044800220008900124804124100924004900204804824104124020901004824024820121000924004a00024005020108104040900204008820124104120900904040820904120820840104900828004100300805004108024040101100824804824021020124100a00804060020a0012100084400492002810010c00094000510002c00010001000016000430010180400c100060001200025000828020140800a00041000908020840804200201004808104040200204801040008000a20021100808820044001120024900824820124008120120904104808024120121000900060800a0402102080810022080490410482020410482084010400c020140104200808804124021020101800828004220021800100048000940020a00805000208004840104200201004808040040001900028800844020220008900124804124008120120901004800304005020108100220804904040820060100a0080880406002000200002c000860020300009000128004140008200121001008000320005100108800224004920040900060800a0400882006010001000016000430000900012800104000190002880022400182000200002c0002400019000100000
private def Case4 := caseAt tree4 4 lossGroups counts4

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem data4 : bucketCountCases lossGroups 4 (lossCap 4) =
    vectorTable lossGroups.length 196 counts4 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem gain4 : checkAbsent (fun x => ! tree4.has (396518514-x)) gains 4
    (396518514 - (losses.take 4).sum) 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_0 : Case4 0 = true := by decide +kernel
  private theorem c4_1 : Case4 1 = true := by decide +kernel
  private theorem c4_2 : Case4 2 = true := by decide +kernel
  private theorem c4_3 : Case4 3 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_4 : Case4 4 = true := by decide +kernel
  private theorem c4_5 : Case4 5 = true := by decide +kernel
  private theorem c4_6 : Case4 6 = true := by decide +kernel
  private theorem c4_7 : Case4 7 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_8 : Case4 8 = true := by decide +kernel
  private theorem c4_9 : Case4 9 = true := by decide +kernel
  private theorem c4_10 : Case4 10 = true := by decide +kernel
  private theorem c4_11 : Case4 11 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_12 : Case4 12 = true := by decide +kernel
  private theorem c4_13 : Case4 13 = true := by decide +kernel
  private theorem c4_14 : Case4 14 = true := by decide +kernel
  private theorem c4_15 : Case4 15 = true := by decide +kernel
end

private theorem part4_0 : CheckedRange Case4 0 16 :=
  checkedCons c4_0 ( checkedCons c4_1 ( checkedCons c4_2 ( checkedCons c4_3 (
  checkedCons c4_4 ( checkedCons c4_5 ( checkedCons c4_6 ( checkedCons c4_7 (
  checkedCons c4_8 ( checkedCons c4_9 ( checkedCons c4_10 ( checkedCons c4_11 (
  checkedCons c4_12 ( checkedCons c4_13 ( checkedCons c4_14 ( checkedCons c4_15 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_16 : Case4 16 = true := by decide +kernel
  private theorem c4_17 : Case4 17 = true := by decide +kernel
  private theorem c4_18 : Case4 18 = true := by decide +kernel
  private theorem c4_19 : Case4 19 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_20 : Case4 20 = true := by decide +kernel
  private theorem c4_21 : Case4 21 = true := by decide +kernel
  private theorem c4_22 : Case4 22 = true := by decide +kernel
  private theorem c4_23 : Case4 23 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_24 : Case4 24 = true := by decide +kernel
  private theorem c4_25 : Case4 25 = true := by decide +kernel
  private theorem c4_26 : Case4 26 = true := by decide +kernel
  private theorem c4_27 : Case4 27 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_28 : Case4 28 = true := by decide +kernel
  private theorem c4_29 : Case4 29 = true := by decide +kernel
  private theorem c4_30 : Case4 30 = true := by decide +kernel
  private theorem c4_31 : Case4 31 = true := by decide +kernel
end

private theorem part4_1 : CheckedRange Case4 16 16 :=
  checkedCons c4_16 ( checkedCons c4_17 ( checkedCons c4_18 ( checkedCons c4_19 (
  checkedCons c4_20 ( checkedCons c4_21 ( checkedCons c4_22 ( checkedCons c4_23 (
  checkedCons c4_24 ( checkedCons c4_25 ( checkedCons c4_26 ( checkedCons c4_27 (
  checkedCons c4_28 ( checkedCons c4_29 ( checkedCons c4_30 ( checkedCons c4_31 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_32 : Case4 32 = true := by decide +kernel
  private theorem c4_33 : Case4 33 = true := by decide +kernel
  private theorem c4_34 : Case4 34 = true := by decide +kernel
  private theorem c4_35 : Case4 35 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_36 : Case4 36 = true := by decide +kernel
  private theorem c4_37 : Case4 37 = true := by decide +kernel
  private theorem c4_38 : Case4 38 = true := by decide +kernel
  private theorem c4_39 : Case4 39 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_40 : Case4 40 = true := by decide +kernel
  private theorem c4_41 : Case4 41 = true := by decide +kernel
  private theorem c4_42 : Case4 42 = true := by decide +kernel
  private theorem c4_43 : Case4 43 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_44 : Case4 44 = true := by decide +kernel
  private theorem c4_45 : Case4 45 = true := by decide +kernel
  private theorem c4_46 : Case4 46 = true := by decide +kernel
  private theorem c4_47 : Case4 47 = true := by decide +kernel
end

private theorem part4_2 : CheckedRange Case4 32 16 :=
  checkedCons c4_32 ( checkedCons c4_33 ( checkedCons c4_34 ( checkedCons c4_35 (
  checkedCons c4_36 ( checkedCons c4_37 ( checkedCons c4_38 ( checkedCons c4_39 (
  checkedCons c4_40 ( checkedCons c4_41 ( checkedCons c4_42 ( checkedCons c4_43 (
  checkedCons c4_44 ( checkedCons c4_45 ( checkedCons c4_46 ( checkedCons c4_47 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_48 : Case4 48 = true := by decide +kernel
  private theorem c4_49 : Case4 49 = true := by decide +kernel
  private theorem c4_50 : Case4 50 = true := by decide +kernel
  private theorem c4_51 : Case4 51 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_52 : Case4 52 = true := by decide +kernel
  private theorem c4_53 : Case4 53 = true := by decide +kernel
  private theorem c4_54 : Case4 54 = true := by decide +kernel
  private theorem c4_55 : Case4 55 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_56 : Case4 56 = true := by decide +kernel
  private theorem c4_57 : Case4 57 = true := by decide +kernel
  private theorem c4_58 : Case4 58 = true := by decide +kernel
  private theorem c4_59 : Case4 59 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_60 : Case4 60 = true := by decide +kernel
  private theorem c4_61 : Case4 61 = true := by decide +kernel
  private theorem c4_62 : Case4 62 = true := by decide +kernel
  private theorem c4_63 : Case4 63 = true := by decide +kernel
end

private theorem part4_3 : CheckedRange Case4 48 16 :=
  checkedCons c4_48 ( checkedCons c4_49 ( checkedCons c4_50 ( checkedCons c4_51 (
  checkedCons c4_52 ( checkedCons c4_53 ( checkedCons c4_54 ( checkedCons c4_55 (
  checkedCons c4_56 ( checkedCons c4_57 ( checkedCons c4_58 ( checkedCons c4_59 (
  checkedCons c4_60 ( checkedCons c4_61 ( checkedCons c4_62 ( checkedCons c4_63 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_64 : Case4 64 = true := by decide +kernel
  private theorem c4_65 : Case4 65 = true := by decide +kernel
  private theorem c4_66 : Case4 66 = true := by decide +kernel
  private theorem c4_67 : Case4 67 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_68 : Case4 68 = true := by decide +kernel
  private theorem c4_69 : Case4 69 = true := by decide +kernel
  private theorem c4_70 : Case4 70 = true := by decide +kernel
  private theorem c4_71 : Case4 71 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_72 : Case4 72 = true := by decide +kernel
  private theorem c4_73 : Case4 73 = true := by decide +kernel
  private theorem c4_74 : Case4 74 = true := by decide +kernel
  private theorem c4_75 : Case4 75 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_76 : Case4 76 = true := by decide +kernel
  private theorem c4_77 : Case4 77 = true := by decide +kernel
  private theorem c4_78 : Case4 78 = true := by decide +kernel
  private theorem c4_79 : Case4 79 = true := by decide +kernel
end

private theorem part4_4 : CheckedRange Case4 64 16 :=
  checkedCons c4_64 ( checkedCons c4_65 ( checkedCons c4_66 ( checkedCons c4_67 (
  checkedCons c4_68 ( checkedCons c4_69 ( checkedCons c4_70 ( checkedCons c4_71 (
  checkedCons c4_72 ( checkedCons c4_73 ( checkedCons c4_74 ( checkedCons c4_75 (
  checkedCons c4_76 ( checkedCons c4_77 ( checkedCons c4_78 ( checkedCons c4_79 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_80 : Case4 80 = true := by decide +kernel
  private theorem c4_81 : Case4 81 = true := by decide +kernel
  private theorem c4_82 : Case4 82 = true := by decide +kernel
  private theorem c4_83 : Case4 83 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_84 : Case4 84 = true := by decide +kernel
  private theorem c4_85 : Case4 85 = true := by decide +kernel
  private theorem c4_86 : Case4 86 = true := by decide +kernel
  private theorem c4_87 : Case4 87 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_88 : Case4 88 = true := by decide +kernel
  private theorem c4_89 : Case4 89 = true := by decide +kernel
  private theorem c4_90 : Case4 90 = true := by decide +kernel
  private theorem c4_91 : Case4 91 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_92 : Case4 92 = true := by decide +kernel
  private theorem c4_93 : Case4 93 = true := by decide +kernel
  private theorem c4_94 : Case4 94 = true := by decide +kernel
  private theorem c4_95 : Case4 95 = true := by decide +kernel
end

private theorem part4_5 : CheckedRange Case4 80 16 :=
  checkedCons c4_80 ( checkedCons c4_81 ( checkedCons c4_82 ( checkedCons c4_83 (
  checkedCons c4_84 ( checkedCons c4_85 ( checkedCons c4_86 ( checkedCons c4_87 (
  checkedCons c4_88 ( checkedCons c4_89 ( checkedCons c4_90 ( checkedCons c4_91 (
  checkedCons c4_92 ( checkedCons c4_93 ( checkedCons c4_94 ( checkedCons c4_95 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_96 : Case4 96 = true := by decide +kernel
  private theorem c4_97 : Case4 97 = true := by decide +kernel
  private theorem c4_98 : Case4 98 = true := by decide +kernel
  private theorem c4_99 : Case4 99 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_100 : Case4 100 = true := by decide +kernel
  private theorem c4_101 : Case4 101 = true := by decide +kernel
  private theorem c4_102 : Case4 102 = true := by decide +kernel
  private theorem c4_103 : Case4 103 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_104 : Case4 104 = true := by decide +kernel
  private theorem c4_105 : Case4 105 = true := by decide +kernel
  private theorem c4_106 : Case4 106 = true := by decide +kernel
  private theorem c4_107 : Case4 107 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_108 : Case4 108 = true := by decide +kernel
  private theorem c4_109 : Case4 109 = true := by decide +kernel
  private theorem c4_110 : Case4 110 = true := by decide +kernel
  private theorem c4_111 : Case4 111 = true := by decide +kernel
end

private theorem part4_6 : CheckedRange Case4 96 16 :=
  checkedCons c4_96 ( checkedCons c4_97 ( checkedCons c4_98 ( checkedCons c4_99 (
  checkedCons c4_100 ( checkedCons c4_101 ( checkedCons c4_102 ( checkedCons c4_103 (
  checkedCons c4_104 ( checkedCons c4_105 ( checkedCons c4_106 ( checkedCons c4_107 (
  checkedCons c4_108 ( checkedCons c4_109 ( checkedCons c4_110 ( checkedCons c4_111 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_112 : Case4 112 = true := by decide +kernel
  private theorem c4_113 : Case4 113 = true := by decide +kernel
  private theorem c4_114 : Case4 114 = true := by decide +kernel
  private theorem c4_115 : Case4 115 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_116 : Case4 116 = true := by decide +kernel
  private theorem c4_117 : Case4 117 = true := by decide +kernel
  private theorem c4_118 : Case4 118 = true := by decide +kernel
  private theorem c4_119 : Case4 119 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_120 : Case4 120 = true := by decide +kernel
  private theorem c4_121 : Case4 121 = true := by decide +kernel
  private theorem c4_122 : Case4 122 = true := by decide +kernel
  private theorem c4_123 : Case4 123 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_124 : Case4 124 = true := by decide +kernel
  private theorem c4_125 : Case4 125 = true := by decide +kernel
  private theorem c4_126 : Case4 126 = true := by decide +kernel
  private theorem c4_127 : Case4 127 = true := by decide +kernel
end

private theorem part4_7 : CheckedRange Case4 112 16 :=
  checkedCons c4_112 ( checkedCons c4_113 ( checkedCons c4_114 ( checkedCons c4_115 (
  checkedCons c4_116 ( checkedCons c4_117 ( checkedCons c4_118 ( checkedCons c4_119 (
  checkedCons c4_120 ( checkedCons c4_121 ( checkedCons c4_122 ( checkedCons c4_123 (
  checkedCons c4_124 ( checkedCons c4_125 ( checkedCons c4_126 ( checkedCons c4_127 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_128 : Case4 128 = true := by decide +kernel
  private theorem c4_129 : Case4 129 = true := by decide +kernel
  private theorem c4_130 : Case4 130 = true := by decide +kernel
  private theorem c4_131 : Case4 131 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_132 : Case4 132 = true := by decide +kernel
  private theorem c4_133 : Case4 133 = true := by decide +kernel
  private theorem c4_134 : Case4 134 = true := by decide +kernel
  private theorem c4_135 : Case4 135 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_136 : Case4 136 = true := by decide +kernel
  private theorem c4_137 : Case4 137 = true := by decide +kernel
  private theorem c4_138 : Case4 138 = true := by decide +kernel
  private theorem c4_139 : Case4 139 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_140 : Case4 140 = true := by decide +kernel
  private theorem c4_141 : Case4 141 = true := by decide +kernel
  private theorem c4_142 : Case4 142 = true := by decide +kernel
  private theorem c4_143 : Case4 143 = true := by decide +kernel
end

private theorem part4_8 : CheckedRange Case4 128 16 :=
  checkedCons c4_128 ( checkedCons c4_129 ( checkedCons c4_130 ( checkedCons c4_131 (
  checkedCons c4_132 ( checkedCons c4_133 ( checkedCons c4_134 ( checkedCons c4_135 (
  checkedCons c4_136 ( checkedCons c4_137 ( checkedCons c4_138 ( checkedCons c4_139 (
  checkedCons c4_140 ( checkedCons c4_141 ( checkedCons c4_142 ( checkedCons c4_143 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_144 : Case4 144 = true := by decide +kernel
  private theorem c4_145 : Case4 145 = true := by decide +kernel
  private theorem c4_146 : Case4 146 = true := by decide +kernel
  private theorem c4_147 : Case4 147 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_148 : Case4 148 = true := by decide +kernel
  private theorem c4_149 : Case4 149 = true := by decide +kernel
  private theorem c4_150 : Case4 150 = true := by decide +kernel
  private theorem c4_151 : Case4 151 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_152 : Case4 152 = true := by decide +kernel
  private theorem c4_153 : Case4 153 = true := by decide +kernel
  private theorem c4_154 : Case4 154 = true := by decide +kernel
  private theorem c4_155 : Case4 155 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_156 : Case4 156 = true := by decide +kernel
  private theorem c4_157 : Case4 157 = true := by decide +kernel
  private theorem c4_158 : Case4 158 = true := by decide +kernel
  private theorem c4_159 : Case4 159 = true := by decide +kernel
end

private theorem part4_9 : CheckedRange Case4 144 16 :=
  checkedCons c4_144 ( checkedCons c4_145 ( checkedCons c4_146 ( checkedCons c4_147 (
  checkedCons c4_148 ( checkedCons c4_149 ( checkedCons c4_150 ( checkedCons c4_151 (
  checkedCons c4_152 ( checkedCons c4_153 ( checkedCons c4_154 ( checkedCons c4_155 (
  checkedCons c4_156 ( checkedCons c4_157 ( checkedCons c4_158 ( checkedCons c4_159 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_160 : Case4 160 = true := by decide +kernel
  private theorem c4_161 : Case4 161 = true := by decide +kernel
  private theorem c4_162 : Case4 162 = true := by decide +kernel
  private theorem c4_163 : Case4 163 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_164 : Case4 164 = true := by decide +kernel
  private theorem c4_165 : Case4 165 = true := by decide +kernel
  private theorem c4_166 : Case4 166 = true := by decide +kernel
  private theorem c4_167 : Case4 167 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_168 : Case4 168 = true := by decide +kernel
  private theorem c4_169 : Case4 169 = true := by decide +kernel
  private theorem c4_170 : Case4 170 = true := by decide +kernel
  private theorem c4_171 : Case4 171 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_172 : Case4 172 = true := by decide +kernel
  private theorem c4_173 : Case4 173 = true := by decide +kernel
  private theorem c4_174 : Case4 174 = true := by decide +kernel
  private theorem c4_175 : Case4 175 = true := by decide +kernel
end

private theorem part4_10 : CheckedRange Case4 160 16 :=
  checkedCons c4_160 ( checkedCons c4_161 ( checkedCons c4_162 ( checkedCons c4_163 (
  checkedCons c4_164 ( checkedCons c4_165 ( checkedCons c4_166 ( checkedCons c4_167 (
  checkedCons c4_168 ( checkedCons c4_169 ( checkedCons c4_170 ( checkedCons c4_171 (
  checkedCons c4_172 ( checkedCons c4_173 ( checkedCons c4_174 ( checkedCons c4_175 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_176 : Case4 176 = true := by decide +kernel
  private theorem c4_177 : Case4 177 = true := by decide +kernel
  private theorem c4_178 : Case4 178 = true := by decide +kernel
  private theorem c4_179 : Case4 179 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_180 : Case4 180 = true := by decide +kernel
  private theorem c4_181 : Case4 181 = true := by decide +kernel
  private theorem c4_182 : Case4 182 = true := by decide +kernel
  private theorem c4_183 : Case4 183 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_184 : Case4 184 = true := by decide +kernel
  private theorem c4_185 : Case4 185 = true := by decide +kernel
  private theorem c4_186 : Case4 186 = true := by decide +kernel
  private theorem c4_187 : Case4 187 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_188 : Case4 188 = true := by decide +kernel
  private theorem c4_189 : Case4 189 = true := by decide +kernel
  private theorem c4_190 : Case4 190 = true := by decide +kernel
  private theorem c4_191 : Case4 191 = true := by decide +kernel
end

private theorem part4_11 : CheckedRange Case4 176 16 :=
  checkedCons c4_176 ( checkedCons c4_177 ( checkedCons c4_178 ( checkedCons c4_179 (
  checkedCons c4_180 ( checkedCons c4_181 ( checkedCons c4_182 ( checkedCons c4_183 (
  checkedCons c4_184 ( checkedCons c4_185 ( checkedCons c4_186 ( checkedCons c4_187 (
  checkedCons c4_188 ( checkedCons c4_189 ( checkedCons c4_190 ( checkedCons c4_191 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c4_192 : Case4 192 = true := by decide +kernel
  private theorem c4_193 : Case4 193 = true := by decide +kernel
  private theorem c4_194 : Case4 194 = true := by decide +kernel
  private theorem c4_195 : Case4 195 = true := by decide +kernel
end

private theorem part4_12 : CheckedRange Case4 192 4 :=
  checkedCons c4_192 ( checkedCons c4_193 ( checkedCons c4_194 ( checkedCons c4_195 (
  checkedNil))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem cases4 : CheckedRange Case4 0 196 :=
  checkedAppend part4_0 ( checkedAppend part4_1 ( checkedAppend part4_2 ( checkedAppend part4_3 (
  checkedAppend part4_4 ( checkedAppend part4_5 ( checkedAppend part4_6 ( checkedAppend part4_7 (
  checkedAppend part4_8 ( checkedAppend part4_9 ( checkedAppend part4_10 ( checkedAppend part4_11 (
  checkedAppend part4_12 (
  checkedNil)))))))))))))

theorem compactRow4 : RowCheck 4 :=
  rowOfPackedChecks tree4 4 196 counts4 lossGroups groups_flatten groups_sorted data4 cases4 gain4

/-- Packed gain keys for row 5. -/
private def tree5 : LookupTree := packedTree 8 [
  ⟨51315248, 27, 16, 0x2bfc196819fe2fb224304de1c8d330b41f056ac70b205dba390b2c5d7c4636fe07933cdb914f24f368d62a3e2f8c3593007e046c4d6b⟩,
  ⟨51730480, 27, 16, 0x289312a330ba39d75b159ac466d73920197f18a60e320c8e16b01df811b53d5b069a13d2265f326021c938e800b813ab354d47b9160b⟩,
  ⟨52029758, 27, 15, 0x1dd511c13d98b0a20c060aac3b95805b38ea004f81010072d242dc8b1406b064fc5938127f436d41790c153c36ca683d8b271⟩,
  ⟨52224611, 28, 16, 0x8f40248353680db535a82a97108968d6124c37641afa5e5848d1083d051106c10959032c468403f032217ffd148d21ab278927155cb11b02⟩,
  ⟨52559677, 27, 17, 0x1f448741804ac032c8084471d203bb231080e3c937805ad02a2820f454ba2fd60582c1b544622036939e78254c0676639c02dd820f50f3c7101⟩,
  ⟨52912482, 27, 15, 0x25a4080a6500776c9f4d9c054a15981ba407ad09a592eb3fbe9b93fa552f72bcc189afb9ce6341cda250a401c430d05640c15⟩,
  ⟨53141059, 27, 15, 0xa159d0a1016b8f841e0c29a0e54fca6b1d2f1237f74ca3d2dbd518849b6ad844d6a09bd039686080e9066b61e49d280e5a09b⟩,
  ⟨53378949, 28, 16, 0x1c94468403d77fef65c22013063d032c9c4b5bbd206f208212aa02e58f0875cb31bc4a9238a1592305010b6e2b13107811c013d910781137⟩,
  ⟨53746214, 27, 15, 0x3458faab0c62bbc2c20a95ad18467b08aca790d47424a88e0329066b038815629e83a65091b7f7091ac08058438ee800506f0⟩,
  ⟨54032348, 27, 16, 0x1a5db71e1a6c742e0f251866361104093fa92f5d1b63057292c401a817b9071f5cb13a143fcd0f691016049f215c477a02e75e2f0c98⟩,
  ⟨54416438, 27, 16, 0x24a12a30043ca7e91a2c6daf1798032ca01e290401cb13b4515871ab03cb18531a1a12ca9d0846fc10d528cb13ab0a0e055861fc2751⟩,
  ⟨54770164, 28, 15, 0x4f9ea8fabb5129f462298a81ed2f8cc1a4db1823985b8a94a11200883ff7011224c162c2c06435f289e5a4046f3a80cd9333d4ba4⟩,
  ⟨55096514, 27, 17, 0xe48456d04080090a817247f440a0e4963015503e080b05060400b24107a63b34a7602368039636948bb98305432703e4f161f884743840265f⟩,
  ⟨55441897, 27, 16, 0x289315fea1202d0a083d07e70d0771ba120c1716329a00cc2082102401914934085b328c0b0502113bc914db1a6c3e912b8806e98b40⟩,
  ⟨55713190, 27, 15, 0x41e4ab4a7894c6e409083c9df38764d8441146754ce9232f53a88d0003969215b16101620f03f52560285f1cf4b176c752281⟩,
  ⟨55989337, 28, 15, 0xc4184fe8e5e72117eee60801a9089df572a77b2fee38d4520580480b1079554d26c142fb611b15c2c146a706c138a1c305a8294ab⟩,
  ⟨56339544, 27, 15, 0x83561af0d4646e6156241b048582f4eedc73d2c6d4c6c6928b6ccab519500d9deb49c616c2303a9ffa0fef8a22127cecc8cbd⟩,
  ⟨56597411, 27, 16, 0x2b0a7be436d0049f0df249b0339a00d61bbe6808639c392f49b0361152ff038220a2a525416418662af70b1a1f7deb5513fa074a7d6d⟩,
  ⟨57021021, 27, 16, 0xb93048325fb0e7a9061527948bdb21e668e28991398434b2dc500a7223813d91e94a9e93c5601da0dca0382328f0382551e52f815de⟩,
  ⟨57395519, 28, 16, 0x2c6b13ec224946d5518f4cf7068c1024b71e1463367b12e61e421c2300d10b440336502e3b362bc80b13040c0da919fe1dfd11b533660110⟩,
  ⟨57681946, 27, 16, 0x2e52f8c032c0f25018108307b9614452c3b8ae3273b0ee11f8b353002f257b9021136110a24728001cb041c084c23115e9701cb7d14⟩,
  ⟨57973172, 27, 16, 0x101610785f43326d05152a97020f0e7a3b36c43426585724152b0d2076a62e6c1b4422321016607e24580b0551ac01090562150a0b65⟩,
  ⟨58294536, 27, 16, 0xdb5361101483eb854b4132f3b4113fa0db524d575091a1230ae5dc405726e200d4b10e5081c17b9338f8fdb5fc111dd0db5290401cb⟩,
  ⟨58612512, 28, 16, 0x2935e8501b583c01cb52f107c049b0019c096927510c152a233dce1bc73d4b7ea43439284f329a0092509a227620e84b488fdb3fa20603⟩,
  ⟨59000024, 27, 16, 0x3825767084d329ab6b741fb408009302c5805ae2658107800eb220313fa032c66d705bb28cb126b475f0d4628cb3eb009860f460a90⟩,
  ⟨59284256, 27, 16, 0x116514f21a9a223813d200070cb654d12faa5dc415de13d211b57e264d4b09b833d40382c5c70a0e435d48b519386a8e639c1d2b9adc⟩,
  ⟨59659460, 27, 17, 0x5c943dd843b20501902f441cc18201ead8ecd81eb828991a0c144dc5fac063b17eb0039099a210162562820f44860575995c4882740540204d⟩,
  ⟨60005036, 28, 17, 0x15c0926482c8018141e305b5c15a8c6511c871f4d0d1ac34482dc9811b06cf616f01b2d853b432fe26d827c200d9c52b6402104c79705c034718ac⟩,
  ⟨60451089, 27, 15, 0x36d74be24da3ad6b77445f8d162bbc77f63158e7a0ab0d77a41c849f820f2c2e60e36c6105f6ba75cd86766359845b362940f⟩,
  ⟨60790363, 28, 16, 0x49b026840d161c942eb41c0c239603bb49b042700cf9466b32ff0a5c26585fad13d92a4001cbd6b702110316977640762a18435d8860796f⟩,
  ⟨61194080, 27, 16, 0x361135d713d93756275101cb84a81fb908c30e3c2a3e275138e9c0100e3260541b17066b150a78da051106e9426e1463260c06e9052c⟩,
  ⟨61507178, 28, 15, 0x50621cf94be101639e99f887a31079247aaad4335a06f41044aa8172bf16089020c1e9c2a7e9ed0cd41b16265f4e76b9b13bd90a7⟩,
  ⟨61759794, 27, 16, 0x54d111390b5b13fa2a5b066b25f4096906b41fb911b549340c0658ae1f12082f33d4038260c46d9f1da122b6287ff5d51e3b152b83b8⟩,
  ⟨62091184, 27, 15, 0x3c44b4a0d55f18d84585d2ffa01a7aefc83c0695154457789e9208950ac39e95cd31515bf6127c45449afacf10c633a48c8e⟩,
  ⟨62354359, 27, 16, 0x9d5ad2e1a531bbe02724da930f264a41f224684032c08cc5b5c347f297c663a2af70b1a1f7d020f2c291d8710f0208212aa557b89c5⟩,
  ⟨62696267, 28, 16, 0x11f30f69477a50a4618e54a52623197f22d704010f2536110db5231115de038f0382336612d45cea1078038214d11db9055889e10de513b4⟩,
  ⟨62991371, 27, 16, 0x656814f25d6140f17d704d8e09ee00d174ad1a5d369c1cc83ab8007e42f03e1d18531dbe047a0a0e1903262a10163ccf5ef72395cf09⟩,
  ⟨63387935, 27, 17, 0x1064864201024173616d3820480e0506470d84445fc13d22bd108eb004222e6c111c04f6628ee36115448082480396bcc40cf983b444ece2249⟩,
  ⟨63788073, 27, 16, 0x283814ab16ff2fd621b983597c0667f37c4301d40e4226065fff03c307051716329a2ad4082f2532050c275138e906b93bc900db49b0⟩,
  ⟨64112048, 28, 16, 0x6446275130b618fa54a505583e91240f53680db5b71e9e8d0a0e066b04ea31923822231101ad068202d7361149b01a030e7a059532603418⟩,
  ⟨64443107, 27, 16, 0x585e13fa2ba81afb81d929d7074c15482311777949b51d3a01cb5ab12373263da9a60ddb82005c8a59ca361140ea45be292222760d16⟩,
  ⟨64847551, 27, 16, 0x22743172049f7ffd3ab04a2617c73b312f5d12a330ba287c98b468b605cadb2d066b21f445792b8802a104480f8a35de0558783b49af⟩,
  ⟨65240489, 27, 16, 0x49b024305759083d82a909692b0c0b0518574684055873a240801024107940f194470cf915de10245dc40c1576fb09b80d160304032c⟩,
  ⟨65562017, 28, 16, 0x382376509ee4d6b478915623b4216b07b09518674067d22083d6464082e107809862fb227e50352ad346f147d0612d5032c000a06f02fd6⟩,
  ⟨65979489, 27, 16, 0x245c11b5066b6c280e7a0c0677c00d8714452c3b59ca36112243148d16d76477307d223813d9062083c600f1096919a8072d8b132831⟩,
  ⟨66289524, 27, 16, 0x5b3340354aa22dc58860659d4d8e04010f253611363510c4083d7b893a141d49603f52206ac749b006e900f737aa589000930d162868⟩,
  ⟨66691252, 27, 16, 0x224b617b051106e91c6c3a6500d1160c1b44066b1bc77d3700e010d52d0351230b6532b80074359d18d645854080217cf51f02110316⟩,
  ⟨66992264, 28, 16, 0x9a7f1a707f6e1537223809300aa921af142817de0c154e8d01cb0f694b48335f01cb14860b053b262263274d41272767224990fba8260a8d⟩,
  ⟨67342100, 27, 16, 0x60c45f2518990c082a30e56bf01542662650032c2d0a438a3123427f13d2206f208211b500f502e52f8c0f8a0e9f2c9738f813e013ab⟩,
  ⟨67710103, 27, 15, 0x309661c9078226ea3742c7d9bd093e345a852216d182afac112023accd1d3e4680db6115a30827538b72c82daa19ac0e21346⟩,
  ⟨68002597, 27, 16, 0x1a03305fa5c61ae13c760a0e435d23f740d052722751613f083d23ec435d0cbd071c5b07227615457211ba5a1cfb074c180277770a7b⟩,
  ⟨68397137, 28, 16, 0x26a0372450242fd600e405ca5bbc215c082f5ae9aad03e9174e00297336612d4083d1860505524023ae74d4b0a0e055827b46b0e411719fe⟩,
  ⟨68772832, 27, 17, 0xaeb9492f123121d905778a73c361104c7976e81370375604d894b2c51961445065007e6c23ae113a13150614c8a9243b21711804e8b1200093⟩,
  ⟨69162185, 27, 16, 0x1cb069f5ea5771806552a3e6f78049f68d62ab718a64bc3021150a4618e596027519311339a032c19683054195c011023205759754e⟩,
  ⟨69558530, 27, 17, 0xc4895bc02d70aff0503c64c05ab124d802c144ea2148d09d580cb015a8809a883314a54247a23df0fbf92d20f1fc03c3098d0f99cf6d600db⟩,
  ⟨69934372, 28, 16, 0x49b0075c1adc36d014e29fac0e3c072d17e508c34db599de1d401de04b4830b64ba4138124a1415910785c179c2d90cd2db710793cf25fc3⟩,
  ⟨70378443, 27, 16, 0x74a06e981a8297c2d0a0bf25835034627510b203ae705b810f020820e7a04304e7331a50b932c4445a536903ae92373589302110316⟩,
  ⟨70644379, 27, 16, 0x13fa058300d61bbe13fa0db5231124580b0502114035271f2751017a287d1c8d032cbc9dd1560d4b10e5456c8de407b2083d07e7501b⟩,
  ⟨70940296, 27, 16, 0x82a909693611444c096902ac0a6a26503036160c10780acc05581cdab86d038251230b65329a0092359d18d68fdb0d0783c63fa20a0e⟩,
  ⟨71273372, 28, 16, 0x225d22abb7031f55192e1798361105bb275d13d91e94361168d2066b01c4375607d754a50448248320e50558313f0c1525e25de41d8735dd⟩,
  ⟨71601660, 27, 16, 0x4f840dea082f064b0d87166c435e2395127c620c2c29646912354080618e3c31a7c8944735fd0db515de5cb1038267e32dfb049f47b2⟩,
  ⟨71983198, 28, 17, 0x159bc839d1ce405720dba17fdc2f0001810bdc8b4006da0083d18eb955c45fac228113f007dfc9690ef731d9b0d64c0aa8100f3614011e8141c09cb⟩,
  ⟨72460023, 27, 16, 0x575d0bbb704b0ed1e2e8289924b25d2b2f8c030e723f224b790c3cf29ac40db538399a600c8e22fe032c10a653820e7a5ccf2311374c⟩,
  ⟨72928004, 28, 16, 0x6a8e12a30e7a427f1024a7e33dce199c0e33277d67a302111a1238dd07e0095949b03dc4302605b813d20d16361115373c001f1210c42405⟩,
  ⟨73245940, 27, 17, 0x2377c6126a48c083c8995cecbc197d006b06ef84438e2b7234200cb03f7ed8f359b8833e45eba0c082a3b00cb0e79e16ce0b2304fe8039733e8⟩,
  ⟨73777327, 27, 16, 0x16fc0c151c1c9e91365b2e6c1eff5ac4161843b20fb2265f40ea0cbdb72c24ed2fd611b5131a03901cbc4ac04ec6083d0fc5240f0382⟩,
  ⟨74098703, 27, 16, 0x4c1c06f02fd600e4074b5ae94db536111338528a1b4b0b0501019e7668b546a3557b0baa046c4d6b427053643b36287d083d28224957⟩,
  ⟨74486727, 28, 16, 0x382297c9c4b7c2c208212aa4e73697c3366331450a414f913d2126b3a7706592fb8368110780e250f461bcd223805ad0e2cfd87074c08c3⟩,
  ⟨74837703, 27, 16, 0x3901904107803822a5b066b15deabaf4a6240804961131427510c150336339a1c9430541a6c39064182082e82a909692b0c0b05d419⟩,
  ⟨75198748, 27, 16, 0x56a186e1151c1cf40b4467a31c230ad483c642f049b02a7e3a542f8c96c500d38474cc4e01cb27518fdb1f8b0bfa2a3e2f8c2f2806e9⟩,
  ⟨75639176, 27, 16, 0x6b722e6c16d50b634b150e3c352180dd095d0fa47b8943dc3822435d6a8b4a9d13fa01cbcc980d16334152eb40f12b37265838e932ff⟩,
  ⟨76052588, 28, 16, 0x252a07e0083d86a801e849b00d1603da20821137007e00f5509a2f7e083d0ba304735d890dea326d796fa19221af09b925a41adc17de49b0⟩,
  ⟨76349080, 27, 16, 0x4d7006b938e903bb49b02c58231108f513fa463a11a20efb3c4d4684170d324a3a6f3c035c17828a083d08a8b23d310273d78da20db5⟩,
  ⟨76745474, 27, 16, 0x361123ec2125049f1d990cbd345101cb63c2409f1016215c477a09693366530c30ba211d9ac466d7284b00b9275129220c8e260c6446⟩,
  ⟨77081149, 27, 17, 0x374b9793a536806da82ac6027c4ac522f60f76850be49b01b0890ba48100209d30668d324431040f12a52823dc38c203730935845cc5eba0c08⟩,
  ⟨77537786, 28, 16, 0x101603c3c2e81c942311710177184585408016764b181dbe047a03b510241a1a0079667a60311c9407010c155dc4032c26844d4b94f4032c⟩,
  ⟨77922975, 27, 16, 0x4a62072d50a428cb1db968d6435d1d6b068cc5a6197f32fb0b063bc2ccfa36c6082f5ae9829966c81b7261bf48bd02b834187b4e0bfa⟩,
  ⟨78400557, 27, 16, 0x2e6c0b201024066b99de16d510d24ce8000a06f013721c64222d32710e7a2c6d45a411b57e2688b11fc804ea8cc5082f22385951bf5b⟩,
  ⟨78762984, 27, 16, 0x38e903bb49b02a7e18d60c1515696e5d0a038fdb72e78fdb02110ad801cb5ab11016107830ba36b82a3eb344708864644a164ade28c4⟩,
  ⟨79210014, 28, 16, 0xed549b000100e42505501cb1f8b36384e9e101605580191518f3fa23bc9a2e968b6361118571e39284b52760b440ac81b442e6c3a220f8a⟩,
  ⟨79538964, 27, 16, 0x317203828f407d7cabe828315d9c0a0e17f513fa0db52f5d51ac5ceb06aa73a20aa55678662550f99e8d081c3ed90c6f2bb31dfd101a⟩,
  ⟨79980561, 27, 16, 0xa350da90c150463393800dc328a753e0e7a38e5032c53ca7d8c0d4b10e5480949b03611066b150a709d010177c00b050d16568690cd⟩,
  ⟨80316121, 27, 16, 0xc5488ad709695923347f00ff287d354786a85c882082083d09db0092509a2c97f1ea14eb2ab735fd361130c605bb173414340fce2238⟩,
  ⟨80733504, 28, 16, 0x19896c50181271526a0361151372fd680721f8be98aa14015de1024082f34f8209d44cb2f8c032c10a611b5324a28cb16fc0c15346b8fdb⟩,
  ⟨81168569, 27, 17, 0xbf5b434873c0011419d507cce5d6e04178a8f8806a26be0d090c8fd6200098f0837827b8424a049f0ecc84f646ec86dae10d78f84822744a92⟩,
  ⟨81625922, 27, 15, 0x719041e901606085c5994d31727d615049de493d21a2d2d210d7ae6cd6e491a561de18e59c88eb334759ca6c220e3c9d5b611⟩,
  ⟨81972207, 27, 17, 0x21a96bfc1fbf1f028db18445a40eb008808e58141c1c0c13a8909c0249a411724d80680c876eb21e3347356f609a6101629068be30105e0613⟩,
  ⟨82431311, 28, 16, 0x7e00a112a4001cb1eb53bfc49b0019c09690211245c00e410d19f183611213112a30382d640387a4e2e5bbc5dba068c438a73a213d235de⟩,
  ⟨82780661, 27, 16, 0xb71e94e5285f3b3630ba17d61e3b103110780acc3366753e0e7a78263e9132710bb636b90cf95c750d071a4a0c150fb221712c441994⟩,
  ⟨83146805, 27, 16, 0x32c10a682f300d3408074ef9d1e069f69d926025dc41df36a36049f0d1667540abd1c943e550b5b2a6d0ce95c7c208e083d639125e2⟩,
  ⟨83522528, 27, 16, 0x153732ff5cdc5fc119209de33883112d3611066b40f139b10b050fef49b0055819cad8d4123510162d3e032c9e21fc0b45a520d50a87⟩,
  ⟨83960081, 28, 16, 0x3ae712ce36110e7a72930b930cc05d89347f09b17b964080618e3b201570668eade8072d659d16fc0c1588320a0e17f5107803828044720f⟩,
  ⟨84416814, 27, 17, 0x9e2c27b26d4d21ae8271c94c445b55fb28084486ba23f73e0356810618c056f08378ac4c447013d928c78e3a414ea45a6152028eb464201da7⟩,
  ⟨84896505, 28, 16, 0x3b2625582458019c0969275136387b6b0d163ae784741e1b329a1cea405714fe2e60353c160c1b44435d1a5d80670e3342f015b42904086a⟩,
  ⟨85233162, 27, 16, 0x49b02751564243b209b9585e13fa0db52e6c6b722a2410781024b71e00e45ce009ae495b361108a8081c83c6214c36114db55aa201cb⟩,
  ⟨85616419, 28, 16, 0x5bb3b3654a53fa21079125e047a0a0e38d75f4324831c9411d81139269f23116deaccfa82556bd988907c4302610db5697c204c7b89326d⟩,
  ⟨86067714, 27, 17, 0x1d978142e0f660e4a18a8022cc90cd234200cb062e53d481eb49e70ca9865b07194d008e8c418a2c7080b15ac8086e73400031015601cf43206⟩,
  ⟨86543510, 27, 16, 0x2fd68fdb05254a92074c33d46bce103026a0361151375a94223806fa2fd66318235cc2aa0382be68075f186074571024127d3e2722fe⟩,
  ⟨86959552, 27, 17, 0x708c66cc13d937ef869b0f51063861b088c2e841aa435e37f340d60c62a069f13138f8040b620fb21a2681ba45826618e19b30127c7e5a01da⟩,
  ⟨87377409, 28, 17, 0x5c99b38c772cb7085b9619a395bd087b945ed0e9dc8a2c131a72b584fe803964e7d0b478c5b8d0e00e052f5a01ba52262575995c48c49c09d4006a⟩,
  ⟨88022291, 27, 16, 0x101a032c2410165f0c15ab090b0536382f8c1f128ad7ebe7102442660db5189b7cfb6a670e7a514207b132710f8a2b5d45a411b530bb⟩,
  ⟨88406381, 27, 17, 0x78ec39f630ba3cd4032f00e7c074a11190b4291dca0af900f793e80410411b5007a939cc5d7c0e7a16220997e198a663914d1008443bfa2238⟩,
  ⟨88751400, 27, 16, 0x5759066b2582038270da52e61a67435d91c2081c2eb41c943e55066b150a1a531bbe4da728cb533b08dc324a49b00f46d4b3ea8c2113⟩,
  ⟨89192313, 28, 16, 0x8a84da940f154a53b362d9c0b05589000935d3115de101603bc0c6186a82e111d87039e049f317292c2c5a060c822fe12ff00d31a9a6859⟩,
  ⟨89584211, 27, 17, 0x1f91eba0a03014e96bb01bd41853060a83814a5d626843eaf972c416b7a56f47ed811b09ad64789086a841e00704de5a09fc8cd990770b703⟩,
  ⟨90116715, 27, 17, 0x5bf0182a038f1b0884eac7b182fd6325207c88c6304ac08de910200107a1860207880f685f1883b8041e82e8cf7f67aef24d80c5c8093e32c5⟩,
  ⟨90554591, 27, 17, 0xb46133bc1d401b0e18f08974802110180034584bf62a30003c8c88529141c9404c7c066c52080db51f09044e8c31c223803460353459c85429⟩,
  ⟨90951978, 28, 17, 0x34620fe4c03964e7d0e25041e0727006e9107e0c24ed81a663910b28a12c6c2227a9056406d10200a36d0382482c14538806b9111c04f640d269919⟩,
  ⟨91355281, 27, 17, 0x19ad33bc72110e7508e5835f674e01b6807250462283c60f388acfc650a367c270e83458105eccfa86cb00cb0247a8c503df580cb0263448d1⟩,
  ⟨91835078, 27, 17, 0x135ac588814eb511991a10e8d40f5c0bfa926c06c223756279b03518000228ca107289d441186387ac0908bf58cdde2650232102c800ab002e5⟩,
  ⟨92277858, 27, 16, 0x36110e7a101a032c28cb1db9055830b9938d71460558408006fa5a94bc20235c42662650899e073e56865fbc07b132712eb41c0c2751⟩,
  ⟨92658200, 28, 17, 0x196027b866cc618e111c04f64135c775f41e311a2c39f603da17c620ee0107a0ba3a94687dfc9690285a308eb2fd430a627a718470a96c0cd62f5d⟩,
  ⟨93130366, 27, 16, 0xa5127fd1944703c3323a83c6018122813ae7d5bd52201f8b032072c819f3051106e9102446ad3a6048df0b5b031f2c6d2519ccfa3e30⟩,
  ⟨93617188, 27, 16, 0x2bdd6e0116d564b426239938dd2e7221639ce7930e42199c0db5007e68fe180f18534ac001911f22326d3fa20093357e03bc01fcf0a2⟩,
  ⟨94096173, 27, 16, 0x204c1e1b329a5d4114feec6586a866d727e8011c50731c1f10781137591240cc4d8e24835ae987740d164b480c153d9b462b3fa20a0e⟩,
  ⟨94558557, 28, 17, 0x4b484e0425d811b52e65085708ef4435d29b42f2b4520866d746e48b39012b247e900e38d844b5d439a0382487efc2a1484d4192509560624709c1⟩,
  ⟨95066829, 27, 17, 0x42013db0abb01fd298a806c220e7a6eb4c712038c215de0812020bc0fc03d6908260cd981f644511024f8345821060cbd038e136d4182a38f8⟩,
  ⟨95485322, 27, 16, 0x72b21825231148901e712b3f317201f4753e01da0ca0812959ca074c2ec51a93667a5cb127152e6c4d4be33f19fedea1055803828fb6⟩,
  ⟨95944335, 27, 16, 0x2f8c032cd4ec51debc9d0a315960367b0b064245369c06f02fd66318011049b039065b580a6a265056ba083d4080b21e5e5f082f8c18⟩,
  ⟨96480641, 28, 16, 0x913157597d6d2a3e435e1cdc193515371b440b1b529f16dd4d8c123540801a6c472229e00986a2576489978aa08d02113611f88513fa01cb⟩,
  ⟨96968120, 27, 17, 0x33a07d600d16777a8f8147c611da4249a20f193e72011036a6877ccf7d6435d11fba6db819d201cb2d588296c0b763b36185d08fac249a5eb4⟩,
  ⟨97509881, 27, 16, 0x7d930a0e17f52b68310d27510c153d9b38d70d4628cb4836057f058684d62cc24021af65d3500fef49b00e521bd5dc4809690a6911b5⟩,
  ⟨97966518, 27, 17, 0xbc84182a3ae706d48112076b40a0e02ac04dc4f3fa15de073d01561619a3172024fe1ca01a2c5686041e92415755a038207199f89807046278⟩,
  ⟨98388184, 28, 17, 0xe3085778214c0f8d3a1c8725047d82125024f8a9580e3892c2175a070304ea2d7550417d2d0c52087d0a041e81f9ecfd656512078888e027b20cc4⟩,
  ⟨98881408, 27, 16, 0x429f451206e93fec59ca36111537ef9c70a06d9f186613d9223836d02281894a3611cf09224b37d8231168d63ae7e23f0fd4197f26d8⟩,
  ⟨99398796, 28, 17, 0x25cf01ae471d203bb065f0f3c9c1643b203dff1352c63245b33041780cb2051a98b127b41a5f04cbe0ca0346b0614c343408f71462126c08ffa3366⟩,
  ⟨99915137, 27, 16, 0x4d6b5295e582021136112e17b79a26ce01cb854f1f12101606e9518fb34401da5912b2dd11b54934045a59600ac80b20102410c41da8⟩,
  ⟨100357028, 28, 17, 0xddf071909ca02fd600721587c268c1016083c00e0844e836115b1ad46e9078c2e6c09fd01d2921f626230582a90040f62327107c50ecd81cf452a3⟩,
  ⟨100799272, 27, 16, 0x49b0009d0db540f1c4d606285b7b7310dae5212614eb30ba1cfb1995697c340dc94fbc9d0d47104c336683c61df336d0451b422d0893⟩,
  ⟨101313596, 27, 17, 0x162406c22e46c06744eaec766c99600edf011e8141c09cb111229f201cf42c6d07d203518519611a4060aa8ef486ba385a47ed89d44582665a6⟩,
  ⟨101820156, 27, 17, 0x1c7740658231141dc52a21884465c408121ce88c34a36110f4a2b20c24d6275135ab0cbfc0ab009ee4a7a2240c6c926395143e92c940fce0beb⟩,
  ⟨102403615, 28, 17, 0x41e303054419e99de25130e68242148fdb73050eb9ca20013280b8b09d441076030e19819463c1ff02faa01de1bf9827a4e23f024f9a358130c6428⟩,
  ⟨102952744, 27, 17, 0x17710bcb8106f1589888e2040816a84fd6097d012d206b44354162b8107a1646506c17c941cf43b3602908ca6a5880899d03358542827f466d7⟩,
  ⟨103484804, 27, 17, 0x126c062e4049f068b05580567e317242d602c140422e118cb87836d561b428c4192885d7c871473a209e90345896908fdb1fd1041e44cae9727⟩,
  ⟨104011311, 27, 17, 0xbec84ea23756531610ab04bc4ac24b0ac029a808206882083c02b305cd827e5207895294766c046c01dd926c08f1207e00aef011e827b25595⟩,
  ⟨104446239, 28, 16, 0x5090307d223813d94db50c158ad73611b5514f82b2b450a43f0a002d50a4104c26841c9474065142038f49bc3d8c0969266d11b52e173611⟩,
  ⟨104890372, 27, 16, 0x14eb518f8bdaf0b99d1e1f7f0d473e012bb31dfd06e93f42178f3221948a1c9465a6050e2fd666ef09b1458530b905580a6f36114db5⟩,
  ⟨105386061, 27, 17, 0x16ac493603256192f00f685f1883b8041e8405993d8809c118892d203688066b0a8510914851e83c6059a91c8a4d3abc221b3e16ccc105e83c6⟩,
  ⟨105919884, 27, 17, 0xcb08d08361126da8c920ebd00eee0582bc594547c603a8f040c840bf780d1616860e92020f0113713e79c83c3522578064699f7f5078c5aa2⟩,
  ⟨106503759, 28, 17, 0x12fa025a40d68d240068b27c3c4098296410ae040586ec81bbc3db5d309841cc066b1482025a0c65404480618040905228055811469c0d46c22f65a⟩,
  ⟨106985318, 27, 16, 0x86a885470a944f363611620c49b07d93618e583524023ae748df0e7a3882038f49bc0a0e066b5ce93cf5721137d808a81a69c8d6e679⟩,
  ⟨107505920, 27, 17, 0x20bcf10436d04d9b11a9a5258359d21aea8838a94a3fa2116b9e7f42bbc65fa0a7a926c062e4049f2083b0f3093681024143e962406c224db5⟩,
  ⟨108073461, 27, 16, 0x13ab367b3128307d3611d0cf945eeef57e174c5103dab344083d07e703bc04739dd22f2806e909db049f7f270c154b4821af99de83c6⟩,
  ⟨108598176, 28, 17, 0x417874a85b2c38f82ce50d84515ae08c00d289fe36058413811250973281a2c50a40b5809d44936006e94509356f4e99618fe2bd1008a06c22810d⟩,
  ⟨109119372, 27, 17, 0x354a492ae4684019646f4800ec8fdb29b23b5fc164008da03a5019ac81e254a50224115a00ab082cc45d5aa1e4f72c144513a8813a8c31c0304⟩,
  ⟨109657272, 27, 17, 0x67061743638274f03d1b5f300a6a13281190819940e7a0ff915294e20249ac1d9b00e086872408030c701f81219a1e71159f8c5c8ecbc1a53⟩,
  ⟨110115903, 27, 16, 0xe7a05584db52faa10d6769ea20e8fdb8ad7b71e3b6473a2935c438a73a2ff9cad2e36114db5234c101a273c2274361103f728cb126b⟩,
  ⟨110692211, 28, 17, 0x755b87078af440974346b26cd9226200930cbf86ffcbb88c8920e0609d45bb05b96d1d7395d6471ae83c617360a3c6c0e80d4b38110a8f85f1813d2⟩,
  ⟨111446454, 27, 17, 0x591b030cf611024f9041c4f9e6dae09fd036d4a98611b519b305bf0678838f802dc3605047eef7cb1dacba628105eda02041e9ee24182a3ae7⟩,
  ⟨112126886, 27, 17, 0xa8c0653448d1041ec53a40dd24f68148219b5c0b76209c0d4d13361b05c0554117b841bc9a9613d9204faf5ec0d7238e9050710d749ed22f5d⟩,
  ⟨112580215, 27, 16, 0x2fd666efb64268d6944710793cf2478960f0268411b52623231183c66901668e5bfa43b236114db599de1d407992204c1aea2fd600e4⟩,
  ⟨113120775, 28, 16, 0x382074aeb0982cc7d31611d0d0783c614eb09862b3f317285ac0b05021152ef113949b027517c6c4d7849af9bbc42e536114db51457083d⟩,
  ⟨113607638, 27, 16, 0x7bfe2899854f2f2806e94db5091c36d0765e00d4185300561c94ea411a9228cb1db9032c022c4080618e223894e650cb32fb96ec76fc⟩,
  ⟨114140142, 27, 17, 0x1b2e41da0894a080b097ee491a4b4847edb4a25c80e2751151f10d78617205581ceaa1e846250123504f7253d00658642859a8020f4f7122e6c⟩,
  ⟨114768139, 27, 17, 0xe9bc182a83c6502480cb1102851ee8852103c4a94a3b36185d0707993d80e424cef038146534317200c884f48772c41c913d9ad0a15828316e⟩,
  ⟨115381870, 28, 17, 0x72d8a08e97102336641e30eca008f40a0e04e58a1f4c0fc24580582931ef049c68d6185d52ef01b6a199c067420bccc4f053ca3a84816e03ab2deb2⟩,
  ⟨116072138, 27, 17, 0x31d0807785ae9a743840904bda2ab7117f04f485f545dc40aef04090105e263d5bc08127c1a2c164633f000cb1bd42cefd08124a7b020f00382⟩,
  ⟨116616566, 28, 17, 0x17c016728202c25fb456b88c441cf483c695c499a200658100f0d98888e027b202d75beb128981f4836110ee88bf596e582fb2ab2aa511c20f22657⟩,
  ⟨117211017, 27, 17, 0xfb4533bd02c20108a6cd95bd02f280374a3684ee6401da586d1b3284622baad6a76833bc73ccccfa4f64026c51fb60a03111c16544107a0c15⟩,
  ⟨117908494, 28, 17, 0x1b08926c0bd4e01cb52308067012d2051103749463c6ec7bc4822c29020015901b440837877f41a2c223809ec80c10936034591e5211c88051c0987⟩,
  ⟨118317438, 27, 18, 0x2cc21008416d516cf040802214c07880db401c941aad05a940f0c44ea60c524235c8207c20af16300899d06dd44d8c461ac10781847555ab11bd43822⟩,
  ⟨119007224, 27, 17, 0x15f4451960f3f019602d380ab027152bac815608100e5b1197dc6ac9cb6296c51a1c92344107ae9ad159e51b40e202051c06d4926c00cd620e6⟩,
  ⟨119607191, 27, 17, 0x1369c27c00473159b86848876415de09e927b8838182751024f87d60435e99de1a0791de8107ab71e131ed38297734376467b89672821aa253c⟩,
  ⟨120136069, 28, 17, 0x24d80345848b80191081206a4c4db03fa21de491ff45cd8d5bd38cf80cb0903849b00b86a04346c224db5080b211d18c2929e60cf9bc594547c2f8c⟩,
  ⟨120738882, 27, 16, 0x5ae96deaade8ae7dbe8f28c449b0a11f082f02d7ca237d8e7f8f0a0e066b3cf25cec4b8d383961a57b89980a2751cf097d3468d60e42⟩,
  ⟨121437900, 27, 18, 0xd606ef849b04134c101601ba6453a008a02623104c4275106d102e6c2f27400de01ae438e927350312312ad407ee21fb411f112f4c99de074440211⟩,
  ⟨121992830, 27, 17, 0x1352c8c3e49bc1ec60576033fc2138073d2dcb09e86a3ade8609ab588eb854a524d80c5c86ec8435d41f2820bcab2a99de1da08db40182a6a49⟩,
  ⟨122651491, 28, 16, 0x49b05dba32fbe5b13a04022d854714450e3c7f8d8fdb3b2045ed36114db510162d0c231183c60e7a8ae61ceaea41435d0d4716b032ff17df⟩,
  ⟨123208970, 27, 17, 0xc38003c10a641e3102002dba7e1733aa04fe810d4054b454803d38f7124a523a8488c463ea324e35b8f0614d4536275109cb22afc0ab06fe6⟩,
  ⟨123802524, 27, 18, 0x1563388fe09ed1cf0090cd05c58329a0c5c80191244c43bc95309805bb23f6c2751126c0981a0920c118e4a4b5026a025a427511d7a019f34073c9a60⟩,
  ⟨124661821, 27, 17, 0x28380ab03e0523c480cb1be63af4f3ce1b9279a9fa2fd6080b23f6c7d60fc0b280d88398c72a22380507019ac4cae1a9a09e9046d466cc4ac0⟩,
  ⟨125273358, 28, 17, 0x21d9057782048082f11888ca110fda003c024f8345895802751060a94f885fac00e42769984586c23943e42a388a07f06e074c346b0305475ce48df⟩,
  ⟨125853928, 27, 17, 0x19a38b394361156f424903242267540e32354a40dd2098626a58c884218883c60e4a126c182f40554405884f649b6a36114086a3f6d15afb95d⟩,
  ⟨126652894, 27, 18, 0x27e5127e09bb92dbbc021114bbc1139001f049341b7a815dc26030083d05b5464b481f7cb72c04bdc0d160a68d13cf164444f680e0e4435d051148dc9⟩,
  ⟨127320515, 27, 17, 0x19b5d33bc6cb902ac10200a4845aec0cbe872509b6ab71e234200cb003380969d08f2c8f486bc4b480da21d25cc54013d24179821a8c8501078⟩,
  ⟨127901085, 28, 17, 0x80b242187c0a5b5b41e30305421aa501b2cdea0f185cd8c8d3440a23a698b4c3f2d080b020f50f3c30ba5aa0c6620d1ac2e6c2a528ecd9546a1078⟩,
  ⟨128613698, 27, 18, 0xb72c81c505c7509d440c150eb9c2b13076f8047a00f0c064b015600473384f8239517a947718267784db5097b4102406a4c13d914a84b232116d4c176⟩,
  ⟨129248610, 27, 17, 0x12d220c9a59ef011400cb0c85030626ec109d460a35cbbb0187014bc0fce50a4117f04f49c3b87c9b66f693edc46221f043a8488c45078c082f⟩,
  ⟨129981433, 27, 17, 0x8d719446b74502ac1020020f240f108122dc782ae2485347ed8280d078c0c15204f8c5c9258563860b23526b48ffa2b401c74126c04ea206e9⟩,
  ⟨130673101, 28, 17, 0x73d0b1b413484db519b320ee2572e13d982698f0c54f900e7a1e0894f28d1ac435d073d11e25078c6d053aac25a5c227249b036f52b7a03e253283⟩,
  ⟨131398706, 27, 16, 0x1c943b3637bb52577ac110160090a20e223813d959caab090c1583c6071183c62e6c54a5f9657d0a611d5142baad683427a700d66639⟩,
  ⟨131986783, 27, 17, 0x1ee24107ab71e34f040ca5254f603c2b2a10e281c0a659d09e91f57e84c436110a9b8aeccc8507fd14cb0131458e85476811259020064425dba⟩,
  ⟨132861205, 27, 17, 0x1560236a25042e04a0f18b5d98168eee30be30061c88e705d1ae7f52d8a6c9210d7a67788a9e2cc208da8b9b0566e24837d670ffb49360066b⟩,
  ⟨133561936, 28, 18, 0x37a84083d35b908fdb2eab41a9a31d085dc41a5f0306212b0106d51152443b201b80287d2d5042715047c44ac021d200e7a0857222e701f80505525cf8108a⟩,
  ⟨134348858, 27, 18, 0x2d70cbfca43a1c1e222041a35853c70f050046c00f0c5dcb0cd9883b817a94313614a40dae50d844062d05198468328ef42e6c23f6c4d4b0f6302caa⟩,
  ⟨135002298, 27, 17, 0x9e9d448a361127b4008a086ba23f73f0b8d845021a5c75041787c88182aa1c386cb038f117447b89041e8ec80f7fcade89d08126c06c22c6ce⟩,
  ⟨135697968, 27, 18, 0x16d5192d0bf5b22051a383025a48672039e8055839bf15fcf237240304126c00d160917011b516250287920f186870a0da04ade08448051101ba488f2⟩,
  ⟨136510102, 28, 17, 0x79158eb9c1b523b36073d0cd98af001dbe07440272dc27c40808c5638fe46d730357083c00e081b6a99de175a070304ea346d041e3126c00cd69596⟩,
  ⟨137206483, 27, 17, 0x4f4dac3ec101639d104f491fb706d564f600cb019f00b5b1188888e06da0e1dc07d23de1c4402215c23bd5f1d8cdae1e701140b16980ab092c2⟩,
  ⟨138014575, 28, 17, 0x3f1317d0c105e02d76d55d8e1b32ba0b67423a00cb229d2d5bd73c9897b42048810d0d0912a483e442b4001961fdb02188361126da8cd9847ee2feb⟩,
  ⟨138853488, 27, 18, 0x49b00c5c892c22870c27e521fb411f112b0087480c2e8afe90d844235c862a8a6a219d501c64354a40d1620b14baad4e15099de1ee24082f2dcb0ade8⟩,
  ⟨139745961, 28, 17, 0x9e920bcdac8ee25d31ca9ce887fd85ae9163695d6540928b4013a89b68c447036d00e4a126c0f730638613a8825a529d80558db781a5f04cbe8dc9⟩,
  ⟨140531106, 27, 17, 0x11cea97218e025a40aecc3bfa71dd54fa820f50f3c7f8d1d90020f74adeb64a1d9b0deec06580da924d82a2901cf4a43a83f4a3a68130ce3f9⟩,
  ⟨141289382, 27, 17, 0x34585cd8223809ecc134c1f4836110a9b9eb442a141c6421ae8944c9b6a1f040b86a0437d50a224bcb5804b006c224db501ed0be3027a46fe6⟩,
  ⟨141988455, 27, 17, 0x30550ee8239547edbde880659eaa628a12eab4236a23112d8a8fac1ebaa0636280da5659101cb71e1088267784ea24ac049610d8458b4030ba⟩,
  ⟨142799895, 28, 18, 0x20ee0000e020bc07e73f749769c02b3045d808bf83e902dc7836b9172c487480bf58b0cd0d8463c0632c5c5f43190a049b009d4441852658022380283809cb⟩,
  ⟨143694820, 27, 18, 0x3b82088e013d91eb048a12356f458c70d4080c15136d43611204360cd016ba4a3bd0ad0038e8126c0012e1723036d00cd9853e2020f427a70aac0bc20⟩,
  ⟨144383163, 27, 17, 0x115a04ea2981ad4773088e965e36118269acad1058a0d164752926c0e3ba4ac0287c838f21ed0b71e56f420f18e41e361164f60eb9cb5d8d739⟩,
  ⟨145368316, 27, 18, 0x20a9404090b71e15d64066b054286f710558c7211046d47e2610200618e2dc788ad7025a48672733a4329a3af9cf96519b5c05bb0aecc0f83039e8462b⟩,
  ⟨146176907, 28, 17, 0x2ce50d8449b1c9030138a972c60daa2e6c47edaeab4944c1016a5444a79821aa3b361bdd986943b7c18536ec100ef0472b4262c739820f51d104f36⟩,
  ⟨147035887, 27, 18, 0x4da70d8444db50cd9a511e14290618e0cd9838e8126c0012023f6c038f21d202fd61cb2036110f814c6ce3c60083b89042033660409073a2020bc0ba3⟩,
  ⟨147839927, 27, 18, 0x2bab01c4040d1620b142cc2288388fdb01d30afd21771099de1c84411b5124d1af4f7e0a03b36039e8b72c653dc27511a5f0265f0280c4ac0046d42751⟩,
  ⟨148831980, 27, 18, 0xc74215d64066b103c458ed0bad01c0c09d44df8409e9ca2450d844098690420082f7a3308fdb039e89bbb041e039382f2756e21126c03611136d4b71e⟩,
  ⟨149800731, 28, 17, 0x4cef12b00720c231105adf2c514a247fd17aea8cd9891a2083d19551237d32c1174f2040186385a188a125b128d8445cf8a29e1b08835306c22c176⟩,
  ⟨150609074, 27, 18, 0x6a491ec8892c20d846c5230345969501fdb05651103c454a5147f41f0405c34810d0920c402107c88add8310d244342dc78083d04058231152a204b48⟩,
  ⟨151610307, 27, 17, 0x253d06c2305b9315021e8486baa20e5b8f23f6cbb8854c3228d92b004ea25ae9424dcaad06da087482d4a37df093615b5839d1040902ac657a2⟩,
  ⟨152476247, 27, 17, 0x20f183bfa8fdb54181ce8a445c4ade917093cacf5823611073d6a4351fb6032c0417f05ec4ea29e55346b3d7556e3c5cb12cba0d845b0cd6204⟩,
  ⟨153534814, 28, 18, 0x4eaec49b03088cdc563de8a00840fa4058352d9083c1139ff9072b10d74899d06dd484d45b4243ae745ab830ba253b16ce002618d5bd2372459ca0d8444da7⟩,
  ⟨154753203, 27, 18, 0x361112898038f21d202fd68ab1c40f110e284c5109d4413d2046d47e264d21431720dd90cf71167283611376fa40a52a8d43b360deec1cea1d9c85c17⟩,
  ⟨155619695, 27, 17, 0x8c447c0b519508379352c27b304d36adea6778657048d1041ea0434202c25fb2ee5830550ee8e56b7dbd0b9b0447013d91b5c85bf0182aab09⟩,
  ⟨156346205, 27, 18, 0x118ac37df03b367b66044ee2e391816803458032c190a07101e605d240f480d03485190a049b003458275123f3483c6020be746e00cb0b6ed3b75c5cb1⟩,
  ⟨157676903, 28, 17, 0x32fd160d54f904a8b94f30d8449b6a7c371d7395d6780fa223809ec936d56e3c63865b9604f4a726abc9d287cc2fbc236a493441e3281248ad00558⟩,
  ⟨158611518, 27, 18, 0xf154783942e6c0d844b745098f42751240c076fb190a049b046f48083d01f9cd5479d1b809050b4304db52a0800efe0614c23112e9c44cba10d75b0ca⟩,
  ⟨159593994, 27, 18, 0xef7316c54c36b126c0c434546545dc4267787211046d4336612b0038f8aab3c8be71672836111cf6046d5128985aec4226857a2267787b89225281016⟩,
  ⟨160619084, 27, 18, 0x101623f6d6d434a6088fdb2dc78038f126f03d8c15da0032c2f080df1e573a01024396c498ad0ecd80e7a0c5c885ba36b943611136d4b71e172c60b08⟩,
  ⟨161695551, 28, 18, 0x118ac49b00b308ef1083aa901cf327b16d0c23f6c83b8020bcccfa8ace9da4f0d844c9ec039e82c6d15d64eb091020094f40d8444da723f6c275118e18d8af⟩,
  ⟨162937893, 27, 18, 0x8fdb00cb05dc409a10735a0bad0435d3234cc5a082690677275094066b103c454a50112036ee039e805580e419720cbed49403741cac435d08fdc2751⟩,
  ⟨164040033, 27, 17, 0x88e06da0e1dc71a0368416e3d91ae24d80c5c86ec8cf7111888dae46c2216fc1b55a405c4e2a5cb172d8fd15091a2083d4f32d46552e4e68d6⟩,
  ⟨165021652, 27, 18, 0x82f333e90d96199e0336612b00390696b6d95d008e342623243ece23f00cb0d5bd47690810d0d8444db504059b9942eb68b2321a6404d8e1fdb0106f⟩,
  ⟨166157797, 28, 18, 0x726e0101652a2129e61ce8810243551c54a5126c005585580083c646a90083d0a1f6f5e6316980d16129a81cea3a904074c0f04453caeaefcc9ec3bbd462a0⟩,
  ⟨167574971, 27, 18, 0x575d34a249b36597dc2b37924dc7b891c7d8b74500cb2c9aa1672836112eab422817e0dc7c370eb9c48df039e8639509d444c5104f48b37000ef0a20e⟩,
  ⟨168708758, 28, 19, 0xcf38617f0060a860f0045ac0b9b05d56811b50fc4c0e3e25d7a8106f22d5c133606827007e0133bc1027c068b0245c0236a204359b5b06cca02df80305454f4810c4⟩,
  ⟨169876413, 27, 18, 0x1658210e2873a28269040801863833660c584525746ac8a29e4eb90082f416e43b367b66036b901d30afd2172c4e5b1208e9af4f04f6504d323f6c1016⟩,
  ⟨171067564, 28, 18, 0x4134de521546548fdb1c0884a8b14f28084d46f0b519c020f47b89b4808bc9d1008427513760829a96caaca83020f1978f45580083c60b430f5d554634032c⟩,
  ⟨172691179, 27, 18, 0x1f68395ad824e1a358996013144102409d440c1520ee003bc597dc8fdb41b54263d388fe260b0f8149742152943b364941899de0bad011eb0c5c892c2⟩,
  ⟨173710158, 27, 17, 0x2046ccea81c64a48f7b6611fb626234a4523e14a4afbd5045f38acdcc9481f220417b7609c7f27f8d76bf8cdfd078c2e6ca5444a7986c224db5⟩,
  ⟨174802459, 27, 18, 0xe5b11c0888fdb04f49593a48b8504d3cdad8fffd039e88fdb0b30a3b9718e5487747a41c8ad75d921072b10d76206c40370a83094649012854654ef73⟩,
  ⟨176655103, 28, 18, 0x34580b5b76a4099de1ee24083d2dc7869e0b335859ca0d8444da72dcb02b130d845effa211d0e0ae31d09265610d74df84129886cca08c44032c2de0640a5⟩,
  ⟨177964904, 27, 18, 0x10b635b4308fdb4a6e4cfc71a925a508088e0618e2dc791ab2039ea444301f8090cd126c00d160917011b52043483c62b76219851bd66746e4197c1563⟩,
  ⟨179356142, 27, 18, 0x2ce4648b84231109d45072b031a05aec605a2013d28eb506d5327b0f5d50d84554b9020bcdd8238fe4083d453a5072b10d7529e66e574435d55800032c⟩,
  ⟨180885824, 27, 18, 0x590838772493721e78083d453a4e25d64844032c2bc194a888f494f5d53323cccfa36b9473a204090b71e3de8a3f1452a2141c800cb192a4126c12bf6⟩,
  ⟨182568372, 28, 19, 0x9bf383bdccd0048e3f90ff1a69310b6a19b95d16e3c0ac4c111c013d909b6a0305413a8883b811fb622b5c514f036113a6601eb041ff608fdb20daa05bf0060a883c6⟩,
  ⟨184069235, 27, 19, 0x20ee110e6904d30202c23f6c5d569adac1e3001ce8809e90b3701ef440bad00e06106d51dafedabd0397890e7700ab028838e8e847d140c850126c013a888fdb⟩,
  ⟨185744703, 27, 18, 0x3c97820f1826230ee0836114134cd5bd267784db50d844810d19292d212171d427510305483b8388fe1e24374b8083d21e79ff831a358720f0d8444db5⟩,
  ⟨187117437, 27, 18, 0x5c7509d448fcd22b5c083d08c46fb527d74887a10f814055828838b71eb644904d304058d3e34e84049b0282442e6c52a23ea26389740d16546563286⟩,
  ⟨188808896, 28, 19, 0x20482dc782ee2051420913812b0013a8811b50fc4cf25e0a8ca8fffdd1ae8771502bc00156316e5911dc41b08904d34439a4134c080b2746e1078c5c83043ba0a20e⟩,
  ⟨191148176, 27, 18, 0xb71e23f6d2d750d844e5b107c88add846f496d0c23f6ce23120f1a746e02d6c8fdb4134c101634f8c0e7a57aac336620f182e6c72c520f510d84459ca⟩,
  ⟨192537573, 27, 20, 0x102402e6c12e7c01c0c106d502311083c60b71e36d6f048d10275108fdb00e7a00558052282746e0361143b8901cea072f10baad040218a5c90361115fbf3e2f50435d⟩,
  ⟨194636651, 27, 18, 0xcc621f8993485c62e6eaf23bdcc9b36333e91bd2b7c6151953323cda1022f9c59ca0d846d5652dc78af0652a2129e600cb0e23f0d844dd82449e1720c⟩,
  ⟨196783614, 28, 18, 0xf25e03611136d4336620ee3f9ca1ce8813d2a7cb05d7b375a649375b42437bb6d775a3fc0d8463a6a38fe4f5d509d45072b890fa68590305483c62dc788ad7⟩,
  ⟨198932328, 27, 19, 0xcdad8a5441adac0c34a0d84426da80c151077009d4447eda493700fce39661208403e052b6b0e2cb432fd08fdb04ea238974068b151958fb5e395ad19432746e⟩,
  ⟨201100888, 27, 19, 0xd84426da8b71e284c47d15047ed965f74e8dc2c8c883958435d792f00d8448269916ae18b4d686441188995d00936046f48041eb5aa14e8dc396c41b0884db5⟩,
  ⟨203472065, 27, 19, 0x39e8ef8f4248d1dee636914873ba44439746c167281b08904d32c70c74cc12084033661078c388c447ed8032c5f04c020f403f3b26a016e3c388fd85de0e56b⟩,
  ⟨205902594, 28, 19, 0x202cbe0d0173614a8889a7c2dc78711f9519511fb72e8d81188883c64ff92693102887389571646441cac21ae929e606c232ec4c21c5087741441c23f6c5b8f56c13⟩,
  ⟨208852746, 27, 19, 0x395aeb691151954650c480d1ef349b95d16e3c2d8941b08cbb1310f42597dc060a883c64ff927a3307aea9e9431078c396c53a37036115aaca25c9c677e94a88⟩,
  ⟨211639029, 27, 19, 0xfeba841e300c152a32a45b108de132e878eb3609d442ce50361109b4ec2128173608fdb04ea224d70d6d622c640202c9d1b839d10102405cd82dd1489e7d9a7e⟩,
  ⟨214593397, 27, 18, 0x2eaf262aa504d3a121083c60b9b2746e0d8444db52dc78baeebed49764841cac435d41b542311fc49cb72c123456d0c396c6f834841810e774903d2034⟩,
  ⟨217136791, 28, 20, 0x114e908fdb296c508fdb0baad3ea26015638a5c965e3008fdb16d433f1270fffd252bd2746e0361104db50b71e1d9ce15ce81f5d22746e0032c3084a0e5b17cb7308fdb23286⟩,
  ⟨221063546, 27, 19, 0x453a53a370b23220e56a43b1a95d07ac14fae703354a8cab52baa9422333ebec678032c61094c9a80b906027510b8ea0cd9841dc336b606d7244f3cd6d64248d⟩,
  ⟨224732096, 27, 19, 0x20f1a3acdee608e710c84181a95d2410804ea20305441e355e6a21cee9110dcc0bb26a0949a6a3140a8cad610d1e3004eb91249b8ed7f4e8dc20f1872d8b87ad⟩,
  ⟨229539009, 27, 19, 0x11c6688395d5e6a1fffa3d754ae74589206a5754500041e37a42216e3cc018d97438e5b171fd44134c080b08fdb4d0b20b9b047ed965f74e8dd1c6681b5c913cf⟩,
  ⟨233773862, 28, 20, 0x336b60b745326a047d820275108fdb9a0970361143b891072b16d434f1247dbdd352ba5089429b8e0b72c241084248d5610d37acd0face4cb643da650361143b8908fdb0baad⟩,
  ⟨239319901, 27, 21, 0x726e025cf87a4226803392325ca280003611026da82dc7866d6c08fdb1342c85c8306071e1a4c41935011f608dcc10352ba9e9050d4ae84821003366225248395ac4e8dc083c6⟩,
  ⟨245984662, 28, 20, 0x7a422882b86e60832b69027517a422defda083c67cbb90e56b2746e03611414380275108fdb7cb8c85b4ef195c8dbda4248d326a0165f708fdb6e6080e56bdefda151959859a⟩,
  ⟨255903466, 27, 21, 0x220ae1d4418eb64417c1a0396c4f96e608fdb6afffbfce84a695c326a094a14a616693828a2746e1f893a36f6864d4144e0a45892023f6c4d0b247daf0b2fb9c7304f484423286⟩,
  ⟨269140539, 28, 24, 0x872a66409e6573dcec07a4221e0acc1aef771ec8e606e608315d0f2475110ba9581a05960882b80326a025db08008fdb170ce20ea20c09b84f08dbda07cb731507a108dbda12139d0de3c50940ff06e608047d82⟩
]

/-- Seven three-bit counts per case, ordered as in bucketCountCases. -/
private def counts5 : ℕ := 0x68000a40021200809020048800240008a00125004128100944004a00205004828104144020a01005024028820141000a24005200028005040108204041100208008840124204121100908040840904220821040108900848004200301005008108044040201101024808824041020224101200808060040a0022100104400892004810020c00114000910004c00020001080016400432010190400c900064001220025100828820144800a20041100908820844804220201104808904044200224801140008800a24021120808920044801124024920824920124808124120924104908024920125000920060900a0482102480812022090490490482420412482094010480c024140124200908804924025020121800928004a20025800120048100940820a04805020208104840904204201024808140040801904028820844120220808904124824124108120920905004820304105020908104220824904140820860104a0082880416002080200402c020860120300809004128024140108200921005008020320105100908804224024920140900860804a04028820160100810004160024300109000928005040021900128800a2400582002200012c000a40005900030000100030000880020400802020010000260004b0010580402c10016000830012180410c10086004030090182080c040060900308001800148004240101204009000228004940104a04025001028024140820a0100502402820014000c200141004208101040044200921020908040840904208021001808028040840201101024808204040300205001044008300040009100128804144100a20041100908820844040220901108008800324005120108904044801124024920824901024824124200920060900a0482102404412092090810480c02414012110090c00480040400582010c104060801204025020828101040824204201020064100a2082110404482092410812080c10414082110410c02080200402c020860101200825004208020320105100844804304020400105800848004320022000100068000a40021200809000228004940104a0020500482804014000c200141004208008840124201021001808028040220201801000084000b2002190080c800244004a2010510020880484404022000c90014480422400892012490102480182402812022090180480040400582010c100240804a04041020064100a20808904060820080100b0080900406402000600011000408000130002580082c001060024300201800068000a4002120004500092800814000c20014100110800c04000210002c80086400122002510020880032400512004490030480040400582004810001400018000440000980012c001060001a000290002280004200059000
private def Case5 := caseAt tree5 5 lossGroups counts5

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem data5 : bucketCountCases lossGroups 5 (lossCap 5) =
    vectorTable lossGroups.length 391 counts5 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem gain5 : checkAbsent (fun x => ! tree5.has (396518514-x)) gains 5
    (396518514 - (losses.take 5).sum) 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_0 : Case5 0 = true := by decide +kernel
  private theorem c5_1 : Case5 1 = true := by decide +kernel
  private theorem c5_2 : Case5 2 = true := by decide +kernel
  private theorem c5_3 : Case5 3 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_4 : Case5 4 = true := by decide +kernel
  private theorem c5_5 : Case5 5 = true := by decide +kernel
  private theorem c5_6 : Case5 6 = true := by decide +kernel
  private theorem c5_7 : Case5 7 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_8 : Case5 8 = true := by decide +kernel
  private theorem c5_9 : Case5 9 = true := by decide +kernel
  private theorem c5_10 : Case5 10 = true := by decide +kernel
  private theorem c5_11 : Case5 11 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_12 : Case5 12 = true := by decide +kernel
  private theorem c5_13 : Case5 13 = true := by decide +kernel
  private theorem c5_14 : Case5 14 = true := by decide +kernel
  private theorem c5_15 : Case5 15 = true := by decide +kernel
end

private theorem part5_0 : CheckedRange Case5 0 16 :=
  checkedCons c5_0 ( checkedCons c5_1 ( checkedCons c5_2 ( checkedCons c5_3 (
  checkedCons c5_4 ( checkedCons c5_5 ( checkedCons c5_6 ( checkedCons c5_7 (
  checkedCons c5_8 ( checkedCons c5_9 ( checkedCons c5_10 ( checkedCons c5_11 (
  checkedCons c5_12 ( checkedCons c5_13 ( checkedCons c5_14 ( checkedCons c5_15 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_16 : Case5 16 = true := by decide +kernel
  private theorem c5_17 : Case5 17 = true := by decide +kernel
  private theorem c5_18 : Case5 18 = true := by decide +kernel
  private theorem c5_19 : Case5 19 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_20 : Case5 20 = true := by decide +kernel
  private theorem c5_21 : Case5 21 = true := by decide +kernel
  private theorem c5_22 : Case5 22 = true := by decide +kernel
  private theorem c5_23 : Case5 23 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_24 : Case5 24 = true := by decide +kernel
  private theorem c5_25 : Case5 25 = true := by decide +kernel
  private theorem c5_26 : Case5 26 = true := by decide +kernel
  private theorem c5_27 : Case5 27 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_28 : Case5 28 = true := by decide +kernel
  private theorem c5_29 : Case5 29 = true := by decide +kernel
  private theorem c5_30 : Case5 30 = true := by decide +kernel
  private theorem c5_31 : Case5 31 = true := by decide +kernel
end

private theorem part5_1 : CheckedRange Case5 16 16 :=
  checkedCons c5_16 ( checkedCons c5_17 ( checkedCons c5_18 ( checkedCons c5_19 (
  checkedCons c5_20 ( checkedCons c5_21 ( checkedCons c5_22 ( checkedCons c5_23 (
  checkedCons c5_24 ( checkedCons c5_25 ( checkedCons c5_26 ( checkedCons c5_27 (
  checkedCons c5_28 ( checkedCons c5_29 ( checkedCons c5_30 ( checkedCons c5_31 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_32 : Case5 32 = true := by decide +kernel
  private theorem c5_33 : Case5 33 = true := by decide +kernel
  private theorem c5_34 : Case5 34 = true := by decide +kernel
  private theorem c5_35 : Case5 35 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_36 : Case5 36 = true := by decide +kernel
  private theorem c5_37 : Case5 37 = true := by decide +kernel
  private theorem c5_38 : Case5 38 = true := by decide +kernel
  private theorem c5_39 : Case5 39 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_40 : Case5 40 = true := by decide +kernel
  private theorem c5_41 : Case5 41 = true := by decide +kernel
  private theorem c5_42 : Case5 42 = true := by decide +kernel
  private theorem c5_43 : Case5 43 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_44 : Case5 44 = true := by decide +kernel
  private theorem c5_45 : Case5 45 = true := by decide +kernel
  private theorem c5_46 : Case5 46 = true := by decide +kernel
  private theorem c5_47 : Case5 47 = true := by decide +kernel
end

private theorem part5_2 : CheckedRange Case5 32 16 :=
  checkedCons c5_32 ( checkedCons c5_33 ( checkedCons c5_34 ( checkedCons c5_35 (
  checkedCons c5_36 ( checkedCons c5_37 ( checkedCons c5_38 ( checkedCons c5_39 (
  checkedCons c5_40 ( checkedCons c5_41 ( checkedCons c5_42 ( checkedCons c5_43 (
  checkedCons c5_44 ( checkedCons c5_45 ( checkedCons c5_46 ( checkedCons c5_47 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_48 : Case5 48 = true := by decide +kernel
  private theorem c5_49 : Case5 49 = true := by decide +kernel
  private theorem c5_50 : Case5 50 = true := by decide +kernel
  private theorem c5_51 : Case5 51 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_52 : Case5 52 = true := by decide +kernel
  private theorem c5_53 : Case5 53 = true := by decide +kernel
  private theorem c5_54 : Case5 54 = true := by decide +kernel
  private theorem c5_55 : Case5 55 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_56 : Case5 56 = true := by decide +kernel
  private theorem c5_57 : Case5 57 = true := by decide +kernel
  private theorem c5_58 : Case5 58 = true := by decide +kernel
  private theorem c5_59 : Case5 59 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_60 : Case5 60 = true := by decide +kernel
  private theorem c5_61 : Case5 61 = true := by decide +kernel
  private theorem c5_62 : Case5 62 = true := by decide +kernel
  private theorem c5_63 : Case5 63 = true := by decide +kernel
end

private theorem part5_3 : CheckedRange Case5 48 16 :=
  checkedCons c5_48 ( checkedCons c5_49 ( checkedCons c5_50 ( checkedCons c5_51 (
  checkedCons c5_52 ( checkedCons c5_53 ( checkedCons c5_54 ( checkedCons c5_55 (
  checkedCons c5_56 ( checkedCons c5_57 ( checkedCons c5_58 ( checkedCons c5_59 (
  checkedCons c5_60 ( checkedCons c5_61 ( checkedCons c5_62 ( checkedCons c5_63 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_64 : Case5 64 = true := by decide +kernel
  private theorem c5_65 : Case5 65 = true := by decide +kernel
  private theorem c5_66 : Case5 66 = true := by decide +kernel
  private theorem c5_67 : Case5 67 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_68 : Case5 68 = true := by decide +kernel
  private theorem c5_69 : Case5 69 = true := by decide +kernel
  private theorem c5_70 : Case5 70 = true := by decide +kernel
  private theorem c5_71 : Case5 71 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_72 : Case5 72 = true := by decide +kernel
  private theorem c5_73 : Case5 73 = true := by decide +kernel
  private theorem c5_74 : Case5 74 = true := by decide +kernel
  private theorem c5_75 : Case5 75 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_76 : Case5 76 = true := by decide +kernel
  private theorem c5_77 : Case5 77 = true := by decide +kernel
  private theorem c5_78 : Case5 78 = true := by decide +kernel
  private theorem c5_79 : Case5 79 = true := by decide +kernel
end

private theorem part5_4 : CheckedRange Case5 64 16 :=
  checkedCons c5_64 ( checkedCons c5_65 ( checkedCons c5_66 ( checkedCons c5_67 (
  checkedCons c5_68 ( checkedCons c5_69 ( checkedCons c5_70 ( checkedCons c5_71 (
  checkedCons c5_72 ( checkedCons c5_73 ( checkedCons c5_74 ( checkedCons c5_75 (
  checkedCons c5_76 ( checkedCons c5_77 ( checkedCons c5_78 ( checkedCons c5_79 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_80 : Case5 80 = true := by decide +kernel
  private theorem c5_81 : Case5 81 = true := by decide +kernel
  private theorem c5_82 : Case5 82 = true := by decide +kernel
  private theorem c5_83 : Case5 83 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_84 : Case5 84 = true := by decide +kernel
  private theorem c5_85 : Case5 85 = true := by decide +kernel
  private theorem c5_86 : Case5 86 = true := by decide +kernel
  private theorem c5_87 : Case5 87 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_88 : Case5 88 = true := by decide +kernel
  private theorem c5_89 : Case5 89 = true := by decide +kernel
  private theorem c5_90 : Case5 90 = true := by decide +kernel
  private theorem c5_91 : Case5 91 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_92 : Case5 92 = true := by decide +kernel
  private theorem c5_93 : Case5 93 = true := by decide +kernel
  private theorem c5_94 : Case5 94 = true := by decide +kernel
  private theorem c5_95 : Case5 95 = true := by decide +kernel
end

private theorem part5_5 : CheckedRange Case5 80 16 :=
  checkedCons c5_80 ( checkedCons c5_81 ( checkedCons c5_82 ( checkedCons c5_83 (
  checkedCons c5_84 ( checkedCons c5_85 ( checkedCons c5_86 ( checkedCons c5_87 (
  checkedCons c5_88 ( checkedCons c5_89 ( checkedCons c5_90 ( checkedCons c5_91 (
  checkedCons c5_92 ( checkedCons c5_93 ( checkedCons c5_94 ( checkedCons c5_95 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_96 : Case5 96 = true := by decide +kernel
  private theorem c5_97 : Case5 97 = true := by decide +kernel
  private theorem c5_98 : Case5 98 = true := by decide +kernel
  private theorem c5_99 : Case5 99 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_100 : Case5 100 = true := by decide +kernel
  private theorem c5_101 : Case5 101 = true := by decide +kernel
  private theorem c5_102 : Case5 102 = true := by decide +kernel
  private theorem c5_103 : Case5 103 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_104 : Case5 104 = true := by decide +kernel
  private theorem c5_105 : Case5 105 = true := by decide +kernel
  private theorem c5_106 : Case5 106 = true := by decide +kernel
  private theorem c5_107 : Case5 107 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_108 : Case5 108 = true := by decide +kernel
  private theorem c5_109 : Case5 109 = true := by decide +kernel
  private theorem c5_110 : Case5 110 = true := by decide +kernel
  private theorem c5_111 : Case5 111 = true := by decide +kernel
end

private theorem part5_6 : CheckedRange Case5 96 16 :=
  checkedCons c5_96 ( checkedCons c5_97 ( checkedCons c5_98 ( checkedCons c5_99 (
  checkedCons c5_100 ( checkedCons c5_101 ( checkedCons c5_102 ( checkedCons c5_103 (
  checkedCons c5_104 ( checkedCons c5_105 ( checkedCons c5_106 ( checkedCons c5_107 (
  checkedCons c5_108 ( checkedCons c5_109 ( checkedCons c5_110 ( checkedCons c5_111 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_112 : Case5 112 = true := by decide +kernel
  private theorem c5_113 : Case5 113 = true := by decide +kernel
  private theorem c5_114 : Case5 114 = true := by decide +kernel
  private theorem c5_115 : Case5 115 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_116 : Case5 116 = true := by decide +kernel
  private theorem c5_117 : Case5 117 = true := by decide +kernel
  private theorem c5_118 : Case5 118 = true := by decide +kernel
  private theorem c5_119 : Case5 119 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_120 : Case5 120 = true := by decide +kernel
  private theorem c5_121 : Case5 121 = true := by decide +kernel
  private theorem c5_122 : Case5 122 = true := by decide +kernel
  private theorem c5_123 : Case5 123 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_124 : Case5 124 = true := by decide +kernel
  private theorem c5_125 : Case5 125 = true := by decide +kernel
  private theorem c5_126 : Case5 126 = true := by decide +kernel
  private theorem c5_127 : Case5 127 = true := by decide +kernel
end

private theorem part5_7 : CheckedRange Case5 112 16 :=
  checkedCons c5_112 ( checkedCons c5_113 ( checkedCons c5_114 ( checkedCons c5_115 (
  checkedCons c5_116 ( checkedCons c5_117 ( checkedCons c5_118 ( checkedCons c5_119 (
  checkedCons c5_120 ( checkedCons c5_121 ( checkedCons c5_122 ( checkedCons c5_123 (
  checkedCons c5_124 ( checkedCons c5_125 ( checkedCons c5_126 ( checkedCons c5_127 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_128 : Case5 128 = true := by decide +kernel
  private theorem c5_129 : Case5 129 = true := by decide +kernel
  private theorem c5_130 : Case5 130 = true := by decide +kernel
  private theorem c5_131 : Case5 131 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_132 : Case5 132 = true := by decide +kernel
  private theorem c5_133 : Case5 133 = true := by decide +kernel
  private theorem c5_134 : Case5 134 = true := by decide +kernel
  private theorem c5_135 : Case5 135 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_136 : Case5 136 = true := by decide +kernel
  private theorem c5_137 : Case5 137 = true := by decide +kernel
  private theorem c5_138 : Case5 138 = true := by decide +kernel
  private theorem c5_139 : Case5 139 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_140 : Case5 140 = true := by decide +kernel
  private theorem c5_141 : Case5 141 = true := by decide +kernel
  private theorem c5_142 : Case5 142 = true := by decide +kernel
  private theorem c5_143 : Case5 143 = true := by decide +kernel
end

private theorem part5_8 : CheckedRange Case5 128 16 :=
  checkedCons c5_128 ( checkedCons c5_129 ( checkedCons c5_130 ( checkedCons c5_131 (
  checkedCons c5_132 ( checkedCons c5_133 ( checkedCons c5_134 ( checkedCons c5_135 (
  checkedCons c5_136 ( checkedCons c5_137 ( checkedCons c5_138 ( checkedCons c5_139 (
  checkedCons c5_140 ( checkedCons c5_141 ( checkedCons c5_142 ( checkedCons c5_143 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_144 : Case5 144 = true := by decide +kernel
  private theorem c5_145 : Case5 145 = true := by decide +kernel
  private theorem c5_146 : Case5 146 = true := by decide +kernel
  private theorem c5_147 : Case5 147 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_148 : Case5 148 = true := by decide +kernel
  private theorem c5_149 : Case5 149 = true := by decide +kernel
  private theorem c5_150 : Case5 150 = true := by decide +kernel
  private theorem c5_151 : Case5 151 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_152 : Case5 152 = true := by decide +kernel
  private theorem c5_153 : Case5 153 = true := by decide +kernel
  private theorem c5_154 : Case5 154 = true := by decide +kernel
  private theorem c5_155 : Case5 155 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_156 : Case5 156 = true := by decide +kernel
  private theorem c5_157 : Case5 157 = true := by decide +kernel
  private theorem c5_158 : Case5 158 = true := by decide +kernel
  private theorem c5_159 : Case5 159 = true := by decide +kernel
end

private theorem part5_9 : CheckedRange Case5 144 16 :=
  checkedCons c5_144 ( checkedCons c5_145 ( checkedCons c5_146 ( checkedCons c5_147 (
  checkedCons c5_148 ( checkedCons c5_149 ( checkedCons c5_150 ( checkedCons c5_151 (
  checkedCons c5_152 ( checkedCons c5_153 ( checkedCons c5_154 ( checkedCons c5_155 (
  checkedCons c5_156 ( checkedCons c5_157 ( checkedCons c5_158 ( checkedCons c5_159 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_160 : Case5 160 = true := by decide +kernel
  private theorem c5_161 : Case5 161 = true := by decide +kernel
  private theorem c5_162 : Case5 162 = true := by decide +kernel
  private theorem c5_163 : Case5 163 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_164 : Case5 164 = true := by decide +kernel
  private theorem c5_165 : Case5 165 = true := by decide +kernel
  private theorem c5_166 : Case5 166 = true := by decide +kernel
  private theorem c5_167 : Case5 167 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_168 : Case5 168 = true := by decide +kernel
  private theorem c5_169 : Case5 169 = true := by decide +kernel
  private theorem c5_170 : Case5 170 = true := by decide +kernel
  private theorem c5_171 : Case5 171 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_172 : Case5 172 = true := by decide +kernel
  private theorem c5_173 : Case5 173 = true := by decide +kernel
  private theorem c5_174 : Case5 174 = true := by decide +kernel
  private theorem c5_175 : Case5 175 = true := by decide +kernel
end

private theorem part5_10 : CheckedRange Case5 160 16 :=
  checkedCons c5_160 ( checkedCons c5_161 ( checkedCons c5_162 ( checkedCons c5_163 (
  checkedCons c5_164 ( checkedCons c5_165 ( checkedCons c5_166 ( checkedCons c5_167 (
  checkedCons c5_168 ( checkedCons c5_169 ( checkedCons c5_170 ( checkedCons c5_171 (
  checkedCons c5_172 ( checkedCons c5_173 ( checkedCons c5_174 ( checkedCons c5_175 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_176 : Case5 176 = true := by decide +kernel
  private theorem c5_177 : Case5 177 = true := by decide +kernel
  private theorem c5_178 : Case5 178 = true := by decide +kernel
  private theorem c5_179 : Case5 179 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_180 : Case5 180 = true := by decide +kernel
  private theorem c5_181 : Case5 181 = true := by decide +kernel
  private theorem c5_182 : Case5 182 = true := by decide +kernel
  private theorem c5_183 : Case5 183 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_184 : Case5 184 = true := by decide +kernel
  private theorem c5_185 : Case5 185 = true := by decide +kernel
  private theorem c5_186 : Case5 186 = true := by decide +kernel
  private theorem c5_187 : Case5 187 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_188 : Case5 188 = true := by decide +kernel
  private theorem c5_189 : Case5 189 = true := by decide +kernel
  private theorem c5_190 : Case5 190 = true := by decide +kernel
  private theorem c5_191 : Case5 191 = true := by decide +kernel
end

private theorem part5_11 : CheckedRange Case5 176 16 :=
  checkedCons c5_176 ( checkedCons c5_177 ( checkedCons c5_178 ( checkedCons c5_179 (
  checkedCons c5_180 ( checkedCons c5_181 ( checkedCons c5_182 ( checkedCons c5_183 (
  checkedCons c5_184 ( checkedCons c5_185 ( checkedCons c5_186 ( checkedCons c5_187 (
  checkedCons c5_188 ( checkedCons c5_189 ( checkedCons c5_190 ( checkedCons c5_191 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_192 : Case5 192 = true := by decide +kernel
  private theorem c5_193 : Case5 193 = true := by decide +kernel
  private theorem c5_194 : Case5 194 = true := by decide +kernel
  private theorem c5_195 : Case5 195 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_196 : Case5 196 = true := by decide +kernel
  private theorem c5_197 : Case5 197 = true := by decide +kernel
  private theorem c5_198 : Case5 198 = true := by decide +kernel
  private theorem c5_199 : Case5 199 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_200 : Case5 200 = true := by decide +kernel
  private theorem c5_201 : Case5 201 = true := by decide +kernel
  private theorem c5_202 : Case5 202 = true := by decide +kernel
  private theorem c5_203 : Case5 203 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_204 : Case5 204 = true := by decide +kernel
  private theorem c5_205 : Case5 205 = true := by decide +kernel
  private theorem c5_206 : Case5 206 = true := by decide +kernel
  private theorem c5_207 : Case5 207 = true := by decide +kernel
end

private theorem part5_12 : CheckedRange Case5 192 16 :=
  checkedCons c5_192 ( checkedCons c5_193 ( checkedCons c5_194 ( checkedCons c5_195 (
  checkedCons c5_196 ( checkedCons c5_197 ( checkedCons c5_198 ( checkedCons c5_199 (
  checkedCons c5_200 ( checkedCons c5_201 ( checkedCons c5_202 ( checkedCons c5_203 (
  checkedCons c5_204 ( checkedCons c5_205 ( checkedCons c5_206 ( checkedCons c5_207 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_208 : Case5 208 = true := by decide +kernel
  private theorem c5_209 : Case5 209 = true := by decide +kernel
  private theorem c5_210 : Case5 210 = true := by decide +kernel
  private theorem c5_211 : Case5 211 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_212 : Case5 212 = true := by decide +kernel
  private theorem c5_213 : Case5 213 = true := by decide +kernel
  private theorem c5_214 : Case5 214 = true := by decide +kernel
  private theorem c5_215 : Case5 215 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_216 : Case5 216 = true := by decide +kernel
  private theorem c5_217 : Case5 217 = true := by decide +kernel
  private theorem c5_218 : Case5 218 = true := by decide +kernel
  private theorem c5_219 : Case5 219 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_220 : Case5 220 = true := by decide +kernel
  private theorem c5_221 : Case5 221 = true := by decide +kernel
  private theorem c5_222 : Case5 222 = true := by decide +kernel
  private theorem c5_223 : Case5 223 = true := by decide +kernel
end

private theorem part5_13 : CheckedRange Case5 208 16 :=
  checkedCons c5_208 ( checkedCons c5_209 ( checkedCons c5_210 ( checkedCons c5_211 (
  checkedCons c5_212 ( checkedCons c5_213 ( checkedCons c5_214 ( checkedCons c5_215 (
  checkedCons c5_216 ( checkedCons c5_217 ( checkedCons c5_218 ( checkedCons c5_219 (
  checkedCons c5_220 ( checkedCons c5_221 ( checkedCons c5_222 ( checkedCons c5_223 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_224 : Case5 224 = true := by decide +kernel
  private theorem c5_225 : Case5 225 = true := by decide +kernel
  private theorem c5_226 : Case5 226 = true := by decide +kernel
  private theorem c5_227 : Case5 227 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_228 : Case5 228 = true := by decide +kernel
  private theorem c5_229 : Case5 229 = true := by decide +kernel
  private theorem c5_230 : Case5 230 = true := by decide +kernel
  private theorem c5_231 : Case5 231 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_232 : Case5 232 = true := by decide +kernel
  private theorem c5_233 : Case5 233 = true := by decide +kernel
  private theorem c5_234 : Case5 234 = true := by decide +kernel
  private theorem c5_235 : Case5 235 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_236 : Case5 236 = true := by decide +kernel
  private theorem c5_237 : Case5 237 = true := by decide +kernel
  private theorem c5_238 : Case5 238 = true := by decide +kernel
  private theorem c5_239 : Case5 239 = true := by decide +kernel
end

private theorem part5_14 : CheckedRange Case5 224 16 :=
  checkedCons c5_224 ( checkedCons c5_225 ( checkedCons c5_226 ( checkedCons c5_227 (
  checkedCons c5_228 ( checkedCons c5_229 ( checkedCons c5_230 ( checkedCons c5_231 (
  checkedCons c5_232 ( checkedCons c5_233 ( checkedCons c5_234 ( checkedCons c5_235 (
  checkedCons c5_236 ( checkedCons c5_237 ( checkedCons c5_238 ( checkedCons c5_239 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_240 : Case5 240 = true := by decide +kernel
  private theorem c5_241 : Case5 241 = true := by decide +kernel
  private theorem c5_242 : Case5 242 = true := by decide +kernel
  private theorem c5_243 : Case5 243 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_244 : Case5 244 = true := by decide +kernel
  private theorem c5_245 : Case5 245 = true := by decide +kernel
  private theorem c5_246 : Case5 246 = true := by decide +kernel
  private theorem c5_247 : Case5 247 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_248 : Case5 248 = true := by decide +kernel
  private theorem c5_249 : Case5 249 = true := by decide +kernel
  private theorem c5_250 : Case5 250 = true := by decide +kernel
  private theorem c5_251 : Case5 251 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_252 : Case5 252 = true := by decide +kernel
  private theorem c5_253 : Case5 253 = true := by decide +kernel
  private theorem c5_254 : Case5 254 = true := by decide +kernel
  private theorem c5_255 : Case5 255 = true := by decide +kernel
end

private theorem part5_15 : CheckedRange Case5 240 16 :=
  checkedCons c5_240 ( checkedCons c5_241 ( checkedCons c5_242 ( checkedCons c5_243 (
  checkedCons c5_244 ( checkedCons c5_245 ( checkedCons c5_246 ( checkedCons c5_247 (
  checkedCons c5_248 ( checkedCons c5_249 ( checkedCons c5_250 ( checkedCons c5_251 (
  checkedCons c5_252 ( checkedCons c5_253 ( checkedCons c5_254 ( checkedCons c5_255 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_256 : Case5 256 = true := by decide +kernel
  private theorem c5_257 : Case5 257 = true := by decide +kernel
  private theorem c5_258 : Case5 258 = true := by decide +kernel
  private theorem c5_259 : Case5 259 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_260 : Case5 260 = true := by decide +kernel
  private theorem c5_261 : Case5 261 = true := by decide +kernel
  private theorem c5_262 : Case5 262 = true := by decide +kernel
  private theorem c5_263 : Case5 263 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_264 : Case5 264 = true := by decide +kernel
  private theorem c5_265 : Case5 265 = true := by decide +kernel
  private theorem c5_266 : Case5 266 = true := by decide +kernel
  private theorem c5_267 : Case5 267 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_268 : Case5 268 = true := by decide +kernel
  private theorem c5_269 : Case5 269 = true := by decide +kernel
  private theorem c5_270 : Case5 270 = true := by decide +kernel
  private theorem c5_271 : Case5 271 = true := by decide +kernel
end

private theorem part5_16 : CheckedRange Case5 256 16 :=
  checkedCons c5_256 ( checkedCons c5_257 ( checkedCons c5_258 ( checkedCons c5_259 (
  checkedCons c5_260 ( checkedCons c5_261 ( checkedCons c5_262 ( checkedCons c5_263 (
  checkedCons c5_264 ( checkedCons c5_265 ( checkedCons c5_266 ( checkedCons c5_267 (
  checkedCons c5_268 ( checkedCons c5_269 ( checkedCons c5_270 ( checkedCons c5_271 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_272 : Case5 272 = true := by decide +kernel
  private theorem c5_273 : Case5 273 = true := by decide +kernel
  private theorem c5_274 : Case5 274 = true := by decide +kernel
  private theorem c5_275 : Case5 275 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_276 : Case5 276 = true := by decide +kernel
  private theorem c5_277 : Case5 277 = true := by decide +kernel
  private theorem c5_278 : Case5 278 = true := by decide +kernel
  private theorem c5_279 : Case5 279 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_280 : Case5 280 = true := by decide +kernel
  private theorem c5_281 : Case5 281 = true := by decide +kernel
  private theorem c5_282 : Case5 282 = true := by decide +kernel
  private theorem c5_283 : Case5 283 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_284 : Case5 284 = true := by decide +kernel
  private theorem c5_285 : Case5 285 = true := by decide +kernel
  private theorem c5_286 : Case5 286 = true := by decide +kernel
  private theorem c5_287 : Case5 287 = true := by decide +kernel
end

private theorem part5_17 : CheckedRange Case5 272 16 :=
  checkedCons c5_272 ( checkedCons c5_273 ( checkedCons c5_274 ( checkedCons c5_275 (
  checkedCons c5_276 ( checkedCons c5_277 ( checkedCons c5_278 ( checkedCons c5_279 (
  checkedCons c5_280 ( checkedCons c5_281 ( checkedCons c5_282 ( checkedCons c5_283 (
  checkedCons c5_284 ( checkedCons c5_285 ( checkedCons c5_286 ( checkedCons c5_287 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_288 : Case5 288 = true := by decide +kernel
  private theorem c5_289 : Case5 289 = true := by decide +kernel
  private theorem c5_290 : Case5 290 = true := by decide +kernel
  private theorem c5_291 : Case5 291 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_292 : Case5 292 = true := by decide +kernel
  private theorem c5_293 : Case5 293 = true := by decide +kernel
  private theorem c5_294 : Case5 294 = true := by decide +kernel
  private theorem c5_295 : Case5 295 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_296 : Case5 296 = true := by decide +kernel
  private theorem c5_297 : Case5 297 = true := by decide +kernel
  private theorem c5_298 : Case5 298 = true := by decide +kernel
  private theorem c5_299 : Case5 299 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_300 : Case5 300 = true := by decide +kernel
  private theorem c5_301 : Case5 301 = true := by decide +kernel
  private theorem c5_302 : Case5 302 = true := by decide +kernel
  private theorem c5_303 : Case5 303 = true := by decide +kernel
end

private theorem part5_18 : CheckedRange Case5 288 16 :=
  checkedCons c5_288 ( checkedCons c5_289 ( checkedCons c5_290 ( checkedCons c5_291 (
  checkedCons c5_292 ( checkedCons c5_293 ( checkedCons c5_294 ( checkedCons c5_295 (
  checkedCons c5_296 ( checkedCons c5_297 ( checkedCons c5_298 ( checkedCons c5_299 (
  checkedCons c5_300 ( checkedCons c5_301 ( checkedCons c5_302 ( checkedCons c5_303 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_304 : Case5 304 = true := by decide +kernel
  private theorem c5_305 : Case5 305 = true := by decide +kernel
  private theorem c5_306 : Case5 306 = true := by decide +kernel
  private theorem c5_307 : Case5 307 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_308 : Case5 308 = true := by decide +kernel
  private theorem c5_309 : Case5 309 = true := by decide +kernel
  private theorem c5_310 : Case5 310 = true := by decide +kernel
  private theorem c5_311 : Case5 311 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_312 : Case5 312 = true := by decide +kernel
  private theorem c5_313 : Case5 313 = true := by decide +kernel
  private theorem c5_314 : Case5 314 = true := by decide +kernel
  private theorem c5_315 : Case5 315 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_316 : Case5 316 = true := by decide +kernel
  private theorem c5_317 : Case5 317 = true := by decide +kernel
  private theorem c5_318 : Case5 318 = true := by decide +kernel
  private theorem c5_319 : Case5 319 = true := by decide +kernel
end

private theorem part5_19 : CheckedRange Case5 304 16 :=
  checkedCons c5_304 ( checkedCons c5_305 ( checkedCons c5_306 ( checkedCons c5_307 (
  checkedCons c5_308 ( checkedCons c5_309 ( checkedCons c5_310 ( checkedCons c5_311 (
  checkedCons c5_312 ( checkedCons c5_313 ( checkedCons c5_314 ( checkedCons c5_315 (
  checkedCons c5_316 ( checkedCons c5_317 ( checkedCons c5_318 ( checkedCons c5_319 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_320 : Case5 320 = true := by decide +kernel
  private theorem c5_321 : Case5 321 = true := by decide +kernel
  private theorem c5_322 : Case5 322 = true := by decide +kernel
  private theorem c5_323 : Case5 323 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_324 : Case5 324 = true := by decide +kernel
  private theorem c5_325 : Case5 325 = true := by decide +kernel
  private theorem c5_326 : Case5 326 = true := by decide +kernel
  private theorem c5_327 : Case5 327 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_328 : Case5 328 = true := by decide +kernel
  private theorem c5_329 : Case5 329 = true := by decide +kernel
  private theorem c5_330 : Case5 330 = true := by decide +kernel
  private theorem c5_331 : Case5 331 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_332 : Case5 332 = true := by decide +kernel
  private theorem c5_333 : Case5 333 = true := by decide +kernel
  private theorem c5_334 : Case5 334 = true := by decide +kernel
  private theorem c5_335 : Case5 335 = true := by decide +kernel
end

private theorem part5_20 : CheckedRange Case5 320 16 :=
  checkedCons c5_320 ( checkedCons c5_321 ( checkedCons c5_322 ( checkedCons c5_323 (
  checkedCons c5_324 ( checkedCons c5_325 ( checkedCons c5_326 ( checkedCons c5_327 (
  checkedCons c5_328 ( checkedCons c5_329 ( checkedCons c5_330 ( checkedCons c5_331 (
  checkedCons c5_332 ( checkedCons c5_333 ( checkedCons c5_334 ( checkedCons c5_335 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_336 : Case5 336 = true := by decide +kernel
  private theorem c5_337 : Case5 337 = true := by decide +kernel
  private theorem c5_338 : Case5 338 = true := by decide +kernel
  private theorem c5_339 : Case5 339 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_340 : Case5 340 = true := by decide +kernel
  private theorem c5_341 : Case5 341 = true := by decide +kernel
  private theorem c5_342 : Case5 342 = true := by decide +kernel
  private theorem c5_343 : Case5 343 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_344 : Case5 344 = true := by decide +kernel
  private theorem c5_345 : Case5 345 = true := by decide +kernel
  private theorem c5_346 : Case5 346 = true := by decide +kernel
  private theorem c5_347 : Case5 347 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_348 : Case5 348 = true := by decide +kernel
  private theorem c5_349 : Case5 349 = true := by decide +kernel
  private theorem c5_350 : Case5 350 = true := by decide +kernel
  private theorem c5_351 : Case5 351 = true := by decide +kernel
end

private theorem part5_21 : CheckedRange Case5 336 16 :=
  checkedCons c5_336 ( checkedCons c5_337 ( checkedCons c5_338 ( checkedCons c5_339 (
  checkedCons c5_340 ( checkedCons c5_341 ( checkedCons c5_342 ( checkedCons c5_343 (
  checkedCons c5_344 ( checkedCons c5_345 ( checkedCons c5_346 ( checkedCons c5_347 (
  checkedCons c5_348 ( checkedCons c5_349 ( checkedCons c5_350 ( checkedCons c5_351 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_352 : Case5 352 = true := by decide +kernel
  private theorem c5_353 : Case5 353 = true := by decide +kernel
  private theorem c5_354 : Case5 354 = true := by decide +kernel
  private theorem c5_355 : Case5 355 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_356 : Case5 356 = true := by decide +kernel
  private theorem c5_357 : Case5 357 = true := by decide +kernel
  private theorem c5_358 : Case5 358 = true := by decide +kernel
  private theorem c5_359 : Case5 359 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_360 : Case5 360 = true := by decide +kernel
  private theorem c5_361 : Case5 361 = true := by decide +kernel
  private theorem c5_362 : Case5 362 = true := by decide +kernel
  private theorem c5_363 : Case5 363 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_364 : Case5 364 = true := by decide +kernel
  private theorem c5_365 : Case5 365 = true := by decide +kernel
  private theorem c5_366 : Case5 366 = true := by decide +kernel
  private theorem c5_367 : Case5 367 = true := by decide +kernel
end

private theorem part5_22 : CheckedRange Case5 352 16 :=
  checkedCons c5_352 ( checkedCons c5_353 ( checkedCons c5_354 ( checkedCons c5_355 (
  checkedCons c5_356 ( checkedCons c5_357 ( checkedCons c5_358 ( checkedCons c5_359 (
  checkedCons c5_360 ( checkedCons c5_361 ( checkedCons c5_362 ( checkedCons c5_363 (
  checkedCons c5_364 ( checkedCons c5_365 ( checkedCons c5_366 ( checkedCons c5_367 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_368 : Case5 368 = true := by decide +kernel
  private theorem c5_369 : Case5 369 = true := by decide +kernel
  private theorem c5_370 : Case5 370 = true := by decide +kernel
  private theorem c5_371 : Case5 371 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_372 : Case5 372 = true := by decide +kernel
  private theorem c5_373 : Case5 373 = true := by decide +kernel
  private theorem c5_374 : Case5 374 = true := by decide +kernel
  private theorem c5_375 : Case5 375 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_376 : Case5 376 = true := by decide +kernel
  private theorem c5_377 : Case5 377 = true := by decide +kernel
  private theorem c5_378 : Case5 378 = true := by decide +kernel
  private theorem c5_379 : Case5 379 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_380 : Case5 380 = true := by decide +kernel
  private theorem c5_381 : Case5 381 = true := by decide +kernel
  private theorem c5_382 : Case5 382 = true := by decide +kernel
  private theorem c5_383 : Case5 383 = true := by decide +kernel
end

private theorem part5_23 : CheckedRange Case5 368 16 :=
  checkedCons c5_368 ( checkedCons c5_369 ( checkedCons c5_370 ( checkedCons c5_371 (
  checkedCons c5_372 ( checkedCons c5_373 ( checkedCons c5_374 ( checkedCons c5_375 (
  checkedCons c5_376 ( checkedCons c5_377 ( checkedCons c5_378 ( checkedCons c5_379 (
  checkedCons c5_380 ( checkedCons c5_381 ( checkedCons c5_382 ( checkedCons c5_383 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_384 : Case5 384 = true := by decide +kernel
  private theorem c5_385 : Case5 385 = true := by decide +kernel
  private theorem c5_386 : Case5 386 = true := by decide +kernel
  private theorem c5_387 : Case5 387 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c5_388 : Case5 388 = true := by decide +kernel
  private theorem c5_389 : Case5 389 = true := by decide +kernel
  private theorem c5_390 : Case5 390 = true := by decide +kernel
end

private theorem part5_24 : CheckedRange Case5 384 7 :=
  checkedCons c5_384 ( checkedCons c5_385 ( checkedCons c5_386 ( checkedCons c5_387 (
  checkedCons c5_388 ( checkedCons c5_389 ( checkedCons c5_390 (
  checkedNil)))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem cases5 : CheckedRange Case5 0 391 :=
  checkedAppend part5_0 ( checkedAppend part5_1 ( checkedAppend part5_2 ( checkedAppend part5_3 (
  checkedAppend part5_4 ( checkedAppend part5_5 ( checkedAppend part5_6 ( checkedAppend part5_7 (
  checkedAppend part5_8 ( checkedAppend part5_9 ( checkedAppend part5_10 ( checkedAppend part5_11 (
  checkedAppend part5_12 ( checkedAppend part5_13 ( checkedAppend part5_14 ( checkedAppend part5_15 (
  checkedAppend part5_16 ( checkedAppend part5_17 ( checkedAppend part5_18 ( checkedAppend part5_19 (
  checkedAppend part5_20 ( checkedAppend part5_21 ( checkedAppend part5_22 ( checkedAppend part5_23 (
  checkedAppend part5_24 (
  checkedNil)))))))))))))))))))))))))

theorem compactRow5 : RowCheck 5 :=
  rowOfPackedChecks tree5 5 391 counts5 lossGroups groups_flatten groups_sorted data5 cases5 gain5

/-- Packed gain keys for row 6. -/
private def tree6 : LookupTree := packedTree 8 [
  ⟨71559916, 17, 16, 0x6a49197d1c9423ec2125049f2a5699de2eb411eb1016215c477a09698672082f5dc4⟩,
  ⟨71783576, 18, 16, 0x359d007442e983e5082f35d61fbf150a5f4d032c0cf81563324a08f71c610373126b0491⟩,
  ⟨71941361, 17, 16, 0x21af0e3c2fd65bcc340f477a083d3b2053681866103026a0361151375a94df7c47e9⟩,
  ⟨72221339, 18, 15, 0x1de04733e443054d0943b21f6467f8d2786e913b6127cecc93d99b6a30553a8849f⟩,
  ⟨72332407, 17, 16, 0xc2e83fa562a036114f680228435d23f732ff4b181dbe082f10241a1a66f31a12323f⟩,
  ⟨72584523, 18, 16, 0x27152e6c3a049bb974cb18fe8fdb3b2045ed3611038f13ab3611006a101621120bfa5768⟩,
  ⟨72847474, 18, 16, 0x27519e5568d60c6801da591224a11016030449b00d16245c11b51a9332fb0b0628793bc9⟩,
  ⟨73059003, 18, 16, 0x1102b5d1e53275111b530bb4d6b6ce33b9604ea8cc5082f1d2a5e5f082f8fdb27516386⟩,
  ⟨73317346, 17, 16, 0x10242e6c0b2008da074a0120054b8a900b06044816d55dc406f02fd61a7c07b13271⟩,
  ⟨73457344, 18, 16, 0x211254010d17f0a02111dfd361113461016107803822274ec462f8c032cd4ec4a164ade⟩,
  ⟨73717788, 17, 15, 0x2e6c9359c4080f7879771d3a5b93a88c156246b110f3887ee14072b0228dc22d⟩,
  ⟨73928402, 18, 16, 0xf4600d00558019191313bc9dae530ba17d61e3b10310cca0e7a0b1b284b413127510cbc⟩,
  ⟨74143538, 17, 15, 0x81c47ee2af4e4a3e5516b64068d298ce91dab26c01fb8a5b3ce08a0585d3638⟩,
  ⟨74282391, 18, 16, 0x32c3b6422380a0e2bef00d31a9a9ad52c6d0fa447b52bed745c0f89435d1a671df37beb⟩,
  ⟨74519261, 18, 16, 0x66b40f144b60fef3b360e7a055819ca0b05589083b803bc101682f30ce83eb0fc0b7101⟩,
  ⟨74810487, 18, 16, 0x37bb032c0da90c150463393838d7361139bc0e7a057f336623f732ff2cc2b7033883112d⟩,
  ⟨75012851, 17, 17, 0x22d007f977104d0822813fc68ec80107a879e836a85bf0182a83c60236028382fea2b68⟩,
  ⟨75284805, 18, 16, 0x1396003c11b54ac0137113e00c156fe613d24fb761163172049f32c5361109868fda5d89⟩,
  ⟨75519640, 17, 16, 0x361151372fd664a43b59e98aa14015de1024082f12c0223813d90cc440f103da083b⟩,
  ⟨75762904, 18, 15, 0x2c52150a27f421a82a5be1222744f65b5c96fc6c22b3900cc082f94c516d538aa311⟩,
  ⟨75942764, 17, 16, 0x1c64847450b50d160fd4405700793221001e10a683c61c94098f1a5d2125049f3172⟩,
  ⟨76123994, 18, 16, 0x284b106f25a2106f173a13d9223836d0a51206b936119fac25f40969275175e848d1083d⟩,
  ⟨76366460, 18, 15, 0xbafa751a824ef249e90d168a2418d8059a0fc5cd9adc923485bb41399dca848668e⟩,
  ⟨76600198, 18, 17, 0x9c3a0d16041780cb1ab7b04d3080b1a5f0409806133abb020f4202c03040b8b023dc518800df⟩,
  ⟨76871699, 17, 15, 0xcbe2db02838e064789447049352419c9423b044e403e26234623621cab195dc⟩,
  ⟨77001514, 18, 15, 0x11d620ce5e2bf5880b56d90820116b2140b200ab02b3173627e581e2241e5cf3fa2⟩,
  ⟨77250159, 17, 15, 0x54d177f91a10196019c12d2084522e11b55c2fc405b08b756b8fb26bd80a387a⟩,
  ⟨77463340, 18, 16, 0xa8a40e7aa43a0acc07b132710bb622fe1c0c611d0d070a170f661c9421712c4414eb0986⟩,
  ⟨77660631, 17, 16, 0x208e083d1db9055830b90fc783c694e6223806fa5a945bb63b3648902e6c10780382⟩,
  ⟨77881293, 18, 15, 0x1c6f1df36da0cd9824f8d16642e405841e805639282af6d74850e5fac0392769874c⟩,
  ⟨78025299, 18, 16, 0x212614eb30ba1cfb03da2f8c13d26fe613e0b56f9d1e069f18e00d473e0105b126021dfd⟩,
  ⟨78269345, 18, 16, 0x3a60543a031f518649b00558bc2205543128123509ee06282d3e13d94db5361109ae775f⟩,
  ⟨78520168, 17, 16, 0x64b09cb2224a7c83ae70fa4361115377ad1150a1c64435d25134db51f0406e91024⟩,
  ⟨78719861, 18, 16, 0xcc04ac0019113d23b9641c9361103bca20e5090668eade85c7527510c1565fa1dbe047a⟩,
  ⟨79002168, 17, 16, 0x8a78501b2a406b56385732101da742150d162d0c3ae712ce0e4227cf0e7a63950efe⟩,
  ⟨79243658, 18, 17, 0x658231113a8c14680422642801960e9bc182a83c6192419710107a07e70777192d04c463b82⟩,
  ⟨79525712, 17, 16, 0x41851bbc14fe2e604b481b44de210ce859ef27e8011c086a642804480c30393827e5⟩,
  ⟨79753711, 18, 16, 0x39a0214c36114db57bf808dc324a25582458019c0969d8f40d163ae76428204c1e1b0b49⟩,
  ⟨80016739, 18, 15, 0x2f74d7590cd6542883c0382194568d4501d2e661c03055067d142038ed844454081c⟩,
  ⟨80211627, 18, 16, 0xe082f07e086a84f36049f0d1616460e1659ca38f85f2549b037bb45d822fe2e6c1024⟩,
  ⟨80426373, 17, 16, 0x1079125e13f9336683c62ab003bc113949b05d7b106fccfa49b438a158905dc415de⟩,
  ⟨80704995, 18, 17, 0x27b252a12e5882d6c944c45b5826984058b5d2359d1f02815601cf44789086a8ecd86f761cea⟩,
  ⟨80989782, 17, 16, 0x629c182523110e7a3172049f22762b3f317201f477180ca081290c154db5133b22d6⟩,
  ⟨81185533, 18, 16, 0x4ac0945e0a6a7d0a48bd186040f1336610244c512751082f0ba35e3d1dbe047a03c30ba3⟩,
  ⟨81432974, 17, 16, 0x52513d936b9074c1bc5940d16fc0c15038f361113ab367b07115a94293210b41f22⟩,
  ⟨81598202, 18, 16, 0x101625fb2aa932210d1650a436d007311563344d06e98a12038f773201da0e3c2fd672c8⟩,
  ⟨81809345, 18, 16, 0x4d4b13d9030430621d2a307d223813d9069347220c1527516386361108c099de6235a08d⟩,
  ⟨82061439, 18, 16, 0xe7a06e93f4204480e053763275106e991315759a584458536110a6f0ac81b440b1b04ea⟩,
  ⟨82267829, 17, 17, 0x5b330417a0f18926922ff45ed001d8f7d6032c098d1443950ae01cb273e85a3c0b762bb3⟩,
  ⟨82610359, 18, 16, 0x4642135d07e7066b150a84d4454f2cc211b50b3572f14080618e58c03fed1e712b3f3285⟩,
  ⟨82864562, 17, 16, 0x234c101a273c165f0c152cc20d4628cb20e527510b0536382f8c1f126ce3c5a096c5⟩,
  ⟨83099065, 18, 17, 0x16e3c073e2b43145081cf43a2200f7923444ea211b53f13039e858882b3ca36803d702fea49b0⟩,
  ⟨83429222, 17, 16, 0x36111e94032c28cb0f3f0e7a0558271509a4084d45680558408071460558a20edf7c⟩,
  ⟨83654933, 18, 16, 0xba31a9ac7425759066b2904096867720c3010242e6c228de44827a75ae9066b06e0287d⟩,
  ⟨83914834, 18, 16, 0x15de10160090032c0c619281223813d909ae039e049f317292c22eb41c0c477a336683c6⟩,
  ⟨84136492, 18, 16, 0x46fc038fb71e72c819f31c1e062d37d808a81a6968d60b5b2f8c25193b3691310093197f⟩,
  ⟨84399602, 17, 16, 0x47fd33665cb18be759ca361115377fd18fdb046c03c35dcb336624cf2402083d32aa⟩,
  ⟨84676031, 18, 15, 0x721275100fda3f932f8a03053b208c0c890241dfc614c60a8e0511eedaadb0883bc⟩,
  ⟨84813636, 17, 16, 0x38e90a0e066b3cf25cec7b89083d3b207bfe2610b71e083d879e7aef49b03172049f⟩,
  ⟨85111770, 18, 15, 0x10d7b04e518835359bfcd8e490646d531e882f3590116860acd4b6da076a3ec73fed⟩,
  ⟨85334176, 17, 16, 0x1d407992204c4ba4021103000d1625fb2a30329a88e70ba3a2452f2806e94f682904⟩,
  ⟨85602168, 18, 16, 0x228245c01c70fee262332711b440d3539a04a2626230b0529c406b936119fac312352a3⟩,
  ⟨85805329, 18, 17, 0x182a390621168224c01ac1381041e871909ca00e7a10ae1e97c20f039380374d7f3d1b92363d⟩,
  ⟨86095271, 18, 16, 0x212614eb09862b3f3285697c1b1d0d16082f4ac0823a7c6c082f4549104c336666783b41⟩,
  ⟨86363081, 17, 16, 0x15d819fed3810b20055802e5009d074a066b40f158ed2eb41c0c27515b7babb03fa5⟩,
  ⟨86606106, 18, 16, 0x57801cea00d40e8809cbd11a074c2ec50d4c0d46000128ca1db9032ca0912e6c4d4b8fdb⟩,
  ⟨86845487, 17, 16, 0x530c0beb2281c5a668d61c0c37bb408003c35dcb2d0c231148901e711cc50e7a3172⟩,
  ⟨87099415, 18, 16, 0x101a49b0055830b92cc2126b87a10b0632ff055809ee3d8c5768032cbc205b58083d022d⟩,
  ⟨87323783, 17, 17, 0x275131c312948d998083d118884058e744d6e625a40a16a53cc032c067c02d6d93d83611⟩,
  ⟨87708129, 18, 15, 0x28802a3e5f180c38862223f27a4ee5890fafaa07783468b6edfc13cacd8466d3b366⟩,
  ⟨87900151, 18, 16, 0x8fdb032cb78122813ae7d5bd40f130ba23eb51fd19f3051106e91024810d48df0e7a0d4b⟩,
  ⟨88229325, 18, 17, 0x1b89009690e0f15e8833380ce825e307a0cf644019148988024c6afc05b8904f10d75133a1b75⟩,
  ⟨88647425, 17, 16, 0x23f727510c153d9b462b3fa20a0e066b265705866e0116d557800d34082fb72c2b13⟩,
  ⟨88858410, 18, 17, 0x93e0d160b2373e94920acc6236d7041e007040db52a619146c2df833c413a885d7c87148774⟩,
  ⟨89234252, 17, 16, 0xa1c327e540f10c153ae70da9044836ee046c0a0e05583e05478907e015de1853ac4c⟩,
  ⟨89440748, 18, 17, 0x4ea208850072099b4236a5cca10ae0bec82f915372148219b5c3ce007e70d4d13360fc4c8253⟩,
  ⟨89750753, 17, 15, 0x32c105e1f80d98a23820989a10e4a4511093e3458ea0071c944c0e3c60ab8f8⟩,
  ⟨89865157, 18, 17, 0x210048d1041ea04346c2259ca080b1eb041966295e073d08c45078d023614a989d4438c215de⟩,
  ⟨90164165, 18, 16, 0x1a12429f27151dfd06e909864d4b322110c436114db51c946ab42fd666ef09b1860513d9⟩,
  ⟨90408687, 18, 16, 0x32c8fdb72b23b36489014eb09862b3f3172773201da0ca08129231136b9074c2ec54da7⟩,
  ⟨90667030, 17, 16, 0x1b44106f0b0612f70d162238428f52573ca44722028e945e4c543b20083df29e5b33⟩,
  ⟨90933494, 18, 17, 0x5c2eb79a13670072d0a9e1f12080b01ba49b6a03da17c620ee030a7072b21ae828c431c04080⟩,
  ⟨91247600, 17, 17, 0x15370da21d25c38c83128091aa47301a2c032c14f00e92020f0611d24fc06a46702e0211⟩,
  ⟨91523188, 18, 17, 0xa48429a906340f96039286ab4185d1a594202c366e02640c52446b8d28985ac0a8f886bc1cdc⟩,
  ⟨91854531, 17, 16, 0xd16e8bf06362b3c37641995697cb428493462e020e638d74021275145680558228d⟩,
  ⟨92161511, 18, 16, 0x2c6d038f53ca63543cf5032c88142751e33f49b00e5240f18fdb275109690a6911b57e26⟩,
  ⟨92471207, 18, 16, 0xce882f3627890863e055b5b22380a0e09cb4db50c1510d55f4d3ae70fa40d4628cb11a4⟩,
  ⟨92761164, 18, 16, 0x79fd15de0e7a055852284cba11eb3172049f410799de73a207e7083d287d58903611263d⟩,
  ⟨93012443, 17, 17, 0x83d03f3ca7987c0a359d30d28d8443d282f21060a8eb9c1b523b28023d028380ab00473⟩,
  ⟨93304694, 18, 16, 0x102403bc0473263db781049f725c18e0032c481c49b071dd032c231183b8000e082f07e7⟩,
  ⟨93548086, 17, 16, 0xcf09224b5ae968d63ae7642846a2030e0d1625ed0164295322fe03da0ff82faa03bc⟩,
  ⟨93784585, 18, 16, 0x6e93fec4a260fa4361115377ad174cb18fe0c154b8d0228361161a51f6839a02281894a⟩,
  ⟨94070238, 17, 16, 0x38f859ca36118ad723117f8d1646d73928c449b037bb0d16032c2b40223813d902d7⟩,
  ⟨94352126, 18, 16, 0x4568055800de06b938e91079bd7e4ab5157148536ecb21100a032238618e0c151f22082f⟩,
  ⟨94599061, 18, 17, 0x4229b3656f407c48202c06e982698076961b45b1508da88c444c46688205900409021881da8⟩,
  ⟨94909151, 18, 16, 0xe7a462b49b02751418508273b360e7a4789223813d94db507e099de15602b3f3172765e⟩,
  ⟨95154400, 17, 18, 0x2e17080e415d8067f82fb209d443756089d036111369c019c19bca0d7c029a86c9206d10106f⟩,
  ⟨95482982, 18, 17, 0x5a184db533ce06dd4681a3b64837f000b486ba0d470826145096e3c038f24de0f630112600d6⟩,
  ⟨95776617, 17, 17, 0x36d00e4a196980a1c083d292b8f0c49d4c0090185c815611c6a13d9826983055078c0711⟩,
  ⟨96068884, 18, 16, 0x1c0ce9ad3b3699601dbe1853c9ec0e7a051c275157590c152cc276fb3b3728f1178f3221⟩,
  ⟨96396364, 17, 16, 0x32c10a627155aec01c5408094f431615257054b99de73a207e70beb7d5f3611f154⟩,
  ⟨96710576, 18, 17, 0x236a3366131e8920c71f0263d6dc34cc9064bc336608121ce88105e10162ce50d8447422809c⟩,
  ⟨97068675, 18, 16, 0x132817162f8c030e330361872faa73a213d29ee2435d049f1f5821af27cf6dae0461454f⟩,
  ⟨97372026, 18, 17, 0xcdae05bb02240715035340e7a02ac046d44ea20c1526d38d8449b6a3366309251f29506019f3⟩,
  ⟨97673495, 17, 17, 0x25f404b481ad1beac083d4b690813035d40e7a10ae04058a640329a2468d309841cc066b⟩,
  ⟨97982051, 18, 17, 0xd1ac46fc01c7926f0141c066b1e7911e240658123725c689a10236a26231188861c675c85bfa⟩,
  ⟨98255212, 17, 17, 0x2b3f18b9216b0160a02112661018b4b5d2a3bd934913cd86c2239481462126c1be428fdb⟩,
  ⟨98655845, 18, 16, 0x2e6c68d653c700de3b36046c94f407e015de18534da707ee0d0749b03136003c049f0d16⟩,
  ⟨98848562, 17, 17, 0xc153524865f4392849b05048898f4105e35d6215618638e0f046a68d59039e8d1041078⟩,
  ⟨99188338, 18, 17, 0x9b6a0c1585b19ab588eb8bada262890d74005a7bd103f380ef008e69dd2179401ba4130c4d4b⟩,
  ⟨99536178, 18, 16, 0x6e93f4249b00120936a87482fd621384f68022836110d4c30b90558a20e1f683128307d⟩,
  ⟨99802665, 18, 17, 0x105e4ac008da89d44b378361126da8f4884622083d3dc4a65820e56435d06a385ac04ea2238d⟩,
  ⟨100116105, 17, 17, 0x4b480da2019ac81e254a502240dbb81cf405581c831495e3f6a87740a2289d44ccf00304⟩,
  ⟨100430691, 18, 16, 0x2684735a2eb4435d53ca750923115aec83c6b71e4684032c64b4b71e083d101677fe51ee⟩,
  ⟨100816508, 17, 17, 0x3f2d074400638107a287d3af403bb8160bcec9346b0b9b0a94a7101068b19d5020f00382⟩,
  ⟨101142650, 18, 17, 0x6ec897272dad9ce8820486d052cde98ca820f01024148a015612584248308c74a4b466cc49b0⟩,
  ⟨101512774, 17, 16, 0x451b4ac0239503bc5ae9849bc9ec102425ed2ab736d02faab232df7c27af2201215c⟩,
  ⟨101854896, 18, 17, 0x126b827512ce50d8443ba22fd69e9b1f0dc75ce48df073d0e208562622380507019ac4cae1a9a⟩,
  ⟨102178772, 18, 17, 0xe0440c15041e8caa891be13d242c700cb1ab7a0974820604091021a1a120dff936d4201e1b31⟩,
  ⟨102492984, 18, 17, 0x93e7f27060a92d20435e667819b305bf067883906118880cb0105eaf5270ee0e79a49c6ea6e⟩,
  ⟨102897754, 17, 16, 0x36114cb43459865409878ad7d8af1646ca68b71e083d07e7082f23117ac12f2806e9⟩,
  ⟨103240689, 18, 16, 0x43f8235cf18d06e909867f6c565140f14cd859ca36114853055433664d4b13d922a21dfd⟩,
  ⟨103538824, 18, 16, 0x1563435d14457558187103044d8c2d9638f859ca361193971a517f8dd20830ba38225cca⟩,
  ⟨103877192, 18, 17, 0x66cc6ce30b6aa6ef11fb636d00e4a1aad0b5283c3127531529425ee36b902ac439dc8f1260f0⟩,
  ⟨104284790, 17, 16, 0x13d282f3343948d1593d07e090cd1e712b3f317290b1021152ef113949b02751051c⟩,
  ⟨104567544, 18, 16, 0x253c91e228cb126b0b4e032c019c0090a20e2238e5b132fb96ec76fc0cca0e7a1ff254a5⟩,
  ⟨104866172, 18, 17, 0x31c04b4815d9a3f68f7122e6c21c5131444ea2935cbb240dd901238ad2e0c938015839283ce0⟩,
  ⟨105254849, 18, 16, 0x2e6c28f1d2899b3648d127512a3e2f8c13d2223f0e7a055839d513e004732b3787749ee2⟩,
  ⟨105582631, 17, 16, 0x52a1b23229a91c0c9008316e435d25136cb90ed0083d810d101625fb5dcb0c15baad⟩,
  ⟨105904095, 18, 16, 0x7b890c153ae7510e0ba3b9fd30ba1c1e611668d60e4299de409f0d16245c019110241a93⟩,
  ⟨106182284, 17, 16, 0x627811b523111f04084d33c438f805b81d5983c6082f52bdf7cb899da049032cda02⟩,
  ⟨106543790, 18, 17, 0x45ee413118311027d7af606b91c7482838139688fb17ae931ed1fb611f17041014bfdba45142⟩,
  ⟨106983261, 17, 16, 0x263dc93616463b362caa032cdea1083dd6e43e0506e9e4fe209c1a9acb1759ef0228⟩,
  ⟨107360867, 18, 16, 0x68d653c74080107940f11024336683b803bc11b5493483c6dae50acc3172146622fec742⟩,
  ⟨107752927, 18, 16, 0x113949b0a091032c2b40223813d902d732ff17dfb71e0fa436111dd12fe487482fd62fb2⟩,
  ⟨108045178, 18, 16, 0x1f22e5b13c31998c0e3c4a8b35020c157b89083d3b2045ed101625fb5dcb2d0c23119240⟩,
  ⟨108373709, 17, 16, 0x6e94db53fec68340efe18530056a2453ae729a923113e050558a20eaa2f0cef50cb⟩,
  ⟨108660879, 18, 17, 0x5626223809ec80c1093600d1613a899d5038c80c1541e301c44107a7b89173671a195bd00905⟩,
  ⟨109030418, 17, 18, 0x5bb0aecc6428011206cb903b40894a0405825fb8ae5c0969253b0084d3901c37bb3346010a6⟩,
  ⟨109554889, 18, 17, 0x66cc4ac01c7c01e2231588ad72a528ecda4a0c99de0702882bc23d6317200c884f48fabe27b3⟩,
  ⟨109943788, 17, 17, 0x96c51a1c94439d04e2cc235ac0920e5a240da924d8019ac41cc0c152bc00558c2dc65b2e⟩,
  ⟨110352690, 18, 17, 0x1cb62583553e404f486d7329e6086a894f09b6a7c3701960614c3ed0575902ac222eb049c68d6⟩,
  ⟨110841576, 18, 16, 0x43b206e00efe1024082f2311032c90302715003c049f0d164ac0336653e22fd64fb7dd5b⟩,
  ⟨111081792, 18, 17, 0x5954032c546c8f8158d9c1016423a02d9d755a1a9a63a16b4b0204825ed26da84f4808e62b37⟩,
  ⟨111536944, 17, 16, 0x59ca101625fbade80e7a83c6dae536111a9366882e6c361102d71c642e6c8fdb2751⟩,
  ⟨111861221, 18, 16, 0x8fdb83b8082f02d7ca230d1629a346d5ccfaa879383957a20a037b89083d0c157b89082f⟩,
  ⟨112317471, 17, 16, 0x2cc2079783c60c15a1c327e587ed11f14bd399de1d11021152ef11b549346deaade8⟩,
  ⟨112661510, 18, 17, 0x392849b082698067012d205110374a23cb7890022821ae88fdc4ea21b441736034586c220304⟩,
  ⟨112989563, 17, 17, 0x9865e1013d0d1fb613d2ac9d389748eb854a51d9b039e862e46a49083c410dd6522ad2e⟩,
  ⟨113528976, 18, 16, 0x435d908699601cea72f1032c0da949b0066b59bd402116d517df435dc8d33e5849bc3d8c⟩,
  ⟨113858838, 18, 16, 0x27152b131dbe0e8805580473e13e408032fbe5b13a04a9f5083d2e7cd8af3b20083dc176⟩,
  ⟨114235717, 18, 17, 0x8ef4083d118887c10ea1223118fa8bb5fc6ec8cf712ce50d8442580275109cb1237c66cc0e7a⟩,
  ⟨114619168, 17, 17, 0x19f380e7b27b0061c001e067c02d6c462222381b68355d018d00fa425a4086bd15200f4e⟩,
  ⟨114981683, 18, 16, 0x3bc947fd2b40032c7f6c5651719f23f7275149b0170d810d2483118e4db510168474dd82⟩,
  ⟨115349682, 17, 17, 0x40f108120558c66cc4ac011ca855c5c4628fdb01967aa99219a49b0068b0917003221024⟩,
  ⟨115718723, 18, 17, 0x8f12032c47ed9771133bc72112d749b7a95bd1519567e397d0c105e02d76511b6b9444700a0e⟩,
  ⟨116270091, 17, 18, 0x27510305453e2020f427a700358afe90d8463c06020f49e6519d50ea4101d303c1114f2868d6⟩,
  ⟨116736257, 18, 16, 0xa29e010f350259cab71e8ad7b23254a549b031723764c742082f23113284514236ab11f1⟩,
  ⟨117160071, 18, 16, 0xe7a639527514c51bada0c685aec4adeb71e4d4b32213b82223836d01c943b360e7a7b98⟩,
  ⟨117521402, 18, 17, 0x658fffd49538803453476ce004c30e8110ee81445071e1fe351fb6810d1b08936d4202c501d⟩,
  ⟨117973506, 17, 16, 0x575d62a096c5086a64282bb31dfd71dd454f6ce32b37dbf4435d899da0497b89f180⟩,
  ⟨118469202, 18, 17, 0xe5e207e00a85213509b6a1f0402ac046d44a085c096f59409a812d3b8fb4d300be30061c10c4⟩,
  ⟨118945607, 17, 17, 0x61a52c8406a6827a411b53f1308e542ac6e23f256041b550f3c083d143ead5063311271d⟩,
  ⟨119451163, 18, 17, 0x626d2d751b0886a4c27b304d322da92898202c7ac117eb040591fb63eb06f908305421aa501b⟩,
  ⟨119884298, 17, 15, 0x74c830a9d4460abae75626773023603c30c961560239cdb5182a9d47011a395⟩,
  ⟨120151894, 18, 17, 0xfce50a4117f0fa4066cc83b81b5c972c50e902fd627db88c447c0a36116367020be95102281⟩,
  ⟨120686384, 18, 17, 0x4c4606e9447904310b83e27a793df008a0065864281831136d46c2259bc13a8971d4105e2b37⟩,
  ⟨120990000, 18, 18, 0x3458aa2f01560a20e113b887a1360b88dc903054409f03458245c046d4810dc2dd82b400e3a049b0⟩,
  ⟨121589434, 17, 18, 0x10780e4e071dd0bad01c0c143e50bef044e4007c124d06dea05770980c020f416d5192d207df⟩,
  ⟨122048522, 18, 17, 0xb1da2eb41f028156125844cc213d3a891475ce575919b36bd3c27b304d371fc8dae427a453ca⟩,
  ⟨122557784, 17, 16, 0x37bb52577ac11016083d2311648da29e435df787220168d62e6c54a53b36be2f66d7⟩,
  ⟨122958542, 18, 16, 0x64a44d8e9030361140ea64287fd199604c51102427510c1583b8e23f87748fdb4080618e⟩,
  ⟨123431764, 17, 17, 0x4a26b1c3483f8981637bb30d2876f8107a1016709f08e55ab7a99de26da897b420482e6c⟩,
  ⟨123932534, 18, 18, 0x3c602f82600c38052f01f9c73a2020bc0ba338771bd5007c103e770b9b02b370920c402107c88082f⟩,
  ⟨124489559, 18, 17, 0x813e317249611330a09a611f1256021d22025038e824d833bf5dee6108a12c389410b82e6754⟩,
  ⟨124991101, 18, 17, 0x2c4084d4b1ec615da17e98df1e43d08f8140ab091ea08122dc78bb88697c132f8280c95803906⟩,
  ⟨125506469, 17, 17, 0xb71e521d26cda09a6e3f9073d23f6c59843c1432fd0cd98b8ea275147e694a40c72ab38e⟩,
  ⟨126049925, 18, 17, 0xb39483b8041787c88182a83c60efec6f491fb67f8d1d902c97e45c28eb61d9b039e858da09a4⟩,
  ⟨126521682, 17, 17, 0x8fdb0e321a1c1c15cc742932b08448449672a1367189e9d1f0a12c01b088261916cea20e⟩,
  ⟨127001431, 18, 18, 0x4eaec49b0019ac9596011207b89020f4b71e1a780510e80210face500dc3611344683611035303611⟩,
  ⟨127666617, 17, 17, 0x68d64cb00b118139659ca43ba6b8f98b41035710d79450891384ac013a8846d446220b5b⟩,
  ⟨128169482, 18, 18, 0x2dc780fa409c545cb121d200e7a0857222e701f8040f129a88108a039e80558046d4810d0920c5f43⟩,
  ⟨128588778, 18, 17, 0x6da0336629f116a5224f08fdb690d84058e744102449c49a924f644fb7a05ad88c4444704a92⟩,
  ⟨129079759, 18, 17, 0x6c23effa21ae9045c06585dcb5b8f23f6e5aea3611031696ba509361f2215a000cb0fed8106f⟩,
  ⟨129627421, 17, 17, 0x32c0417b33ea1b2c0e3c45d11ee24107ab71e56f43d7546c2354b9041780b5dae720372⟩,
  ⟨130142488, 18, 18, 0x126c00d160917011b52043483c6077f44a73115a23e0012b7922e1327b036111464067543fa8c82c5⟩,
  ⟨130742694, 17, 18, 0x10242dc78575906dd484d4480d0223818638b71e18e182751025a48672039e8055891b2c8dc9⟩,
  ⟨131304028, 18, 17, 0x6f76032c06d48ecd81cf48ae60edf0614dbb0403bcac9638fe56e8a3e902c1ab591c381929e6⟩,
  ⟨131881060, 17, 17, 0x336608120b9b0b21004732ce50d8449b1c90303b7dd08310f3c083d5d5688a046f774a88⟩,
  ⟨132371527, 18, 17, 0x4ea28298009003e906c224a2601c795d745fd62fd639640d847eca6101639d104f491fb706d5⟩,
  ⟨132817747, 18, 18, 0x4d214106f58e18d82e26778275102d9c3f59046d433661369c3611b48e42e6c088e013d90dae416fc⟩,
  ⟨133421117, 18, 18, 0xd8463c063d7543485190a049b009d440d1620b14ced00305483c62dc78f7a200cb23be8331882311⟩,
  ⟨134215239, 17, 17, 0x40804a7a0c5844f4e2ab05b9618e1bbb04082f03f3bf74b02d0a7661f02abf48b9628748⟩,
  ⟨134835257, 18, 17, 0x1cb62223809ec936d45a188a128d5904f491d983611ed279ce887fd85ae9163695d6540922eb4⟩,
  ⟨135458269, 17, 17, 0x1072b21ae92d20936071dd256017cd4107a879e3fc6fa330e41e361126da8cd9891a23ae7⟩,
  ⟨135967079, 18, 18, 0xd84504d3356f4316e03e0c54a5011204568021341f0405c34810d19293519c0d8444db52dc781853⟩,
  ⟨136550556, 17, 17, 0xed7f77b9d46547c0aebe737b8a64a4af44268439ad0bad086ba92c21b08b1683ff060d16⟩,
  ⟨137297691, 18, 17, 0x209a61016a54430dac936068d61bdd986946c224db5060aa0ee00778239547edaca1c8a364ac0⟩,
  ⟨137904154, 18, 17, 0x658bc20dc2720ee0001c082f03f3ee65175b40acc346b0fa4066fe361126c70009d6e3c5cb1⟩,
  ⟨138447983, 18, 17, 0xccf02751060a936d46c224da719b37673a530433661c7408e344c46012e47e680e3d0e90083d⟩,
  ⟨138927674, 17, 18, 0x338c720b140d16129a9072b01d303c117bca5da4f0d844c9ec0eb9d16ae316983b820d84504d3⟩,
  ⟨139875591, 18, 19, 0x20788438a02ac60dbb809e9027510236a1f89851070b71e983bc2a8d41d9b00e7a08c56126c0166123b97⟩,
  ⟨140639839, 17, 18, 0x996023f6c032c21120a20e10d7529e60d8442e7c020f423112eab4361182a5010242dc785759⟩,
  ⟨141209848, 18, 17, 0x462236b91b0885bf18d8427152e58c1b5446220b5b47edc134c202c510ef7fd0cd98a21c32b8⟩,
  ⟨141722790, 17, 18, 0x3611136d684842c8c8b71e1fdb0106f4b5d4361134138156307c88add803458b71e910d0bf5b⟩,
  ⟨142533916, 18, 17, 0xe98afd22ee2267789580275108da924d35e9f18ac6fbe0ecd81cf5df1e3682a4334f64411b5⟩,
  ⟨143215519, 18, 18, 0x54634032c020bdc17b09d448fdb039e8578041cac435d4a7983611c72a43611416e462a032bf8a20e⟩,
  ⟨144134043, 18, 17, 0x16c4a3611688d031a0535304d356ec2a0c0e74410246aa3a1e84381906d527959eb04120a2d0c⟩,
  ⟨144726145, 17, 17, 0xed7fa8cad2a20b82e8be72ce50d845755aa512bad31f0dc107a32aa246fa65822e9ea20e⟩,
  ⟨145521079, 18, 18, 0x409015631f89852283897431725827c3611db23097420deec1cea34a245b1510084ccfa310d15195⟩,
  ⟨146336337, 17, 18, 0x510e453a40c1520f182e6c2eab48fdb41b5416fc0305483c62dc78038f21d205a94a12104c51⟩,
  ⟨146996162, 18, 17, 0x10770082fa077fb6606d72b71e2e58965d06c22d866b1021352c27b2811b1b089369d1fb68ad7⟩,
  ⟨147708715, 17, 18, 0xa049115a005589cf7a328691d88032c190a0710123f6ca8301ce8adf180c58520343bdcc2751⟩,
  ⟨148786279, 18, 18, 0x2405e40a5197e88fdb09d4448d112a2c5c17546562c643de882eb4747403e90439dcbc9d19dc9072b⟩,
  ⟨149775811, 18, 18, 0x175ec263d09d448fdb0ac4e1e2401f9cd54723f6ded98047ac31720dd90a82009d4423110dae43611⟩,
  ⟨150350497, 18, 17, 0x4c4671930fb4395adab7a99de3dc4820f5021a101612fd9772c182a8774f0728b9b06c224db5⟩,
  ⟨150881225, 17, 18, 0xea41c7b5d240f480d098ad126c00d162dc7883c6020be41080cd984ac01bd66746e396c43611⟩,
  ⟨151906741, 18, 17, 0x11f9a275131c35d9220e56435d94f36e5747c0a0558ab0000cb3367d6d0c72d8b4f8d8b4c0d16⟩,
  ⟨152840004, 17, 18, 0x352ba48b844a622e9c44cbaba7f0fffd5d1c43611136d47c370eb9c575918e548774355d03611⟩,
  ⟨153804168, 18, 19, 0x3f13038f866d6c167281b08904d322d5c13360b90643b890d99408c4401960b7811b646126c08de90083d⟩,
  ⟨154867268, 17, 17, 0x36110b7e0dae56e3c5cb172d8fd150a21c9e65832fb89772422032c2ee21450891387211⟩,
  ⟨155631516, 18, 17, 0x11fb729b921c54a6091fb6b71e1589888e0c31c336641dc46ac9453db01f4c568ecd81cf43172⟩,
  ⟨156312704, 18, 18, 0x1cbc4baad14f2babbf327b2809f020bcccfa3f2f92e7c96b6db95d10d75560000cb08fdb58e1904d3⟩,
  ⟨157639284, 18, 18, 0x20ee003bc2883a80d6040594a886b6b0d547152943b36039e805586ac482eb448b86e9f441cac4a6a⟩,
  ⟨158661024, 17, 18, 0x2d21220f18337f00cb0af0652a2129e60d844dd2e020f5effa25c9c68d61c83c2751131441024⟩,
  ⟨159453059, 18, 18, 0x2dc78e23f54654ef730d8464df175a7016fc0305483c60988c3b8216420e1dc38d00da1022f9c2b37⟩,
  ⟨160413105, 17, 19, 0x33661078c46a90041eb1e6323a4c41cac03a608fdba78d2040583d60a7d7305cd8331883f13293e1⟩,
  ⟨161766703, 18, 18, 0x9d4459ca0d8444da7c2128f1801ce8813d22cdc1265648b84dd690405a746e1ce881024396c513cf⟩,
  ⟨162882719, 17, 18, 0x7e026778409f03458245c046d4810dcdad883c603055519545b111bc2395ae746e1ee25293b⟩,
  ⟨163869087, 18, 18, 0x2dd142e6c52a21adac25ed904d323f6c1016389755eab09d440c1520f182e6c72c520f5199041271d⟩,
  ⟨165053756, 18, 18, 0xb3bd083c648b8423114b9f067545960a7d7310d74a20e1931c52576f5411bc207c88082f37608e3f9⟩,
  ⟨166164698, 18, 19, 0x72d88fffd2da1848b848269b36b611fb61c0884f2a857801991e69f7e38cd14a88080424134cee2a0a830⟩,
  ⟨167788515, 17, 18, 0x2746e0d8444db52dc782b130d84459cabed4810242dc78af062eab48fdb41b54231100cb0e23f⟩,
  ⟨168600578, 18, 18, 0x8a339d1d094af4ef730d84504d32b76288de23f6eeaf23bdcc0b5b23f6d04d338fe47f8d483f883c6⟩,
  ⟨170117318, 17, 18, 0x336620ee36d6f1c0888fdb04f4ac6960d84726a0453a48fdb2eab69f2c21dd1e9078047d072b⟩,
  ⟨171571264, 18, 19, 0x677e94a88665f42dcb00ab18ccfa01a2c546573d120032c1c47e0d844f7fd0847459c8c48b84118882751⟩,
  ⟨173201965, 17, 18, 0x16d436e57565f7030542751171d4b71e22b5eabdf1eb04cfc76b6b061a520f18b71eb644914e9⟩,
  ⟨174419542, 18, 19, 0x39d10102416e3c3de8825601f454518a054657294693ae43b8a81b38e7f4e83611474d438fe4041e914e9⟩,
  ⟨176388386, 18, 18, 0xd844e5b13b5fe410809d440c1520f18e231c0e3c879e020f514e9389755eab0cd98b232e605ce56b⟩,
  ⟨177657522, 18, 20, 0x23114a853048d10c5a6005580a20e6b30c049b01240f4df9c0ef7384f7f061a50361104db500c150ab0908fdb⟩,
  ⟨179751557, 17, 19, 0xe23f2a32a3323e23b88361109b6a2dc7910e6904d30202c23f6d342c9720c1646441cac13a881c0c⟩,
  ⟨180986379, 18, 19, 0xb2fbb0fa4209a60405869f18f5d525cf80b9b0fae92746e616ec59890663107e26792f020f1a3acdb2e87⟩,
  ⟨183038610, 17, 20, 0x1adac4248d0fffd065fa08fdb6e6080e56b015638a5c9036114fe9d087740a20e08fdb0b71e0b6254f124⟩,
  ⟨185540874, 18, 19, 0x23acd8ccfa237a4b7c6041e32746e1cb620d8456ab2966242951083d441b08859ca10770c212817360b72c⟩,
  ⟨187583498, 17, 19, 0x102405cd89d1b841e30b71e76c800deec72b5a746e06c23050e013a888fdb5371cbe0d2066a83611⟩,
  ⟨189320575, 18, 19, 0x1342c80c151078c2dc799b5b27f0dbb8b409d4477b9eb4af4650c167281b08c3b89482100cd98fc7f28484⟩,
  ⟨191962357, 18, 19, 0x1f89388fdb4d0b31f6bcb2fbb26a029510f25e01b0884db516e3ddf7941188b038f349886d775eef2a1060⟩,
  ⟨194831938, 18, 19, 0x13a370b23220e579799f4524151956a575450001b0884db516e3ccdad97c1a1720c00658c018c03f3b26a0⟩,
  ⟨197831969, 17, 20, 0x27d7355e6a26d090e5b15089410e7724443bc6a21995d08fdb151955610d4248d0510e43b8908fdb0baad⟩,
  ⟨201429057, 18, 19, 0x1b08c143804ea31b5b0080b2f83405cd82dd17e5b988fdb9ba8e20f1a3acdb89571646441cacb6a183611⟩,
  ⟨204073390, 18, 20, 0x104d33084a02e6c08fdb268591720c4719a036b9113cf5d2397a4222328612034de3c500c15083c655e6a352ba⟩,
  ⟨207925005, 18, 20, 0x33663f1278dbda326a04a4d3a30724719a1072b16d433f1270fffd252bd2f834290ec352baec0e32328632e87⟩,
  ⟨212931604, 17, 21, 0x55e6a1a95d37bf68f4844083c605b8f0cdad85f0680e5b11c7f50453a411fb6296c5047edb57ffea509e352ba⟩,
  ⟨218683197, 18, 21, 0x6a575507a146ded0395ac4e8dc4719a42db3bf4220f4844d0067193500597dce39825610d23acd932d916c714352ba⟩,
  ⟨227447053, 18, 21, 0xf96e6defda7f9d0ffdd888fb5e882b81935011f60bc1598352ba3d2110be0d1a00ce9a09701b0890ee2411fb7026da⟩,
  ⟨240333624, 18, 24, 0xb47b5125aeee617b7825aeee1aef7722884e0326a025db082ff7181e0acc07a4220882b820508408b124008fdb06e6081026da0ea20c⟩
]

/-- Seven three-bit counts per case, ordered as in bucketCountCases. -/
private def counts6 : ℕ := 0x88000b40021a0080d020068800340009200129004148100a44005200209004848104244021201009024048820241001224009200048005140108a04045100228008940124a04125100928040940904a20825040128900948004a00305005028108144040a01105024828824141020a24105200828060140a00a21005044028920148100a0c00514002910014c000a00241004a0810504402820104102420882104100822404120020800c840144204221101108044840924220921040908904848024201821028108840841104224821204108300845004244021300108010040160204301101808048040940220a01041008908048040201901028808844041120224901204808304045020244101300808080040b0022180104800894004820020c80114400912004c10021000116000920004000610011080408410042400210004c800964020b2080592002c80106402432082192010c80806412032410190800c920065000320029100848820244801220045100928820944804a20205104828904144200a24805140028801844028220841120208808844124224121108108920845004220301105008908044220224901140808860044a00228801160008801224025120828920144808224121124108908044920225001120064900a2482112480892022490492490492420492482494012480c124140924204908824924125020921804928024a20125800920080900b0482182480c120240904a0490502420812484094020480c824144124220908904924825024121820928104a2082580412040090580490c024240124a00941004864024a20128900910004960025200120068100a40821204809020228104940904a0420502482814014080c204141024208108840924205021021808128040a20205801020084100b2082190480c820244104a2090510420882484414022080c904144824224108920924905024821824128120a20904080820b0412182084810494082820410c82094410440082018010440090200404c020960120b0084180490c028060101a00829004848021140124a00a0500430802504010210082c8048640212201251008648040a0020c00100050000980020c0080602003000108002440082202011000808012040410200801012008100040002980084c02026080130004580092c020960804b0020580482c104160200b0480584002c00186002830084182020c00886012430412180810c12086100430030180500c10806022030490184080c060060a0030880186000c001240025200829020148008240121204109008048120241001200065000a28021140808a00225004928104940204a0482504012800c140140a04205008828124141020a01805028028220141800a00081000b0802184080c200241004a0810504020820484104020800c840144204221008908124841024201821028108220840080200b0102180804804094020820100c808144040400200068800a44021220809100228804944104a2020510482884014400c220141104208808844124221021101808828044220220010900164804324101920048900944820a2404112090890804480192402892084490112482492420492030490502480202402c12086090120482502406412003010088082040400982012c10416080830412182100c10034080520410902022810494080c20401082016410432080910400220002d000868020340009200129004148008240121200065000a28021140044a0092500040800584000610011080408400132002590082c80106402432000d10014880114400212000a0001300003600
private def Case6 := caseAt tree6 6 lossGroups counts6

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem data6 : bucketCountCases lossGroups 6 (lossCap 6) =
    vectorTable lossGroups.length 507 counts6 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem gain6 : checkAbsent (fun x => ! tree6.has (396518514-x)) gains 6
    (396518514 - (losses.take 6).sum) 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_0 : Case6 0 = true := by decide +kernel
  private theorem c6_1 : Case6 1 = true := by decide +kernel
  private theorem c6_2 : Case6 2 = true := by decide +kernel
  private theorem c6_3 : Case6 3 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_4 : Case6 4 = true := by decide +kernel
  private theorem c6_5 : Case6 5 = true := by decide +kernel
  private theorem c6_6 : Case6 6 = true := by decide +kernel
  private theorem c6_7 : Case6 7 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_8 : Case6 8 = true := by decide +kernel
  private theorem c6_9 : Case6 9 = true := by decide +kernel
  private theorem c6_10 : Case6 10 = true := by decide +kernel
  private theorem c6_11 : Case6 11 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_12 : Case6 12 = true := by decide +kernel
  private theorem c6_13 : Case6 13 = true := by decide +kernel
  private theorem c6_14 : Case6 14 = true := by decide +kernel
  private theorem c6_15 : Case6 15 = true := by decide +kernel
end

private theorem part6_0 : CheckedRange Case6 0 16 :=
  checkedCons c6_0 ( checkedCons c6_1 ( checkedCons c6_2 ( checkedCons c6_3 (
  checkedCons c6_4 ( checkedCons c6_5 ( checkedCons c6_6 ( checkedCons c6_7 (
  checkedCons c6_8 ( checkedCons c6_9 ( checkedCons c6_10 ( checkedCons c6_11 (
  checkedCons c6_12 ( checkedCons c6_13 ( checkedCons c6_14 ( checkedCons c6_15 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_16 : Case6 16 = true := by decide +kernel
  private theorem c6_17 : Case6 17 = true := by decide +kernel
  private theorem c6_18 : Case6 18 = true := by decide +kernel
  private theorem c6_19 : Case6 19 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_20 : Case6 20 = true := by decide +kernel
  private theorem c6_21 : Case6 21 = true := by decide +kernel
  private theorem c6_22 : Case6 22 = true := by decide +kernel
  private theorem c6_23 : Case6 23 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_24 : Case6 24 = true := by decide +kernel
  private theorem c6_25 : Case6 25 = true := by decide +kernel
  private theorem c6_26 : Case6 26 = true := by decide +kernel
  private theorem c6_27 : Case6 27 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_28 : Case6 28 = true := by decide +kernel
  private theorem c6_29 : Case6 29 = true := by decide +kernel
  private theorem c6_30 : Case6 30 = true := by decide +kernel
  private theorem c6_31 : Case6 31 = true := by decide +kernel
end

private theorem part6_1 : CheckedRange Case6 16 16 :=
  checkedCons c6_16 ( checkedCons c6_17 ( checkedCons c6_18 ( checkedCons c6_19 (
  checkedCons c6_20 ( checkedCons c6_21 ( checkedCons c6_22 ( checkedCons c6_23 (
  checkedCons c6_24 ( checkedCons c6_25 ( checkedCons c6_26 ( checkedCons c6_27 (
  checkedCons c6_28 ( checkedCons c6_29 ( checkedCons c6_30 ( checkedCons c6_31 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_32 : Case6 32 = true := by decide +kernel
  private theorem c6_33 : Case6 33 = true := by decide +kernel
  private theorem c6_34 : Case6 34 = true := by decide +kernel
  private theorem c6_35 : Case6 35 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_36 : Case6 36 = true := by decide +kernel
  private theorem c6_37 : Case6 37 = true := by decide +kernel
  private theorem c6_38 : Case6 38 = true := by decide +kernel
  private theorem c6_39 : Case6 39 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_40 : Case6 40 = true := by decide +kernel
  private theorem c6_41 : Case6 41 = true := by decide +kernel
  private theorem c6_42 : Case6 42 = true := by decide +kernel
  private theorem c6_43 : Case6 43 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_44 : Case6 44 = true := by decide +kernel
  private theorem c6_45 : Case6 45 = true := by decide +kernel
  private theorem c6_46 : Case6 46 = true := by decide +kernel
  private theorem c6_47 : Case6 47 = true := by decide +kernel
end

private theorem part6_2 : CheckedRange Case6 32 16 :=
  checkedCons c6_32 ( checkedCons c6_33 ( checkedCons c6_34 ( checkedCons c6_35 (
  checkedCons c6_36 ( checkedCons c6_37 ( checkedCons c6_38 ( checkedCons c6_39 (
  checkedCons c6_40 ( checkedCons c6_41 ( checkedCons c6_42 ( checkedCons c6_43 (
  checkedCons c6_44 ( checkedCons c6_45 ( checkedCons c6_46 ( checkedCons c6_47 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_48 : Case6 48 = true := by decide +kernel
  private theorem c6_49 : Case6 49 = true := by decide +kernel
  private theorem c6_50 : Case6 50 = true := by decide +kernel
  private theorem c6_51 : Case6 51 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_52 : Case6 52 = true := by decide +kernel
  private theorem c6_53 : Case6 53 = true := by decide +kernel
  private theorem c6_54 : Case6 54 = true := by decide +kernel
  private theorem c6_55 : Case6 55 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_56 : Case6 56 = true := by decide +kernel
  private theorem c6_57 : Case6 57 = true := by decide +kernel
  private theorem c6_58 : Case6 58 = true := by decide +kernel
  private theorem c6_59 : Case6 59 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_60 : Case6 60 = true := by decide +kernel
  private theorem c6_61 : Case6 61 = true := by decide +kernel
  private theorem c6_62 : Case6 62 = true := by decide +kernel
  private theorem c6_63 : Case6 63 = true := by decide +kernel
end

private theorem part6_3 : CheckedRange Case6 48 16 :=
  checkedCons c6_48 ( checkedCons c6_49 ( checkedCons c6_50 ( checkedCons c6_51 (
  checkedCons c6_52 ( checkedCons c6_53 ( checkedCons c6_54 ( checkedCons c6_55 (
  checkedCons c6_56 ( checkedCons c6_57 ( checkedCons c6_58 ( checkedCons c6_59 (
  checkedCons c6_60 ( checkedCons c6_61 ( checkedCons c6_62 ( checkedCons c6_63 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_64 : Case6 64 = true := by decide +kernel
  private theorem c6_65 : Case6 65 = true := by decide +kernel
  private theorem c6_66 : Case6 66 = true := by decide +kernel
  private theorem c6_67 : Case6 67 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_68 : Case6 68 = true := by decide +kernel
  private theorem c6_69 : Case6 69 = true := by decide +kernel
  private theorem c6_70 : Case6 70 = true := by decide +kernel
  private theorem c6_71 : Case6 71 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_72 : Case6 72 = true := by decide +kernel
  private theorem c6_73 : Case6 73 = true := by decide +kernel
  private theorem c6_74 : Case6 74 = true := by decide +kernel
  private theorem c6_75 : Case6 75 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_76 : Case6 76 = true := by decide +kernel
  private theorem c6_77 : Case6 77 = true := by decide +kernel
  private theorem c6_78 : Case6 78 = true := by decide +kernel
  private theorem c6_79 : Case6 79 = true := by decide +kernel
end

private theorem part6_4 : CheckedRange Case6 64 16 :=
  checkedCons c6_64 ( checkedCons c6_65 ( checkedCons c6_66 ( checkedCons c6_67 (
  checkedCons c6_68 ( checkedCons c6_69 ( checkedCons c6_70 ( checkedCons c6_71 (
  checkedCons c6_72 ( checkedCons c6_73 ( checkedCons c6_74 ( checkedCons c6_75 (
  checkedCons c6_76 ( checkedCons c6_77 ( checkedCons c6_78 ( checkedCons c6_79 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_80 : Case6 80 = true := by decide +kernel
  private theorem c6_81 : Case6 81 = true := by decide +kernel
  private theorem c6_82 : Case6 82 = true := by decide +kernel
  private theorem c6_83 : Case6 83 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_84 : Case6 84 = true := by decide +kernel
  private theorem c6_85 : Case6 85 = true := by decide +kernel
  private theorem c6_86 : Case6 86 = true := by decide +kernel
  private theorem c6_87 : Case6 87 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_88 : Case6 88 = true := by decide +kernel
  private theorem c6_89 : Case6 89 = true := by decide +kernel
  private theorem c6_90 : Case6 90 = true := by decide +kernel
  private theorem c6_91 : Case6 91 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_92 : Case6 92 = true := by decide +kernel
  private theorem c6_93 : Case6 93 = true := by decide +kernel
  private theorem c6_94 : Case6 94 = true := by decide +kernel
  private theorem c6_95 : Case6 95 = true := by decide +kernel
end

private theorem part6_5 : CheckedRange Case6 80 16 :=
  checkedCons c6_80 ( checkedCons c6_81 ( checkedCons c6_82 ( checkedCons c6_83 (
  checkedCons c6_84 ( checkedCons c6_85 ( checkedCons c6_86 ( checkedCons c6_87 (
  checkedCons c6_88 ( checkedCons c6_89 ( checkedCons c6_90 ( checkedCons c6_91 (
  checkedCons c6_92 ( checkedCons c6_93 ( checkedCons c6_94 ( checkedCons c6_95 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_96 : Case6 96 = true := by decide +kernel
  private theorem c6_97 : Case6 97 = true := by decide +kernel
  private theorem c6_98 : Case6 98 = true := by decide +kernel
  private theorem c6_99 : Case6 99 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_100 : Case6 100 = true := by decide +kernel
  private theorem c6_101 : Case6 101 = true := by decide +kernel
  private theorem c6_102 : Case6 102 = true := by decide +kernel
  private theorem c6_103 : Case6 103 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_104 : Case6 104 = true := by decide +kernel
  private theorem c6_105 : Case6 105 = true := by decide +kernel
  private theorem c6_106 : Case6 106 = true := by decide +kernel
  private theorem c6_107 : Case6 107 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_108 : Case6 108 = true := by decide +kernel
  private theorem c6_109 : Case6 109 = true := by decide +kernel
  private theorem c6_110 : Case6 110 = true := by decide +kernel
  private theorem c6_111 : Case6 111 = true := by decide +kernel
end

private theorem part6_6 : CheckedRange Case6 96 16 :=
  checkedCons c6_96 ( checkedCons c6_97 ( checkedCons c6_98 ( checkedCons c6_99 (
  checkedCons c6_100 ( checkedCons c6_101 ( checkedCons c6_102 ( checkedCons c6_103 (
  checkedCons c6_104 ( checkedCons c6_105 ( checkedCons c6_106 ( checkedCons c6_107 (
  checkedCons c6_108 ( checkedCons c6_109 ( checkedCons c6_110 ( checkedCons c6_111 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_112 : Case6 112 = true := by decide +kernel
  private theorem c6_113 : Case6 113 = true := by decide +kernel
  private theorem c6_114 : Case6 114 = true := by decide +kernel
  private theorem c6_115 : Case6 115 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_116 : Case6 116 = true := by decide +kernel
  private theorem c6_117 : Case6 117 = true := by decide +kernel
  private theorem c6_118 : Case6 118 = true := by decide +kernel
  private theorem c6_119 : Case6 119 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_120 : Case6 120 = true := by decide +kernel
  private theorem c6_121 : Case6 121 = true := by decide +kernel
  private theorem c6_122 : Case6 122 = true := by decide +kernel
  private theorem c6_123 : Case6 123 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_124 : Case6 124 = true := by decide +kernel
  private theorem c6_125 : Case6 125 = true := by decide +kernel
  private theorem c6_126 : Case6 126 = true := by decide +kernel
  private theorem c6_127 : Case6 127 = true := by decide +kernel
end

private theorem part6_7 : CheckedRange Case6 112 16 :=
  checkedCons c6_112 ( checkedCons c6_113 ( checkedCons c6_114 ( checkedCons c6_115 (
  checkedCons c6_116 ( checkedCons c6_117 ( checkedCons c6_118 ( checkedCons c6_119 (
  checkedCons c6_120 ( checkedCons c6_121 ( checkedCons c6_122 ( checkedCons c6_123 (
  checkedCons c6_124 ( checkedCons c6_125 ( checkedCons c6_126 ( checkedCons c6_127 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_128 : Case6 128 = true := by decide +kernel
  private theorem c6_129 : Case6 129 = true := by decide +kernel
  private theorem c6_130 : Case6 130 = true := by decide +kernel
  private theorem c6_131 : Case6 131 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_132 : Case6 132 = true := by decide +kernel
  private theorem c6_133 : Case6 133 = true := by decide +kernel
  private theorem c6_134 : Case6 134 = true := by decide +kernel
  private theorem c6_135 : Case6 135 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_136 : Case6 136 = true := by decide +kernel
  private theorem c6_137 : Case6 137 = true := by decide +kernel
  private theorem c6_138 : Case6 138 = true := by decide +kernel
  private theorem c6_139 : Case6 139 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_140 : Case6 140 = true := by decide +kernel
  private theorem c6_141 : Case6 141 = true := by decide +kernel
  private theorem c6_142 : Case6 142 = true := by decide +kernel
  private theorem c6_143 : Case6 143 = true := by decide +kernel
end

private theorem part6_8 : CheckedRange Case6 128 16 :=
  checkedCons c6_128 ( checkedCons c6_129 ( checkedCons c6_130 ( checkedCons c6_131 (
  checkedCons c6_132 ( checkedCons c6_133 ( checkedCons c6_134 ( checkedCons c6_135 (
  checkedCons c6_136 ( checkedCons c6_137 ( checkedCons c6_138 ( checkedCons c6_139 (
  checkedCons c6_140 ( checkedCons c6_141 ( checkedCons c6_142 ( checkedCons c6_143 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_144 : Case6 144 = true := by decide +kernel
  private theorem c6_145 : Case6 145 = true := by decide +kernel
  private theorem c6_146 : Case6 146 = true := by decide +kernel
  private theorem c6_147 : Case6 147 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_148 : Case6 148 = true := by decide +kernel
  private theorem c6_149 : Case6 149 = true := by decide +kernel
  private theorem c6_150 : Case6 150 = true := by decide +kernel
  private theorem c6_151 : Case6 151 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_152 : Case6 152 = true := by decide +kernel
  private theorem c6_153 : Case6 153 = true := by decide +kernel
  private theorem c6_154 : Case6 154 = true := by decide +kernel
  private theorem c6_155 : Case6 155 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_156 : Case6 156 = true := by decide +kernel
  private theorem c6_157 : Case6 157 = true := by decide +kernel
  private theorem c6_158 : Case6 158 = true := by decide +kernel
  private theorem c6_159 : Case6 159 = true := by decide +kernel
end

private theorem part6_9 : CheckedRange Case6 144 16 :=
  checkedCons c6_144 ( checkedCons c6_145 ( checkedCons c6_146 ( checkedCons c6_147 (
  checkedCons c6_148 ( checkedCons c6_149 ( checkedCons c6_150 ( checkedCons c6_151 (
  checkedCons c6_152 ( checkedCons c6_153 ( checkedCons c6_154 ( checkedCons c6_155 (
  checkedCons c6_156 ( checkedCons c6_157 ( checkedCons c6_158 ( checkedCons c6_159 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_160 : Case6 160 = true := by decide +kernel
  private theorem c6_161 : Case6 161 = true := by decide +kernel
  private theorem c6_162 : Case6 162 = true := by decide +kernel
  private theorem c6_163 : Case6 163 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_164 : Case6 164 = true := by decide +kernel
  private theorem c6_165 : Case6 165 = true := by decide +kernel
  private theorem c6_166 : Case6 166 = true := by decide +kernel
  private theorem c6_167 : Case6 167 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_168 : Case6 168 = true := by decide +kernel
  private theorem c6_169 : Case6 169 = true := by decide +kernel
  private theorem c6_170 : Case6 170 = true := by decide +kernel
  private theorem c6_171 : Case6 171 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_172 : Case6 172 = true := by decide +kernel
  private theorem c6_173 : Case6 173 = true := by decide +kernel
  private theorem c6_174 : Case6 174 = true := by decide +kernel
  private theorem c6_175 : Case6 175 = true := by decide +kernel
end

private theorem part6_10 : CheckedRange Case6 160 16 :=
  checkedCons c6_160 ( checkedCons c6_161 ( checkedCons c6_162 ( checkedCons c6_163 (
  checkedCons c6_164 ( checkedCons c6_165 ( checkedCons c6_166 ( checkedCons c6_167 (
  checkedCons c6_168 ( checkedCons c6_169 ( checkedCons c6_170 ( checkedCons c6_171 (
  checkedCons c6_172 ( checkedCons c6_173 ( checkedCons c6_174 ( checkedCons c6_175 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_176 : Case6 176 = true := by decide +kernel
  private theorem c6_177 : Case6 177 = true := by decide +kernel
  private theorem c6_178 : Case6 178 = true := by decide +kernel
  private theorem c6_179 : Case6 179 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_180 : Case6 180 = true := by decide +kernel
  private theorem c6_181 : Case6 181 = true := by decide +kernel
  private theorem c6_182 : Case6 182 = true := by decide +kernel
  private theorem c6_183 : Case6 183 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_184 : Case6 184 = true := by decide +kernel
  private theorem c6_185 : Case6 185 = true := by decide +kernel
  private theorem c6_186 : Case6 186 = true := by decide +kernel
  private theorem c6_187 : Case6 187 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_188 : Case6 188 = true := by decide +kernel
  private theorem c6_189 : Case6 189 = true := by decide +kernel
  private theorem c6_190 : Case6 190 = true := by decide +kernel
  private theorem c6_191 : Case6 191 = true := by decide +kernel
end

private theorem part6_11 : CheckedRange Case6 176 16 :=
  checkedCons c6_176 ( checkedCons c6_177 ( checkedCons c6_178 ( checkedCons c6_179 (
  checkedCons c6_180 ( checkedCons c6_181 ( checkedCons c6_182 ( checkedCons c6_183 (
  checkedCons c6_184 ( checkedCons c6_185 ( checkedCons c6_186 ( checkedCons c6_187 (
  checkedCons c6_188 ( checkedCons c6_189 ( checkedCons c6_190 ( checkedCons c6_191 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_192 : Case6 192 = true := by decide +kernel
  private theorem c6_193 : Case6 193 = true := by decide +kernel
  private theorem c6_194 : Case6 194 = true := by decide +kernel
  private theorem c6_195 : Case6 195 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_196 : Case6 196 = true := by decide +kernel
  private theorem c6_197 : Case6 197 = true := by decide +kernel
  private theorem c6_198 : Case6 198 = true := by decide +kernel
  private theorem c6_199 : Case6 199 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_200 : Case6 200 = true := by decide +kernel
  private theorem c6_201 : Case6 201 = true := by decide +kernel
  private theorem c6_202 : Case6 202 = true := by decide +kernel
  private theorem c6_203 : Case6 203 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_204 : Case6 204 = true := by decide +kernel
  private theorem c6_205 : Case6 205 = true := by decide +kernel
  private theorem c6_206 : Case6 206 = true := by decide +kernel
  private theorem c6_207 : Case6 207 = true := by decide +kernel
end

private theorem part6_12 : CheckedRange Case6 192 16 :=
  checkedCons c6_192 ( checkedCons c6_193 ( checkedCons c6_194 ( checkedCons c6_195 (
  checkedCons c6_196 ( checkedCons c6_197 ( checkedCons c6_198 ( checkedCons c6_199 (
  checkedCons c6_200 ( checkedCons c6_201 ( checkedCons c6_202 ( checkedCons c6_203 (
  checkedCons c6_204 ( checkedCons c6_205 ( checkedCons c6_206 ( checkedCons c6_207 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_208 : Case6 208 = true := by decide +kernel
  private theorem c6_209 : Case6 209 = true := by decide +kernel
  private theorem c6_210 : Case6 210 = true := by decide +kernel
  private theorem c6_211 : Case6 211 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_212 : Case6 212 = true := by decide +kernel
  private theorem c6_213 : Case6 213 = true := by decide +kernel
  private theorem c6_214 : Case6 214 = true := by decide +kernel
  private theorem c6_215 : Case6 215 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_216 : Case6 216 = true := by decide +kernel
  private theorem c6_217 : Case6 217 = true := by decide +kernel
  private theorem c6_218 : Case6 218 = true := by decide +kernel
  private theorem c6_219 : Case6 219 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_220 : Case6 220 = true := by decide +kernel
  private theorem c6_221 : Case6 221 = true := by decide +kernel
  private theorem c6_222 : Case6 222 = true := by decide +kernel
  private theorem c6_223 : Case6 223 = true := by decide +kernel
end

private theorem part6_13 : CheckedRange Case6 208 16 :=
  checkedCons c6_208 ( checkedCons c6_209 ( checkedCons c6_210 ( checkedCons c6_211 (
  checkedCons c6_212 ( checkedCons c6_213 ( checkedCons c6_214 ( checkedCons c6_215 (
  checkedCons c6_216 ( checkedCons c6_217 ( checkedCons c6_218 ( checkedCons c6_219 (
  checkedCons c6_220 ( checkedCons c6_221 ( checkedCons c6_222 ( checkedCons c6_223 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_224 : Case6 224 = true := by decide +kernel
  private theorem c6_225 : Case6 225 = true := by decide +kernel
  private theorem c6_226 : Case6 226 = true := by decide +kernel
  private theorem c6_227 : Case6 227 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_228 : Case6 228 = true := by decide +kernel
  private theorem c6_229 : Case6 229 = true := by decide +kernel
  private theorem c6_230 : Case6 230 = true := by decide +kernel
  private theorem c6_231 : Case6 231 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_232 : Case6 232 = true := by decide +kernel
  private theorem c6_233 : Case6 233 = true := by decide +kernel
  private theorem c6_234 : Case6 234 = true := by decide +kernel
  private theorem c6_235 : Case6 235 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_236 : Case6 236 = true := by decide +kernel
  private theorem c6_237 : Case6 237 = true := by decide +kernel
  private theorem c6_238 : Case6 238 = true := by decide +kernel
  private theorem c6_239 : Case6 239 = true := by decide +kernel
end

private theorem part6_14 : CheckedRange Case6 224 16 :=
  checkedCons c6_224 ( checkedCons c6_225 ( checkedCons c6_226 ( checkedCons c6_227 (
  checkedCons c6_228 ( checkedCons c6_229 ( checkedCons c6_230 ( checkedCons c6_231 (
  checkedCons c6_232 ( checkedCons c6_233 ( checkedCons c6_234 ( checkedCons c6_235 (
  checkedCons c6_236 ( checkedCons c6_237 ( checkedCons c6_238 ( checkedCons c6_239 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_240 : Case6 240 = true := by decide +kernel
  private theorem c6_241 : Case6 241 = true := by decide +kernel
  private theorem c6_242 : Case6 242 = true := by decide +kernel
  private theorem c6_243 : Case6 243 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_244 : Case6 244 = true := by decide +kernel
  private theorem c6_245 : Case6 245 = true := by decide +kernel
  private theorem c6_246 : Case6 246 = true := by decide +kernel
  private theorem c6_247 : Case6 247 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_248 : Case6 248 = true := by decide +kernel
  private theorem c6_249 : Case6 249 = true := by decide +kernel
  private theorem c6_250 : Case6 250 = true := by decide +kernel
  private theorem c6_251 : Case6 251 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_252 : Case6 252 = true := by decide +kernel
  private theorem c6_253 : Case6 253 = true := by decide +kernel
  private theorem c6_254 : Case6 254 = true := by decide +kernel
  private theorem c6_255 : Case6 255 = true := by decide +kernel
end

private theorem part6_15 : CheckedRange Case6 240 16 :=
  checkedCons c6_240 ( checkedCons c6_241 ( checkedCons c6_242 ( checkedCons c6_243 (
  checkedCons c6_244 ( checkedCons c6_245 ( checkedCons c6_246 ( checkedCons c6_247 (
  checkedCons c6_248 ( checkedCons c6_249 ( checkedCons c6_250 ( checkedCons c6_251 (
  checkedCons c6_252 ( checkedCons c6_253 ( checkedCons c6_254 ( checkedCons c6_255 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_256 : Case6 256 = true := by decide +kernel
  private theorem c6_257 : Case6 257 = true := by decide +kernel
  private theorem c6_258 : Case6 258 = true := by decide +kernel
  private theorem c6_259 : Case6 259 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_260 : Case6 260 = true := by decide +kernel
  private theorem c6_261 : Case6 261 = true := by decide +kernel
  private theorem c6_262 : Case6 262 = true := by decide +kernel
  private theorem c6_263 : Case6 263 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_264 : Case6 264 = true := by decide +kernel
  private theorem c6_265 : Case6 265 = true := by decide +kernel
  private theorem c6_266 : Case6 266 = true := by decide +kernel
  private theorem c6_267 : Case6 267 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_268 : Case6 268 = true := by decide +kernel
  private theorem c6_269 : Case6 269 = true := by decide +kernel
  private theorem c6_270 : Case6 270 = true := by decide +kernel
  private theorem c6_271 : Case6 271 = true := by decide +kernel
end

private theorem part6_16 : CheckedRange Case6 256 16 :=
  checkedCons c6_256 ( checkedCons c6_257 ( checkedCons c6_258 ( checkedCons c6_259 (
  checkedCons c6_260 ( checkedCons c6_261 ( checkedCons c6_262 ( checkedCons c6_263 (
  checkedCons c6_264 ( checkedCons c6_265 ( checkedCons c6_266 ( checkedCons c6_267 (
  checkedCons c6_268 ( checkedCons c6_269 ( checkedCons c6_270 ( checkedCons c6_271 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_272 : Case6 272 = true := by decide +kernel
  private theorem c6_273 : Case6 273 = true := by decide +kernel
  private theorem c6_274 : Case6 274 = true := by decide +kernel
  private theorem c6_275 : Case6 275 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_276 : Case6 276 = true := by decide +kernel
  private theorem c6_277 : Case6 277 = true := by decide +kernel
  private theorem c6_278 : Case6 278 = true := by decide +kernel
  private theorem c6_279 : Case6 279 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_280 : Case6 280 = true := by decide +kernel
  private theorem c6_281 : Case6 281 = true := by decide +kernel
  private theorem c6_282 : Case6 282 = true := by decide +kernel
  private theorem c6_283 : Case6 283 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_284 : Case6 284 = true := by decide +kernel
  private theorem c6_285 : Case6 285 = true := by decide +kernel
  private theorem c6_286 : Case6 286 = true := by decide +kernel
  private theorem c6_287 : Case6 287 = true := by decide +kernel
end

private theorem part6_17 : CheckedRange Case6 272 16 :=
  checkedCons c6_272 ( checkedCons c6_273 ( checkedCons c6_274 ( checkedCons c6_275 (
  checkedCons c6_276 ( checkedCons c6_277 ( checkedCons c6_278 ( checkedCons c6_279 (
  checkedCons c6_280 ( checkedCons c6_281 ( checkedCons c6_282 ( checkedCons c6_283 (
  checkedCons c6_284 ( checkedCons c6_285 ( checkedCons c6_286 ( checkedCons c6_287 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_288 : Case6 288 = true := by decide +kernel
  private theorem c6_289 : Case6 289 = true := by decide +kernel
  private theorem c6_290 : Case6 290 = true := by decide +kernel
  private theorem c6_291 : Case6 291 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_292 : Case6 292 = true := by decide +kernel
  private theorem c6_293 : Case6 293 = true := by decide +kernel
  private theorem c6_294 : Case6 294 = true := by decide +kernel
  private theorem c6_295 : Case6 295 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_296 : Case6 296 = true := by decide +kernel
  private theorem c6_297 : Case6 297 = true := by decide +kernel
  private theorem c6_298 : Case6 298 = true := by decide +kernel
  private theorem c6_299 : Case6 299 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_300 : Case6 300 = true := by decide +kernel
  private theorem c6_301 : Case6 301 = true := by decide +kernel
  private theorem c6_302 : Case6 302 = true := by decide +kernel
  private theorem c6_303 : Case6 303 = true := by decide +kernel
end

private theorem part6_18 : CheckedRange Case6 288 16 :=
  checkedCons c6_288 ( checkedCons c6_289 ( checkedCons c6_290 ( checkedCons c6_291 (
  checkedCons c6_292 ( checkedCons c6_293 ( checkedCons c6_294 ( checkedCons c6_295 (
  checkedCons c6_296 ( checkedCons c6_297 ( checkedCons c6_298 ( checkedCons c6_299 (
  checkedCons c6_300 ( checkedCons c6_301 ( checkedCons c6_302 ( checkedCons c6_303 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_304 : Case6 304 = true := by decide +kernel
  private theorem c6_305 : Case6 305 = true := by decide +kernel
  private theorem c6_306 : Case6 306 = true := by decide +kernel
  private theorem c6_307 : Case6 307 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_308 : Case6 308 = true := by decide +kernel
  private theorem c6_309 : Case6 309 = true := by decide +kernel
  private theorem c6_310 : Case6 310 = true := by decide +kernel
  private theorem c6_311 : Case6 311 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_312 : Case6 312 = true := by decide +kernel
  private theorem c6_313 : Case6 313 = true := by decide +kernel
  private theorem c6_314 : Case6 314 = true := by decide +kernel
  private theorem c6_315 : Case6 315 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_316 : Case6 316 = true := by decide +kernel
  private theorem c6_317 : Case6 317 = true := by decide +kernel
  private theorem c6_318 : Case6 318 = true := by decide +kernel
  private theorem c6_319 : Case6 319 = true := by decide +kernel
end

private theorem part6_19 : CheckedRange Case6 304 16 :=
  checkedCons c6_304 ( checkedCons c6_305 ( checkedCons c6_306 ( checkedCons c6_307 (
  checkedCons c6_308 ( checkedCons c6_309 ( checkedCons c6_310 ( checkedCons c6_311 (
  checkedCons c6_312 ( checkedCons c6_313 ( checkedCons c6_314 ( checkedCons c6_315 (
  checkedCons c6_316 ( checkedCons c6_317 ( checkedCons c6_318 ( checkedCons c6_319 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_320 : Case6 320 = true := by decide +kernel
  private theorem c6_321 : Case6 321 = true := by decide +kernel
  private theorem c6_322 : Case6 322 = true := by decide +kernel
  private theorem c6_323 : Case6 323 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_324 : Case6 324 = true := by decide +kernel
  private theorem c6_325 : Case6 325 = true := by decide +kernel
  private theorem c6_326 : Case6 326 = true := by decide +kernel
  private theorem c6_327 : Case6 327 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_328 : Case6 328 = true := by decide +kernel
  private theorem c6_329 : Case6 329 = true := by decide +kernel
  private theorem c6_330 : Case6 330 = true := by decide +kernel
  private theorem c6_331 : Case6 331 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_332 : Case6 332 = true := by decide +kernel
  private theorem c6_333 : Case6 333 = true := by decide +kernel
  private theorem c6_334 : Case6 334 = true := by decide +kernel
  private theorem c6_335 : Case6 335 = true := by decide +kernel
end

private theorem part6_20 : CheckedRange Case6 320 16 :=
  checkedCons c6_320 ( checkedCons c6_321 ( checkedCons c6_322 ( checkedCons c6_323 (
  checkedCons c6_324 ( checkedCons c6_325 ( checkedCons c6_326 ( checkedCons c6_327 (
  checkedCons c6_328 ( checkedCons c6_329 ( checkedCons c6_330 ( checkedCons c6_331 (
  checkedCons c6_332 ( checkedCons c6_333 ( checkedCons c6_334 ( checkedCons c6_335 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_336 : Case6 336 = true := by decide +kernel
  private theorem c6_337 : Case6 337 = true := by decide +kernel
  private theorem c6_338 : Case6 338 = true := by decide +kernel
  private theorem c6_339 : Case6 339 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_340 : Case6 340 = true := by decide +kernel
  private theorem c6_341 : Case6 341 = true := by decide +kernel
  private theorem c6_342 : Case6 342 = true := by decide +kernel
  private theorem c6_343 : Case6 343 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_344 : Case6 344 = true := by decide +kernel
  private theorem c6_345 : Case6 345 = true := by decide +kernel
  private theorem c6_346 : Case6 346 = true := by decide +kernel
  private theorem c6_347 : Case6 347 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_348 : Case6 348 = true := by decide +kernel
  private theorem c6_349 : Case6 349 = true := by decide +kernel
  private theorem c6_350 : Case6 350 = true := by decide +kernel
  private theorem c6_351 : Case6 351 = true := by decide +kernel
end

private theorem part6_21 : CheckedRange Case6 336 16 :=
  checkedCons c6_336 ( checkedCons c6_337 ( checkedCons c6_338 ( checkedCons c6_339 (
  checkedCons c6_340 ( checkedCons c6_341 ( checkedCons c6_342 ( checkedCons c6_343 (
  checkedCons c6_344 ( checkedCons c6_345 ( checkedCons c6_346 ( checkedCons c6_347 (
  checkedCons c6_348 ( checkedCons c6_349 ( checkedCons c6_350 ( checkedCons c6_351 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_352 : Case6 352 = true := by decide +kernel
  private theorem c6_353 : Case6 353 = true := by decide +kernel
  private theorem c6_354 : Case6 354 = true := by decide +kernel
  private theorem c6_355 : Case6 355 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_356 : Case6 356 = true := by decide +kernel
  private theorem c6_357 : Case6 357 = true := by decide +kernel
  private theorem c6_358 : Case6 358 = true := by decide +kernel
  private theorem c6_359 : Case6 359 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_360 : Case6 360 = true := by decide +kernel
  private theorem c6_361 : Case6 361 = true := by decide +kernel
  private theorem c6_362 : Case6 362 = true := by decide +kernel
  private theorem c6_363 : Case6 363 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_364 : Case6 364 = true := by decide +kernel
  private theorem c6_365 : Case6 365 = true := by decide +kernel
  private theorem c6_366 : Case6 366 = true := by decide +kernel
  private theorem c6_367 : Case6 367 = true := by decide +kernel
end

private theorem part6_22 : CheckedRange Case6 352 16 :=
  checkedCons c6_352 ( checkedCons c6_353 ( checkedCons c6_354 ( checkedCons c6_355 (
  checkedCons c6_356 ( checkedCons c6_357 ( checkedCons c6_358 ( checkedCons c6_359 (
  checkedCons c6_360 ( checkedCons c6_361 ( checkedCons c6_362 ( checkedCons c6_363 (
  checkedCons c6_364 ( checkedCons c6_365 ( checkedCons c6_366 ( checkedCons c6_367 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_368 : Case6 368 = true := by decide +kernel
  private theorem c6_369 : Case6 369 = true := by decide +kernel
  private theorem c6_370 : Case6 370 = true := by decide +kernel
  private theorem c6_371 : Case6 371 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_372 : Case6 372 = true := by decide +kernel
  private theorem c6_373 : Case6 373 = true := by decide +kernel
  private theorem c6_374 : Case6 374 = true := by decide +kernel
  private theorem c6_375 : Case6 375 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_376 : Case6 376 = true := by decide +kernel
  private theorem c6_377 : Case6 377 = true := by decide +kernel
  private theorem c6_378 : Case6 378 = true := by decide +kernel
  private theorem c6_379 : Case6 379 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_380 : Case6 380 = true := by decide +kernel
  private theorem c6_381 : Case6 381 = true := by decide +kernel
  private theorem c6_382 : Case6 382 = true := by decide +kernel
  private theorem c6_383 : Case6 383 = true := by decide +kernel
end

private theorem part6_23 : CheckedRange Case6 368 16 :=
  checkedCons c6_368 ( checkedCons c6_369 ( checkedCons c6_370 ( checkedCons c6_371 (
  checkedCons c6_372 ( checkedCons c6_373 ( checkedCons c6_374 ( checkedCons c6_375 (
  checkedCons c6_376 ( checkedCons c6_377 ( checkedCons c6_378 ( checkedCons c6_379 (
  checkedCons c6_380 ( checkedCons c6_381 ( checkedCons c6_382 ( checkedCons c6_383 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_384 : Case6 384 = true := by decide +kernel
  private theorem c6_385 : Case6 385 = true := by decide +kernel
  private theorem c6_386 : Case6 386 = true := by decide +kernel
  private theorem c6_387 : Case6 387 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_388 : Case6 388 = true := by decide +kernel
  private theorem c6_389 : Case6 389 = true := by decide +kernel
  private theorem c6_390 : Case6 390 = true := by decide +kernel
  private theorem c6_391 : Case6 391 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_392 : Case6 392 = true := by decide +kernel
  private theorem c6_393 : Case6 393 = true := by decide +kernel
  private theorem c6_394 : Case6 394 = true := by decide +kernel
  private theorem c6_395 : Case6 395 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_396 : Case6 396 = true := by decide +kernel
  private theorem c6_397 : Case6 397 = true := by decide +kernel
  private theorem c6_398 : Case6 398 = true := by decide +kernel
  private theorem c6_399 : Case6 399 = true := by decide +kernel
end

private theorem part6_24 : CheckedRange Case6 384 16 :=
  checkedCons c6_384 ( checkedCons c6_385 ( checkedCons c6_386 ( checkedCons c6_387 (
  checkedCons c6_388 ( checkedCons c6_389 ( checkedCons c6_390 ( checkedCons c6_391 (
  checkedCons c6_392 ( checkedCons c6_393 ( checkedCons c6_394 ( checkedCons c6_395 (
  checkedCons c6_396 ( checkedCons c6_397 ( checkedCons c6_398 ( checkedCons c6_399 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_400 : Case6 400 = true := by decide +kernel
  private theorem c6_401 : Case6 401 = true := by decide +kernel
  private theorem c6_402 : Case6 402 = true := by decide +kernel
  private theorem c6_403 : Case6 403 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_404 : Case6 404 = true := by decide +kernel
  private theorem c6_405 : Case6 405 = true := by decide +kernel
  private theorem c6_406 : Case6 406 = true := by decide +kernel
  private theorem c6_407 : Case6 407 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_408 : Case6 408 = true := by decide +kernel
  private theorem c6_409 : Case6 409 = true := by decide +kernel
  private theorem c6_410 : Case6 410 = true := by decide +kernel
  private theorem c6_411 : Case6 411 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_412 : Case6 412 = true := by decide +kernel
  private theorem c6_413 : Case6 413 = true := by decide +kernel
  private theorem c6_414 : Case6 414 = true := by decide +kernel
  private theorem c6_415 : Case6 415 = true := by decide +kernel
end

private theorem part6_25 : CheckedRange Case6 400 16 :=
  checkedCons c6_400 ( checkedCons c6_401 ( checkedCons c6_402 ( checkedCons c6_403 (
  checkedCons c6_404 ( checkedCons c6_405 ( checkedCons c6_406 ( checkedCons c6_407 (
  checkedCons c6_408 ( checkedCons c6_409 ( checkedCons c6_410 ( checkedCons c6_411 (
  checkedCons c6_412 ( checkedCons c6_413 ( checkedCons c6_414 ( checkedCons c6_415 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_416 : Case6 416 = true := by decide +kernel
  private theorem c6_417 : Case6 417 = true := by decide +kernel
  private theorem c6_418 : Case6 418 = true := by decide +kernel
  private theorem c6_419 : Case6 419 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_420 : Case6 420 = true := by decide +kernel
  private theorem c6_421 : Case6 421 = true := by decide +kernel
  private theorem c6_422 : Case6 422 = true := by decide +kernel
  private theorem c6_423 : Case6 423 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_424 : Case6 424 = true := by decide +kernel
  private theorem c6_425 : Case6 425 = true := by decide +kernel
  private theorem c6_426 : Case6 426 = true := by decide +kernel
  private theorem c6_427 : Case6 427 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_428 : Case6 428 = true := by decide +kernel
  private theorem c6_429 : Case6 429 = true := by decide +kernel
  private theorem c6_430 : Case6 430 = true := by decide +kernel
  private theorem c6_431 : Case6 431 = true := by decide +kernel
end

private theorem part6_26 : CheckedRange Case6 416 16 :=
  checkedCons c6_416 ( checkedCons c6_417 ( checkedCons c6_418 ( checkedCons c6_419 (
  checkedCons c6_420 ( checkedCons c6_421 ( checkedCons c6_422 ( checkedCons c6_423 (
  checkedCons c6_424 ( checkedCons c6_425 ( checkedCons c6_426 ( checkedCons c6_427 (
  checkedCons c6_428 ( checkedCons c6_429 ( checkedCons c6_430 ( checkedCons c6_431 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_432 : Case6 432 = true := by decide +kernel
  private theorem c6_433 : Case6 433 = true := by decide +kernel
  private theorem c6_434 : Case6 434 = true := by decide +kernel
  private theorem c6_435 : Case6 435 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_436 : Case6 436 = true := by decide +kernel
  private theorem c6_437 : Case6 437 = true := by decide +kernel
  private theorem c6_438 : Case6 438 = true := by decide +kernel
  private theorem c6_439 : Case6 439 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_440 : Case6 440 = true := by decide +kernel
  private theorem c6_441 : Case6 441 = true := by decide +kernel
  private theorem c6_442 : Case6 442 = true := by decide +kernel
  private theorem c6_443 : Case6 443 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_444 : Case6 444 = true := by decide +kernel
  private theorem c6_445 : Case6 445 = true := by decide +kernel
  private theorem c6_446 : Case6 446 = true := by decide +kernel
  private theorem c6_447 : Case6 447 = true := by decide +kernel
end

private theorem part6_27 : CheckedRange Case6 432 16 :=
  checkedCons c6_432 ( checkedCons c6_433 ( checkedCons c6_434 ( checkedCons c6_435 (
  checkedCons c6_436 ( checkedCons c6_437 ( checkedCons c6_438 ( checkedCons c6_439 (
  checkedCons c6_440 ( checkedCons c6_441 ( checkedCons c6_442 ( checkedCons c6_443 (
  checkedCons c6_444 ( checkedCons c6_445 ( checkedCons c6_446 ( checkedCons c6_447 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_448 : Case6 448 = true := by decide +kernel
  private theorem c6_449 : Case6 449 = true := by decide +kernel
  private theorem c6_450 : Case6 450 = true := by decide +kernel
  private theorem c6_451 : Case6 451 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_452 : Case6 452 = true := by decide +kernel
  private theorem c6_453 : Case6 453 = true := by decide +kernel
  private theorem c6_454 : Case6 454 = true := by decide +kernel
  private theorem c6_455 : Case6 455 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_456 : Case6 456 = true := by decide +kernel
  private theorem c6_457 : Case6 457 = true := by decide +kernel
  private theorem c6_458 : Case6 458 = true := by decide +kernel
  private theorem c6_459 : Case6 459 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_460 : Case6 460 = true := by decide +kernel
  private theorem c6_461 : Case6 461 = true := by decide +kernel
  private theorem c6_462 : Case6 462 = true := by decide +kernel
  private theorem c6_463 : Case6 463 = true := by decide +kernel
end

private theorem part6_28 : CheckedRange Case6 448 16 :=
  checkedCons c6_448 ( checkedCons c6_449 ( checkedCons c6_450 ( checkedCons c6_451 (
  checkedCons c6_452 ( checkedCons c6_453 ( checkedCons c6_454 ( checkedCons c6_455 (
  checkedCons c6_456 ( checkedCons c6_457 ( checkedCons c6_458 ( checkedCons c6_459 (
  checkedCons c6_460 ( checkedCons c6_461 ( checkedCons c6_462 ( checkedCons c6_463 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_464 : Case6 464 = true := by decide +kernel
  private theorem c6_465 : Case6 465 = true := by decide +kernel
  private theorem c6_466 : Case6 466 = true := by decide +kernel
  private theorem c6_467 : Case6 467 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_468 : Case6 468 = true := by decide +kernel
  private theorem c6_469 : Case6 469 = true := by decide +kernel
  private theorem c6_470 : Case6 470 = true := by decide +kernel
  private theorem c6_471 : Case6 471 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_472 : Case6 472 = true := by decide +kernel
  private theorem c6_473 : Case6 473 = true := by decide +kernel
  private theorem c6_474 : Case6 474 = true := by decide +kernel
  private theorem c6_475 : Case6 475 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_476 : Case6 476 = true := by decide +kernel
  private theorem c6_477 : Case6 477 = true := by decide +kernel
  private theorem c6_478 : Case6 478 = true := by decide +kernel
  private theorem c6_479 : Case6 479 = true := by decide +kernel
end

private theorem part6_29 : CheckedRange Case6 464 16 :=
  checkedCons c6_464 ( checkedCons c6_465 ( checkedCons c6_466 ( checkedCons c6_467 (
  checkedCons c6_468 ( checkedCons c6_469 ( checkedCons c6_470 ( checkedCons c6_471 (
  checkedCons c6_472 ( checkedCons c6_473 ( checkedCons c6_474 ( checkedCons c6_475 (
  checkedCons c6_476 ( checkedCons c6_477 ( checkedCons c6_478 ( checkedCons c6_479 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_480 : Case6 480 = true := by decide +kernel
  private theorem c6_481 : Case6 481 = true := by decide +kernel
  private theorem c6_482 : Case6 482 = true := by decide +kernel
  private theorem c6_483 : Case6 483 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_484 : Case6 484 = true := by decide +kernel
  private theorem c6_485 : Case6 485 = true := by decide +kernel
  private theorem c6_486 : Case6 486 = true := by decide +kernel
  private theorem c6_487 : Case6 487 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_488 : Case6 488 = true := by decide +kernel
  private theorem c6_489 : Case6 489 = true := by decide +kernel
  private theorem c6_490 : Case6 490 = true := by decide +kernel
  private theorem c6_491 : Case6 491 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_492 : Case6 492 = true := by decide +kernel
  private theorem c6_493 : Case6 493 = true := by decide +kernel
  private theorem c6_494 : Case6 494 = true := by decide +kernel
  private theorem c6_495 : Case6 495 = true := by decide +kernel
end

private theorem part6_30 : CheckedRange Case6 480 16 :=
  checkedCons c6_480 ( checkedCons c6_481 ( checkedCons c6_482 ( checkedCons c6_483 (
  checkedCons c6_484 ( checkedCons c6_485 ( checkedCons c6_486 ( checkedCons c6_487 (
  checkedCons c6_488 ( checkedCons c6_489 ( checkedCons c6_490 ( checkedCons c6_491 (
  checkedCons c6_492 ( checkedCons c6_493 ( checkedCons c6_494 ( checkedCons c6_495 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_496 : Case6 496 = true := by decide +kernel
  private theorem c6_497 : Case6 497 = true := by decide +kernel
  private theorem c6_498 : Case6 498 = true := by decide +kernel
  private theorem c6_499 : Case6 499 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_500 : Case6 500 = true := by decide +kernel
  private theorem c6_501 : Case6 501 = true := by decide +kernel
  private theorem c6_502 : Case6 502 = true := by decide +kernel
  private theorem c6_503 : Case6 503 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c6_504 : Case6 504 = true := by decide +kernel
  private theorem c6_505 : Case6 505 = true := by decide +kernel
  private theorem c6_506 : Case6 506 = true := by decide +kernel
end

private theorem part6_31 : CheckedRange Case6 496 11 :=
  checkedCons c6_496 ( checkedCons c6_497 ( checkedCons c6_498 ( checkedCons c6_499 (
  checkedCons c6_500 ( checkedCons c6_501 ( checkedCons c6_502 ( checkedCons c6_503 (
  checkedCons c6_504 ( checkedCons c6_505 ( checkedCons c6_506 (
  checkedNil)))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem cases6 : CheckedRange Case6 0 507 :=
  checkedAppend part6_0 ( checkedAppend part6_1 ( checkedAppend part6_2 ( checkedAppend part6_3 (
  checkedAppend part6_4 ( checkedAppend part6_5 ( checkedAppend part6_6 ( checkedAppend part6_7 (
  checkedAppend part6_8 ( checkedAppend part6_9 ( checkedAppend part6_10 ( checkedAppend part6_11 (
  checkedAppend part6_12 ( checkedAppend part6_13 ( checkedAppend part6_14 ( checkedAppend part6_15 (
  checkedAppend part6_16 ( checkedAppend part6_17 ( checkedAppend part6_18 ( checkedAppend part6_19 (
  checkedAppend part6_20 ( checkedAppend part6_21 ( checkedAppend part6_22 ( checkedAppend part6_23 (
  checkedAppend part6_24 ( checkedAppend part6_25 ( checkedAppend part6_26 ( checkedAppend part6_27 (
  checkedAppend part6_28 ( checkedAppend part6_29 ( checkedAppend part6_30 ( checkedAppend part6_31 (
  checkedNil))))))))))))))))))))))))))))))))

theorem compactRow6 : RowCheck 6 :=
  rowOfPackedChecks tree6 6 507 counts6 lossGroups groups_flatten groups_sorted data6 cases6 gain6

/-- Packed gain keys for row 7. -/
private def tree7 : LookupTree := packedTree 6 [
  ⟨98494249, 15, 17, 0xb1b4aeb2a0490b6a85f7e951087482d4a3c9cd793aa20e19b320f182ac6ccfa⟩,
  ⟨98998951, 16, 17, 0x1d73a2afc0ab0a20e83f484f643e44e5b171fc8dae427a4c4dd1d9036726f1e81139⟩,
  ⟨99536255, 15, 17, 0x70309690ac3f07a71ee245cd88fdbf6cc10d746ec8a82013a880158b2e83611⟩,
  ⟨99948838, 16, 18, 0x11206cb903b40083d204341016097ec5dcb0305668593901c37bb33460185308c45072b⟩,
  ⟨100448796, 15, 17, 0x12b035c7cc5a0928326778813e0d16122e0064420482e6c2950ac8c9ab7a316e⟩,
  ⟨100935988, 16, 18, 0x3a90497b64134c8fdb3c9cc052f8fc50ef7307c10981a0920c5f43020bda7df0b1186ce3⟩,
  ⟨101667185, 16, 17, 0x1bb22a0803e44082f118880cb16e8a11f125600cd98a7c56d0c72d8bfff495165c17⟩,
  ⟨102122639, 16, 17, 0x17360d84405ae4ade47e689d44c70c57685fa659afc86ba91ea08122dc7b7aa00acc⟩,
  ⟨102703609, 15, 17, 0x1c64e09a6d5bd071e1fe34182a7b89041ea0434202c25fb2ee59407524806395⟩,
  ⟨103092286, 16, 18, 0x28838361100c1049b003458ab090305483c6077f62b3a3b5fd22e1327b03ae7132e965f7⟩,
  ⟨103771108, 16, 18, 0x558c7211046d47e260e3e1203466cf96d0c6e650aa3523f6c84d4b97bc0969253b1240f⟩,
  ⟨104696303, 16, 18, 0xb1180558011cc59ca21dd245620b9f11c0c168f0baad23f6d29e600cb00da9126c0066b⟩,
  ⟨105221077, 15, 17, 0x9c54b962874817eb13edc4623b01f7ffe84f4ac13e361126da9234466cc3ae7⟩,
  ⟨105687190, 16, 18, 0x41bcb7812b01504d304058847402d9cd21bc21280b5b08c44223812a4816fc0cd9883b8⟩,
  ⟨106267760, 16, 18, 0x1b7a8ade8a027c082f00b5cca230345951953323d720c00cb2d2390d84504d30ad00032c⟩,
  ⟨107092793, 16, 18, 0xc5c97ef80bad122e109e9f2b132799467544b67853ca395acafd21771099de1c84411b5⟩,
  ⟨107877938, 15, 17, 0xcd990770a5cab906088e0c31c2d0c450922b5d1fb613d247667d09ca94a3b36⟩,
  ⟨108425600, 16, 17, 0x246fa65803b7c1853709f564b07408a9f5041ec1cae09a6101669f19c83c4ea24c51⟩,
  ⟨108955972, 16, 18, 0x8b8e8c9ec00c380d160b9b0590838771072b2d8941f041b38c2b3719290baada5bbc37bb⟩,
  ⟨109784726, 16, 18, 0x1ce8810240558c7e2608e54f7a212b00451b54656e9f420a60cefd073a8d2890d8442504⟩,
  ⟨110438978, 15, 18, 0x83d7bfe8074c23f6c68d6197e80c1509d445c752dc7b26a0040587ac133f1dadac⟩,
  ⟨111295065, 16, 18, 0x387712d750d84459ca20ee0082f0acdf03500cd9883c60daac5cb121d20083d361983611⟩,
  ⟨111911966, 16, 18, 0x41cacccfa281247b894a4edb5dd65a0e47620d845da4f1ce88c74249958b5fe0ee083161⟩,
  ⟨112938239, 16, 19, 0x2331049c748e93007e0081e2163b426da81f0400ab0046d44086dbf01206ae126c038ee84ac0⟩,
  ⟨113833918, 15, 18, 0x4d8e23f6c10169042027510305483c6388c5174f28838435d41b54231119234083d⟩,
  ⟨114428497, 16, 18, 0x7c88082f3760ad08f0deec61a5097ec1016136d40c1521dd0239523f6d2d750d8442e6c⟩,
  ⟨115011974, 16, 18, 0xcdad838e8126c0012e48b85518d19d510de420f18082f9d1b807e71ce883e902dc79bd50⟩,
  ⟨115951007, 16, 18, 0x41cac27510703129e6d4ae99e6a31698055828839a4bd237240c151027c0d160917011b5⟩,
  ⟨116732446, 15, 17, 0x1495d6c4b072b9d72726a9cad687a19170b27b075ce5759fb474134dc7f29e55⟩,
  ⟨117642466, 16, 19, 0xa21c0cae204688361106d7208c445d568361114a245960808120b71e1c47e21dd047ed8a20e⟩,
  ⟨118468738, 16, 18, 0x3bdcc108a0961cd04e0d214add86484635b28efa0cc6208c440b5b13ee840214134d6386⟩,
  ⟨119460379, 16, 17, 0x59c716ba6c4084d4b4a7a20ee2356487a1b2fbbf748f64596b00b7e3b75cb9628748⟩,
  ⟨120282988, 15, 18, 0x32c020bcccfa46f488fdb1fe365adb0d84636f8396c436118cd5ca20e23f6cb71e⟩,
  ⟨121285217, 16, 18, 0x5465529ec7e8682eb4747423b050d844d11a0d84504d31a1c04568a237922e1327b03611⟩,
  ⟨122377023, 16, 18, 0xd8444d8eb6448dd2e0deed4a884346c68d62658036111672883b800ef332fa2dcb0935c⟩,
  ⟨123266818, 16, 18, 0x30542751171d42623243ec038f21d205a949d1b810161ce88102424e25e0e50b9b083c6⟩,
  ⟨123820364, 15, 19, 0x23f6ea63f916c41058a03458a8cac0cd506c228e9a8711f836113dff41443819b33f127⟩,
  ⟨125664076, 16, 18, 0xcd99f8fe49959d1d00fa42746e1ce8810242dc785759281244ac0355d083c62dc786386⟩,
  ⟨126649600, 16, 18, 0x3054ab0923f6d2d750d844e5b1f5588cf7108c4436b90d844ddbe6e41c879e020f514e9⟩,
  ⟨127521564, 16, 18, 0x20f18b71e3de884ac07d150ef7363e6a4c23267787211046d4810d0d846d2390b9b03611⟩,
  ⟨128460659, 15, 19, 0x7030836a84f2b00658be0d00417807e7373283169853b30b745ac634262b424d8185fc⟩,
  ⟨129529246, 16, 18, 0x41cac4a6a52a23c9780d8444db51f0dc3ae785f583611136d4b71e6f540361196b6db95d⟩,
  ⟨130955342, 16, 19, 0x6582bc185d5688fdb20daa08c4585bb1995d098a2133603f130a20ecbcce1529424d81240f⟩,
  ⟨132206581, 16, 18, 0x2dc78e23f54654ef73a1009a08b0d84416fc0dae4b71e172c5c51c4134c10161443aa726⟩,
  ⟨133253264, 15, 19, 0x767189170bd58f0cbf423f6c5d56f10c620e5601d31159d42be16f0824134d069a12982⟩,
  ⟨135268668, 16, 18, 0xd844e56b7bfe884741ee24996023f6c8774288396d430d84459ca20ee3084a3551c8fdb⟩,
  ⟨136199007, 16, 19, 0x4fae60b9b0a5441adac33912c212872d8e170b488860558c667d00d1616e3ccdad841e32746e⟩,
  ⟨138028438, 16, 18, 0x77150a8301ce881024b3bd083c648b85518d733591d2641cad6d430d8471ca90d844dd82⟩,
  ⟨139813556, 15, 19, 0xe2cb48e930e25d062e45827c1b08c143804ea23bdcdbefc8f7a247e288ca182ce503611⟩,
  ⟨141263525, 16, 18, 0x4eb90082fcba1fdde525ed904d323f6d6386453a40c1520f182e6c9a1640c1520f18b71e⟩,
  ⟨142464003, 16, 19, 0x94c42e9c59b5b08fdb0e0447e0dcb9061e0ae521d852a2190a400558ddb8c19d52969392034⟩,
  ⟨144581092, 16, 19, 0x448a378e9993500cc620fc4cf25e01b0884db516e3ddf79411888032c1c47e8789003f3b52ba⟩,
  ⟨146698856, 15, 20, 0x43b8908fdb151959d6a84fe9d087741e9072011f1072b16d431b95d165f70336619e6a252bd⟩,
  ⟨149114227, 16, 19, 0x4fae61869441e30b71e37aa046f09aaec0e5b12951091588d2620e25d2bd560cd98591976592⟩,
  ⟨151192052, 16, 20, 0x73a2010240b71e326a0010162f8340e5b126d09122e143b8908fdb10e778c831389571b95d1995d⟩,
  ⟨153659115, 16, 20, 0xcf051010162f83402e6c882b80ef730361143b8900c15083c63e5c008fdb389570b2322746e03611⟩,
  ⟨156450627, 15, 20, 0x30b761662414a8820f51b670a165f70cc8f7a422104d33084a352ba122e1023114a853113cf⟩,
  ⟨159390815, 16, 20, 0x24108033663f1270fffd7dbdd0e56b2746e4719aa3072578c54759b104d30e3f92245102e6c2f834⟩,
  ⟨162983274, 16, 20, 0x7a422083c60b71e747d403611326a0114e908fdb593c27cb736fcbc603ab0ef738b12403611059ca⟩,
  ⟨167190507, 16, 20, 0x47daf48c9714a885d2399d6a8f03f900c15083c60b71e336b62f8344759b114e9326a047d822f834⟩,
  ⟨171878315, 15, 20, 0x2746e4719a85b677cb73defda0b2321072b16d434f1247dbdd352bac7dce4759b32e871995d⟩,
  ⟨177207497, 16, 21, 0x1a95d0be0d2d41fc0361121dc491b5b06109402e6c17c1a162a1011fb66e6084d04b80d845e07f25ee45⟩,
  ⟨183459860, 16, 21, 0xbce5e9584348eb3643b89047eddc33886a574defda7f9d092934c64d40defda51e0ad29226214cad0067⟩,
  ⟨195287909, 16, 24, 0x25aeeeb47b511026da2901a84e01e430775e0d00670326a022884e0352ba213d5404719a2ff7180882b8205084055e6a⟩
]

/-- Seven three-bit counts per case, ordered as in bucketCountCases. -/
private def counts7 : ℕ := 0x188004440102204011100088001340025a0082d020168800b40041a0090d020868804340201a0480d104068200344801a4000d000a48021240809220049001148024a40825220129008148120a44105208029120149000a40061200a0902104880824022120490910484820424482124010900c048140244201208809124049020241801228009001228025140828a20145008228121144108a08045120229001140064a00a25021128808940224a04925104928204944824a4012500c128140944204a08825124128300940080a00b0502182880c140240a04a05105028208144840a01905028828844141120a02005001a08029040848220241008a0812504412820814100c208141040084200b2102190880c840244204a21105108064840180204401009808001420026100830820184800c20042100910820884804420202104810904084200424802140010800a6402132080992004c801164024b2082592012c808164120b2410590802c920165000b20061900a0c82106480832022190490c90486420432482194010c80c06414032420190880c924064300320049100948820a44805220209104848904244201224809140048801944028a20845120228808944124a24125108128920944060a20a05121028844144010220161104308901844048220941120a08841044064220a21100344805224109124048901144824a24825121028901844828224010920164904324901924048920944900c0480220402d02002a000850020280801400046000930020980804c00206004830104180200c0480600031000508010840404200111002488082440102200181002808000930012980414c100a6004130090982084c04026000cb0014580422c101160044b0092580182c00206002c30086180120c001a4002920084900114800214002ca000888
private def Case7 := caseAt tree7 7 lossGroups counts7

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem data7 : bucketCountCases lossGroups 7 (lossCap 7) =
    vectorTable lossGroups.length 259 counts7 := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem gain7 : checkAbsent (fun x => ! tree7.has (396518514-x)) gains 7
    (396518514 - (losses.take 7).sum) 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_0 : Case7 0 = true := by decide +kernel
  private theorem c7_1 : Case7 1 = true := by decide +kernel
  private theorem c7_2 : Case7 2 = true := by decide +kernel
  private theorem c7_3 : Case7 3 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_4 : Case7 4 = true := by decide +kernel
  private theorem c7_5 : Case7 5 = true := by decide +kernel
  private theorem c7_6 : Case7 6 = true := by decide +kernel
  private theorem c7_7 : Case7 7 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_8 : Case7 8 = true := by decide +kernel
  private theorem c7_9 : Case7 9 = true := by decide +kernel
  private theorem c7_10 : Case7 10 = true := by decide +kernel
  private theorem c7_11 : Case7 11 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_12 : Case7 12 = true := by decide +kernel
  private theorem c7_13 : Case7 13 = true := by decide +kernel
  private theorem c7_14 : Case7 14 = true := by decide +kernel
  private theorem c7_15 : Case7 15 = true := by decide +kernel
end

private theorem part7_0 : CheckedRange Case7 0 16 :=
  checkedCons c7_0 ( checkedCons c7_1 ( checkedCons c7_2 ( checkedCons c7_3 (
  checkedCons c7_4 ( checkedCons c7_5 ( checkedCons c7_6 ( checkedCons c7_7 (
  checkedCons c7_8 ( checkedCons c7_9 ( checkedCons c7_10 ( checkedCons c7_11 (
  checkedCons c7_12 ( checkedCons c7_13 ( checkedCons c7_14 ( checkedCons c7_15 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_16 : Case7 16 = true := by decide +kernel
  private theorem c7_17 : Case7 17 = true := by decide +kernel
  private theorem c7_18 : Case7 18 = true := by decide +kernel
  private theorem c7_19 : Case7 19 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_20 : Case7 20 = true := by decide +kernel
  private theorem c7_21 : Case7 21 = true := by decide +kernel
  private theorem c7_22 : Case7 22 = true := by decide +kernel
  private theorem c7_23 : Case7 23 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_24 : Case7 24 = true := by decide +kernel
  private theorem c7_25 : Case7 25 = true := by decide +kernel
  private theorem c7_26 : Case7 26 = true := by decide +kernel
  private theorem c7_27 : Case7 27 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_28 : Case7 28 = true := by decide +kernel
  private theorem c7_29 : Case7 29 = true := by decide +kernel
  private theorem c7_30 : Case7 30 = true := by decide +kernel
  private theorem c7_31 : Case7 31 = true := by decide +kernel
end

private theorem part7_1 : CheckedRange Case7 16 16 :=
  checkedCons c7_16 ( checkedCons c7_17 ( checkedCons c7_18 ( checkedCons c7_19 (
  checkedCons c7_20 ( checkedCons c7_21 ( checkedCons c7_22 ( checkedCons c7_23 (
  checkedCons c7_24 ( checkedCons c7_25 ( checkedCons c7_26 ( checkedCons c7_27 (
  checkedCons c7_28 ( checkedCons c7_29 ( checkedCons c7_30 ( checkedCons c7_31 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_32 : Case7 32 = true := by decide +kernel
  private theorem c7_33 : Case7 33 = true := by decide +kernel
  private theorem c7_34 : Case7 34 = true := by decide +kernel
  private theorem c7_35 : Case7 35 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_36 : Case7 36 = true := by decide +kernel
  private theorem c7_37 : Case7 37 = true := by decide +kernel
  private theorem c7_38 : Case7 38 = true := by decide +kernel
  private theorem c7_39 : Case7 39 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_40 : Case7 40 = true := by decide +kernel
  private theorem c7_41 : Case7 41 = true := by decide +kernel
  private theorem c7_42 : Case7 42 = true := by decide +kernel
  private theorem c7_43 : Case7 43 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_44 : Case7 44 = true := by decide +kernel
  private theorem c7_45 : Case7 45 = true := by decide +kernel
  private theorem c7_46 : Case7 46 = true := by decide +kernel
  private theorem c7_47 : Case7 47 = true := by decide +kernel
end

private theorem part7_2 : CheckedRange Case7 32 16 :=
  checkedCons c7_32 ( checkedCons c7_33 ( checkedCons c7_34 ( checkedCons c7_35 (
  checkedCons c7_36 ( checkedCons c7_37 ( checkedCons c7_38 ( checkedCons c7_39 (
  checkedCons c7_40 ( checkedCons c7_41 ( checkedCons c7_42 ( checkedCons c7_43 (
  checkedCons c7_44 ( checkedCons c7_45 ( checkedCons c7_46 ( checkedCons c7_47 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_48 : Case7 48 = true := by decide +kernel
  private theorem c7_49 : Case7 49 = true := by decide +kernel
  private theorem c7_50 : Case7 50 = true := by decide +kernel
  private theorem c7_51 : Case7 51 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_52 : Case7 52 = true := by decide +kernel
  private theorem c7_53 : Case7 53 = true := by decide +kernel
  private theorem c7_54 : Case7 54 = true := by decide +kernel
  private theorem c7_55 : Case7 55 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_56 : Case7 56 = true := by decide +kernel
  private theorem c7_57 : Case7 57 = true := by decide +kernel
  private theorem c7_58 : Case7 58 = true := by decide +kernel
  private theorem c7_59 : Case7 59 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_60 : Case7 60 = true := by decide +kernel
  private theorem c7_61 : Case7 61 = true := by decide +kernel
  private theorem c7_62 : Case7 62 = true := by decide +kernel
  private theorem c7_63 : Case7 63 = true := by decide +kernel
end

private theorem part7_3 : CheckedRange Case7 48 16 :=
  checkedCons c7_48 ( checkedCons c7_49 ( checkedCons c7_50 ( checkedCons c7_51 (
  checkedCons c7_52 ( checkedCons c7_53 ( checkedCons c7_54 ( checkedCons c7_55 (
  checkedCons c7_56 ( checkedCons c7_57 ( checkedCons c7_58 ( checkedCons c7_59 (
  checkedCons c7_60 ( checkedCons c7_61 ( checkedCons c7_62 ( checkedCons c7_63 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_64 : Case7 64 = true := by decide +kernel
  private theorem c7_65 : Case7 65 = true := by decide +kernel
  private theorem c7_66 : Case7 66 = true := by decide +kernel
  private theorem c7_67 : Case7 67 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_68 : Case7 68 = true := by decide +kernel
  private theorem c7_69 : Case7 69 = true := by decide +kernel
  private theorem c7_70 : Case7 70 = true := by decide +kernel
  private theorem c7_71 : Case7 71 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_72 : Case7 72 = true := by decide +kernel
  private theorem c7_73 : Case7 73 = true := by decide +kernel
  private theorem c7_74 : Case7 74 = true := by decide +kernel
  private theorem c7_75 : Case7 75 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_76 : Case7 76 = true := by decide +kernel
  private theorem c7_77 : Case7 77 = true := by decide +kernel
  private theorem c7_78 : Case7 78 = true := by decide +kernel
  private theorem c7_79 : Case7 79 = true := by decide +kernel
end

private theorem part7_4 : CheckedRange Case7 64 16 :=
  checkedCons c7_64 ( checkedCons c7_65 ( checkedCons c7_66 ( checkedCons c7_67 (
  checkedCons c7_68 ( checkedCons c7_69 ( checkedCons c7_70 ( checkedCons c7_71 (
  checkedCons c7_72 ( checkedCons c7_73 ( checkedCons c7_74 ( checkedCons c7_75 (
  checkedCons c7_76 ( checkedCons c7_77 ( checkedCons c7_78 ( checkedCons c7_79 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_80 : Case7 80 = true := by decide +kernel
  private theorem c7_81 : Case7 81 = true := by decide +kernel
  private theorem c7_82 : Case7 82 = true := by decide +kernel
  private theorem c7_83 : Case7 83 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_84 : Case7 84 = true := by decide +kernel
  private theorem c7_85 : Case7 85 = true := by decide +kernel
  private theorem c7_86 : Case7 86 = true := by decide +kernel
  private theorem c7_87 : Case7 87 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_88 : Case7 88 = true := by decide +kernel
  private theorem c7_89 : Case7 89 = true := by decide +kernel
  private theorem c7_90 : Case7 90 = true := by decide +kernel
  private theorem c7_91 : Case7 91 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_92 : Case7 92 = true := by decide +kernel
  private theorem c7_93 : Case7 93 = true := by decide +kernel
  private theorem c7_94 : Case7 94 = true := by decide +kernel
  private theorem c7_95 : Case7 95 = true := by decide +kernel
end

private theorem part7_5 : CheckedRange Case7 80 16 :=
  checkedCons c7_80 ( checkedCons c7_81 ( checkedCons c7_82 ( checkedCons c7_83 (
  checkedCons c7_84 ( checkedCons c7_85 ( checkedCons c7_86 ( checkedCons c7_87 (
  checkedCons c7_88 ( checkedCons c7_89 ( checkedCons c7_90 ( checkedCons c7_91 (
  checkedCons c7_92 ( checkedCons c7_93 ( checkedCons c7_94 ( checkedCons c7_95 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_96 : Case7 96 = true := by decide +kernel
  private theorem c7_97 : Case7 97 = true := by decide +kernel
  private theorem c7_98 : Case7 98 = true := by decide +kernel
  private theorem c7_99 : Case7 99 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_100 : Case7 100 = true := by decide +kernel
  private theorem c7_101 : Case7 101 = true := by decide +kernel
  private theorem c7_102 : Case7 102 = true := by decide +kernel
  private theorem c7_103 : Case7 103 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_104 : Case7 104 = true := by decide +kernel
  private theorem c7_105 : Case7 105 = true := by decide +kernel
  private theorem c7_106 : Case7 106 = true := by decide +kernel
  private theorem c7_107 : Case7 107 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_108 : Case7 108 = true := by decide +kernel
  private theorem c7_109 : Case7 109 = true := by decide +kernel
  private theorem c7_110 : Case7 110 = true := by decide +kernel
  private theorem c7_111 : Case7 111 = true := by decide +kernel
end

private theorem part7_6 : CheckedRange Case7 96 16 :=
  checkedCons c7_96 ( checkedCons c7_97 ( checkedCons c7_98 ( checkedCons c7_99 (
  checkedCons c7_100 ( checkedCons c7_101 ( checkedCons c7_102 ( checkedCons c7_103 (
  checkedCons c7_104 ( checkedCons c7_105 ( checkedCons c7_106 ( checkedCons c7_107 (
  checkedCons c7_108 ( checkedCons c7_109 ( checkedCons c7_110 ( checkedCons c7_111 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_112 : Case7 112 = true := by decide +kernel
  private theorem c7_113 : Case7 113 = true := by decide +kernel
  private theorem c7_114 : Case7 114 = true := by decide +kernel
  private theorem c7_115 : Case7 115 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_116 : Case7 116 = true := by decide +kernel
  private theorem c7_117 : Case7 117 = true := by decide +kernel
  private theorem c7_118 : Case7 118 = true := by decide +kernel
  private theorem c7_119 : Case7 119 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_120 : Case7 120 = true := by decide +kernel
  private theorem c7_121 : Case7 121 = true := by decide +kernel
  private theorem c7_122 : Case7 122 = true := by decide +kernel
  private theorem c7_123 : Case7 123 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_124 : Case7 124 = true := by decide +kernel
  private theorem c7_125 : Case7 125 = true := by decide +kernel
  private theorem c7_126 : Case7 126 = true := by decide +kernel
  private theorem c7_127 : Case7 127 = true := by decide +kernel
end

private theorem part7_7 : CheckedRange Case7 112 16 :=
  checkedCons c7_112 ( checkedCons c7_113 ( checkedCons c7_114 ( checkedCons c7_115 (
  checkedCons c7_116 ( checkedCons c7_117 ( checkedCons c7_118 ( checkedCons c7_119 (
  checkedCons c7_120 ( checkedCons c7_121 ( checkedCons c7_122 ( checkedCons c7_123 (
  checkedCons c7_124 ( checkedCons c7_125 ( checkedCons c7_126 ( checkedCons c7_127 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_128 : Case7 128 = true := by decide +kernel
  private theorem c7_129 : Case7 129 = true := by decide +kernel
  private theorem c7_130 : Case7 130 = true := by decide +kernel
  private theorem c7_131 : Case7 131 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_132 : Case7 132 = true := by decide +kernel
  private theorem c7_133 : Case7 133 = true := by decide +kernel
  private theorem c7_134 : Case7 134 = true := by decide +kernel
  private theorem c7_135 : Case7 135 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_136 : Case7 136 = true := by decide +kernel
  private theorem c7_137 : Case7 137 = true := by decide +kernel
  private theorem c7_138 : Case7 138 = true := by decide +kernel
  private theorem c7_139 : Case7 139 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_140 : Case7 140 = true := by decide +kernel
  private theorem c7_141 : Case7 141 = true := by decide +kernel
  private theorem c7_142 : Case7 142 = true := by decide +kernel
  private theorem c7_143 : Case7 143 = true := by decide +kernel
end

private theorem part7_8 : CheckedRange Case7 128 16 :=
  checkedCons c7_128 ( checkedCons c7_129 ( checkedCons c7_130 ( checkedCons c7_131 (
  checkedCons c7_132 ( checkedCons c7_133 ( checkedCons c7_134 ( checkedCons c7_135 (
  checkedCons c7_136 ( checkedCons c7_137 ( checkedCons c7_138 ( checkedCons c7_139 (
  checkedCons c7_140 ( checkedCons c7_141 ( checkedCons c7_142 ( checkedCons c7_143 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_144 : Case7 144 = true := by decide +kernel
  private theorem c7_145 : Case7 145 = true := by decide +kernel
  private theorem c7_146 : Case7 146 = true := by decide +kernel
  private theorem c7_147 : Case7 147 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_148 : Case7 148 = true := by decide +kernel
  private theorem c7_149 : Case7 149 = true := by decide +kernel
  private theorem c7_150 : Case7 150 = true := by decide +kernel
  private theorem c7_151 : Case7 151 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_152 : Case7 152 = true := by decide +kernel
  private theorem c7_153 : Case7 153 = true := by decide +kernel
  private theorem c7_154 : Case7 154 = true := by decide +kernel
  private theorem c7_155 : Case7 155 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_156 : Case7 156 = true := by decide +kernel
  private theorem c7_157 : Case7 157 = true := by decide +kernel
  private theorem c7_158 : Case7 158 = true := by decide +kernel
  private theorem c7_159 : Case7 159 = true := by decide +kernel
end

private theorem part7_9 : CheckedRange Case7 144 16 :=
  checkedCons c7_144 ( checkedCons c7_145 ( checkedCons c7_146 ( checkedCons c7_147 (
  checkedCons c7_148 ( checkedCons c7_149 ( checkedCons c7_150 ( checkedCons c7_151 (
  checkedCons c7_152 ( checkedCons c7_153 ( checkedCons c7_154 ( checkedCons c7_155 (
  checkedCons c7_156 ( checkedCons c7_157 ( checkedCons c7_158 ( checkedCons c7_159 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_160 : Case7 160 = true := by decide +kernel
  private theorem c7_161 : Case7 161 = true := by decide +kernel
  private theorem c7_162 : Case7 162 = true := by decide +kernel
  private theorem c7_163 : Case7 163 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_164 : Case7 164 = true := by decide +kernel
  private theorem c7_165 : Case7 165 = true := by decide +kernel
  private theorem c7_166 : Case7 166 = true := by decide +kernel
  private theorem c7_167 : Case7 167 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_168 : Case7 168 = true := by decide +kernel
  private theorem c7_169 : Case7 169 = true := by decide +kernel
  private theorem c7_170 : Case7 170 = true := by decide +kernel
  private theorem c7_171 : Case7 171 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_172 : Case7 172 = true := by decide +kernel
  private theorem c7_173 : Case7 173 = true := by decide +kernel
  private theorem c7_174 : Case7 174 = true := by decide +kernel
  private theorem c7_175 : Case7 175 = true := by decide +kernel
end

private theorem part7_10 : CheckedRange Case7 160 16 :=
  checkedCons c7_160 ( checkedCons c7_161 ( checkedCons c7_162 ( checkedCons c7_163 (
  checkedCons c7_164 ( checkedCons c7_165 ( checkedCons c7_166 ( checkedCons c7_167 (
  checkedCons c7_168 ( checkedCons c7_169 ( checkedCons c7_170 ( checkedCons c7_171 (
  checkedCons c7_172 ( checkedCons c7_173 ( checkedCons c7_174 ( checkedCons c7_175 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_176 : Case7 176 = true := by decide +kernel
  private theorem c7_177 : Case7 177 = true := by decide +kernel
  private theorem c7_178 : Case7 178 = true := by decide +kernel
  private theorem c7_179 : Case7 179 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_180 : Case7 180 = true := by decide +kernel
  private theorem c7_181 : Case7 181 = true := by decide +kernel
  private theorem c7_182 : Case7 182 = true := by decide +kernel
  private theorem c7_183 : Case7 183 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_184 : Case7 184 = true := by decide +kernel
  private theorem c7_185 : Case7 185 = true := by decide +kernel
  private theorem c7_186 : Case7 186 = true := by decide +kernel
  private theorem c7_187 : Case7 187 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_188 : Case7 188 = true := by decide +kernel
  private theorem c7_189 : Case7 189 = true := by decide +kernel
  private theorem c7_190 : Case7 190 = true := by decide +kernel
  private theorem c7_191 : Case7 191 = true := by decide +kernel
end

private theorem part7_11 : CheckedRange Case7 176 16 :=
  checkedCons c7_176 ( checkedCons c7_177 ( checkedCons c7_178 ( checkedCons c7_179 (
  checkedCons c7_180 ( checkedCons c7_181 ( checkedCons c7_182 ( checkedCons c7_183 (
  checkedCons c7_184 ( checkedCons c7_185 ( checkedCons c7_186 ( checkedCons c7_187 (
  checkedCons c7_188 ( checkedCons c7_189 ( checkedCons c7_190 ( checkedCons c7_191 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_192 : Case7 192 = true := by decide +kernel
  private theorem c7_193 : Case7 193 = true := by decide +kernel
  private theorem c7_194 : Case7 194 = true := by decide +kernel
  private theorem c7_195 : Case7 195 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_196 : Case7 196 = true := by decide +kernel
  private theorem c7_197 : Case7 197 = true := by decide +kernel
  private theorem c7_198 : Case7 198 = true := by decide +kernel
  private theorem c7_199 : Case7 199 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_200 : Case7 200 = true := by decide +kernel
  private theorem c7_201 : Case7 201 = true := by decide +kernel
  private theorem c7_202 : Case7 202 = true := by decide +kernel
  private theorem c7_203 : Case7 203 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_204 : Case7 204 = true := by decide +kernel
  private theorem c7_205 : Case7 205 = true := by decide +kernel
  private theorem c7_206 : Case7 206 = true := by decide +kernel
  private theorem c7_207 : Case7 207 = true := by decide +kernel
end

private theorem part7_12 : CheckedRange Case7 192 16 :=
  checkedCons c7_192 ( checkedCons c7_193 ( checkedCons c7_194 ( checkedCons c7_195 (
  checkedCons c7_196 ( checkedCons c7_197 ( checkedCons c7_198 ( checkedCons c7_199 (
  checkedCons c7_200 ( checkedCons c7_201 ( checkedCons c7_202 ( checkedCons c7_203 (
  checkedCons c7_204 ( checkedCons c7_205 ( checkedCons c7_206 ( checkedCons c7_207 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_208 : Case7 208 = true := by decide +kernel
  private theorem c7_209 : Case7 209 = true := by decide +kernel
  private theorem c7_210 : Case7 210 = true := by decide +kernel
  private theorem c7_211 : Case7 211 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_212 : Case7 212 = true := by decide +kernel
  private theorem c7_213 : Case7 213 = true := by decide +kernel
  private theorem c7_214 : Case7 214 = true := by decide +kernel
  private theorem c7_215 : Case7 215 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_216 : Case7 216 = true := by decide +kernel
  private theorem c7_217 : Case7 217 = true := by decide +kernel
  private theorem c7_218 : Case7 218 = true := by decide +kernel
  private theorem c7_219 : Case7 219 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_220 : Case7 220 = true := by decide +kernel
  private theorem c7_221 : Case7 221 = true := by decide +kernel
  private theorem c7_222 : Case7 222 = true := by decide +kernel
  private theorem c7_223 : Case7 223 = true := by decide +kernel
end

private theorem part7_13 : CheckedRange Case7 208 16 :=
  checkedCons c7_208 ( checkedCons c7_209 ( checkedCons c7_210 ( checkedCons c7_211 (
  checkedCons c7_212 ( checkedCons c7_213 ( checkedCons c7_214 ( checkedCons c7_215 (
  checkedCons c7_216 ( checkedCons c7_217 ( checkedCons c7_218 ( checkedCons c7_219 (
  checkedCons c7_220 ( checkedCons c7_221 ( checkedCons c7_222 ( checkedCons c7_223 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_224 : Case7 224 = true := by decide +kernel
  private theorem c7_225 : Case7 225 = true := by decide +kernel
  private theorem c7_226 : Case7 226 = true := by decide +kernel
  private theorem c7_227 : Case7 227 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_228 : Case7 228 = true := by decide +kernel
  private theorem c7_229 : Case7 229 = true := by decide +kernel
  private theorem c7_230 : Case7 230 = true := by decide +kernel
  private theorem c7_231 : Case7 231 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_232 : Case7 232 = true := by decide +kernel
  private theorem c7_233 : Case7 233 = true := by decide +kernel
  private theorem c7_234 : Case7 234 = true := by decide +kernel
  private theorem c7_235 : Case7 235 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_236 : Case7 236 = true := by decide +kernel
  private theorem c7_237 : Case7 237 = true := by decide +kernel
  private theorem c7_238 : Case7 238 = true := by decide +kernel
  private theorem c7_239 : Case7 239 = true := by decide +kernel
end

private theorem part7_14 : CheckedRange Case7 224 16 :=
  checkedCons c7_224 ( checkedCons c7_225 ( checkedCons c7_226 ( checkedCons c7_227 (
  checkedCons c7_228 ( checkedCons c7_229 ( checkedCons c7_230 ( checkedCons c7_231 (
  checkedCons c7_232 ( checkedCons c7_233 ( checkedCons c7_234 ( checkedCons c7_235 (
  checkedCons c7_236 ( checkedCons c7_237 ( checkedCons c7_238 ( checkedCons c7_239 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_240 : Case7 240 = true := by decide +kernel
  private theorem c7_241 : Case7 241 = true := by decide +kernel
  private theorem c7_242 : Case7 242 = true := by decide +kernel
  private theorem c7_243 : Case7 243 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_244 : Case7 244 = true := by decide +kernel
  private theorem c7_245 : Case7 245 = true := by decide +kernel
  private theorem c7_246 : Case7 246 = true := by decide +kernel
  private theorem c7_247 : Case7 247 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_248 : Case7 248 = true := by decide +kernel
  private theorem c7_249 : Case7 249 = true := by decide +kernel
  private theorem c7_250 : Case7 250 = true := by decide +kernel
  private theorem c7_251 : Case7 251 = true := by decide +kernel
end

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_252 : Case7 252 = true := by decide +kernel
  private theorem c7_253 : Case7 253 = true := by decide +kernel
  private theorem c7_254 : Case7 254 = true := by decide +kernel
  private theorem c7_255 : Case7 255 = true := by decide +kernel
end

private theorem part7_15 : CheckedRange Case7 240 16 :=
  checkedCons c7_240 ( checkedCons c7_241 ( checkedCons c7_242 ( checkedCons c7_243 (
  checkedCons c7_244 ( checkedCons c7_245 ( checkedCons c7_246 ( checkedCons c7_247 (
  checkedCons c7_248 ( checkedCons c7_249 ( checkedCons c7_250 ( checkedCons c7_251 (
  checkedCons c7_252 ( checkedCons c7_253 ( checkedCons c7_254 ( checkedCons c7_255 (
  checkedNil))))))))))))))))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
mutual
  private theorem c7_256 : Case7 256 = true := by decide +kernel
  private theorem c7_257 : Case7 257 = true := by decide +kernel
  private theorem c7_258 : Case7 258 = true := by decide +kernel
end

private theorem part7_16 : CheckedRange Case7 256 3 :=
  checkedCons c7_256 ( checkedCons c7_257 ( checkedCons c7_258 (
  checkedNil)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem cases7 : CheckedRange Case7 0 259 :=
  checkedAppend part7_0 ( checkedAppend part7_1 ( checkedAppend part7_2 ( checkedAppend part7_3 (
  checkedAppend part7_4 ( checkedAppend part7_5 ( checkedAppend part7_6 ( checkedAppend part7_7 (
  checkedAppend part7_8 ( checkedAppend part7_9 ( checkedAppend part7_10 ( checkedAppend part7_11 (
  checkedAppend part7_12 ( checkedAppend part7_13 ( checkedAppend part7_14 ( checkedAppend part7_15 (
  checkedAppend part7_16 (
  checkedNil)))))))))))))))))

theorem compactRow7 : RowCheck 7 :=
  rowOfPackedChecks tree7 7 259 counts7 lossGroups groups_flatten groups_sorted data7 cases7 gain7

theorem allRows (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ 8) : RowCheck r := by
  interval_cases r
  · exact row1
  · exact row2
  · exact compactRow3
  · exact compactRow4
  · exact compactRow5
  · exact compactRow6
  · exact compactRow7
  · exact row8

open A121571H1

theorem not71 {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime ∧ 5 < p) (hc : s.card = 71) :
    total s ≠ 340250525111 := not_71_from_rows allRows hp hc

end A121571Search.Compact

namespace A121571Six

def target : ℕ := 340250525046

def primes : List ℕ := [
  7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
  139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
  401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487,
  491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593,
  599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677,
  683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761
]

def sumFourth (xs : List ℕ) : ℕ := (xs.map (· ^ 4)).sum

def leftKey (xs : List ℕ) : Option ℕ :=
  let s := sumFourth xs
  if 2 * s < target then some (s * 1024 + xs.getLastD 0) else none

def rightKey (xs : List ℕ) : Option ℕ :=
  let s := sumFourth xs
  if target < 2 * s ∧ s < target then
    some ((target - s) * 1024 + (1023 - xs.headD 0))
  else none

def leftKeys (pool : List ℕ) : List ℕ :=
  ((List.sublistsLen 3 pool).filterMap leftKey).mergeSort (· ≤ ·)

def rightKeys (pool : List ℕ) : List ℕ :=
  ((List.sublistsLen 3 pool).filterMap rightKey).mergeSort (· ≤ ·)

/-- Compare equal sum buckets. The secondary keys order the left triples by their largest
and the right triples by their smallest member, in opposite directions. -/
def compareKeys : List ℕ → List ℕ → Bool
  | [], _ => true
  | a :: rest, bs =>
    let candidate := bs.dropWhile (fun b => decide (b / 1024 < a / 1024))
    match candidate with
    | [] => true
    | b :: _ =>
      if a / 1024 = b / 1024 ∧ a % 1024 + b % 1024 < 1023 then false
      else compareKeys rest candidate

def checkSix (pool : List ℕ) : Bool := compareKeys (leftKeys pool) (rightKeys pool)

end A121571Six

open scoped List

namespace A121571Six

private theorem mem_dropWhile_of_false {p : ℕ → Bool} {a : ℕ} {bs : List ℕ}
    (ha : a ∈ bs) (hp : p a = false) : a ∈ bs.dropWhile p := by
  induction bs with
  | nil => simp at ha
  | cons b bs ih =>
    by_cases hb : p b = true
    · have hat : a ∈ bs := by
        rcases List.mem_cons.mp ha with h | h
        · exact False.elim (by rw [h, hb] at hp; contradiction)
        · exact h
      simpa [List.dropWhile_cons, hb] using ih hat
    · simpa [List.dropWhile_cons, hb] using ha

theorem compareKeys_sound {as bs : List ℕ} (has : as.Pairwise (· ≤ ·))
    (hbs : bs.Pairwise (· ≤ ·)) (hcheck : compareKeys as bs = true)
    {a b : ℕ} (ha : a ∈ as) (hb : b ∈ bs) (heq : a / 1024 = b / 1024) :
    1023 ≤ a % 1024 + b % 1024 := by
  induction as generalizing bs a b with
  | nil => simp at ha
  | cons x xs ih =>
    have hxs := List.pairwise_cons.mp has
    have hle : x ≤ a := by
      rcases List.mem_cons.mp ha with h | h
      · simp [h]
      · exact hxs.1 a h
    have hn : ¬ b / 1024 < x / 1024 := by
      have hp := Nat.div_le_div_right (c := 1024) hle
      omega
    let p : ℕ → Bool := fun z => decide (z / 1024 < x / 1024)
    let candidate := bs.dropWhile p
    have hbc : b ∈ candidate := mem_dropWhile_of_false hb (by simpa [p] using hn)
    have hs : candidate.Pairwise (· ≤ ·) := hbs.sublist (List.dropWhile_sublist _)
    cases hc : candidate with
    | nil => simp [hc] at hbc
    | cons y ys =>
      have hcheck' : (if x / 1024 = y / 1024 ∧ x % 1024 + y % 1024 < 1023 then false
          else compareKeys xs (y :: ys)) = true := by
        have hh : bs.dropWhile (fun b => decide (b / 1024 < x / 1024)) = y :: ys := hc
        simpa only [compareKeys, hh] using hcheck
      have hneq : ¬ (x / 1024 = y / 1024 ∧ x % 1024 + y % 1024 < 1023) := by
        intro h
        simp [h] at hcheck'
      have hrest : compareKeys xs (y :: ys) = true := by simpa [hneq] using hcheck'
      rw [hc] at hbc hs
      rcases List.mem_cons.mp ha with he | ha'
      · subst a
        have hny := List.head?_dropWhile_not p bs
        have hh : bs.dropWhile p = y :: ys := hc
        rw [hh] at hny
        have hgy : x / 1024 ≤ y / 1024 := by simpa [p] using hny
        have hyb : y ≤ b := by
          rcases List.mem_cons.mp hbc with rfl | h
          · exact le_rfl
          · exact (List.pairwise_cons.mp hs).1 _ h
        have hq : y / 1024 ≤ b / 1024 := Nat.div_le_div_right hyb
        have hbucket : x / 1024 = y / 1024 := by omega
        have hbrem : y % 1024 ≤ b % 1024 := by omega
        omega
      · exact ih hxs.2 hs hrest ha' hbc heq

private theorem leftKeys_sorted (pool : List ℕ) : (leftKeys pool).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' (· ≤ ·) _

private theorem rightKeys_sorted (pool : List ℕ) : (rightKeys pool).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' (· ≤ ·) _

theorem six_from_check {pool : List ℕ} (hcheck : checkSix pool = true)
    {a b c d e f : ℕ} (hleft : [a,b,c] <+ pool) (hright : [d,e,f] <+ pool)
    (hbd : c < d) (hm : c < 1024 ∧ d < 1024)
    (hsmaller : a ^ 4 + b ^ 4 + c ^ 4 < d ^ 4 + e ^ 4 + f ^ 4) (hpos : 0 < a) :
    a ^ 4 + b ^ 4 + c ^ 4 + (d ^ 4 + e ^ 4 + f ^ 4) ≠ target := by
  intro heq
  let L := a ^ 4 + b ^ 4 + c ^ 4
  let R := d ^ 4 + e ^ 4 + f ^ 4
  have heq' : L + R = target := heq
  have hsmall : L < R := hsmaller
  have hL : 2 * L < target := by omega
  have hRlo : target < 2 * R := by omega
  have hLp : 0 < L := by
    have ha : 0 < a ^ 4 := Nat.pow_pos hpos
    dsimp [L]
    omega
  have hR : R < target := by omega
  have hsumL : sumFourth [a,b,c] = L := by simp [sumFourth, L, Nat.add_assoc]
  have hsumR : sumFourth [d,e,f] = R := by simp [sumFourth, R, Nat.add_assoc]
  have hkeyL : L * 1024 + c ∈ leftKeys pool := by
    apply (List.mergeSort_perm _ _).mem_iff.mpr
    apply List.mem_filterMap.mpr
    refine ⟨[a,b,c], List.mem_sublistsLen.mpr ⟨hleft,rfl⟩, ?_⟩
    simp [leftKey, hsumL, hL]
  have hkeyR : (target - R) * 1024 + (1023 - d) ∈ rightKeys pool := by
    apply (List.mergeSort_perm _ _).mem_iff.mpr
    apply List.mem_filterMap.mpr
    refine ⟨[d,e,f], List.mem_sublistsLen.mpr ⟨hright,rfl⟩, ?_⟩
    simp [rightKey, hsumR, hRlo, hR]
  have hdiv : (L * 1024 + c) / 1024 = ((target - R) * 1024 + (1023 - d)) / 1024 := by omega
  have hout := compareKeys_sound (leftKeys_sorted pool) (rightKeys_sorted pool) hcheck hkeyL hkeyR hdiv
  omega

end A121571Six

open scoped List

namespace A121571Six

private def wheelFactors : List ℕ := [2,3,5,7,11,13,17,19,23]

private def wheelPool : List ℕ :=
  (List.range 764).filter fun p =>
    decide (5 < p) && wheelFactors.all (fun q => decide (q = p ∨ p % q ≠ 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem wheelPool_eq : wheelPool = primes := by decide +kernel

theorem prime_mem_pool (p : ℕ) (hp : p.Prime) (hlo : 5 < p) (hhi : p < 764) : p ∈ primes := by
  rw [← wheelPool_eq]
  simp only [wheelPool, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨hhi, hlo, fun q hq => ?_⟩
  by_cases heq : q = p
  · exact Or.inl heq
  · apply Or.inr
    intro hmod
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
    · subst q
      simp [wheelFactors] at hq
    · exact heq h2

theorem sum_map_toFinset (weight : ℕ → ℕ) {xs : List ℕ} (hn : xs.Nodup) :
    (xs.map weight).sum = ∑ i ∈ xs.toFinset, weight i := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := List.nodup_cons.mp hn
    have hmem : a ∉ xs.toFinset := by simpa using h.1
    rw [List.toFinset_cons, Finset.sum_insert hmem, ← ih h.2]
    rfl

set_option maxRecDepth 10000 in
theorem ordered_six {s : Finset ℕ}
    (hp : ∀ p ∈ s, p.Prime ∧ 5 < p) (hc : s.card = 6) :
    (∑ p ∈ s, p ^ 4) = 340250525046 →
    ∃ a b c d e f : ℕ, [a,b,c,d,e,f] <+ primes ∧
      [a,b,c,d,e,f].Pairwise (· < ·) ∧ [a,b,c,d,e,f].toFinset = s := by
  intro hsum
  have hlt (p) (hm : p ∈ s) : p < 764 := by
    have hle : p ^ 4 ≤ ∑ q ∈ s, q ^ 4 :=
      Finset.single_le_sum (fun q _ => Nat.zero_le (q ^ 4)) hm
    by_contra! hge
    have hh := Nat.pow_le_pow_left hge 4
    rw [hsum] at hle
    norm_num at hh
    omega
  have hpool (p) (hm : p ∈ s) : p ∈ primes :=
    prime_mem_pool p (hp p hm).1 (hp p hm).2 (hlt p hm)
  let xs := primes.filter (fun p => decide (p ∈ s))
  have hsubset : xs <+ primes := List.filter_sublist
  have hsorted : xs.Pairwise (· < ·) :=
    (by decide : primes.Pairwise (· < ·)).sublist hsubset
  have hn : xs.Nodup := hsorted.imp (fun h => ne_of_lt h)
  have hs : xs.toFinset = s := by
    ext p
    simp only [xs, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨hpool p h, h⟩⟩
  have hlen : xs.length = 6 := by
    rwa [← List.toFinset_card_of_nodup hn, hs]
  obtain ⟨a, aTail, ha, hla⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨b, bTail, hb, hlb⟩ := List.length_eq_succ_iff.mp hla
  obtain ⟨c, cTail, hd, hld⟩ := List.length_eq_succ_iff.mp hlb
  obtain ⟨d, dTail, he, hle⟩ := List.length_eq_succ_iff.mp hld
  obtain ⟨e, eTail, hf, hlf⟩ := List.length_eq_succ_iff.mp hle
  obtain ⟨f, fTail, hg, hlg⟩ := List.length_eq_succ_iff.mp hlf
  have hnil : fTail = [] := List.eq_nil_of_length_eq_zero hlg
  have hshape : xs = [a,b,c,d,e,f] := by rw [← ha, ← hb, ← hd, ← he, ← hf, ← hg, hnil]
  rw [hshape] at hsubset hsorted hs
  exact ⟨a, b, c, d, e, f, hsubset, hsorted, hs⟩

set_option maxRecDepth 10000 in
theorem exclude_six (hcheck : checkSix primes = true) {s : Finset ℕ}
    (hp : ∀ p ∈ s, p.Prime ∧ 5 < p) (hc : s.card = 6) :
    (∑ p ∈ s, p ^ 4) ≠ 340250525046 := by
  intro hsum
  obtain ⟨a, b, c, d, e, f, hsubset, hsorted, hs⟩ := ordered_six hp hc hsum
  have hn := hsorted.imp (fun h => ne_of_lt h)
  have hxs : sumFourth [a,b,c,d,e,f] = target := by
    unfold sumFourth
    rw [sum_map_toFinset (· ^ 4) hn, hs, hsum]
    rfl
  have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2)
  have hcc := List.pairwise_cons.mp hbc.2
  have had : a < d := (List.pairwise_cons.mp hsorted).1 _ (by simp)
  have hbe : b < e := hbc.1 _ (by simp)
  have hcd : c < d := hcc.1 _ (by simp)
  have hcf : c < f := hcc.1 _ (by simp)
  have hl : [a,b,c] <+ primes := (List.sublist_append_left [a,b,c] [d,e,f]).trans hsubset
  have hr : [d,e,f] <+ primes := (List.sublist_append_right [a,b,c] [d,e,f]).trans hsubset
  have hm (x) (hx : x ∈ [a,b,c,d,e,f]) : x ∈ s := by
    rw [← hs]
    exact List.mem_toFinset.mpr hx
  have hbound : ∀ p ∈ primes, p < 1024 := by decide
  have hbounds : c < 1024 ∧ d < 1024 :=
    ⟨hbound c (hsubset.subset (by simp)), hbound d (hsubset.subset (by simp))⟩
  have hltSum : a ^ 4 + b ^ 4 + c ^ 4 < d ^ 4 + e ^ 4 + f ^ 4 := by
    have h1 := Nat.pow_lt_pow_left had (by decide : 4 ≠ 0)
    have h2 := Nat.pow_lt_pow_left hbe (by decide : 4 ≠ 0)
    have h3 := Nat.pow_lt_pow_left hcf (by decide : 4 ≠ 0)
    omega
  have ha0 : 0 < a := by have h := (hp a (hm a (by simp))).2; omega
  have hbad := six_from_check hcheck hl hr hcd hbounds hltSum ha0
  exact hbad (by simpa [sumFourth, Nat.add_assoc] using hxs)

end A121571Six

open scoped List

namespace A121571Six.PairReduction

def modulus : ℕ := 4093

/-- Keys store the sum of two fourth powers and the larger prime. -/
abbrev Key := ℕ × ℕ

inductive Index where
  | leaf (keys : List Key)
  | branch (pivot : ℕ) (below above : Index)

def Index.lookup (residue : ℕ) : Index → List Key
  | .leaf keys => keys
  | .branch pivot below above =>
      if residue < pivot then lookup residue below else lookup residue above

def keysFor (index : Index) (value : ℕ) : List Key :=
  index.lookup (value % modulus)

/-- Separate index coverage check for each larger prime. -/
def coverSecond (index : Index) (b : ℕ) : Bool :=
  (primes.filter fun a => decide (a < b)).all fun a =>
    (keysFor index (a^4 + b^4)).contains (a^4 + b^4, b)

def Covers (index : Index) : Prop :=
  ∀ a ∈ primes, ∀ b ∈ primes, a < b → b < 521 →
    (a^4 + b^4, b) ∈ keysFor index (a^4 + b^4)

theorem covers_of_checks {index : Index}
    (h : ∀ b ∈ primes, b < 521 → coverSecond index b = true) : Covers index := by
  intro a ha b hb hab hcap
  have hf : a ∈ primes.filter (fun q => decide (q < b)) :=
    List.mem_filter.mpr ⟨ha, by simp [hab]⟩
  have hk := List.all_eq_true.mp (h b hb hcap) a hf
  exact List.contains_iff_mem.mp hk

/-- A candidate is allowed only if some indexed pair has the exact sum and lies below c. -/
def pairPossible (index : Index) (value c : ℕ) : Bool :=
  (keysFor index value).any fun key => decide (key.1 = value ∧ key.2 < c)

def belowMaximum (p : ℕ) : ℕ :=
  (primes.filter fun q => decide (q < p)).max?.getD 0

private theorem le_belowMaximum {q p : ℕ} (hq : q ∈ primes) (hqp : q < p) :
    q ≤ belowMaximum p := by
  let xs := primes.filter fun r => decide (r < p)
  have hmem : q ∈ xs := List.mem_filter.mpr ⟨hq, by simp [hqp]⟩
  have hmax := List.le_max_of_mem hmem
  change q ≤ xs.max?.getD 0
  simpa only [List.max?_eq_some_max (List.ne_nil_of_mem hmem), Option.getD_some] using hmax

def maxPair (p : ℕ) : ℕ :=
  let a := belowMaximum p
  let b := belowMaximum a
  a^4 + b^4

def maxTriple (p : ℕ) : ℕ :=
  let a := belowMaximum p
  let b := belowMaximum a
  let c := belowMaximum b
  a^4 + b^4 + c^4

structure Choice where
  prime : ℕ
  fourth : ℕ
  upper : ℕ
  deriving DecidableEq

def choices (p : ℕ) : List Choice :=
  (primes.filter fun q => decide (q < p ∧ q ≤ 521)).map
    (fun q => ⟨q, q^4, maxPair q⟩)

def minPair : ℕ := 7^4 + 11^4
def minTriple : ℕ := minPair + 13^4

def candidateQuery (remaining : ℕ) (choice : Choice) : Option Key :=
  if choice.fourth + minPair ≤ remaining ∧ remaining ≤ choice.fourth + choice.upper then
    some (remaining - choice.fourth, choice.prime)
  else none

def acceptedComplement (pivotWeight upper : ℕ) (right : List ℕ) : Option ℕ :=
  let used := pivotWeight + sumFourth right
  let remaining := target - used
  if used ≤ target ∧ minTriple ≤ remaining ∧ remaining ≤ upper then
    some remaining
  else none

def rightResiduals (d : ℕ) : List ℕ :=
  ((primes.filter fun q => decide (d < q)).sublistsLen 2).filterMap
    (acceptedComplement (d^4) (maxTriple d))

def queriesFor (d : ℕ) : List Key :=
  let cs := choices d
  (rightResiduals d).flatMap (fun remaining => cs.filterMap (candidateQuery remaining))

def checkQueries (index : Index) (queries : List Key) : Bool :=
  queries.all (fun query => !(pairPossible index query.1 query.2))

def checkResiduals (index : Index) (cs : List Choice) (rs : List ℕ) : Bool :=
  rs.all fun remaining => checkQueries index (cs.filterMap (candidateQuery remaining))

theorem checkResiduals_append (index : Index) (cs : List Choice) (xs ys : List ℕ) :
    checkResiduals index cs (xs ++ ys) =
      (checkResiduals index cs xs && checkResiduals index cs ys) := by
  simp only [checkResiduals, List.all_append]

/-- Verify one pivot's queries. It requires no assertion of index coverage. -/
def checkPivot (index : Index) (d : ℕ) : Bool :=
  checkQueries index (queriesFor d)

theorem checkPivot_of_prepared {index : Index} {d : ℕ} {cs : List Choice} {rs : List ℕ}
    {queries : List Key} (hchoices : choices d = cs) (hresiduals : rightResiduals d = rs)
    (hqueries : rs.flatMap (fun remaining => cs.filterMap (candidateQuery remaining)) = queries)
    (hcheck : checkQueries index queries = true) : checkPivot index d = true := by
  unfold checkPivot queriesFor
  rw [hchoices, hresiduals, hqueries]
  exact hcheck

theorem checkPivot_of_residuals {index : Index} {d : ℕ} {cs : List Choice} {rs : List ℕ}
    (hchoices : choices d = cs) (hresiduals : rightResiduals d = rs)
    (hcheck : checkResiduals index cs rs = true) : checkPivot index d = true := by
  unfold checkPivot queriesFor checkQueries
  rw [hchoices, hresiduals]
  apply List.all_eq_true.mpr
  intro query hquery
  obtain ⟨remaining, hm, hq⟩ := List.mem_flatMap.mp hquery
  unfold checkResiduals at hcheck
  have h := List.all_eq_true.mp hcheck remaining hm
  unfold checkQueries at h
  exact List.all_eq_true.mp h query hq

set_option maxRecDepth 10000 in
private theorem prime_small_bounds :
    ∀ p ∈ primes, 7 ≤ p ∧ (p = 7 ∨ 11 ≤ p) ∧ (p = 7 ∨ p = 11 ∨ 13 ≤ p) := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem prime_large_bounds : ∀ p ∈ primes,
    (521 < p → 523 ≤ p) ∧ (523 < p → 541 ≤ p) ∧
    (541 < p → 547 ≤ p) ∧ (547 < p → 557 ≤ p) := by
  decide +kernel

private theorem sublist_filtered {xs ys : List ℕ} {keep : ℕ → Bool}
    (hsub : xs <+ ys) (hkeep : ∀ p ∈ xs, keep p = true) : xs <+ ys.filter keep :=
  List.sublist_filter_iff.mpr ⟨xs, hsub, (List.filter_eq_self.mpr hkeep).symm⟩

set_option maxRecDepth 10000 in
theorem not_six_of_pair_queries {index : Index} (hcover : Covers index)
    (hcheck : ∀ d ∈ primes, checkPivot index d = true)
    {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime ∧ 5 < p) (hc : s.card = 6) :
    (∑ p ∈ s, p^4) ≠ 340250525046 := by
  intro hsum
  obtain ⟨a, b, c, d, e, f, hsub, hsorted, hset⟩ := ordered_six hp hc hsum
  have h_ab := List.pairwise_cons.mp hsorted
  have h_bc := List.pairwise_cons.mp h_ab.2
  have h_cd := List.pairwise_cons.mp h_bc.2
  have h_de := List.pairwise_cons.mp h_cd.2
  have h_ef := List.pairwise_cons.mp h_de.2
  have hab : a < b := h_ab.1 b (by simp)
  have hbc : b < c := h_bc.1 c (by simp)
  have hcd : c < d := h_cd.1 d (by simp)
  have hde : d < e := h_de.1 e (by simp)
  have hef : e < f := h_ef.1 f (by simp)
  have ha : a ∈ primes := hsub.subset (by simp)
  have hb : b ∈ primes := hsub.subset (by simp)
  have hcp : c ∈ primes := hsub.subset (by simp)
  have hd : d ∈ primes := hsub.subset (by simp)
  have he : e ∈ primes := hsub.subset (by simp)
  have hf : f ∈ primes := hsub.subset (by simp)
  have hn := hsorted.imp (fun h => ne_of_lt h)
  have hvalues := sum_map_toFinset (fun p : ℕ => p^4) hn
  rw [hset, hsum] at hvalues
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hvalues
  have hcap : c ≤ 521 := by
    by_contra! hbad
    have hc' := (prime_large_bounds c hcp).1 hbad
    have hd' := (prime_large_bounds d hd).2.1 (lt_of_le_of_lt hc' hcd)
    have he' := (prime_large_bounds e he).2.2.1 (lt_of_le_of_lt hd' hde)
    have hf' := (prime_large_bounds f hf).2.2.2 (lt_of_le_of_lt he' hef)
    have h0 := Nat.pow_le_pow_left hc' 4
    have h1 := Nat.pow_le_pow_left hd' 4
    have h2 := Nat.pow_le_pow_left he' 4
    have h3 := Nat.pow_le_pow_left hf' 4
    norm_num at h0 h1 h2 h3
    omega
  have amin : 7 ≤ a := (prime_small_bounds a ha).1
  have bmin : 11 ≤ b := by
    rcases (prime_small_bounds b hb).2.1 with h | h
    · omega
    · exact h
  have cmin : 13 ≤ c := by
    rcases (prime_small_bounds c hcp).2.2 with h | h | h
    · omega
    · omega
    · exact h
  have apow := Nat.pow_le_pow_left amin 4
  have bpow := Nat.pow_le_pow_left bmin 4
  have cpow := Nat.pow_le_pow_left cmin 4
  have hlo2 : minPair ≤ a^4 + b^4 := by unfold minPair; omega
  have hlo3 : minTriple ≤ a^4 + b^4 + c^4 := Nat.add_le_add hlo2 cpow
  have btop := le_belowMaximum hb hbc
  have atop := le_belowMaximum ha (lt_of_lt_of_le hab btop)
  have bp := Nat.pow_le_pow_left btop 4
  have ap := Nat.pow_le_pow_left atop 4
  have hhi2 : a^4 + b^4 ≤ maxPair c := by
    change a^4 + b^4 ≤ (belowMaximum c)^4 + (belowMaximum (belowMaximum c))^4
    omega
  have ctop' := le_belowMaximum hcp hcd
  have btop' := le_belowMaximum hb (lt_of_lt_of_le hbc ctop')
  have atop' := le_belowMaximum ha (lt_of_lt_of_le hab btop')
  have cp' := Nat.pow_le_pow_left ctop' 4
  have bp' := Nat.pow_le_pow_left btop' 4
  have ap' := Nat.pow_le_pow_left atop' 4
  have hhi3 : a^4 + b^4 + c^4 ≤ maxTriple d := by
    change a^4 + b^4 + c^4 ≤ (belowMaximum d)^4 +
      (belowMaximum (belowMaximum d))^4 + (belowMaximum (belowMaximum (belowMaximum d)))^4
    omega
  have hr : [e,f] <+ primes :=
    (List.sublist_append_right [a,b,c,d] [e,f]).trans hsub
  have hright : [e,f] <+ primes.filter (fun q => decide (d < q)) :=
    sublist_filtered hr (by
      intro p hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · simp [hde]
      · simp [lt_trans hde hef])
  have hrmem : [e,f] ∈ ((primes.filter fun q => decide (d < q)).sublistsLen 2) :=
    List.mem_sublistsLen.mpr ⟨hright, by simp⟩
  have hused : d^4 + sumFourth [e,f] ≤ target := by
    simp [sumFourth, target]; omega
  have hremaining : target - (d^4 + sumFourth [e,f]) = a^4 + b^4 + c^4 := by
    simp [sumFourth, target]; omega
  have hrmem' : a^4 + b^4 + c^4 ∈ rightResiduals d := by
    unfold rightResiduals
    exact List.mem_filterMap.mpr
      ⟨[e,f], hrmem, by simp [acceptedComplement, hused, hremaining, hlo3, hhi3]⟩
  let ch : Choice := ⟨c, c^4, maxPair c⟩
  have hchoice : ch ∈ choices d := by
    exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcp, by simp [hcd, hcap]⟩, rfl⟩
  have hlo : c^4 + minPair ≤ a^4 + b^4 + c^4 := by omega
  have hhi : a^4 + b^4 + c^4 ≤ c^4 + maxPair c := by omega
  have hdiff : a^4 + b^4 + c^4 - c^4 = a^4 + b^4 := by omega
  have hq : (a^4 + b^4, c) ∈ queriesFor d := by
    unfold queriesFor
    exact List.mem_flatMap.mpr ⟨a^4 + b^4 + c^4, hrmem',
      List.mem_filterMap.mpr ⟨ch, hchoice, by simp [candidateQuery, ch, hlo, hhi, hdiff]⟩⟩
  have hnopair : Bool.not (pairPossible index (a^4 + b^4) c) = true :=
    List.all_eq_true.mp (hcheck d hd) _ hq
  have hyespair : pairPossible index (a^4 + b^4) c = true := by
    apply List.any_eq_true.mpr
    refine ⟨(a^4 + b^4, b), hcover a ha b hb hab (lt_of_lt_of_le hbc hcap), ?_⟩
    simp [hbc]
  simp [hyespair] at hnopair

end A121571Six.PairReduction

namespace A121571Six.PairReduction

private def unpackPairs : ℕ → ℕ → List Key
  | 0, _ => []
  | fuel + 1, packed =>
      if packed = 0 then []
      else
        let u := packed % 1024
        let v := (packed / 1024) % 1024
        (u^4 + v^4, v) :: unpackPairs fuel (packed / 1048576)

private abbrev b := Index.branch
private def l (packed : ℕ) : Index := .leaf (unpackPairs 7 packed)

set_option maxRecDepth 4000 in
private def t0 : Index :=
  (b 57 (b 30 (b 15 (b 8 (b 3 (b 2 (l 201765)
(l 54319))
(b 4 (l 244819)
(b 5 (l 376145)
(l 361896244237))))
(b 11 (b 10 (l 275485)
(l 478281))
(b 12 (l 411571647615)
(b 14 (l 522945185009)
(l 232545)))))
(b 24 (b 17 (b 16 (l 566419427350168847)
(l 130059))
(b 20 (l 48157)
(b 22 (l 336321346583)
(l 352623572202769505))))
(b 26 (b 25 (l 410997)
(l 152685))
(b 28 (l 406691)
(b 29 (l 451573079532995655)
(l 275679))))))
(b 46 (b 37 (b 33 (b 32 (l 495138831533)
(l 474543))
(b 34 (l 246963)
(b 36 (l 468209)
(l 514510306483))))
(b 43 (b 38 (l 514802001167)
(l 288900742191))
(b 44 (l 318733)
(b 45 (l 140361)
(l 439335900339)))))
(b 51 (b 48 (b 47 (l 601455504192754964440437)
(l 62511))
(b 49 (l 324705)
(b 50 (l 301835930703)
(l 468047))))
(b 54 (b 52 (l 503185)
(b 53 (l 497162705967)
(l 271494826815489035)))
(b 55 (l 300055)
(b 56 (l 130055)
(l 514468363403)))))))
(b 87 (b 70 (b 64 (b 59 (b 58 (l 460113)
(l 314531))
(b 61 (l 111683)
(b 62 (l 453969)
(l 345371))))
(b 66 (b 65 (l 160869)
(l 382091))
(b 68 (l 449883)
(b 69 (l 398667)
(l 142415)))))
(b 80 (b 72 (b 71 (l 105503)
(l 357549))
(b 73 (l 527395169453)
(b 78 (l 503241)
(l 406709))))
(b 82 (b 81 (l 526060689124902255)
(l 430615721043))
(b 83 (l 171097)
(b 84 (l 514812497167)
(l 257191))))))
(b 105 (b 96 (b 92 (b 90 (l 177165)
(l 195747))
(b 94 (l 552970188204639239)
(b 95 (l 42015)
(l 471827143811))))
(b 102 (b 101 (l 478287)
(l 375987))
(b 103 (l 491085024299)
(b 104 (l 468011)
(l 314714512437)))))
(b 112 (b 107 (b 106 (l 339143)
(l 367725))
(b 109 (l 345237)
(b 110 (l 398395)
(l 452474490037))))
(b 119 (b 114 (l 244893)
(b 117 (l 246921)
(l 539457138462047369)))
(b 120 (l 553330776351071261)
(b 121 (l 361503)
(l 375947))))))))

set_option maxRecDepth 4000 in
private def t1 : Index :=
  (b 182 (b 150 (b 138 (b 131 (b 126 (b 124 (l 523030899755)
(l 515229))
(b 128 (l 382089)
(b 130 (l 300073)
(l 147185583127))))
(b 133 (b 132 (l 561944275189056793)
(l 238755))
(b 135 (l 482531007871)
(b 137 (l 345195)
(l 454033)))))
(b 145 (b 141 (b 140 (l 410907)
(l 228503))
(b 142 (l 463065138243)
(b 144 (l 471612980405)
(l 449733))))
(b 147 (b 146 (l 497317983579)
(l 213736666213))
(b 148 (l 452138798093)
(b 149 (l 478575)
(l 525842987804154941))))))
(b 163 (b 158 (b 153 (b 151 (l 441391)
(l 388127))
(b 154 (l 502921)
(b 155 (l 505726250092125335)
(l 546817123777))))
(b 160 (b 159 (l 453811)
(l 491164822707))
(b 161 (l 468251)
(b 162 (l 302888248293952705)
(l 283701)))))
(b 174 (b 167 (b 164 (l 177235)
(l 546583903249))
(b 169 (l 419073)
(b 170 (l 282615565505)
(l 495050603539))))
(b 178 (b 175 (l 530246381742863005660291)
(b 177 (l 282468746311)
(l 372910609437)))
(b 179 (l 453771)
(b 180 (l 289931)
(l 497581933671)))))))
(b 215 (b 200 (b 188 (b 184 (b 183 (l 375945)
(l 451650064802260011))
(b 185 (l 250371712053)
(b 186 (l 495025777957)
(l 398535))))
(b 195 (b 194 (l 367953)
(l 244909))
(b 198 (l 460837549690385601)
(b 199 (l 314624464095)
(l 194360976413)))))
(b 207 (b 204 (b 201 (l 282405831691)
(l 478657))
(b 205 (l 289454324949566505)
(b 206 (l 501902419093)
(l 684878685248173293200155419170331075710053))))
(b 211 (b 209 (l 430865404989)
(b 210 (l 355519)
(l 474533)))
(b 212 (l 430682760229)
(b 213 (l 426677427477)
(l 536150797349))))))
(b 233 (b 224 (b 220 (b 217 (l 472125)
(l 410691))
(b 221 (l 495321316425)
(b 223 (l 406757)
(l 426482240595))))
(b 229 (b 228 (l 152715)
(l 287923))
(b 230 (l 490994738237)
(b 232 (l 361585)
(l 336174697579)))))
(b 240 (b 235 (b 234 (l 468075)
(l 336344702025))
(b 238 (l 459913)
(b 239 (l 487724871605996611)
(l 539608115333239850337287))))
(b 250 (b 244 (l 289929)
(b 248 (l 392499)
(l 287883)))
(b 251 (l 375099882527)
(b 252 (l 501594025193)
(l 462941203563))))))))

set_option maxRecDepth 4000 in
private def t2 : Index :=
  (b 315 (b 284 (b 269 (b 261 (b 255 (b 254 (l 314597)
(l 303050952210103459))
(b 257 (l 314565)
(b 258 (l 514378185781)
(l 194453318723))))
(b 264 (b 263 (l 388209)
(l 171055))
(b 266 (l 410983)
(b 267 (l 601095792599632086133773)
(l 474369)))))
(b 276 (b 272 (b 270 (l 246813)
(l 355646651445))
(b 274 (l 565537126198220126575635)
(b 275 (l 497181377553)
(l 501732267091))))
(b 279 (b 278 (l 392383)
(l 339155))
(b 280 (l 525913369536197763)
(b 281 (l 465174766723)
(l 381981))))))
(b 299 (b 290 (b 286 (b 285 (l 355483292799)
(l 578199420415209596653398998045))
(b 287 (l 523027031399)
(b 289 (l 211727516703)
(l 536218078477))))
(b 294 (b 293 (l 247007)
(l 552875642932444383))
(b 295 (l 111639)
(b 298 (l 521636268951604237)
(l 429103)))))
(b 307 (b 304 (b 302 (l 246845)
(l 539373526326721597))
(b 305 (l 355741261041)
(b 306 (l 367755)
(l 256814316623))))
(b 310 (b 308 (l 514648759567)
(b 309 (l 502813)
(l 355420365961)))
(b 311 (l 535985306901)
(b 313 (l 562326930898259003)
(l 140395)))))))
(b 342 (b 325 (b 320 (b 317 (b 316 (l 80957)
(l 382263))
(b 318 (l 471801920861)
(b 319 (l 566527160193776873)
(l 474299856030147651))))
(b 322 (b 321 (l 318543)
(l 300129))
(b 323 (l 375861)
(b 324 (l 54315)
(l 521493)))))
(b 330 (b 327 (b 326 (l 372694391867)
(l 357605))
(b 328 (l 238821)
(b 329 (l 452094948549)
(l 527441306821))))
(b 333 (b 332 (l 535943205907)
(l 601453157949230139215005))
(b 337 (l 392205)
(b 338 (l 375837)
(l 552884419483970589))))))
(b 356 (b 348 (b 344 (b 343 (l 372675679245)
(l 503095))
(b 345 (l 211540882535)
(b 346 (l 324667)
(l 521289))))
(b 351 (b 350 (l 338951)
(l 60427))
(b 352 (l 398563)
(b 354 (l 74771)
(l 494368380675034213)))))
(b 365 (b 358 (b 357 (l 449787)
(l 511443))
(b 359 (l 376031)
(b 360 (l 417907047467)
(l 130161))))
(b 368 (b 366 (l 417760189591)
(b 367 (l 367753)
(l 375869)))
(b 371 (l 548683907131831339)
(b 372 (l 465017375827)
(l 376119))))))))

set_option maxRecDepth 4000 in
private def t3 : Index :=
  (b 430 (b 403 (b 390 (b 383 (b 376 (b 375 (l 372839341099)
(l 459829))
(b 379 (l 361875387649)
(b 380 (l 453685)
(l 289845))))
(b 385 (b 384 (l 275493)
(l 185501))
(b 388 (l 566709601694909487)
(b 389 (l 232647)
(l 60423)))))
(b 396 (b 392 (b 391 (l 482140886027)
(l 511113))
(b 394 (l 411349072933)
(b 395 (l 475698398317)
(l 289821))))
(b 400 (b 397 (l 439576906951)
(l 115809))
(b 401 (l 429207)
(b 402 (l 234597)
(l 511472205538339044138055))))))
(b 418 (b 413 (b 405 (b 404 (l 201829)
(l 320781))
(b 409 (l 514774711567)
(b 411 (l 392275)
(l 459999))))
(b 415 (b 414 (l 320559)
(l 594337366704504989463715))
(b 416 (l 453855)
(b 417 (l 546787585247)
(l 474551)))))
(b 424 (b 420 (b 419 (l 462865798227)
(l 547037377807))
(b 422 (l 482174243923)
(b 423 (l 340585071635)
(l 283815))))
(b 427 (b 425 (l 453693)
(b 426 (l 621802190382451084122441411705590837)
(l 345191)))
(b 428 (l 203787)
(b 429 (l 546926126387)
(l 475994133511)))))))
(b 463 (b 445 (b 435 (b 432 (b 431 (l 452203961627)
(l 472231))
(b 433 (l 521295)
(b 434 (l 406617)
(l 419981838400029727))))
(b 440 (b 438 (l 406779)
(l 117055765523))
(b 441 (l 411493880861)
(b 444 (l 503215)
(l 499089)))))
(b 453 (b 450 (b 449 (l 171081)
(l 301777272037))
(b 451 (l 345129)
(b 452 (l 372753284293)
(l 540494152727))))
(b 459 (b 455 (l 109621)
(b 458 (l 521707)
(l 429333)))
(b 460 (l 68661)
(b 461 (l 419007)
(l 566579968531987605))))))
(b 475 (b 468 (b 465 (b 464 (l 515269)
(l 287773))
(b 466 (l 523100277849)
(b 467 (l 575475523917750742471853)
(l 314619))))
(b 471 (b 470 (l 330178159071833117)
(l 463167706173))
(b 473 (l 441387)
(b 474 (l 183319)
(l 490724199453)))))
(b 487 (b 480 (b 476 (l 318613)
(l 361809))
(b 484 (l 487687732962948227)
(b 485 (l 521583)
(l 573130854641198303))))
(b 490 (b 488 (l 263319)
(b 489 (l 431381)
(l 228459)))
(b 491 (l 375827)
(b 493 (l 44051)
(l 142359))))))))

set_option maxRecDepth 4000 in
private def t4 : Index :=
  (b 550 (b 523 (b 506 (b 499 (b 496 (b 495 (l 301785570341)
(l 228419))
(b 497 (l 497559221669)
(b 498 (l 195673)
(l 109629))))
(b 502 (b 501 (l 334228614335)
(l 419165))
(b 503 (l 439405134951)
(b 504 (l 318571)
(l 68669)))))
(b 515 (b 509 (b 507 (l 367669)
(l 388433))
(b 510 (l 318531)
(b 512 (l 431177)
(l 499155))))
(b 518 (b 517 (l 336239772839)
(l 418829))
(b 520 (l 539490085227478183)
(b 521 (l 501461894161)
(l 367645))))))
(b 538 (b 529 (b 526 (b 524 (l 482562198631)
(l 490808147053))
(b 527 (l 494566258345432227)
(b 528 (l 499247948923901085)
(l 497464818971))))
(b 533 (b 531 (l 201885)
(l 535852915791))
(b 535 (l 355501)
(b 537 (l 449583)
(l 521665)))))
(b 543 (b 540 (b 539 (l 357465)
(l 238681))
(b 541 (l 357627)
(b 542 (l 546999364841)
(l 546831703263))))
(b 546 (b 544 (l 505550304334457959)
(b 545 (l 282512786545)
(l 283905)))
(b 547 (l 535828077705)
(b 548 (l 475687734313)
(l 490743294995)))))))
(b 584 (b 567 (b 556 (b 552 (b 551 (l 429297)
(l 367677))
(b 553 (l 430940902437)
(b 554 (l 539767246014549263)
(l 553000619828405261))))
(b 561 (b 560 (l 385799678989)
(l 497343214629))
(b 562 (l 243960755297)
(b 566 (l 487705325463581827)
(l 429135)))))
(b 576 (b 573 (b 570 (l 589372609670299788651561)
(l 478311))
(b 574 (l 485427066300589333)
(b 575 (l 491070235685)
(l 216135))))
(b 580 (b 577 (l 535861552229)
(l 339237))
(b 581 (l 431345)
(b 583 (l 536123749689)
(l 565989240579338897046695))))))
(b 601 (b 594 (b 589 (b 587 (l 179360033823)
(l 546691151075))
(b 592 (l 503203)
(b 593 (l 452436659211)
(l 482958062954175582589971))))
(b 596 (b 595 (l 478249)
(l 340597728329))
(b 597 (l 452128556049)
(b 600 (l 441625)
(l 411424738315)))))
(b 607 (b 604 (b 602 (l 521675849321477191)
(l 474345))
(b 605 (l 407135986791)
(b 606 (l 491097830669)
(l 361984236555))))
(b 613 (b 609 (l 441411)
(b 611 (l 234669)
(l 546829440173)))
(b 614 (l 103513)
(b 615 (l 406575)
(l 546647043173))))))))

set_option maxRecDepth 4000 in
private def t5 : Index :=
  (b 675 (b 645 (b 630 (b 622 (b 619 (b 618 (l 521306252260854801)
(l 514555399407703099))
(b 620 (l 527649115179)
(b 621 (l 478561)
(l 546604952595))))
(b 626 (b 624 (l 465101294723)
(l 460756262896135307))
(b 627 (l 324619)
(b 628 (l 68627)
(l 140329)))))
(b 639 (b 632 (b 631 (l 91219)
(l 232455))
(b 636 (l 257107)
(b 637 (l 540521464999)
(l 518454158589455429151761))))
(b 641 (b 640 (l 216071)
(l 539589105708973313))
(b 643 (l 289959)
(b 644 (l 345185)
(l 246821))))))
(b 660 (b 651 (b 647 (b 646 (l 372778277895)
(l 314415))
(b 648 (l 514361408549)
(b 649 (l 431471)
(l 452090778881))))
(b 654 (b 653 (l 478587)
(l 355527296079))
(b 656 (l 463159526537)
(b 658 (l 381989)
(l 398629)))))
(b 668 (b 663 (b 661 (l 411414117413)
(l 256717823007))
(b 664 (l 257263)
(b 665 (l 478225)
(l 340383818993))))
(b 671 (b 669 (l 573478291908125967)
(b 670 (l 289037063331)
(l 11271)))
(b 673 (l 482549634211)
(b 674 (l 515161)
(l 487714056760906883)))))))
(b 708 (b 693 (b 681 (b 677 (b 676 (l 540355784099)
(l 553099925996866843))
(b 678 (l 382265)
(b 679 (l 195631)
(l 511407))))
(b 683 (b 682 (l 320591)
(l 410751))
(b 685 (l 502821)
(b 686 (l 388233)
(l 522968013973)))))
(b 701 (b 695 (b 694 (l 547058302035)
(l 121394746391))
(b 698 (l 471663416519)
(b 699 (l 140305)
(l 510995))))
(b 704 (b 702 (l 522943137189)
(b 703 (l 418973)
(l 495455489151)))
(b 705 (l 527535907967)
(b 706 (l 476109454593)
(l 452342318123))))))
(b 720 (b 713 (b 710 (b 709 (l 282508592237)
(l 29719))
(b 711 (l 375018251431)
(b 712 (l 275689)
(l 411433286693))))
(b 716 (b 714 (l 44069)
(l 171115))
(b 717 (l 406679)
(b 719 (l 449609)
(l 430672540719)))))
(b 726 (b 722 (b 721 (l 250231299139)
(l 450054296757))
(b 723 (l 498911)
(b 724 (l 211717074047)
(l 474351))))
(b 733 (b 730 (l 275469)
(b 731 (l 228375)
(l 498749)))
(b 734 (l 376121)
(b 735 (l 417804379179)
(l 48141))))))))

set_option maxRecDepth 4000 in
private def t6 : Index :=
  (b 803 (b 770 (b 755 (b 745 (b 740 (b 739 (l 540578127159)
(l 168670852119))
(b 741 (l 183393)
(b 744 (l 539642691950366753549469)
(l 333957930037))))
(b 749 (b 748 (l 429337)
(l 314519))
(b 750 (l 429163)
(b 751 (l 478335)
(l 431253)))))
(b 763 (b 759 (b 758 (l 429123)
(l 460033))
(b 760 (l 105501)
(b 762 (l 142433)
(l 453889))))
(b 767 (b 765 (l 290049)
(l 459813))
(b 768 (l 367783)
(b 769 (l 54313)
(l 453669))))))
(b 786 (b 780 (b 774 (b 771 (l 465067863077)
(l 203889))
(b 775 (l 406805)
(b 779 (l 431385)
(l 452157898075))))
(b 783 (b 782 (l 239552625815)
(l 472461))
(b 784 (l 42013)
(b 785 (l 439341950079)
(l 452115838053)))))
(b 791 (b 788 (b 787 (l 460089)
(l 501539593457))
(b 789 (l 355557)
(b 790 (l 105533)
(l 622334596209395578740751625736242369))))
(b 796 (b 792 (l 320795)
(b 794 (l 511143)
(l 397501275273532463)))
(b 799 (l 406601)
(b 802 (l 449909)
(l 521464730468234323)))))))
(b 833 (b 818 (b 811 (b 806 (b 804 (l 449615)
(l 228393))
(b 808 (l 314645)
(b 809 (l 487936183997039765)
(l 361501))))
(b 814 (b 813 (l 85039)
(l 62505))
(b 815 (l 472371)
(b 817 (l 152613)
(l 487766803348690051)))))
(b 825 (b 821 (b 819 (l 318505)
(l 465136981123))
(b 822 (l 393105279594669153)
(b 823 (l 238743)
(l 257197))))
(b 828 (b 826 (l 388149)
(b 827 (l 527667792927)
(l 511395)))
(b 830 (l 314441)
(b 832 (l 361695)
(l 452422034689))))))
(b 845 (b 839 (b 836 (b 834 (l 275695)
(l 523364420639))
(b 837 (l 336237692011)
(b 838 (l 154637)
(l 297626817553))))
(b 842 (b 840 (l 379095114789)
(l 406978632735))
(b 843 (l 485288424638757935)
(b 844 (l 109605)
(l 439331685687)))))
(b 854 (b 848 (b 846 (l 515341)
(l 472255))
(b 849 (l 521703)
(b 853 (l 68645)
(l 29713))))
(b 857 (b 855 (l 540141919251)
(b 856 (l 471757880549)
(l 546559155243)))
(b 858 (l 536239013061)
(b 860 (l 111675)
(l 374283637050010649164873))))))))

set_option maxRecDepth 4000 in
private def t7 : Index :=
  (b 920 (b 892 (b 878 (b 868 (b 864 (b 862 (l 388319)
(l 23571))
(b 865 (l 320619)
(b 866 (l 31755)
(l 473720909961888449926341))))
(b 870 (b 869 (l 300243)
(l 514739025167))
(b 874 (l 407012435011)
(b 875 (l 314681031697)
(l 388407)))))
(b 883 (b 880 (b 879 (l 406901)
(l 357653))
(b 881 (l 283881)
(b 882 (l 167001)
(l 406607))))
(b 887 (b 884 (l 269680178193)
(l 474285))
(b 888 (l 519423869194536115)
(b 889 (l 544521882687219894115345)
(l 367873))))))
(b 905 (b 899 (b 895 (b 894 (l 441447)
(l 324901))
(b 896 (l 283661)
(b 898 (l 460692459015527525)
(l 417800178929))))
(b 902 (b 901 (l 362198373387)
(l 539643980260101391))
(b 903 (l 238665)
(b 904 (l 472077)
(l 31751)))))
(b 911 (b 907 (b 906 (l 503181)
(l 521319))
(b 908 (l 282540049547)
(b 910 (l 460215)
(l 382259))))
(b 914 (b 912 (l 275613)
(b 913 (l 476128058387)
(l 471669562451)))
(b 916 (l 536066968655)
(b 917 (l 441385)
(l 385801593869)))))))
(b 960 (b 939 (b 934 (b 924 (b 921 (l 160815)
(l 511013))
(b 930 (l 130101)
(b 933 (l 546577827007)
(l 539516353283019865))))
(b 936 (b 935 (l 526084929693824367)
(l 447029811715710061))
(b 937 (l 243857925139)
(b 938 (l 503091)
(l 300039)))))
(b 947 (b 942 (b 940 (l 130077)
(l 345147))
(b 944 (l 562168663807218879)
(b 946 (l 521471134046309489)
(l 195663))))
(b 955 (b 950 (l 498855)
(b 954 (l 115783)
(l 283749)))
(b 956 (l 171031)
(b 958 (l 546905250967)
(l 449685))))))
(b 972 (b 967 (b 962 (b 961 (l 228479)
(l 99381))
(b 963 (l 495101248531)
(b 966 (l 419163)
(l 376115))))
(b 969 (b 968 (l 314411)
(l 282537952393))
(b 970 (l 527407643709)
(b 971 (l 324721)
(l 374988887123)))))
(b 979 (b 974 (b 973 (l 247017)
(l 441723))
(b 975 (l 539690159956089983)
(b 976 (l 565772468884305630839819)
(l 108524569629))))
(b 983 (b 980 (l 472147)
(b 982 (l 398673)
(l 523352071449)))
(b 984 (l 382301)
(b 986 (l 382185)
(l 471485299729))))))))

set_option maxRecDepth 4000 in
private def t8 : Index :=
  (b 1055 (b 1017 (b 1000 (b 993 (b 990 (b 988 (l 601358598161347455992845)
(l 238671))
(b 991 (l 539320798950997005)
(b 992 (l 454029)
(l 518357455200551437743387))))
(b 997 (b 996 (l 426737244432321609)
(l 497332595891))
(b 998 (l 491047320673)
(b 999 (l 375999)
(l 400519527467)))))
(b 1010 (b 1003 (b 1002 (l 546552769625)
(l 390963542770234415))
(b 1005 (l 80909)
(b 1006 (l 171111)
(l 104216939537))))
(b 1012 (b 1011 (l 527573660911)
(l 527451872353))
(b 1014 (l 499109)
(b 1016 (l 540382708743)
(l 430632676491))))))
(b 1036 (b 1024 (b 1020 (b 1019 (l 345287)
(l 460083))
(b 1022 (l 431127)
(b 1023 (l 540575691927)
(l 453939))))
(b 1029 (b 1026 (l 329935731785)
(l 502797))
(b 1030 (l 487612695555738713)
(b 1031 (l 419199)
(l 465193659523)))))
(b 1041 (b 1038 (b 1037 (l 515145)
(l 426431925307))
(b 1039 (l 468027)
(b 1040 (l 494665223179189597)
(l 471865704972645419))))
(b 1049 (b 1043 (l 439367214123)
(b 1046 (l 478539)
(l 246885)))
(b 1051 (l 514428517477)
(b 1053 (l 459967)
(l 275619)))))))
(b 1080 (b 1067 (b 1062 (b 1057 (b 1056 (l 498984059529430183)
(l 451913876736355341))
(b 1058 (l 142395)
(b 1061 (l 382053)
(l 406809))))
(b 1064 (b 1063 (l 175069303887)
(l 497506567251))
(b 1065 (l 536257924137)
(b 1066 (l 406635)
(l 514409643091)))))
(b 1075 (b 1070 (b 1069 (l 392281)
(l 548596240627322005))
(b 1071 (l 431207)
(b 1072 (l 406595)
(l 441471))))
(b 1077 (b 1076 (l 382035)
(l 522951300185))
(b 1078 (l 438172231895614487)
(b 1079 (l 514964237199807577)
(l 85071))))))
(b 1097 (b 1090 (b 1085 (b 1084 (l 297591368901)
(l 501499335703))
(b 1086 (l 502885)
(b 1088 (l 546668145831)
(l 472221))))
(b 1093 (b 1092 (l 429409)
(l 547113656839831565761555))
(b 1094 (l 505785675161062681)
(b 1096 (l 452088546543)
(l 453981)))))
(b 1102 (b 1099 (b 1098 (l 663286721205734798071558153840750111243503)
(l 290025))
(b 1100 (l 171025)
(b 1101 (l 232557)
(l 195733))))
(b 1105 (b 1103 (l 527294428233)
(b 1104 (l 314435)
(l 177303)))
(b 1106 (l 336105583797)
(b 1108 (l 540345226479)
(l 530100921851853854147637))))))))

set_option maxRecDepth 4000 in
private def t9 : Index :=
  (b 1174 (b 1135 (b 1123 (b 1115 (b 1112 (b 1110 (l 566854859588287585)
(l 244815))
(b 1113 (l 453645)
(b 1114 (l 289805)
(l 433393794126343679620167))))
(b 1120 (b 1118 (l 490908783659)
(l 566738197631083579))
(b 1121 (l 431457)
(b 1122 (l 429435)
(l 515151)))))
(b 1130 (b 1125 (b 1124 (l 573189987635495965)
(l 478597))
(b 1127 (l 287935)
(b 1129 (l 263271)
(l 205196985363))))
(b 1132 (b 1131 (l 474495)
(l 375891))
(b 1133 (l 85035)
(b 1134 (l 527458145311)
(l 494687845776504709553189))))))
(b 1155 (b 1144 (b 1141 (b 1139 (l 195651)
(l 497382700043))
(b 1142 (l 474309)
(b 1143 (l 357525)
(l 536213693589))))
(b 1150 (b 1145 (l 282628160705)
(l 515563))
(b 1151 (l 367923)
(b 1153 (l 452442981417)
(l 282458260541)))))
(b 1164 (b 1161 (b 1158 (l 320615)
(l 481724665586862897195983610917))
(b 1162 (l 478407)
(b 1163 (l 394314142893)
(l 244779))))
(b 1170 (b 1166 (l 452063300759)
(b 1167 (l 357657)
(l 482216273129)))
(b 1171 (l 495176741995)
(b 1172 (l 475773772907)
(l 390983340277351581)))))))
(b 1209 (b 1186 (b 1179 (b 1176 (b 1175 (l 515439)
(l 593887723007674051476637))
(b 1177 (l 357443)
(b 1178 (l 379300586563)
(l 111623))))
(b 1182 (b 1181 (l 320553)
(l 355375))
(b 1184 (l 404408435366716429)
(b 1185 (l 530181750320667691234377)
(l 171135)))))
(b 1195 (b 1189 (b 1188 (l 109581)
(l 475754820687))
(b 1190 (l 289875)
(b 1192 (l 345299)
(l 68621))))
(b 1205 (b 1196 (l 203913)
(b 1201 (l 345159)
(l 465212552323)))
(b 1207 (l 361785)
(b 1208 (l 511167)
(l 388353))))))
(b 1223 (b 1217 (b 1211 (b 1210 (l 115743)
(l 464979627055))
(b 1215 (l 502941)
(b 1216 (l 482361076773)
(l 362183578775))))
(b 1220 (b 1219 (l 355464270949)
(l 523373047023))
(b 1221 (l 450031283439)
(b 1222 (l 361862792209)
(l 297597574241)))))
(b 1231 (b 1227 (b 1224 (l 367965)
(l 367849))
(b 1228 (l 540563397655)
(b 1230 (l 37905)
(l 472227))))
(b 1236 (b 1232 (l 515515)
(b 1234 (l 540389223453)
(l 152659)))
(b 1239 (l 388409)
(b 1240 (l 411525553165)
(l 375965))))))))

set_option maxRecDepth 4000 in
private def t10 : Index :=
  (b 1299 (b 1268 (b 1256 (b 1249 (b 1244 (b 1243 (l 301827519531)
(l 300145))
(b 1245 (l 166985)
(b 1248 (l 109669)
(l 562208194365240549))))
(b 1251 (b 1250 (l 536041808913)
(l 452178752709))
(b 1253 (l 439253832771)
(b 1254 (l 439423937759)
(l 246957)))))
(b 1262 (b 1258 (b 1257 (l 463058943169)
(l 565703313602941759493167))
(b 1259 (l 451735753591942197)
(b 1260 (l 201775)
(l 345095))))
(b 1265 (b 1264 (l 355472616531)
(l 510989))
(b 1266 (l 244885)
(b 1267 (l 430792103085)
(l 339255))))))
(b 1283 (b 1276 (b 1272 (b 1270 (l 85059)
(l 573372770878141519))
(b 1273 (l 410695)
(b 1274 (l 60445)
(l 283829))))
(b 1279 (b 1277 (l 282414220307)
(l 540248824935))
(b 1280 (l 232627)
(b 1282 (l 468195)
(l 472245)))))
(b 1292 (b 1288 (b 1287 (l 355479)
(l 452147236019))
(b 1289 (l 468179)
(b 1290 (l 287983)
(l 257113))))
(b 1296 (b 1293 (l 410941)
(b 1294 (l 579870446894484169083975)
(l 490774690875)))
(b 1297 (l 185417)
(b 1298 (l 475832665099)
(l 575406267160431680580765)))))))
(b 1333 (b 1314 (b 1307 (b 1303 (b 1301 (l 256694783115)
(l 540387236905))
(b 1305 (l 62523)
(b 1306 (l 515179)
(l 406551))))
(b 1311 (b 1308 (l 276085034123)
(l 318523))
(b 1312 (l 515139)
(b 1313 (l 465088699523)
(l 438007290162981959)))))
(b 1322 (b 1317 (b 1315 (l 547085980172607189810213)
(l 367699))
(b 1318 (l 514493529251)
(b 1319 (l 183307)
(l 467979))))
(b 1326 (b 1323 (l 375981)
(l 535903253547))
(b 1327 (l 501675840675)
(b 1330 (l 449889)
(l 523234348111))))))
(b 1348 (b 1340 (b 1335 (b 1334 (l 324747)
(l 501659079903))
(b 1336 (l 336214563893)
(b 1338 (l 410631)
(l 329662999563))))
(b 1343 (b 1341 (l 535884680263)
(l 355605))
(b 1344 (l 417749693589)
(b 1346 (l 263265)
(l 367855)))))
(b 1356 (b 1350 (b 1349 (l 398647)
(l 472411))
(b 1351 (l 411401657373)
(b 1353 (l 497235887141)
(l 527378627835))))
(b 1359 (b 1357 (l 406631)
(b 1358 (l 183303)
(l 566722868524014971)))
(b 1360 (l 234647)
(b 1361 (l 501770062985)
(l 201879))))))))

set_option maxRecDepth 4000 in
private def t11 : Index :=
  (b 1430 (b 1388 (b 1373 (b 1368 (b 1365 (b 1363 (l 498879)
(l 355401))
(b 1366 (l 501449407819)
(b 1367 (l 246965)
(l 287901))))
(b 1370 (b 1369 (l 216201)
(l 565712370434142782031015))
(b 1371 (l 487819521947794455)
(b 1372 (l 589391261266579731674219)
(l 320609)))))
(b 1379 (b 1375 (b 1374 (l 111647)
(l 140359))
(b 1377 (l 459949)
(b 1378 (l 168647863303)
(l 519516440722003125))))
(b 1382 (b 1380 (l 546882120877)
(l 447027647043804221))
(b 1383 (l 394234352719)
(b 1385 (l 540615543851)
(l 355428785351))))))
(b 1411 (b 1404 (b 1394 (b 1392 (l 314471)
(l 465006890057))
(b 1399 (l 324745)
(b 1403 (l 140299)
(l 499037))))
(b 1406 (b 1405 (l 575217275803355951041729)
(l 502965))
(b 1407 (l 462844999009)
(b 1408 (l 300141)
(l 392469)))))
(b 1420 (b 1416 (b 1412 (l 357399)
(l 329681970199))
(b 1417 (l 472447)
(b 1419 (l 283877)
(l 522926183621))))
(b 1425 (b 1423 (l 546596650087)
(b 1424 (l 419085)
(l 367773)))
(b 1426 (l 495235282069)
(b 1427 (l 60435)
(l 495201573901)))))))
(b 1461 (b 1441 (b 1436 (b 1433 (b 1432 (l 392265)
(l 418863))
(b 1434 (l 355569)
(b 1435 (l 474293484586908853)
(l 482281182251))))
(b 1438 (b 1437 (l 514686545167)
(l 406907))
(b 1439 (l 379352916999)
(b 1440 (l 475838780489)
(l 289955)))))
(b 1450 (b 1445 (b 1444 (l 201801)
(l 195625))
(b 1446 (l 382299)
(b 1449 (l 441733)
(l 561997049511568557))))
(b 1457 (b 1453 (l 406545)
(b 1455 (l 177259)
(l 345119)))
(b 1459 (l 449663)
(b 1460 (l 177219)
(l 546942760025))))))
(b 1478 (b 1470 (b 1465 (b 1462 (l 357479)
(l 511474328996560613123175))
(b 1466 (l 566003140785691394587779)
(b 1469 (l 398355)
(l 407270155311))))
(b 1472 (b 1471 (l 361663)
(l 257071))
(b 1474 (l 503131)
(b 1477 (l 465321710723)
(l 105485)))))
(b 1487 (b 1483 (b 1482 (l 575065051963221261552719)
(l 314385))
(b 1485 (l 462991508589)
(b 1486 (l 374779055253)
(l 250224940055))))
(b 1492 (b 1489 (l 459957)
(b 1491 (l 345381)
(l 498972952999756993)))
(b 1494 (l 289973)
(b 1495 (l 449633)
(l 498771))))))))

set_option maxRecDepth 4000 in
private def t12 : Index :=
  (b 1555 (b 1527 (b 1512 (b 1503 (b 1500 (b 1498 (l 521415)
(l 282433094693))
(b 1501 (l 411496057909)
(b 1502 (l 608352603990960265226406110221)
(l 355371))))
(b 1508 (b 1506 (l 565945386777750103215127)
(l 367789))
(b 1509 (l 216117)
(b 1511 (l 301892617445)
(l 379397063877)))))
(b 1519 (b 1514 (b 1513 (l 565767836978356415642853)
(l 450245069931))
(b 1515 (l 565730817195731210804277)
(b 1516 (l 232477)
(l 392271))))
(b 1523 (b 1521 (l 369828748259317301546051)
(l 382181))
(b 1525 (l 521587826208492573)
(b 1526 (l 234575)
(l 498927))))))
(b 1542 (b 1534 (b 1530 (b 1529 (l 379044697167)
(l 72733))
(b 1531 (l 465315413123)
(b 1532 (l 589315161720654490897451)
(l 474159))))
(b 1537 (b 1536 (l 460659428586404887)
(l 447122144966581349))
(b 1538 (l 185493)
(b 1539 (l 515559)
(l 527608894475)))))
(b 1548 (b 1544 (b 1543 (l 388445)
(l 452392774889))
(b 1545 (l 228563)
(b 1546 (l 232509)
(l 515095))))
(b 1552 (b 1549 (l 503013)
(b 1550 (l 324637)
(l 553033792222362695)))
(b 1553 (l 183327)
(b 1554 (l 514570568911133779)
(l 505911038666896395)))))))
(b 1583 (b 1569 (b 1561 (b 1558 (b 1556 (l 357393)
(l 238609))
(b 1559 (l 499155596228222163)
(b 1560 (l 438159055088852029)
(l 103465))))
(b 1565 (b 1564 (l 287925)
(l 318535))
(b 1566 (l 451808381520499819)
(b 1568 (l 367779)
(l 411628260479)))))
(b 1575 (b 1571 (b 1570 (l 392235)
(l 324831))
(b 1572 (l 203861712645932045)
(b 1573 (l 142367)
(l 426377473175))))
(b 1578 (b 1577 (l 228363)
(l 394303458345))
(b 1579 (l 245932020743)
(b 1580 (l 394270143549)
(l 201771))))))
(b 1596 (b 1589 (b 1586 (b 1584 (l 482564572291)
(l 497097451943277280424971))
(b 1587 (l 379137070259)
(b 1588 (l 514858890456132739)
(l 465227246723))))
(b 1592 (b 1591 (l 318475)
(l 511139))
(b 1593 (l 419093)
(b 1594 (l 29703)
(l 429445)))))
(b 1605 (b 1600 (b 1599 (l 540200344743)
(l 478239))
(b 1603 (l 519489912988433535)
(b 1604 (l 361555)
(l 523077250197))))
(b 1608 (b 1606 (l 314465)
(b 1607 (l 300171)
(l 338981)))
(b 1612 (l 244777)
(b 1614 (l 160791)
(l 439237180423))))))))

set_option maxRecDepth 4000 in
private def t13 : Index :=
  (b 1678 (b 1641 (b 1630 (b 1624 (b 1620 (b 1618 (l 388197)
(l 367797))
(b 1621 (l 515113)
(b 1623 (l 460159)
(l 62471))))
(b 1626 (b 1625 (l 431493)
(l 454015))
(b 1628 (l 392475)
(b 1629 (l 390996586178862087)
(l 283737)))))
(b 1635 (b 1632 (b 1631 (l 482350306321)
(l 450106774779))
(b 1633 (l 482317003883)
(b 1634 (l 551674580554527905293343)
(l 546788510565210996966639))))
(b 1637 (b 1636 (l 290021)
(l 453829))
(b 1638 (l 519138017665023073)
(b 1639 (l 355395)
(l 472315))))))
(b 1661 (b 1648 (b 1643 (b 1642 (l 570188516021530833944496413366027323)
(l 238719))
(b 1646 (l 511157)
(b 1647 (l 515425)
(l 85009))))
(b 1653 (b 1651 (l 463020813349)
(l 91209))
(b 1656 (l 257097)
(b 1657 (l 441555)
(l 487823924289207309)))))
(b 1668 (b 1663 (b 1662 (l 487632759661137003)
(l 601183333467825600885863))
(b 1665 (l 468081)
(b 1667 (l 388335)
(l 487588641692060739))))
(b 1671 (b 1669 (l 232467)
(b 1670 (l 320571)
(l 521427)))
(b 1676 (l 392341)
(b 1677 (l 546609253395)
(l 515451)))))))
(b 1706 (b 1690 (b 1684 (b 1680 (b 1679 (l 374837853201)
(l 238689))
(b 1681 (l 234645)
(b 1682 (l 398593)
(l 509200686612422891478035))))
(b 1686 (b 1685 (l 419057)
(l 367963))
(b 1687 (l 523093832745)
(b 1688 (l 539756218428056847)
(l 398373)))))
(b 1699 (b 1694 (b 1692 (l 515089)
(l 474389))
(b 1695 (l 185781552141)
(b 1696 (l 392473)
(l 546867406197))))
(b 1702 (b 1700 (l 392299)
(b 1701 (l 497626276943)
(l 521227)))
(b 1704 (l 324627)
(b 1705 (l 287973)
(l 392259))))))
(b 1721 (b 1712 (b 1708 (b 1707 (l 287941)
(l 19467))
(b 1709 (l 234603)
(b 1710 (l 501556319545)
(l 536161227883))))
(b 1716 (b 1714 (l 361629)
(l 546698571571767681455171))
(b 1718 (l 211597524069)
(b 1720 (l 263367)
(l 426551686337)))))
(b 1729 (b 1724 (b 1723 (l 246873)
(l 527636360433))
(b 1725 (l 514415934553)
(b 1726 (l 203813)
(l 539582495586532603))))
(b 1737 (b 1733 (l 345197)
(b 1735 (l 400599153747)
(l 382203)))
(b 1739 (l 91215)
(b 1740 (l 562300677984087119)
(l 521223))))))))

set_option maxRecDepth 4000 in
private def t14 : Index :=
  (b 1818 (b 1784 (b 1762 (b 1753 (b 1746 (b 1744 (l 426888977013941361)
(l 177255))
(b 1750 (l 548492811317562375)
(b 1752 (l 449867)
(l 506761604424354597036046310447))))
(b 1756 (b 1754 (l 439205598305)
(l 166935))
(b 1760 (l 160785)
(b 1761 (l 502873)
(l 385713671335)))))
(b 1770 (b 1764 (b 1763 (l 503035)
(l 367813))
(b 1768 (l 244863)
(b 1769 (l 177193)
(l 216231))))
(b 1775 (b 1773 (l 99411)
(l 54303))
(b 1776 (l 171079)
(b 1777 (l 515199)
(l 511359))))))
(b 1796 (b 1790 (b 1787 (b 1786 (l 521556921765004479)
(l 511205))
(b 1788 (l 514808298767)
(b 1789 (l 536003771421)
(l 375897))))
(b 1792 (b 1791 (l 91179)
(l 471434902779))
(b 1794 (l 257067)
(b 1795 (l 361645)
(l 324775)))))
(b 1805 (b 1800 (b 1798 (l 497534012643)
(l 498869))
(b 1801 (l 497225473035)
(b 1804 (l 297708797025)
(l 450119240807))))
(b 1809 (b 1806 (l 482539357293)
(b 1807 (l 185367)
(l 300085)))
(b 1810 (l 519336101779045407)
(b 1813 (l 471830565750068271)
(l 515169)))))))
(b 1847 (b 1832 (b 1827 (b 1823 (b 1822 (l 495044326431)
(l 300061))
(b 1825 (l 553326262109877321)
(b 1826 (l 426906655216989377)
(l 497291081871688006290541))))
(b 1829 (b 1828 (l 468077)
(l 166953))
(b 1830 (l 406859)
(b 1831 (l 429373)
(l 449925)))))
(b 1840 (b 1835 (b 1834 (l 74799)
(l 431315))
(b 1838 (l 429067)
(b 1839 (l 177169)
(l 171015))))
(b 1843 (b 1841 (l 431175)
(b 1842 (l 282407928845)
(l 482203563135)))
(b 1844 (l 300255)
(b 1846 (l 460027)
(l 475761093741))))))
(b 1861 (b 1854 (b 1849 (b 1848 (l 289881)
(l 453883))
(b 1852 (l 290043)
(b 1853 (l 497527591997)
(l 474155))))
(b 1856 (b 1855 (l 361635)
(l 418965))
(b 1857 (l 185447)
(b 1860 (l 318757)
(l 431421)))))
(b 1874 (b 1868 (b 1865 (l 339251)
(l 523276555275))
(b 1870 (l 449735)
(b 1873 (l 406587)
(l 501552081943))))
(b 1883 (b 1879 (l 429063)
(b 1880 (l 439455216737)
(l 185385)))
(b 1885 (l 460610985832596533)
(b 1887 (l 388259)
(l 410961))))))))

set_option maxRecDepth 4000 in
private def t15 : Index :=
  (b 1941 (b 1914 (b 1902 (b 1894 (b 1891 (b 1890 (l 418883)
(l 232485))
(b 1892 (l 263379)
(b 1893 (l 152665)
(l 355609097457))))
(b 1897 (b 1896 (l 548789866217073813)
(l 514604678413))
(b 1898 (l 263239)
(b 1900 (l 237605737311880221)
(l 282500203621)))))
(b 1908 (b 1905 (b 1904 (l 511223034681646459784215)
(l 452052720677))
(b 1906 (l 565558095420094913199151)
(b 1907 (l 361653)
(l 140397))))
(b 1910 (b 1909 (l 345267)
(l 521779231572898895))
(b 1911 (l 497439618437)
(b 1912 (l 320739)
(l 283799))))))
(b 1925 (b 1920 (b 1917 (b 1916 (l 381999)
(l 287833))
(b 1918 (l 357193127438779475)
(b 1919 (l 301984726063)
(l 336302668913))))
(b 1922 (b 1921 (l 495153425497)
(l 441375))
(b 1923 (l 275963440235)
(b 1924 (l 355431)
(l 340415132799)))))
(b 1933 (b 1928 (b 1926 (l 320583)
(l 91203))
(b 1929 (l 379581370301793341)
(b 1932 (l 37899)
(l 527489801599))))
(b 1936 (b 1934 (l 318577)
(b 1935 (l 393303210983578697)
(l 546567433449)))
(b 1937 (l 419175)
(b 1940 (l 388277)
(l 392215)))))))
(b 1976 (b 1955 (b 1948 (b 1943 (b 1942 (l 552869054458657811)
(l 398643))
(b 1945 (l 498885)
(b 1947 (l 324921)
(l 426484526121))))
(b 1950 (b 1949 (l 282644954305)
(l 234519))
(b 1951 (l 372687498908980241)
(b 1952 (l 201751)
(l 465038347367)))))
(b 1969 (b 1961 (b 1960 (l 526166289213209893)
(l 540368428225))
(b 1962 (l 589587177134682839102561)
(b 1968 (l 275499)
(l 37895))))
(b 1973 (b 1970 (l 521509)
(b 1971 (l 375855)
(l 48171)))
(b 1974 (l 385566999899)
(b 1975 (l 398527)
(l 404474418773136403))))))
(b 1998 (b 1985 (b 1979 (b 1978 (l 487559989883440169)
(l 472341))
(b 1983 (l 497437428935)
(b 1984 (l 474219)
(l 430758333567))))
(b 1990 (b 1989 (l 468369)
(l 521365686142166023))
(b 1991 (l 392295)
(b 1992 (l 60429)
(l 283721)))))
(b 2004 (b 2000 (b 1999 (l 511065)
(l 234599))
(b 2001 (l 536060834889)
(b 2002 (l 201831)
(l 465300718723))))
(b 2009 (b 2006 (l 451639102072407191)
(b 2007 (l 468147)
(l 514480946327)))
(b 2011 (l 339045)
(b 2014 (l 203967)
(l 482392538153))))))))

set_option maxRecDepth 4000 in
private def t16 : Index :=
  (b 2080 (b 2046 (b 2027 (b 2020 (b 2017 (b 2016 (l 398685)
(l 417930269847))
(b 2018 (l 355345)
(b 2019 (l 453901)
(l 290061))))
(b 2023 (b 2021 (l 154703)
(l 167009))
(b 2025 (l 482159596585)
(b 2026 (l 211570314379)
(l 539690999521408506332317)))))
(b 2036 (b 2031 (b 2028 (l 453679)
(l 289839))
(b 2033 (l 526236623559857165)
(b 2034 (l 494520113571425411)
(l 171039))))
(b 2041 (b 2040 (l 497519088767)
(l 392545))
(b 2043 (l 449747)
(b 2045 (l 502935)
(l 521329))))))
(b 2064 (b 2052 (b 2049 (b 2047 (l 464948169745)
(l 471447221301))
(b 2050 (l 361701)
(b 2051 (l 103483)
(l 379237549075))))
(b 2057 (b 2053 (l 501625484487)
(l 501916869831))
(b 2061 (l 339183)
(b 2062 (l 511439)
(l 297679303709)))))
(b 2070 (b 2067 (b 2065 (l 275605)
(l 539611050812921103))
(b 2068 (l 471705144379)
(b 2069 (l 314781670413)
(l 540439645215))))
(b 2073 (b 2071 (l 472305)
(b 2072 (l 392571)
(l 525948559996337303)))
(b 2074 (l 593531138185922268899233125423)
(b 2078 (l 382229)
(l 283727)))))))
(b 2108 (b 2095 (b 2087 (b 2083 (b 2082 (l 388325)
(l 495386488005))
(b 2084 (l 228461)
(b 2086 (l 411261191241)
(l 495078001801))))
(b 2090 (b 2088 (l 539386810570390601)
(l 288013))
(b 2092 (l 398437)
(b 2093 (l 288948859965)
(l 234513)))))
(b 2100 (b 2097 (b 2096 (l 201745)
(l 382025))
(b 2098 (l 334048289839)
(b 2099 (l 288907050043)
(l 431135))))
(b 2103 (b 2101 (l 80969)
(l 527497800751))
(b 2106 (l 450205412479)
(b 2107 (l 142473)
(l 417772669999))))))
(b 2126 (b 2116 (b 2110 (b 2109 (l 282575701165)
(l 503245))
(b 2111 (l 515131)
(b 2112 (l 449543)
(l 406755))))
(b 2123 (b 2120 (l 499097)
(l 406739))
(b 2124 (l 502857)
(b 2125 (l 418839)
(l 459927)))))
(b 2132 (b 2129 (b 2127 (l 406599)
(l 203877))
(b 2130 (l 475826308149)
(b 2131 (l 394353994903)
(l 283691))))
(b 2138 (b 2133 (l 465063513215)
(b 2135 (l 501581518117)
(l 339101)))
(b 2139 (l 495380206831)
(b 2140 (l 472107)
(l 355425))))))))

set_option maxRecDepth 4000 in
private def t17 : Index :=
  (b 2205 (b 2173 (b 2157 (b 2152 (b 2146 (b 2145 (l 397893156806475509832817)
(l 367885))
(b 2150 (l 406845)
(b 2151 (l 515461)
(l 406539))))
(b 2154 (b 2153 (l 394140110035)
(l 523005666347))
(b 2155 (l 367663)
(b 2156 (l 498939)
(l 263199)))))
(b 2165 (b 2160 (b 2158 (l 514575318257)
(l 314439))
(b 2161 (l 490767)
(b 2163 (l 91159)
(l 269533352991))))
(b 2168 (b 2166 (l 345311)
(l 382193))
(b 2169 (l 282565215395)
(b 2170 (l 565933913666571449011297)
(l 562120233518875727))))))
(b 2187 (b 2179 (b 2175 (b 2174 (l 514405448783)
(l 439268754493))
(b 2176 (l 256833117333)
(b 2178 (l 243939832891)
(l 324915))))
(b 2182 (b 2181 (l 589169877925372720551039)
(l 201855))
(b 2183 (l 382031)
(b 2184 (l 482400848907)
(l 336113913023)))))
(b 2195 (b 2190 (b 2188 (l 540301258005)
(l 290069))
(b 2191 (l 446990274473950279)
(b 2193 (l 472513)
(l 503025))))
(b 2198 (b 2196 (l 495459941485)
(b 2197 (l 553344047821305115)
(l 300069)))
(b 2199 (l 418857)
(b 2203 (l 287895)
(l 154731)))))))
(b 2235 (b 2220 (b 2213 (b 2209 (b 2207 (l 553227454283924533)
(l 392289))
(b 2210 (l 630243832672661979991832157251)
(b 2211 (l 340576726089)
(l 105561))))
(b 2216 (b 2215 (l 257127)
(l 205096334355))
(b 2217 (l 548822746366448737)
(b 2218 (l 374974262445)
(l 352729078168753249)))))
(b 2226 (b 2223 (b 2222 (l 451518031065187509)
(l 394316270599))
(b 2224 (l 246827)
(b 2225 (l 497167000929)
(l 539709970492781779))))
(b 2232 (b 2227 (l 565553267114742266383413)
(b 2231 (l 468021)
(l 357447)))
(b 2233 (l 238663)
(b 2234 (l 297582955533)
(l 382319))))))
(b 2252 (b 2242 (b 2238 (b 2237 (l 400550880297)
(l 257065))
(b 2239 (l 375887)
(b 2241 (l 80939)
(l 544424974186193341303837))))
(b 2247 (b 2246 (l 467997)
(l 142389))
(b 2250 (l 72717)
(b 2251 (l 410685)
(l 357693)))))
(b 2257 (b 2254 (b 2253 (l 324841)
(l 203933))
(b 2255 (l 195591)
(b 2256 (l 460910207702291529)
(l 385632007179))))
(b 2262 (b 2258 (l 302012146699)
(b 2261 (l 177211)
(l 580094005505260851964957)))
(b 2263 (l 527252552883)
(b 2265 (l 490934207739)
(l 472345))))))))

set_option maxRecDepth 4000 in
private def t18 : Index :=
  (b 2324 (b 2291 (b 2277 (b 2272 (b 2268 (b 2267 (l 263281)
(l 340390073411))
(b 2269 (l 418833)
(b 2271 (l 472171)
(l 183357))))
(b 2274 (b 2273 (l 490763990027)
(l 501493122085))
(b 2275 (l 474215)
(b 2276 (l 495065695473)
(l 318643)))))
(b 2282 (b 2279 (b 2278 (l 514878668679752867)
(l 514793604367))
(b 2280 (l 475920622665)
(b 2281 (l 290033)
(l 511127))))
(b 2287 (b 2283 (l 539793614980742283)
(l 539617521321487433))
(b 2288 (l 505939548874042561)
(b 2289 (l 478237)
(l 74819))))))
(b 2307 (b 2297 (b 2294 (b 2292 (l 630519418174686375107823283261)
(l 426814322030906469))
(b 2295 (l 407211664497)
(b 2296 (l 475750822919)
(l 350308007096329223))))
(b 2300 (b 2298 (l 345107)
(l 497185854637))
(b 2305 (l 216165)
(b 2306 (l 91153)
(l 471405270087)))))
(b 2316 (b 2309 (b 2308 (l 269527163957)
(l 171117))
(b 2311 (l 501671496787)
(b 2314 (l 13319)
(l 527678414101))))
(b 2319 (b 2317 (l 511499877853498633815171)
(b 2318 (l 216147)
(l 553304439412395067)))
(b 2322 (l 503067)
(b 2323 (l 495371559965)
(l 501763624007)))))))
(b 2352 (b 2337 (b 2331 (b 2326 (b 2325 (l 474465)
(l 523194582165))
(b 2328 (l 324709)
(b 2329 (l 514478849173)
(l 339125))))
(b 2334 (b 2333 (l 103435)
(l 275479))
(b 2335 (l 498735)
(b 2336 (l 203949)
(l 367689)))))
(b 2343 (b 2340 (b 2339 (l 382101)
(l 511253))
(b 2341 (l 471680138467)
(b 2342 (l 152655)
(l 48151))))
(b 2347 (b 2344 (l 530509231766556585983113)
(l 459819))
(b 2348 (l 536281017711)
(b 2349 (l 523052077119195749370891)
(l 303914312945))))))
(b 2362 (b 2357 (b 2354 (b 2353 (l 594099838017723790664765)
(l 463203452011))
(b 2355 (l 483008825413753617235015)
(b 2356 (l 474491)
(l 514434808939))))
(b 2359 (b 2358 (l 318601)
(l 398499))
(b 2360 (l 246851)
(b 2361 (l 515283)
(l 535874098457)))))
(b 2367 (b 2364 (b 2363 (l 514392865859)
(l 282634458305))
(b 2365 (l 502933)
(b 2366 (l 440484353593605191046337)
(l 515143))))
(b 2370 (b 2368 (l 521617)
(b 2369 (l 474129)
(l 109647)))
(b 2371 (l 194409239559)
(b 2373 (l 382019)
(l 452160013331))))))))

set_option maxRecDepth 4000 in
private def t19 : Index :=
  (b 2435 (b 2406 (b 2391 (b 2386 (b 2379 (b 2375 (l 462970746095)
(l 491152030787))
(b 2383 (l 244747)
(b 2385 (l 275559)
(l 406559))))
(b 2388 (b 2387 (l 515389)
(l 84999))
(b 2389 (l 546722786585)
(b 2390 (l 521673)
(l 345255)))))
(b 2396 (b 2393 (b 2392 (l 566340187031993433)
(l 527319538735))
(b 2394 (l 394219744383)
(b 2395 (l 485415884185293867)
(l 490720140451))))
(b 2400 (b 2398 (l 355659)
(l 502851))
(b 2401 (l 460219)
(b 2405 (l 460059)
(l 453915))))))
(b 2421 (b 2414 (b 2408 (b 2407 (l 367857)
(l 275497))
(b 2409 (l 521355)
(b 2410 (l 514699140367)
(l 398517))))
(b 2417 (b 2416 (l 142355)
(l 471491197993))
(b 2418 (l 394358213663)
(b 2419 (l 440774889773157728881821)
(l 406821)))))
(b 2428 (b 2425 (b 2422 (l 501889743979)
(l 385556261931))
(b 2426 (l 487879048263183491)
(b 2427 (l 216221)
(l 375875))))
(b 2432 (b 2430 (l 104246348843)
(b 2431 (l 566335625789434977)
(l 511217)))
(b 2433 (l 160839)
(b 2434 (l 361741)
(l 536299949327)))))))
(b 2466 (b 2449 (b 2443 (b 2437 (b 2436 (l 521683)
(l 498839))
(b 2441 (l 372650390565)
(b 2442 (l 478227)
(l 361519))))
(b 2445 (b 2444 (l 511349)
(l 154647))
(b 2446 (l 503143)
(b 2447 (l 459925)
(l 535880211637)))))
(b 2455 (b 2451 (b 2450 (l 195615)
(l 453781))
(b 2452 (l 329946262677)
(b 2454 (l 324765)
(l 474239))))
(b 2462 (b 2457 (l 462926812497)
(b 2458 (l 160779)
(l 320621)))
(b 2463 (l 54301)
(b 2464 (l 392523)
(l 388365))))))
(b 2480 (b 2474 (b 2470 (b 2469 (l 487579961594612795)
(l 521353))
(b 2472 (l 536312481049)
(b 2473 (l 339173)
(l 388143))))
(b 2477 (b 2475 (l 530209499386126546578629)
(l 404245649720222739))
(b 2478 (l 418049700881)
(b 2479 (l 453739)
(l 289899)))))
(b 2487 (b 2484 (b 2483 (l 459843)
(l 314806860853))
(b 2485 (l 453699)
(b 2486 (l 289859)
(l 48145))))
(b 2491 (b 2488 (l 183463)
(b 2490 (l 468135)
(l 357407)))
(b 2492 (l 497244415007)
(b 2494 (l 62517)
(l 523202878567))))))))

set_option maxRecDepth 4000 in
private def t20 : Index :=
  (b 2554 (b 2520 (b 2507 (b 2500 (b 2497 (b 2496 (l 406641)
(l 160775))
(b 2498 (l 318517)
(b 2499 (l 228381)
(l 511343))))
(b 2502 (b 2501 (l 535842491565)
(l 429457))
(b 2504 (l 523395945495)
(b 2506 (l 392251)
(l 487942787509025805)))))
(b 2514 (b 2510 (b 2508 (l 179460699165)
(l 216237))
(b 2512 (l 472087)
(b 2513 (l 362120797213)
(l 234555))))
(b 2516 (b 2515 (l 372797256775)
(l 201787))
(b 2518 (l 498761)
(b 2519 (l 154665)
(l 345125))))))
(b 2533 (b 2527 (b 2523 (b 2522 (l 287893)
(l 429235))
(b 2524 (l 468387)
(b 2525 (l 393261384494818327)
(l 300265))))
(b 2530 (b 2528 (l 482486832241)
(l 228413))
(b 2531 (l 152643)
(b 2532 (l 476044498321)
(l 367899)))))
(b 2542 (b 2538 (b 2534 (l 318687)
(l 501612868781))
(b 2539 (l 439436600513)
(b 2540 (l 177163)
(l 362179499021))))
(b 2548 (b 2543 (l 450043894845)
(b 2544 (l 465139080323)
(l 418087535767)))
(b 2552 (l 287851)
(b 2553 (l 562318186468627559)
(l 491141862629)))))))
(b 2584 (b 2569 (b 2559 (b 2556 (b 2555 (l 287811)
(l 398533))
(b 2557 (l 511419)
(b 2558 (l 511259)
(l 109635))))
(b 2563 (b 2560 (l 195697)
(l 495103216803))
(b 2565 (l 275583)
(b 2568 (l 103455)
(l 226730613897)))))
(b 2577 (b 2574 (b 2572 (l 478627)
(l 452191190063))
(b 2575 (l 175094471753)
(b 2576 (l 426882373436769369)
(l 283689))))
(b 2580 (b 2578 (l 404362176446590145)
(l 177159))
(b 2581 (l 449645)
(b 2582 (l 392391)
(l 85023))))))
(b 2599 (b 2592 (b 2588 (b 2586 (l 472105)
(l 498929))
(b 2589 (l 430840110097)
(b 2590 (l 523415035151)
(l 234695))))
(b 2595 (b 2594 (l 203973)
(l 340547322903))
(b 2597 (l 462838711333)
(b 2598 (l 514346728471)
(l 523303461929)))))
(b 2605 (b 2601 (b 2600 (l 526258465603226635)
(l 374854661217))
(b 2602 (l 385768203377)
(b 2603 (l 561988403742475541)
(l 429193))))
(b 2610 (b 2606 (l 367723)
(b 2609 (l 381975)
(l 573141602838610991)))
(b 2611 (l 544660233261147556494359)
(b 2612 (l 367683)
(l 232629))))))))

set_option maxRecDepth 4000 in
private def t21 : Index :=
  (b 2688 (b 2647 (b 2631 (b 2624 (b 2616 (b 2615 (l 244767)
(l 54291))
(b 2617 (l 473778434318748284470285)
(b 2620 (l 468005)
(l 216245))))
(b 2626 (b 2625 (l 546565358665)
(l 540125146599))
(b 2629 (l 536092005447)
(b 2630 (l 263307)
(l 535909397523)))))
(b 2640 (b 2636 (b 2633 (l 441567)
(l 552842595216518421))
(b 2637 (l 535867567141)
(b 2638 (l 320691)
(l 546917660252226674920455))))
(b 2644 (b 2641 (l 441405)
(l 472443))
(b 2645 (l 246887)
(b 2646 (l 546768862519)
(l 340566234129))))))
(b 2665 (b 2657 (b 2654 (b 2651 (l 565622598095929624247399)
(l 239464535051))
(b 2655 (l 573150646089757713)
(b 2656 (l 522957745225)
(l 501707297895))))
(b 2660 (b 2659 (l 320651)
(l 573425541098910829))
(b 2662 (l 110678307859)
(b 2663 (l 471726406679)
(l 501476273175)))))
(b 2679 (b 2671 (b 2668 (l 318483)
(l 258814845969))
(b 2674 (l 514365602857)
(b 2675 (l 154751)
(l 115813))))
(b 2684 (b 2680 (l 355555)
(b 2683 (l 381993)
(l 536174111847)))
(b 2686 (l 526139759136947241)
(b 2687 (l 339195)
(l 355539)))))))
(b 2725 (b 2710 (b 2694 (b 2691 (b 2690 (l 418875)
(l 276095489031))
(b 2692 (l 329753195551)
(b 2693 (l 115795)
(l 355399))))
(b 2706 (b 2697 (l 361713)
(l 539694562297390117))
(b 2707 (l 382305)
(b 2708 (l 527250726337)
(l 487764492679289909)))))
(b 2716 (b 2712 (b 2711 (l 361551)
(l 523376942177))
(b 2713 (l 523209391207)
(b 2715 (l 372920917035)
(l 459799))))
(b 2720 (b 2718 (l 465151675523)
(b 2719 (l 372600267913)
(l 453655)))
(b 2722 (l 289815)
(b 2723 (l 465004792903)
(l 269214527748480029))))))
(b 2741 (b 2735 (b 2728 (b 2727 (l 426981361766720571)
(l 257083))
(b 2732 (l 539723209853234447)
(b 2733 (l 283775)
(l 503137))))
(b 2737 (b 2736 (l 515185)
(l 375849))
(b 2738 (l 407339314217)
(b 2740 (l 471793386513)
(l 472191)))))
(b 2747 (b 2743 (b 2742 (l 565523433342423797087249)
(l 465262933123))
(b 2744 (l 429109)
(b 2746 (l 228519)
(l 392419))))
(b 2754 (b 2750 (l 573566903844580573260429790219)
(b 2753 (l 381969)
(l 171069)))
(b 2755 (l 431451797716024337)
(b 2756 (l 234723)
(l 282443580463))))))))

set_option maxRecDepth 4000 in
private def t22 : Index :=
  (b 2828 (b 2789 (b 2770 (b 2763 (b 2759 (b 2758 (l 601418592591102365371589)
(l 449928551591))
(b 2760 (l 449715)
(b 2762 (l 491160730695)
(l 376161))))
(b 2765 (b 2764 (l 485284129646286035)
(l 527605003373))
(b 2767 (l 582966396940869567767673747727864855)
(b 2769 (l 398587)
(l 498887205957375047)))))
(b 2780 (b 2773 (b 2771 (l 289895)
(l 201799))
(b 2777 (l 474062497070101535)
(b 2779 (l 573104470529356897)
(l 471518842079))))
(b 2785 (b 2781 (l 411575628813)
(l 498969))
(b 2786 (l 523024858123)
(b 2788 (l 464937683975)
(l 521356980130319421))))))
(b 2806 (b 2799 (b 2793 (b 2791 (l 505574478765646871)
(l 548387262494245961))
(b 2794 (l 523049829853918504528919)
(b 2796 (l 426763647605511179)
(l 201739))))
(b 2802 (b 2801 (l 68631)
(l 160881))
(b 2804 (l 203865)
(b 2805 (l 257223)
(l 345279)))))
(b 2818 (b 2809 (b 2807 (l 501898132497)
(l 314787802129))
(b 2815 (l 431327)
(b 2817 (l 482480378983)
(l 411021))))
(b 2823 (b 2819 (l 431165)
(b 2820 (l 453985)
(l 361755)))
(b 2824 (l 431415)
(b 2827 (l 411250705535)
(l 514455780479)))))))
(b 2862 (b 2845 (b 2837 (b 2833 (b 2830 (l 474501)
(l 263221))
(b 2835 (l 245894384671)
(b 2836 (l 201735)
(l 382079))))
(b 2839 (b 2838 (l 54309)
(l 523289113779))
(b 2840 (l 539988396996469434987621)
(b 2843 (l 471516445775)
(l 109671)))))
(b 2851 (b 2847 (b 2846 (l 263197)
(l 505946158577055057))
(b 2849 (l 345321)
(b 2850 (l 430892489795)
(l 454011))))
(b 2858 (b 2852 (l 388379)
(b 2856 (l 37917)
(l 485446833981731923)))
(b 2859 (l 468855481979180149834903)
(b 2861 (l 459793)
(l 246881))))))
(b 2876 (b 2867 (b 2864 (b 2863 (l 345101)
(l 589677244467699697083433))
(b 2865 (l 539413011892550753)
(b 2866 (l 521510838869503023)
(l 263391))))
(b 2871 (b 2870 (l 314777381929)
(l 546710015155))
(b 2873 (l 535821755699)
(b 2875 (l 440472860352337442573353)
(l 263229)))))
(b 2883 (b 2880 (b 2877 (l 171027)
(l 99407))
(b 2881 (l 318721)
(b 2882 (l 410815)
(l 62501))))
(b 2889 (b 2885 (l 177265)
(b 2887 (l 501853901855)
(l 333972749421)))
(b 2890 (l 361753)
(b 2891 (l 314507)
(l 441763))))))))

set_option maxRecDepth 4000 in
private def t23 : Index :=
  (b 2965 (b 2923 (b 2906 (b 2899 (b 2894 (b 2893 (l 375935)
(l 379143191595))
(b 2896 (l 320735)
(b 2897 (l 407104756839)
(l 275515))))
(b 2902 (b 2900 (l 540206793795)
(l 502881))
(b 2903 (l 195763)
(b 2905 (l 490900612157)
(l 521635)))))
(b 2917 (b 2909 (b 2908 (l 60463)
(l 320823))
(b 2911 (l 152593)
(b 2916 (l 429075)
(l 297702544577))))
(b 2920 (b 2919 (l 478515)
(l 426419459253))
(b 2921 (l 407243168809)
(b 2922 (l 561937766436652133)
(l 430936620171))))))
(b 2944 (b 2935 (b 2929 (b 2924 (l 410857)
(l 519329523810298987))
(b 2930 (l 375905)
(b 2933 (l 460743058056643627)
(l 287761))))
(b 2938 (b 2937 (l 521637)
(l 417967746065))
(b 2941 (l 506573032848266626241968407625)
(b 2943 (l 431123)
(l 393136055207922705)))))
(b 2951 (b 2946 (b 2945 (l 514920426220266675)
(l 561869624435999871))
(b 2949 (l 417735220577)
(b 2950 (l 501638163583)
(l 289919))))
(b 2960 (b 2952 (l 314505)
(b 2959 (l 355359)
(l 183309)))
(b 2963 (l 467981)
(b 2964 (l 357515)
(l 439493043339)))))))
(b 2998 (b 2981 (b 2975 (b 2969 (b 2967 (l 160877)
(l 355567111257))
(b 2971 (l 460505518628400355)
(b 2974 (l 511329)
(l 275655))))
(b 2978 (b 2977 (l 216153)
(l 407324847315))
(b 2979 (l 441601)
(b 2980 (l 142349)
(l 449589)))))
(b 2987 (b 2983 (b 2982 (l 594226607316795609146439)
(l 459873))
(b 2985 (l 282679155667172489)
(b 2986 (l 441381)
(l 475769695525))))
(b 2992 (b 2990 (l 289889)
(b 2991 (l 501803752465)
(l 478441)))
(b 2995 (l 521473)
(b 2997 (l 494302139407029375)
(l 410725))))))
(b 3014 (b 3004 (b 3001 (b 2999 (l 263187)
(l 521253))
(b 3002 (l 324697)
(b 3003 (l 511355)
(l 324859))))
(b 3006 (b 3005 (l 429223)
(l 37907))
(b 3008 (l 525810013257688075)
(b 3011 (l 506326249322190779357607386171)
(l 565807144197903996959937)))))
(b 3020 (b 3016 (b 3015 (l 410707)
(l 561843210449884291))
(b 3018 (l 449759)
(b 3019 (l 183397)
(l 514647719377396863))))
(b 3025 (b 3023 (l 573427600504247489)
(b 3024 (l 130155)
(l 393089983058216015)))
(b 3026 (l 494337485012444297)
(b 3028 (l 522936706067)
(l 234527))))))))

set_option maxRecDepth 4000 in
private def t24 : Index :=
  (b 3104 (b 3064 (b 3045 (b 3035 (b 3032 (b 3030 (l 130115)
(l 521541717706609695))
(b 3033 (l 152673)
(b 3034 (l 472395)
(l 431271))))
(b 3038 (b 3036 (l 183379)
(l 468051))
(b 3040 (l 497363856485)
(b 3044 (l 140301)
(l 474183)))))
(b 3056 (b 3048 (b 3047 (l 430821172231)
(l 637688439555290128799661857457747053))
(b 3053 (l 398487)
(b 3055 (l 392485)
(l 142419))))
(b 3059 (b 3057 (l 287841)
(l 515473))
(b 3060 (l 406581)
(b 3062 (l 109665)
(l 372707202277))))))
(b 3082 (b 3074 (b 3066 (b 3065 (l 497475163333)
(l 478309))
(b 3067 (l 311939402193536067)
(b 3069 (l 468207)
(l 497154430371))))
(b 3077 (b 3076 (l 495057253405)
(l 575067283699185445346431))
(b 3078 (l 282439386155)
(b 3079 (l 515251)
(l 515529)))))
(b 3091 (b 3085 (b 3084 (l 478291)
(l 105495))
(b 3086 (l 203927)
(b 3088 (l 244875)
(l 74811))))
(b 3099 (b 3095 (l 511326797610481311943793)
(b 3098 (l 406751)
(l 540238060581)))
(b 3100 (l 140389)
(b 3101 (l 498729)
(l 511103)))))))
(b 3138 (b 3120 (b 3113 (b 3107 (b 3106 (l 406589)
(l 417976339485))
(b 3108 (l 167021)
(b 3109 (l 497149846551)
(l 406839))))
(b 3116 (b 3114 (l 501688409185)
(l 472453))
(b 3117 (l 140371)
(b 3119 (l 339185)
(l 320679)))))
(b 3128 (b 3125 (b 3123 (l 514669751567)
(l 430735293493))
(b 3126 (l 515539)
(b 3127 (l 523282844929)
(l 314591))))
(b 3133 (b 3129 (l 471824995401)
(l 556153555438277287719438992557))
(b 3134 (l 523305805319839220575311)
(b 3136 (l 397468260027886785)
(l 314429))))))
(b 3151 (b 3143 (b 3140 (b 3139 (l 561930952147926045)
(l 275683))
(b 3141 (l 201841)
(b 3142 (l 318771)
(l 521655))))
(b 3145 (b 3144 (l 283847)
(l 183453))
(b 3147 (l 468125)
(b 3148 (l 289058045065)
(l 471392816175)))))
(b 3158 (b 3154 (b 3153 (l 472263)
(l 275527))
(b 3156 (l 429369)
(b 3157 (l 553181244923530287)
(l 499067))))
(b 3162 (b 3159 (l 258833751081)
(b 3161 (l 566478525879735405)
(l 514384477243)))
(b 3163 (l 72751)
(b 3164 (l 431141)
(l 374791632011))))))))

set_option maxRecDepth 4000 in
private def t25 : Index :=
  (b 3239 (b 3203 (b 3185 (b 3178 (b 3170 (b 3168 (l 426741603698416713)
(l 195645))
(b 3173 (l 522930476091)
(b 3174 (l 340658543807)
(l 80955))))
(b 3180 (b 3179 (l 288848108561)
(l 392971235875816597))
(b 3182 (l 250212307981)
(b 3184 (l 324655)
(l 452373873767)))))
(b 3195 (b 3187 (b 3186 (l 376139)
(l 338987))
(b 3189 (l 48139)
(b 3191 (l 345251)
(l 478365))))
(b 3198 (b 3197 (l 29709)
(l 502843))
(b 3200 (l 398577)
(b 3201 (l 357599)
(l 539734183370794207))))))
(b 3217 (b 3210 (b 3207 (b 3205 (l 460527448756610241)
(l 410797))
(b 3208 (l 485699648471893099)
(b 3209 (l 361513)
(l 357437))))
(b 3214 (b 3213 (l 418076927037)
(l 282464552003))
(b 3215 (l 417768764727)
(b 3216 (l 407056473321)
(l 228365)))))
(b 3227 (b 3221 (b 3220 (l 275463)
(l 263205))
(b 3225 (l 521613)
(b 3226 (l 168721183757)
(l 433345537979368575384583))))
(b 3235 (b 3228 (l 514726899234171947)
(b 3230 (l 105489)
(l 318477)))
(b 3237 (l 246983)
(b 3238 (l 527615550757)
(l 539525340648979655)))))))
(b 3267 (b 3252 (b 3246 (b 3241 (b 3240 (l 485600816910144565)
(l 91167))
(b 3242 (l 494454039586858241)
(b 3243 (l 476014963743)
(l 339227))))
(b 3248 (b 3247 (l 177291)
(l 382151))
(b 3250 (l 320549)
(b 3251 (l 232599)
(l 203855)))))
(b 3258 (b 3254 (b 3253 (l 42001)
(l 521523))
(b 3255 (l 103453)
(b 3256 (l 465044638829)
(l 523045522485))))
(b 3264 (b 3259 (l 216215)
(b 3260 (l 314387)
(l 385749458113)))
(b 3265 (l 162209594391)
(b 3266 (l 430741777761)
(l 398703))))))
(b 3285 (b 3276 (b 3273 (b 3271 (l 398379)
(l 462983089181))
(b 3274 (l 478381)
(b 3275 (l 527416202329)
(l 228453))))
(b 3279 (b 3278 (l 471812314363)
(l 361489))
(b 3283 (l 459835)
(b 3284 (l 453691)
(l 357076600655811645)))))
(b 3291 (b 3287 (b 3286 (l 573293595377257665)
(l 183459))
(b 3288 (l 490871176245)
(b 3289 (l 339093)
(l 334039768075))))
(b 3299 (b 3292 (l 195603)
(b 3293 (l 228435)
(l 523014372461)))
(b 3301 (l 515125)
(b 3302 (l 104177159229)
(l 256654939245))))))))

set_option maxRecDepth 4000 in
private def t26 : Index :=
  (b 3361 (b 3330 (b 3317 (b 3309 (b 3306 (b 3304 (l 497175346375)
(l 213719913581))
(b 3307 (l 494733287520111755)
(b 3308 (l 177289)
(l 372942066915))))
(b 3313 (b 3312 (l 388113)
(l 463149018393))
(b 3314 (l 463027463281)
(b 3316 (l 540122676327)
(l 519289801714980051)))))
(b 3324 (b 3320 (b 3319 (l 410805)
(l 460165))
(b 3322 (l 406695)
(b 3323 (l 355479082055)
(l 476075769055))))
(b 3327 (b 3326 (l 495216629019)
(l 521565))
(b 3328 (l 521449)
(b 3329 (l 462796512263)
(l 152635))))))
(b 3348 (b 3338 (b 3333 (b 3332 (l 495069662281)
(l 374756064317))
(b 3335 (l 501608588307)
(b 3337 (l 515295)
(l 546952214278568309742831))))
(b 3342 (b 3339 (l 237645339227716649)
(l 468149))
(b 3344 (l 546548544789)
(b 3347 (l 540156175431)
(l 283659)))))
(b 3353 (b 3350 (b 3349 (l 19469)
(l 515383))
(b 3351 (l 495327495257)
(b 3352 (l 105569)
(l 329814109297))))
(b 3357 (b 3355 (l 287803)
(b 3356 (l 495006944653)
(l 459975)))
(b 3358 (l 109627)
(b 3360 (l 185483)
(l 453831)))))))
(b 3403 (b 3385 (b 3369 (b 3364 (b 3363 (l 289991)
(l 471642213435))
(b 3365 (l 379164357705)
(b 3367 (l 160821)
(l 167049))))
(b 3375 (b 3370 (l 438139276814787595)
(l 449573))
(b 3380 (l 411596588073)
(b 3384 (l 160797)
(l 451867755270044839)))))
(b 3394 (b 3387 (b 3386 (l 501627655565)
(l 362057847815))
(b 3391 (l 462889061683)
(b 3393 (l 449849)
(l 398617))))
(b 3397 (b 3395 (l 536144720903)
(l 388223))
(b 3400 (l 398443)
(b 3401 (l 247011)
(l 573194482390105245))))))
(b 3414 (b 3408 (b 3405 (b 3404 (l 539556062273223907)
(l 441427))
(b 3406 (l 355507)
(b 3407 (l 491064073365)
(l 103443))))
(b 3411 (b 3410 (l 271574010885645319)
(l 385535341629))
(b 3412 (l 514543860947)
(b 3413 (l 400744002591)
(l 521416367033173123)))))
(b 3419 (b 3416 (b 3415 (l 246855)
(l 318621))
(b 3417 (l 232527)
(b 3418 (l 539384573070687303)
(l 521299))))
(b 3424 (b 3420 (l 450098287753)
(b 3421 (l 382163)
(l 48159)))
(b 3425 (l 226642447379)
(b 3426 (l 374911364235)
(l 400580388007))))))))

set_option maxRecDepth 4000 in
private def t27 : Index :=
  (b 3491 (b 3460 (b 3446 (b 3439 (b 3434 (b 3432 (l 301930200135)
(l 388193))
(b 3435 (l 511402901895430278401155)
(b 3437 (l 589183756119596844104943)
(l 514655057167))))
(b 3441 (b 3440 (l 527445509131)
(l 548602949305310275))
(b 3442 (l 171021)
(b 3445 (l 539318576550788107)
(l 99345)))))
(b 3451 (b 3448 (b 3447 (l 400838399245)
(l 566802070082073653))
(b 3449 (l 282418414615)
(b 3450 (l 573346288107926565)
(l 418062333007))))
(b 3453 (b 3452 (l 430972457995)
(l 478555))
(b 3454 (l 502855)
(b 3455 (l 465076104323)
(l 329940606395694091))))))
(b 3475 (b 3469 (b 3462 (b 3461 (l 450264188133)
(l 547062451433))
(b 3467 (l 430777218077)
(b 3468 (l 515091)
(l 376035))))
(b 3472 (b 3470 (l 232491)
(l 406841))
(b 3473 (l 392371)
(b 3474 (l 527540102527)
(l 314625)))))
(b 3482 (b 3477 (b 3476 (l 511365)
(l 449911831763))
(b 3478 (l 439274916907)
(b 3481 (l 527219016711)
(l 621787001005761919953344601783506099))))
(b 3486 (b 3483 (l 490940513351)
(b 3484 (l 251266106452417579)
(l 468165)))
(b 3487 (l 355465)
(b 3490 (l 367815)
(l 452411642887)))))))
(b 3523 (b 3507 (b 3500 (b 3494 (b 3492 (l 431337)
(l 411389047869))
(b 3497 (l 80903)
(b 3498 (l 318637)
(l 282502300775))))
(b 3502 (b 3501 (l 171109)
(l 234635))
(b 3503 (l 394395968819)
(b 3506 (l 340421448843)
(l 452059202751)))))
(b 3515 (b 3512 (b 3508 (l 394074950709)
(l 44043))
(b 3513 (l 511175)
(b 3514 (l 462947548197)
(l 111705))))
(b 3519 (b 3516 (l 465074005123)
(b 3517 (l 257133)
(l 527214746707)))
(b 3521 (l 478591)
(b 3522 (l 460003)
(l 317709722259966966008861))))))
(b 3535 (b 3529 (b 3526 (b 3525 (l 154655)
(l 453859))
(b 3527 (l 290019)
(b 3528 (l 521373)
(l 478437))))
(b 3531 (b 3530 (l 459987)
(l 478405))
(b 3533 (l 136467039279)
(b 3534 (l 475889038355)
(l 336281758931)))))
(b 3547 (b 3540 (b 3539 (l 482184957029)
(l 453703))
(b 3543 (l 289863)
(b 3546 (l 228515)
(l 375815))))
(b 3552 (b 3548 (l 375005424647)
(b 3549 (l 417052458124106846682279)
(l 499019)))
(b 3553 (l 449985023037)
(b 3554 (l 392329)
(l 357413))))))))

set_option maxRecDepth 4000 in
private def t28 : Index :=
  (b 3629 (b 3590 (b 3574 (b 3563 (b 3559 (b 3557 (l 482442716197)
(l 372698492037272727))
(b 3560 (l 499122643431248949)
(b 3562 (l 566511753705616667)
(l 234633))))
(b 3565 (b 3564 (l 263181)
(l 475679364233))
(b 3570 (l 452151503883)
(b 3571 (l 37901)
(l 232597)))))
(b 3581 (b 3576 (b 3575 (l 185373)
(l 357689))
(b 3577 (l 320745)
(b 3579 (l 474221)
(l 427005643402202261))))
(b 3583 (b 3582 (l 283679)
(l 431187))
(b 3585 (l 429295)
(b 3589 (l 152647)
(l 472095))))))
(b 3607 (b 3598 (b 3592 (b 3591 (l 498747)
(l 320525))
(b 3595 (l 494706847632262161)
(b 3596 (l 594321144784665474989237)
(l 345177))))
(b 3603 (b 3599 (l 362114247703)
(l 482117651563))
(b 3604 (l 498781657255453727)
(b 3605 (l 303876461629)
(l 340532628547)))))
(b 3619 (b 3610 (b 3609 (l 355516763243)
(l 573273602218288199))
(b 3613 (l 152587)
(b 3615 (l 474266870689672263)
(l 314896987155))))
(b 3624 (b 3622 (l 72771)
(b 3623 (l 263269)
(l 472357)))
(b 3625 (l 449843)
(b 3626 (l 515493)
(l 372644158621)))))))
(b 3660 (b 3644 (b 3635 (b 3631 (b 3630 (l 340670911525)
(l 499077))
(b 3633 (l 338985)
(b 3634 (l 340488510577)
(l 287755))))
(b 3638 (b 3637 (l 419217)
(l 300105))
(b 3639 (l 417709796363)
(b 3641 (l 340446676051)
(l 355357)))))
(b 3652 (b 3648 (b 3646 (l 68619)
(l 85029))
(b 3649 (l 105531)
(b 3650 (l 152583)
(l 320613))))
(b 3656 (b 3655 (l 367843)
(l 487573396732906549))
(b 3657 (l 471573357747)
(b 3659 (l 491129242955)
(l 474449))))))
(b 3674 (b 3669 (b 3662 (b 3661 (l 367827)
(l 429213))
(b 3666 (l 355551)
(b 3667 (l 367687)
(l 523121255507))))
(b 3671 (b 3670 (l 521379)
(l 487546821702454301))
(b 3672 (l 355389)
(b 3673 (l 430663855145)
(l 301729039391)))))
(b 3682 (b 3676 (b 3675 (l 410875)
(l 213698907155))
(b 3677 (l 565539587536549756288031)
(b 3678 (l 562073899317177351)
(l 282527466623))))
(b 3686 (b 3683 (l 515329)
(b 3685 (l 68615)
(l 536018801695)))
(b 3688 (l 385805988973)
(b 3689 (l 417793961291)
(l 540131015711))))))))

set_option maxRecDepth 4000 in
private def t29 : Index :=
  (b 3752 (b 3715 (b 3702 (b 3697 (b 3694 (b 3693 (l 647829572592960629775615732441382019)
(l 411298876505))
(b 3695 (l 468057)
(b 3696 (l 269697004591)
(l 468219))))
(b 3699 (b 3698 (l 449885)
(l 494526624406234351))
(b 3700 (l 472177)
(b 3701 (l 464994307133)
(l 338961)))))
(b 3708 (b 3704 (b 3703 (l 234549)
(l 501866706227))
(b 3705 (l 201781)
(b 3707 (l 465256635523)
(l 462972818673))))
(b 3711 (b 3710 (l 411273704615)
(l 566672314911200527))
(b 3712 (l 511293)
(b 3713 (l 527240139817)
(l 494284502098625609))))))
(b 3735 (b 3723 (b 3717 (b 3716 (l 296218597782652001)
(l 510987))
(b 3719 (l 234525)
(b 3721 (l 400813134877)
(l 521397))))
(b 3727 (b 3725 (l 300111)
(l 203879))
(b 3729 (l 185363)
(b 3730 (l 411477339195)
(l 367623)))))
(b 3742 (b 3738 (b 3737 (l 497563350207)
(l 418953))
(b 3740 (l 438363602673702111)
(b 3741 (l 501530983621)
(l 375839))))
(b 3747 (b 3743 (l 526071297282714655)
(b 3746 (l 450079620407)
(l 503077)))
(b 3748 (l 234557)
(b 3749 (l 263325)
(l 213717816381)))))))
(b 3794 (b 3774 (b 3767 (b 3755 (b 3754 (l 318693)
(l 318661))
(b 3756 (l 535804671013)
(b 3757 (l 474291)
(l 474569))))
(b 3769 (b 3768 (l 314559)
(l 362133232803))
(b 3772 (l 398715)
(b 3773 (l 449637)
(l 431277)))))
(b 3783 (b 3776 (b 3775 (l 463146722393)
(l 394370843847))
(b 3777 (l 573334747975653110262474730633)
(b 3782 (l 426520167471)
(l 398353))))
(b 3788 (b 3786 (l 246897)
(b 3787 (l 514441100401)
(l 339071)))
(b 3789 (l 521563)
(b 3792 (l 449619)
(l 406541))))))
(b 3819 (b 3803 (b 3797 (b 3795 (l 482142940179)
(l 382065))
(b 3798 (l 154733)
(b 3799 (l 453663)
(l 303901557839))))
(b 3808 (b 3806 (l 551870577520676143795363)
(l 388295))
(b 3809 (l 357683)
(b 3817 (l 314601)
(l 546989143171)))))
(b 3828 (b 3822 (b 3820 (l 203793)
(l 471623455911))
(b 3823 (l 502897)
(b 3824 (l 464950266899)
(l 355510569997))))
(b 3833 (b 3830 (l 482417441851)
(b 3832 (l 263341)
(l 566810861897182501)))
(b 3837 (l 452216526107)
(b 3840 (l 497286296613)
(l 548545626522225687))))))))

set_option maxRecDepth 4000 in
private def t30 : Index :=
  (b 3906 (b 3871 (b 3856 (b 3851 (b 3846 (b 3844 (l 463184569535)
(l 430852690975))
(b 3848 (l 498759)
(b 3850 (l 216087)
(l 441573))))
(b 3853 (b 3852 (l 426381786225)
(l 462989411371))
(b 3854 (l 410671)
(b 3855 (l 72727)
(l 573504615624234093)))))
(b 3864 (b 3861 (b 3858 (l 195597)
(l 320685))
(b 3862 (l 392211)
(b 3863 (l 269505)
(l 472173))))
(b 3866 (b 3865 (l 521445)
(l 289024345147))
(b 3868 (l 573300179618702605)
(b 3870 (l 447073940300653599)
(l 234515))))))
(b 3887 (b 3878 (b 3874 (b 3872 (l 498699)
(l 211547171871))
(b 3875 (l 340400458799)
(b 3877 (l 468015)
(l 439216092233))))
(b 3882 (b 3879 (l 314762660895)
(l 362009353227))
(b 3883 (l 357609)
(b 3885 (l 314469)
(l 452235375755)))))
(b 3898 (b 3892 (b 3890 (l 355495)
(l 276122799207))
(b 3894 (l 418845)
(b 3897 (l 142383)
(l 374749695013))))
(b 3902 (b 3899 (l 494442932625165415)
(b 3900 (l 406767)
(l 314451)))
(b 3904 (l 300313)
(b 3905 (l 482228673607)
(l 417787485311)))))))
(b 3940 (b 3918 (b 3912 (b 3909 (b 3908 (l 300139)
(l 453745))
(b 3910 (l 289905)
(b 3911 (l 498695)
(l 515469))))
(b 3914 (b 3913 (l 501719798851)
(l 419039))
(b 3915 (l 243782476853)
(b 3916 (l 195685)
(l 487698547669638275)))))
(b 3927 (b 3922 (b 3921 (l 336252132359)
(l 478255))
(b 3924 (l 472134030726482985)
(b 3925 (l 324711)
(l 367647))))
(b 3931 (b 3928 (l 419127)
(b 3929 (l 72745)
(l 110607033373)))
(b 3932 (l 329889606685)
(b 3937 (l 195667)
(l 345365))))))
(b 3952 (b 3947 (b 3943 (b 3942 (l 361699)
(l 276141644897))
(b 3945 (l 515379)
(b 3946 (l 472401)
(l 275593))))
(b 3949 (b 3948 (l 246893)
(l 379252438057))
(b 3950 (l 185381)
(b 3951 (l 589151498730824296266841)
(l 465369992323)))))
(b 3957 (b 3954 (b 3953 (l 452409421023)
(l 41995))
(b 3955 (l 431403661868029041)
(b 3956 (l 430728946735)
(l 357477))))
(b 3963 (b 3959 (l 238693)
(b 3961 (l 440486747492181953569853)
(l 257085)))
(b 3964 (l 269300330518393935)
(b 3965 (l 318553)
(l 201895))))))))

set_option maxRecDepth 4000 in
private def t31 : Index :=
  (b 4028 (b 3992 (b 3978 (b 3973 (b 3970 (b 3968 (l 318715)
(l 105479))
(b 3971 (l 320693)
(b 3972 (l 426966009517518017)
(l 103437))))
(b 3975 (b 3974 (l 357459)
(l 379363501139))
(b 3976 (l 515263)
(b 3977 (l 183447)
(l 521350421843162269)))))
(b 3984 (b 3980 (b 3979 (l 287857)
(l 407169762315))
(b 3981 (l 449709)
(b 3982 (l 465372091523)
(l 115819))))
(b 3986 (b 3985 (l 536104635409)
(l 388167))
(b 3988 (l 502893)
(b 3989 (l 115779)
(l 450299513869))))))
(b 4015 (b 4005 (b 3998 (b 3996 (l 521323769282733063)
(l 154763))
(b 4000 (l 450138020881)
(b 4004 (l 429253)
(l 357615))))
(b 4010 (b 4009 (l 407280794857)
(l 372858211485))
(b 4012 (l 388107)
(b 4013 (l 282456163387)
(l 497376707861)))))
(b 4020 (b 4017 (b 4016 (l 375917)
(l 566711755327255595))
(b 4018 (l 515305)
(b 4019 (l 379038528529)
(l 431487))))
(b 4023 (b 4021 (l 244749)
(b 4022 (l 472465)
(l 474173)))
(b 4025 (l 501595784203)
(b 4027 (l 441753)
(l 474423)))))))
(b 4060 (b 4041 (b 4035 (b 4030 (b 4029 (l 431333)
(l 345329))
(b 4032 (l 431301)
(b 4034 (l 566342461469050127)
(l 283827))))
(b 4038 (b 4037 (l 514841252795358321)
(l 355641))
(b 4039 (l 465199957123)
(b 4040 (l 521625)
(l 449699)))))
(b 4049 (b 4043 (b 4042 (l 400859266205)
(l 472243))
(b 4045 (l 472521)
(b 4048 (l 511239290380624101248037)
(l 103507))))
(b 4056 (b 4052 (l 388103)
(b 4054 (l 417961743553)
(l 283787)))
(b 4057 (l 183369)
(b 4059 (l 490776714377)
(l 406701))))))
(b 4079 (b 4070 (b 4064 (b 4062 (l 511089)
(l 519193152046777351))
(b 4066 (l 441595)
(b 4068 (l 465258734723)
(l 527561065581))))
(b 4073 (b 4072 (l 232575)
(l 453741))
(b 4076 (l 289901)
(b 4078 (l 573181320630512713)
(l 546797997183)))))
(b 4085 (b 4082 (b 4081 (l 244837)
(l 478485))
(b 4083 (l 374900614163)
(b 4084 (l 411282154653)
(l 269529250887))))
(b 4089 (b 4086 (l 263397)
(b 4087 (l 275509)
(l 263365)))
(b 4091 (l 526302413958880449)
(b 4092 (l 540198358189)
(l 471562687525))))))))

def compactIndex : Index :=
  (Index.branch 2015 (Index.branch 987 (Index.branch 494 (Index.branch 253 (Index.branch 122 t0
t1)
(Index.branch 373 t2
t3))
(Index.branch 736 (Index.branch 617 t4
t5)
(Index.branch 861 t6
t7)))
(Index.branch 1497 (Index.branch 1241 (Index.branch 1109 t8
t9)
(Index.branch 1362 t10
t11))
(Index.branch 1743 (Index.branch 1617 t12
t13)
(Index.branch 1889 t14
t15))))
(Index.branch 3029 (Index.branch 2495 (Index.branch 2266 (Index.branch 2144 t16
t17)
(Index.branch 2374 t18
t19))
(Index.branch 2757 (Index.branch 2613 t20
t21)
(Index.branch 2892 t22
t23)))
(Index.branch 3555 (Index.branch 3303 (Index.branch 3165 t24
t25)
(Index.branch 3430 t26
t27))
(Index.branch 3841 (Index.branch 3691 t28
t29)
(Index.branch 3966 t30
t31)))))

end A121571Six.PairReduction

namespace A121571Six.PairReduction

set_option maxRecDepth 20000 in
private theorem c7 : coverSecond compactIndex 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c11 : coverSecond compactIndex 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c13 : coverSecond compactIndex 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c17 : coverSecond compactIndex 17 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c19 : coverSecond compactIndex 19 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c23 : coverSecond compactIndex 23 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c29 : coverSecond compactIndex 29 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c31 : coverSecond compactIndex 31 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c37 : coverSecond compactIndex 37 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c41 : coverSecond compactIndex 41 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c43 : coverSecond compactIndex 43 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c47 : coverSecond compactIndex 47 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c53 : coverSecond compactIndex 53 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c59 : coverSecond compactIndex 59 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c61 : coverSecond compactIndex 61 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c67 : coverSecond compactIndex 67 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c71 : coverSecond compactIndex 71 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c73 : coverSecond compactIndex 73 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c79 : coverSecond compactIndex 79 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c83 : coverSecond compactIndex 83 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c89 : coverSecond compactIndex 89 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c97 : coverSecond compactIndex 97 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c101 : coverSecond compactIndex 101 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c103 : coverSecond compactIndex 103 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c107 : coverSecond compactIndex 107 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c109 : coverSecond compactIndex 109 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c113 : coverSecond compactIndex 113 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c127 : coverSecond compactIndex 127 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c131 : coverSecond compactIndex 131 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c137 : coverSecond compactIndex 137 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c139 : coverSecond compactIndex 139 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c149 : coverSecond compactIndex 149 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c151 : coverSecond compactIndex 151 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c157 : coverSecond compactIndex 157 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c163 : coverSecond compactIndex 163 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c167 : coverSecond compactIndex 167 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c173 : coverSecond compactIndex 173 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c179 : coverSecond compactIndex 179 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c181 : coverSecond compactIndex 181 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c191 : coverSecond compactIndex 191 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c193 : coverSecond compactIndex 193 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c197 : coverSecond compactIndex 197 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c199 : coverSecond compactIndex 199 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c211 : coverSecond compactIndex 211 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c223 : coverSecond compactIndex 223 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c227 : coverSecond compactIndex 227 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c229 : coverSecond compactIndex 229 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c233 : coverSecond compactIndex 233 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c239 : coverSecond compactIndex 239 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c241 : coverSecond compactIndex 241 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c251 : coverSecond compactIndex 251 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c257 : coverSecond compactIndex 257 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c263 : coverSecond compactIndex 263 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c269 : coverSecond compactIndex 269 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c271 : coverSecond compactIndex 271 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c277 : coverSecond compactIndex 277 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c281 : coverSecond compactIndex 281 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c283 : coverSecond compactIndex 283 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c293 : coverSecond compactIndex 293 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c307 : coverSecond compactIndex 307 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c311 : coverSecond compactIndex 311 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c313 : coverSecond compactIndex 313 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c317 : coverSecond compactIndex 317 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c331 : coverSecond compactIndex 331 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c337 : coverSecond compactIndex 337 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c347 : coverSecond compactIndex 347 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c349 : coverSecond compactIndex 349 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c353 : coverSecond compactIndex 353 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c359 : coverSecond compactIndex 359 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c367 : coverSecond compactIndex 367 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c373 : coverSecond compactIndex 373 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c379 : coverSecond compactIndex 379 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c383 : coverSecond compactIndex 383 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c389 : coverSecond compactIndex 389 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c397 : coverSecond compactIndex 397 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c401 : coverSecond compactIndex 401 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c409 : coverSecond compactIndex 409 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c419 : coverSecond compactIndex 419 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c421 : coverSecond compactIndex 421 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c431 : coverSecond compactIndex 431 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c433 : coverSecond compactIndex 433 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c439 : coverSecond compactIndex 439 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c443 : coverSecond compactIndex 443 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c449 : coverSecond compactIndex 449 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c457 : coverSecond compactIndex 457 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c461 : coverSecond compactIndex 461 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c463 : coverSecond compactIndex 463 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c467 : coverSecond compactIndex 467 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c479 : coverSecond compactIndex 479 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c487 : coverSecond compactIndex 487 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c491 : coverSecond compactIndex 491 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c499 : coverSecond compactIndex 499 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c503 : coverSecond compactIndex 503 = true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem c509 : coverSecond compactIndex 509 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p7 : checkPivot compactIndex 7 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p11 : checkPivot compactIndex 11 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p13 : checkPivot compactIndex 13 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p17 : checkPivot compactIndex 17 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p19 : checkPivot compactIndex 19 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p23 : checkPivot compactIndex 23 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p29 : checkPivot compactIndex 29 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p31 : checkPivot compactIndex 31 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p37 : checkPivot compactIndex 37 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p41 : checkPivot compactIndex 41 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p43 : checkPivot compactIndex 43 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p47 : checkPivot compactIndex 47 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p53 : checkPivot compactIndex 53 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p59 : checkPivot compactIndex 59 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p61 : checkPivot compactIndex 61 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p67 : checkPivot compactIndex 67 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p71 : checkPivot compactIndex 71 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p73 : checkPivot compactIndex 73 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p79 : checkPivot compactIndex 79 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p83 : checkPivot compactIndex 83 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p89 : checkPivot compactIndex 89 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p97 : checkPivot compactIndex 97 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p101 : checkPivot compactIndex 101 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p103 : checkPivot compactIndex 103 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p107 : checkPivot compactIndex 107 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p109 : checkPivot compactIndex 109 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p113 : checkPivot compactIndex 113 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p127 : checkPivot compactIndex 127 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p131 : checkPivot compactIndex 131 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p137 : checkPivot compactIndex 137 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p139 : checkPivot compactIndex 139 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p149 : checkPivot compactIndex 149 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p151 : checkPivot compactIndex 151 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p157 : checkPivot compactIndex 157 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p163 : checkPivot compactIndex 163 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p167 : checkPivot compactIndex 167 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p173 : checkPivot compactIndex 173 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p179 : checkPivot compactIndex 179 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p181 : checkPivot compactIndex 181 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p191 : checkPivot compactIndex 191 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p193 : checkPivot compactIndex 193 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p197 : checkPivot compactIndex 197 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p199 : checkPivot compactIndex 199 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p211 : checkPivot compactIndex 211 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p223 : checkPivot compactIndex 223 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p227 : checkPivot compactIndex 227 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p229 : checkPivot compactIndex 229 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p233 : checkPivot compactIndex 233 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p239 : checkPivot compactIndex 239 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p241 : checkPivot compactIndex 241 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p251 : checkPivot compactIndex 251 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p257 : checkPivot compactIndex 257 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p263 : checkPivot compactIndex 263 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p269 : checkPivot compactIndex 269 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p271 : checkPivot compactIndex 271 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p277 : checkPivot compactIndex 277 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p281 : checkPivot compactIndex 281 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p283 : checkPivot compactIndex 283 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p293 : checkPivot compactIndex 293 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p307 : checkPivot compactIndex 307 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p311 : checkPivot compactIndex 311 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p313 : checkPivot compactIndex 313 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p317 : checkPivot compactIndex 317 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p331 : checkPivot compactIndex 331 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p337 : checkPivot compactIndex 337 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p347 : checkPivot compactIndex 347 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p349 : checkPivot compactIndex 349 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p353 : checkPivot compactIndex 353 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p359 : checkPivot compactIndex 359 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p367 : checkPivot compactIndex 367 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p373 : checkPivot compactIndex 373 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p379 : checkPivot compactIndex 379 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p383 : checkPivot compactIndex 383 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p389 : checkPivot compactIndex 389 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p397 : checkPivot compactIndex 397 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p401 : checkPivot compactIndex 401 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p409 : checkPivot compactIndex 409 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p419 : checkPivot compactIndex 419 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p421 : checkPivot compactIndex 421 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p431 : checkPivot compactIndex 431 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p433 : checkPivot compactIndex 433 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p439 : checkPivot compactIndex 439 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p443 : checkPivot compactIndex 443 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p449 : checkPivot compactIndex 449 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p457 : checkPivot compactIndex 457 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p461 : checkPivot compactIndex 461 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p463 : checkPivot compactIndex 463 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p467 : checkPivot compactIndex 467 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p479 : checkPivot compactIndex 479 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p487 : checkPivot compactIndex 487 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p491 : checkPivot compactIndex 491 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p499 : checkPivot compactIndex 499 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p503 : checkPivot compactIndex 503 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p509 : checkPivot compactIndex 509 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p521 : checkPivot compactIndex 521 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p523 : checkPivot compactIndex 523 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p541 : checkPivot compactIndex 541 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p547 : checkPivot compactIndex 547 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p557 : checkPivot compactIndex 557 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p563 : checkPivot compactIndex 563 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p569 : checkPivot compactIndex 569 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p571 : checkPivot compactIndex 571 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p577 : checkPivot compactIndex 577 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p587 : checkPivot compactIndex 587 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p593 : checkPivot compactIndex 593 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p599 : checkPivot compactIndex 599 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p601 : checkPivot compactIndex 601 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p607 : checkPivot compactIndex 607 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p613 : checkPivot compactIndex 613 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p617 : checkPivot compactIndex 617 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p619 : checkPivot compactIndex 619 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p631 : checkPivot compactIndex 631 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p641 : checkPivot compactIndex 641 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p643 : checkPivot compactIndex 643 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p647 : checkPivot compactIndex 647 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p653 : checkPivot compactIndex 653 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p659 : checkPivot compactIndex 659 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p661 : checkPivot compactIndex 661 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p673 : checkPivot compactIndex 673 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p677 : checkPivot compactIndex 677 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p683 : checkPivot compactIndex 683 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p691 : checkPivot compactIndex 691 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p701 : checkPivot compactIndex 701 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p709 : checkPivot compactIndex 709 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p719 : checkPivot compactIndex 719 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p727 : checkPivot compactIndex 727 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p733 : checkPivot compactIndex 733 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p739 : checkPivot compactIndex 739 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p743 : checkPivot compactIndex 743 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p751 : checkPivot compactIndex 751 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p757 : checkPivot compactIndex 757 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem p761 : checkPivot compactIndex 761 = true := by decide +kernel

private theorem checkedCons {f : ℕ → Bool} {x : ℕ} {xs : List ℕ}
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by
  simp [hx, hxs]

set_option maxRecDepth 20000 in
private theorem allCompactCover :
    (primes.filter (fun p => decide (p < 521))).all (coverSecond compactIndex) = true :=
  checkedCons c7 (
  checkedCons c11 (
  checkedCons c13 (
  checkedCons c17 (
  checkedCons c19 (
  checkedCons c23 (
  checkedCons c29 (
  checkedCons c31 (
  checkedCons c37 (
  checkedCons c41 (
  checkedCons c43 (
  checkedCons c47 (
  checkedCons c53 (
  checkedCons c59 (
  checkedCons c61 (
  checkedCons c67 (
  checkedCons c71 (
  checkedCons c73 (
  checkedCons c79 (
  checkedCons c83 (
  checkedCons c89 (
  checkedCons c97 (
  checkedCons c101 (
  checkedCons c103 (
  checkedCons c107 (
  checkedCons c109 (
  checkedCons c113 (
  checkedCons c127 (
  checkedCons c131 (
  checkedCons c137 (
  checkedCons c139 (
  checkedCons c149 (
  checkedCons c151 (
  checkedCons c157 (
  checkedCons c163 (
  checkedCons c167 (
  checkedCons c173 (
  checkedCons c179 (
  checkedCons c181 (
  checkedCons c191 (
  checkedCons c193 (
  checkedCons c197 (
  checkedCons c199 (
  checkedCons c211 (
  checkedCons c223 (
  checkedCons c227 (
  checkedCons c229 (
  checkedCons c233 (
  checkedCons c239 (
  checkedCons c241 (
  checkedCons c251 (
  checkedCons c257 (
  checkedCons c263 (
  checkedCons c269 (
  checkedCons c271 (
  checkedCons c277 (
  checkedCons c281 (
  checkedCons c283 (
  checkedCons c293 (
  checkedCons c307 (
  checkedCons c311 (
  checkedCons c313 (
  checkedCons c317 (
  checkedCons c331 (
  checkedCons c337 (
  checkedCons c347 (
  checkedCons c349 (
  checkedCons c353 (
  checkedCons c359 (
  checkedCons c367 (
  checkedCons c373 (
  checkedCons c379 (
  checkedCons c383 (
  checkedCons c389 (
  checkedCons c397 (
  checkedCons c401 (
  checkedCons c409 (
  checkedCons c419 (
  checkedCons c421 (
  checkedCons c431 (
  checkedCons c433 (
  checkedCons c439 (
  checkedCons c443 (
  checkedCons c449 (
  checkedCons c457 (
  checkedCons c461 (
  checkedCons c463 (
  checkedCons c467 (
  checkedCons c479 (
  checkedCons c487 (
  checkedCons c491 (
  checkedCons c499 (
  checkedCons c503 (
  checkedCons c509 (
  (rfl : ([] : List ℕ).all (coverSecond compactIndex) = true)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 20000 in
private theorem allCompactPivot : primes.all (checkPivot compactIndex) = true :=
  checkedCons p7 (
  checkedCons p11 (
  checkedCons p13 (
  checkedCons p17 (
  checkedCons p19 (
  checkedCons p23 (
  checkedCons p29 (
  checkedCons p31 (
  checkedCons p37 (
  checkedCons p41 (
  checkedCons p43 (
  checkedCons p47 (
  checkedCons p53 (
  checkedCons p59 (
  checkedCons p61 (
  checkedCons p67 (
  checkedCons p71 (
  checkedCons p73 (
  checkedCons p79 (
  checkedCons p83 (
  checkedCons p89 (
  checkedCons p97 (
  checkedCons p101 (
  checkedCons p103 (
  checkedCons p107 (
  checkedCons p109 (
  checkedCons p113 (
  checkedCons p127 (
  checkedCons p131 (
  checkedCons p137 (
  checkedCons p139 (
  checkedCons p149 (
  checkedCons p151 (
  checkedCons p157 (
  checkedCons p163 (
  checkedCons p167 (
  checkedCons p173 (
  checkedCons p179 (
  checkedCons p181 (
  checkedCons p191 (
  checkedCons p193 (
  checkedCons p197 (
  checkedCons p199 (
  checkedCons p211 (
  checkedCons p223 (
  checkedCons p227 (
  checkedCons p229 (
  checkedCons p233 (
  checkedCons p239 (
  checkedCons p241 (
  checkedCons p251 (
  checkedCons p257 (
  checkedCons p263 (
  checkedCons p269 (
  checkedCons p271 (
  checkedCons p277 (
  checkedCons p281 (
  checkedCons p283 (
  checkedCons p293 (
  checkedCons p307 (
  checkedCons p311 (
  checkedCons p313 (
  checkedCons p317 (
  checkedCons p331 (
  checkedCons p337 (
  checkedCons p347 (
  checkedCons p349 (
  checkedCons p353 (
  checkedCons p359 (
  checkedCons p367 (
  checkedCons p373 (
  checkedCons p379 (
  checkedCons p383 (
  checkedCons p389 (
  checkedCons p397 (
  checkedCons p401 (
  checkedCons p409 (
  checkedCons p419 (
  checkedCons p421 (
  checkedCons p431 (
  checkedCons p433 (
  checkedCons p439 (
  checkedCons p443 (
  checkedCons p449 (
  checkedCons p457 (
  checkedCons p461 (
  checkedCons p463 (
  checkedCons p467 (
  checkedCons p479 (
  checkedCons p487 (
  checkedCons p491 (
  checkedCons p499 (
  checkedCons p503 (
  checkedCons p509 (
  checkedCons p521 (
  checkedCons p523 (
  checkedCons p541 (
  checkedCons p547 (
  checkedCons p557 (
  checkedCons p563 (
  checkedCons p569 (
  checkedCons p571 (
  checkedCons p577 (
  checkedCons p587 (
  checkedCons p593 (
  checkedCons p599 (
  checkedCons p601 (
  checkedCons p607 (
  checkedCons p613 (
  checkedCons p617 (
  checkedCons p619 (
  checkedCons p631 (
  checkedCons p641 (
  checkedCons p643 (
  checkedCons p647 (
  checkedCons p653 (
  checkedCons p659 (
  checkedCons p661 (
  checkedCons p673 (
  checkedCons p677 (
  checkedCons p683 (
  checkedCons p691 (
  checkedCons p701 (
  checkedCons p709 (
  checkedCons p719 (
  checkedCons p727 (
  checkedCons p733 (
  checkedCons p739 (
  checkedCons p743 (
  checkedCons p751 (
  checkedCons p757 (
  checkedCons p761 (
  (rfl : ([] : List ℕ).all (checkPivot compactIndex) = true)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem compactIndexCovered : Covers compactIndex :=
  covers_of_checks (fun b hb hlt => List.all_eq_true.mp allCompactCover b
    (List.mem_filter.mpr ⟨hb, by simp [hlt]⟩))

theorem not_six_compact {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime ∧ 5 < p)
    (hc : s.card = 6) : (∑ p ∈ s, p^4) ≠ 340250525046 :=
  not_six_of_pair_queries compactIndexCovered (List.all_eq_true.mp allCompactPivot) hp hc

end A121571Six.PairReduction

namespace A121571Six

open A121571H1

theorem boundary_of_checks
    (six : ∀ {s : Finset ℕ}, (∀ p ∈ s, p.Prime ∧ 5 < p) → s.card = 6 →
      total s ≠ 340250525046)
    (seventyOne : ∀ {s : Finset ℕ}, (∀ p ∈ s, p.Prime ∧ 5 < p) → s.card = 71 →
      total s ≠ 340250525111) :
    OMA.R_oeis_a121571_R1.H1 := by
  change ¬ OMA.S_oeis_a121571.Rep 340250525752
  rintro ⟨s, hs, hx⟩
  have hsum : total s = A121571H1.target := hx.symm
  have hpr : ∀ p ∈ s \ small, p.Prime ∧ 5 < p := by
    intro p hp
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hp
    exact ⟨hs p hm, special_prime_gt_five (hs p hm) hn⟩
  rcases remaining_cases hs hsum with h | h
  · exact six hpr h.1 h.2
  · exact seventyOne hpr h.1 h.2

end A121571Six

theorem OMA.solution : OMA.R_oeis_a121571_R1.H1 :=
  A121571Six.boundary_of_checks
    A121571Six.PairReduction.not_six_compact A121571Search.Compact.not71
