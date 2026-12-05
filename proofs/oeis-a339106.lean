import OMAStatements.S_oeis_a339106
import Mathlib
open Finset

open OMA.S_oeis_a339106

namespace OMA.S_oeis_a339106.Proof

private lemma sumDivisorsOfValue_eq_mul_count (row : List ℕ) (v : ℕ) :
    sumDivisorsOfValue row v = sigma v * row.count v := by
  unfold sumDivisorsOfValue
  induction row with
  | nil => simp
  | cons x xs ih =>
    by_cases h : x = v
    · subst h
      simp [ih]
      ring
    · have hb : (x == v) = false := beq_false_of_ne h
      simp [hb, List.count_cons, ih]

private lemma a000070_mono : Monotone a000070 := by
  intro a b hab
  unfold a000070
  exact sum_le_sum_of_subset (range_mono (Nat.add_le_add_right hab 1))

private lemma a000070_succ (k : ℕ) : a000070 (k + 1) = a000070 k + p (k + 1) := by
  unfold a000070
  exact sum_range_succ p (k + 1)

private lemma a000070_zero : a000070 0 = p 0 := by
  unfold a000070
  simp

private lemma count_a176206Row {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (a176206Row n).count (n - k + 1) = p (k - 1) := by
  unfold a176206Row
  set f : ℕ → ℕ := fun c => ((Icc 1 n).filter (fun r => c ≤ a000070 (r - 1))).card
  have hcount :
      ((List.range' 1 (a000070 (n - 1))).map f).count (n - k + 1) =
      ((Icc 1 (a000070 (n - 1))).filter (fun c => f c = n - k + 1)).card := by
    rw [List.count_eq_length_filter, List.filter_map]
    have hnodup : (List.range' 1 (a000070 (n - 1))).Nodup := List.nodup_range'
    have htoFinset : (List.range' 1 (a000070 (n - 1))).toFinset = Icc 1 (a000070 (n - 1)) := by
      ext c
      simp only [List.mem_toFinset, List.mem_range'_1, mem_Icc]
      omega
    rw [List.length_map, ← List.toFinset_card_of_nodup (hnodup.filter _)]
    congr 1
    ext c
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, mem_filter,
      mem_Icc, Function.comp_def, beq_iff_eq]
    omega
  rw [hcount]
  have hiff : ∀ c, c ∈ Icc 1 (a000070 (n - 1)) →
      (f c = n - k + 1 ↔
        (if k = 1 then 1 else a000070 (k - 2) + 1) ≤ c ∧ c ≤ a000070 (k - 1)) := by
    intro c hc
    simp only [mem_Icc] at hc
    have hcard_ge : ∀ m, 1 ≤ m → m ≤ n →
        (c ≤ a000070 (m - 1) ↔ n - m + 1 ≤ f c) := by
      intro m hm1 hmn
      constructor
      · intro hcm
        have hsub : Icc m n ⊆ (Icc 1 n).filter (fun r => c ≤ a000070 (r - 1)) := by
          intro r hr
          simp only [mem_Icc] at hr
          simp only [mem_filter, mem_Icc]
          exact ⟨⟨by omega, hr.2⟩, hcm.trans (a000070_mono (by omega))⟩
        have hle := card_le_card hsub
        rw [Nat.card_Icc] at hle
        change n + 1 - m ≤ f c at hle
        omega
      · intro hle
        by_contra hlt
        push Not at hlt
        have hsub : (Icc 1 n).filter (fun r => c ≤ a000070 (r - 1)) ⊆
            Icc (m + 1) n := by
          intro r hr
          simp only [mem_filter, mem_Icc] at hr
          simp only [mem_Icc]
          refine ⟨?_, hr.1.2⟩
          by_contra hrm
          push Not at hrm
          have hrm' : r - 1 ≤ m - 1 := by omega
          have hmono := a000070_mono hrm'
          omega
        have hc2 := card_le_card hsub
        rw [Nat.card_Icc] at hc2
        change f c ≤ n + 1 - (m + 1) at hc2
        omega
    by_cases hk : k = 1
    · subst hk
      simp only [↓reduceIte]
      constructor
      · intro hfeq
        refine ⟨hc.1, ?_⟩
        exact (hcard_ge 1 le_rfl hn).mpr (by omega)
      · intro ⟨_, hcle⟩
        have hge := (hcard_ge 1 le_rfl hn).mp hcle
        have hle : f c ≤ n := by
          have := card_le_card
            (filter_subset (fun r => c ≤ a000070 (r - 1)) (Icc 1 n))
          rw [Nat.card_Icc] at this
          change f c ≤ n + 1 - 1 at this
          omega
        omega
    · simp only [hk, ↓reduceIte]
      have hk2 : 2 ≤ k := by omega
      constructor
      · intro hfeq
        have h1 : c ≤ a000070 (k - 1) := (hcard_ge k hk1 hkn).mpr (by omega)
        have h2 : ¬ (c ≤ a000070 (k - 2)) := by
          intro hle2
          have hge := (hcard_ge (k - 1) (by omega) (by omega)).mp (by simpa [show k - 1 - 1 = k - 2 by omega] using hle2)
          omega
        omega
      · intro ⟨hgt, hle⟩
        have hge := (hcard_ge k hk1 hkn).mp hle
        have hlt : f c < n - (k - 1) + 1 := by
          by_contra hge2
          push Not at hge2
          have := (hcard_ge (k - 1) (by omega) (by omega)).mpr hge2
          have heq : k - 1 - 1 = k - 2 := by omega
          rw [heq] at this
          omega
        omega
  have hset :
      (Icc 1 (a000070 (n - 1))).filter (fun c => f c = n - k + 1) =
      Icc (if k = 1 then 1 else a000070 (k - 2) + 1) (a000070 (k - 1)) := by
    ext c
    simp only [mem_filter, mem_Icc]
    constructor
    · intro ⟨hc, hfeq⟩
      exact (hiff c (mem_Icc.mpr hc)).mp hfeq
    · intro ⟨hl, hr⟩
      have hmono : a000070 (k - 1) ≤ a000070 (n - 1) := a000070_mono (by omega)
      have hc1 : 1 ≤ c := by
        split_ifs at hl <;> omega
      have hc : c ∈ Icc 1 (a000070 (n - 1)) := mem_Icc.mpr ⟨hc1, hr.trans hmono⟩
      exact ⟨⟨hc1, hr.trans hmono⟩, (hiff c hc).mpr ⟨hl, hr⟩⟩
  rw [hset, Nat.card_Icc]
  by_cases hk : k = 1
  · subst hk
    simp [a000070_zero]
  · simp only [hk, ↓reduceIte]
    have hsucc : a000070 (k - 1) = a000070 (k - 2) + p (k - 1) := by
      have hk2 : k - 1 = (k - 2) + 1 := by omega
      rw [hk2, a000070_succ]
    omega

private lemma count_a340061Row {n k : ℕ} (_hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (a340061Row n).count (n - k + 1) = p (k - 1) := by
  unfold a340061Row
  set v := n - k + 1
  have hv_mem : v ∈ List.range' 1 n := by
    simp only [List.mem_range'_1]; omega
  have hflat : ∀ (l : List ℕ), l.Nodup →
      (l.flatMap fun m => List.replicate (p (n - m)) m).count v =
      if v ∈ l then p (n - v) else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.count_append, ih hnd.2]
      by_cases hxv : x = v
      · subst hxv
        simp [hnd.1]
      · have hc : (List.replicate (p (n - x)) x).count v = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          exact hxv (List.eq_of_mem_replicate hmem).symm
        simp [hc, hxv, eq_comm]
  rw [hflat (List.range' 1 n) List.nodup_range', if_pos hv_mem]
  have heq : n - v = k - 1 := by omega
  rw [heq]

private lemma card_partitions_with_multiplicity (n d r : ℕ) (hd : 1 ≤ d) (_hr : 1 ≤ r)
    (hdr : r * d ≤ n) :
    ((univ : Finset (Nat.Partition n)).filter (fun P => r ≤ P.parts.count d)).card =
    p (n - r * d) := by
  unfold p
  rw [← card_univ]
  refine card_nbij'
    (fun P =>
      if h : r ≤ P.parts.count d then
        ⟨P.parts - Multiset.replicate r d,
          by
            intro i hi
            exact P.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
          by
            have hle : Multiset.replicate r d ≤ P.parts :=
              Multiset.le_iff_count.mpr fun a => by
                rw [Multiset.count_replicate]
                split_ifs with ha
                · subst ha; exact h
                · exact Nat.zero_le _
            have hadd := Multiset.sub_add_cancel hle
            have hsum := congrArg Multiset.sum hadd
            rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, P.parts_sum] at hsum
            omega⟩
      else Nat.Partition.indiscrete (n - r * d))
    (fun Q =>
      ⟨Q.parts + Multiset.replicate r d,
        by
          intro i hi
          rcases Multiset.mem_add.mp hi with hq | hrep
          · exact Q.parts_pos hq
          · have := Multiset.eq_of_mem_replicate hrep
            omega,
        by
          rw [Multiset.sum_add, Q.parts_sum, Multiset.sum_replicate, smul_eq_mul]
          omega⟩)
    ?_ ?_ ?_ ?_
  · intro P _
    simp
  · intro Q _
    simp only [mem_coe, mem_filter, mem_univ, true_and,
      Multiset.count_add, Multiset.count_replicate_self]
    omega
  · intro P hP
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hP
    dsimp only
    rw [dif_pos hP]
    apply Nat.Partition.ext
    have hle : Multiset.replicate r d ≤ P.parts :=
      Multiset.le_iff_count.mpr fun a => by
        rw [Multiset.count_replicate]
        split_ifs with ha
        · subst ha; exact hP
        · exact Nat.zero_le _
    exact Multiset.sub_add_cancel hle
  · intro Q _
    dsimp only
    have hcnt : r ≤ (Q.parts + Multiset.replicate r d).count d := by
      rw [Multiset.count_add, Multiset.count_replicate_self]
      omega
    rw [dif_pos hcnt]
    apply Nat.Partition.ext
    exact Multiset.add_sub_cancel_right

private lemma multiset_sum_eq_sum_count (s : Multiset ℕ) (S : Finset ℕ) (hS : ∀ x ∈ s, x ∈ S) :
    s.sum = ∑ d ∈ S, d * s.count d := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    have hx : x ∈ S := hS x (Multiset.mem_cons_self x t)
    have ht : ∀ y ∈ t, y ∈ S := fun y hy => hS y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.sum_cons, ih ht]
    have hterm : ∀ d ∈ S, d * (x ::ₘ t).count d = d * t.count d + if d = x then d else 0 := by
      intro d _
      rw [Multiset.count_cons]
      split_ifs with h
      · subst h; ring
      · rw [add_zero, add_zero]
    rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq' S x, if_pos hx,
      add_comm]

private lemma partition_sum_eq_double_sum {n : ℕ} (P : Nat.Partition n) :
    P.parts.sum =
      ∑ d ∈ Icc 1 n, ∑ r ∈ Icc 1 (n / d), if r ≤ P.parts.count d then d else 0 := by
  have h1 : P.parts.sum = ∑ d ∈ Icc 1 n, d * P.parts.count d := by
    refine multiset_sum_eq_sum_count P.parts (Icc 1 n) fun d hd => ?_
    simp only [mem_Icc]
    exact ⟨P.parts_pos hd, P.le_of_mem_parts hd⟩
  rw [h1]
  refine sum_congr rfl fun d hd => ?_
  simp only [mem_Icc] at hd
  have hcnt_le : P.parts.count d ≤ n / d := by
    have hle : Multiset.replicate (P.parts.count d) d ≤ P.parts :=
      Multiset.le_iff_count.mpr fun a => by
        rw [Multiset.count_replicate]
        split_ifs with ha
        · subst ha; exact le_rfl
        · exact Nat.zero_le _
    have hadd := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, P.parts_sum] at hadd
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  rw [← sum_filter]
  have hfilt : (Icc 1 (n / d)).filter (fun r => r ≤ P.parts.count d) =
      Icc 1 (P.parts.count d) := by
    ext r
    simp only [mem_filter, mem_Icc]
    omega
  rw [hfilt, sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]
  simp

private lemma row_sum_eq_a066186 (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Icc 1 n, T n k) = a066186 n := by
  unfold a066186
  have hstep1 :
      (∑ P : Nat.Partition n, P.parts.sum) =
      ∑ d ∈ Icc 1 n, ∑ r ∈ Icc 1 (n / d), d * p (n - r * d) := by
    calc ∑ P : Nat.Partition n, P.parts.sum
        = ∑ P : Nat.Partition n, ∑ d ∈ Icc 1 n,
            ∑ r ∈ Icc 1 (n / d), if r ≤ P.parts.count d then d else 0 :=
          sum_congr rfl fun P _ => partition_sum_eq_double_sum P
      _ = ∑ d ∈ Icc 1 n, ∑ P : Nat.Partition n,
            ∑ r ∈ Icc 1 (n / d), if r ≤ P.parts.count d then d else 0 :=
          sum_comm
      _ = ∑ d ∈ Icc 1 n, ∑ r ∈ Icc 1 (n / d),
            ∑ P : Nat.Partition n, if r ≤ P.parts.count d then d else 0 :=
          sum_congr rfl fun d _ => sum_comm
      _ = ∑ d ∈ Icc 1 n, ∑ r ∈ Icc 1 (n / d), d * p (n - r * d) := by
          refine sum_congr rfl fun d hd => sum_congr rfl fun r hr => ?_
          simp only [mem_Icc] at hd hr
          have hdr : r * d ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hr.2
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm,
            card_partitions_with_multiplicity n d r hd.1 hr.1 hdr]
  rw [hstep1]
  have hrev : (∑ k ∈ Icc 1 n, T n k) =
      ∑ m ∈ Icc 1 n, sigma m * p (n - m) := by
    refine sum_bij (fun k _ => n - k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro a ha b hb hab; simp only [mem_Icc] at ha hb; omega
    · intro m hm; simp only [mem_Icc] at hm
      exact ⟨n - m + 1, by simp [mem_Icc]; omega, by omega⟩
    · intro k hk
      simp only [mem_Icc] at hk
      unfold T
      congr 2; omega
  rw [hrev]
  have hgrp :
      (∑ m ∈ Icc 1 n, sigma m * p (n - m)) =
      ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, d * p (n - m) := by
    refine sum_congr rfl fun m _ => ?_
    unfold sigma
    rw [sum_mul]
  rw [hgrp, sum_sigma', sum_sigma']
  refine sum_bij
    (fun (x : Σ m : ℕ, ℕ) _ => (⟨x.2, x.1 / x.2⟩ : Σ d : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨m, d⟩ hx
    simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hx ⊢
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
    have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hx.2.1
    have hmul : (m / d) * d = m := Nat.div_mul_cancel hx.2.1
    refine ⟨⟨hd_pos, by omega⟩, ⟨?_, ?_⟩⟩
    · exact Nat.div_pos hd_le hd_pos
    · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
  · rintro ⟨m₁, d₁⟩ hx₁ ⟨m₂, d₂⟩ hx₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨rfl, hq⟩ := heq
    simp only [mem_sigma, Nat.mem_divisors] at hx₁ hx₂
    have hm1 : m₁ / d₁ * d₁ = m₁ := Nat.div_mul_cancel hx₁.2.1
    have hm2 : m₂ / d₁ * d₁ = m₂ := Nat.div_mul_cancel hx₂.2.1
    have hm : m₁ = m₂ := by rw [← hm1, hq, hm2]
    subst hm; rfl
  · rintro ⟨d, r⟩ hy
    simp only [mem_sigma, mem_Icc] at hy
    have hdr : r * d ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp hy.2.2
    have hpos : 1 ≤ r * d := Nat.mul_pos hy.2.1 hy.1.1
    refine ⟨⟨r * d, d⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hpos, hdr⟩, ⟨dvd_mul_left d r, by omega⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact Nat.mul_div_cancel r (by omega)
  · rintro ⟨m, d⟩ hx
    simp only [mem_sigma, Nat.mem_divisors] at hx
    have hmul : m / d * d = m := Nat.div_mul_cancel hx.2.1
    rw [hmul]

end OMA.S_oeis_a339106.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a339106.main := by
  refine ⟨?_, fun n hn => OMA.S_oeis_a339106.Proof.row_sum_eq_a066186 n hn⟩
  intro n k hn hk1 hkn
  unfold OMA.S_oeis_a339106.T
  constructor
  · rw [OMA.S_oeis_a339106.Proof.sumDivisorsOfValue_eq_mul_count,
      OMA.S_oeis_a339106.Proof.count_a176206Row hn hk1 hkn]
  · rw [OMA.S_oeis_a339106.Proof.sumDivisorsOfValue_eq_mul_count,
      OMA.S_oeis_a339106.Proof.count_a340061Row hn hk1 hkn]
