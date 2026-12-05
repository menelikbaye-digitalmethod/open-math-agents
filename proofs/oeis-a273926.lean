import OMAStatements.S_oeis_a273926

namespace OMA.P_oeis_a273926

open BigOperators PowerSeries
open OMA.S_oeis_a273926

/-! ### Part 1: Binary weight and carry-free tuple counting -/

private lemma binWeight_zero : binWeight 0 = 0 := by
  simp [binWeight]

private lemma binWeight_one : binWeight 1 = 1 := by
  simp [binWeight]

private lemma binWeight_two_mul (m : ℕ) : binWeight (2 * m) = binWeight m := by
  by_cases hm : m = 0
  · subst hm; simp [binWeight]
  · unfold binWeight
    rw [Nat.digits_def' (by omega) (by omega : 0 < 2 * m)]
    simp [Nat.mul_div_right _ (by omega : 0 < 2)]

private lemma binWeight_two_mul_add_one (m : ℕ) : binWeight (2 * m + 1) = binWeight m + 1 := by
  unfold binWeight
  rw [Nat.digits_def' (by omega) (by omega : 0 < 2 * m + 1)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]
  simp [add_comm]

private lemma binWeight_div_add_mod (m : ℕ) : binWeight m = binWeight (m / 2) + m % 2 := by
  have hm : m = 2 * (m / 2) + m % 2 := (Nat.div_add_mod m 2).symm
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · conv_lhs => rw [hm, h, add_zero, binWeight_two_mul]
    omega
  · conv_lhs => rw [hm, h, binWeight_two_mul_add_one]
    rw [h]

private lemma binWeight_le (m : ℕ) : binWeight m ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst hm; simp [binWeight_zero]
    · rw [binWeight_div_add_mod]
      have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have := ih (m / 2) hlt
      omega

private lemma binWeight_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ binWeight m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [binWeight_div_add_mod]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · have hdiv : 1 ≤ m / 2 := by omega
      have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have := ih (m / 2) hlt hdiv
      omega
    · omega

private lemma binWeight_succ_le (x : ℕ) : binWeight (x + 1) ≤ binWeight x + 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have h1 : x = 2 * (x / 2) := by omega
      have h2 : x + 1 = 2 * (x / 2) + 1 := by omega
      rw [h2, binWeight_two_mul_add_one]
      conv_rhs => rw [h1, binWeight_two_mul]
    · have h1 : x = 2 * (x / 2) + 1 := by omega
      have h2 : x + 1 = 2 * (x / 2 + 1) := by omega
      have hlt : x / 2 < x := by omega
      rw [h2, binWeight_two_mul]
      conv_rhs => rw [h1, binWeight_two_mul_add_one]
      have := ih (x / 2) hlt
      omega

private lemma binWeight_add_le' (a b : ℕ) : binWeight (a + b) ≤ binWeight a + binWeight b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases ha : a = 0
    · subst ha; simp [binWeight_zero]
    · rw [binWeight_div_add_mod (a + b), binWeight_div_add_mod a, binWeight_div_add_mod b]
      have hlt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2
      · have hq : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hr : (a + b) % 2 = 0 := by omega
        rw [hq, hr, ha2, hb2]; linarith [ih (a / 2) hlt (b / 2)]
      · have hq : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hr : (a + b) % 2 = 1 := by omega
        rw [hq, hr, ha2, hb2]; linarith [ih (a / 2) hlt (b / 2)]
      · have hq : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hr : (a + b) % 2 = 1 := by omega
        rw [hq, hr, ha2, hb2]; linarith [ih (a / 2) hlt (b / 2)]
      · have hq : (a + b) / 2 = a / 2 + (b / 2 + 1) := by omega
        have hr : (a + b) % 2 = 0 := by omega
        rw [hq, hr, ha2, hb2]
        have h1 := ih (a / 2) hlt (b / 2 + 1)
        have h2 := binWeight_succ_le (b / 2)
        omega

private lemma binWeight_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    binWeight (∑ i ∈ s, f i) ≤ ∑ i ∈ s, binWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [binWeight_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (binWeight_add_le' _ _).trans (Nat.add_le_add_left ih _)

private lemma binWeight_succ_v2 (n : ℕ) :
    ∃ a u : ℕ, Odd u ∧ n + 1 = 2 ^ a * u ∧ binWeight (n + 1) + a = binWeight n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · refine ⟨0, n + 1, ⟨n / 2, by omega⟩, by simp, ?_⟩
      have h1 : n = 2 * (n / 2) := by omega
      have h2 : n + 1 = 2 * (n / 2) + 1 := by omega
      rw [h2, binWeight_two_mul_add_one]
      conv_rhs => rw [h1, binWeight_two_mul]
    · have hlt : n / 2 < n := by omega
      obtain ⟨a, u, hu, hmul, hbw⟩ := ih (n / 2) hlt
      refine ⟨a + 1, u, hu, ?_, ?_⟩
      · rw [pow_succ', mul_assoc, ← hmul]; omega
      · have h1 : n = 2 * (n / 2) + 1 := by omega
        have h2 : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [h2, binWeight_two_mul]
        conv_rhs => rw [h1, binWeight_two_mul_add_one]
        omega

private lemma centralBinom_dyadic (n : ℕ) :
    ∃ v : ℕ, Odd v ∧ n.centralBinom = 2 ^ binWeight n * v := by
  induction n with
  | zero => exact ⟨1, ⟨0, by ring⟩, by simp [binWeight_zero]⟩
  | succ n ih =>
    obtain ⟨v, hv, hcb⟩ := ih
    obtain ⟨a, u, hu, hmul, hbw⟩ := binWeight_succ_v2 n
    have hrec := Nat.succ_mul_centralBinom_succ n
    have hrec' : (2 ^ a * u) * (n + 1).centralBinom = 2 * (2 * n + 1) * (2 ^ binWeight n * v) := by
      rw [← hmul, ← hcb]; exact hrec
    have hpow : 2 ^ binWeight (n + 1) * 2 ^ a = 2 * 2 ^ binWeight n := by
      rw [← pow_add, hbw, pow_succ']
    have hmul2 : 2 ^ a * (u * (n + 1).centralBinom) =
        2 ^ a * (2 ^ binWeight (n + 1) * ((2 * n + 1) * v)) := by
      calc 2 ^ a * (u * (n + 1).centralBinom)
          = (2 ^ a * u) * (n + 1).centralBinom := by ring
        _ = 2 * (2 * n + 1) * (2 ^ binWeight n * v) := hrec'
        _ = (2 * 2 ^ binWeight n) * ((2 * n + 1) * v) := by ring
        _ = (2 ^ binWeight (n + 1) * 2 ^ a) * ((2 * n + 1) * v) := by rw [← hpow]
        _ = 2 ^ a * (2 ^ binWeight (n + 1) * ((2 * n + 1) * v)) := by ring
    have hcancel : u * (n + 1).centralBinom = 2 ^ binWeight (n + 1) * ((2 * n + 1) * v) :=
      Nat.eq_of_mul_eq_mul_left (by positivity) hmul2
    have hcop : Nat.Coprime u (2 ^ binWeight (n + 1)) := by
      refine Nat.Coprime.pow_right _ ?_
      exact Nat.coprime_two_right.mpr hu
    have hdvd : 2 ^ binWeight (n + 1) ∣ (n + 1).centralBinom :=
      hcop.symm.dvd_of_dvd_mul_left ⟨(2 * n + 1) * v, hcancel⟩
    obtain ⟨w, hw⟩ := hdvd
    refine ⟨w, ?_, hw⟩
    rw [hw] at hcancel
    have huw : u * w = (2 * n + 1) * v := by
      have h1 : 2 ^ binWeight (n + 1) * (u * w) = 2 ^ binWeight (n + 1) * ((2 * n + 1) * v) := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
    have hodd_rhs : Odd ((2 * n + 1) * v) := Odd.mul ⟨n, rfl⟩ hv
    rw [← huw] at hodd_rhs
    exact (Nat.odd_mul.mp hodd_rhs).2

private lemma catalan_dyadic (n : ℕ) :
    ∃ v : ℕ, Odd v ∧ catalan n = 2 ^ (binWeight (n + 1) - 1) * v := by
  obtain ⟨v, hv, hcb⟩ := centralBinom_dyadic n
  obtain ⟨a, u, hu, hmul, hbw⟩ := binWeight_succ_v2 n
  have hcat := succ_mul_catalan_eq_centralBinom n
  rw [hmul, hcb] at hcat
  have hbw1 : 1 ≤ binWeight (n + 1) := binWeight_pos (by omega)
  have hpow : 2 ^ a * 2 ^ (binWeight (n + 1) - 1) = 2 ^ binWeight n := by
    rw [← pow_add]; congr 1; omega
  have hcancel : u * catalan n = 2 ^ (binWeight (n + 1) - 1) * v := by
    have h1 : 2 ^ a * (u * catalan n) = 2 ^ a * (2 ^ (binWeight (n + 1) - 1) * v) := by
      calc 2 ^ a * (u * catalan n)
          = (2 ^ a * u) * catalan n := by ring
        _ = 2 ^ binWeight n * v := hcat
        _ = (2 ^ a * 2 ^ (binWeight (n + 1) - 1)) * v := by rw [hpow]
        _ = 2 ^ a * (2 ^ (binWeight (n + 1) - 1) * v) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
  have hcop : Nat.Coprime u (2 ^ (binWeight (n + 1) - 1)) := by
    refine Nat.Coprime.pow_right _ ?_
    exact Nat.coprime_two_right.mpr hu
  obtain ⟨w, hw⟩ := hcop.symm.dvd_of_dvd_mul_left ⟨v, hcancel⟩
  refine ⟨w, ?_, hw⟩
  rw [hw] at hcancel
  have huw : u * w = v := by
    have h1 : 2 ^ (binWeight (n + 1) - 1) * (u * w) = 2 ^ (binWeight (n + 1) - 1) * v := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
  rw [← huw] at hv
  exact (Nat.odd_mul.mp hv).2

/-- Carry-free `k`-tuples summing to `R`. -/
private def tupleSet (k R : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range (R + 1))).filter
    (fun t => ∑ i, t i = R)

private def carryFreeTuples (k R : ℕ) : Finset (Fin k → ℕ) :=
  (tupleSet k R).filter (fun t => ∑ i, binWeight (t i) = binWeight R)

private lemma carryFreeTuples_card (k : ℕ) (hk : 1 ≤ k) (R : ℕ) :
    (carryFreeTuples k R).card = k ^ binWeight R := by
  induction R using Nat.strong_induction_on with
  | h R ih =>
    by_cases hR : R = 0
    · subst hR
      rw [binWeight_zero, pow_zero]
      have hEq : carryFreeTuples k 0 = {fun _ => 0} := by
        ext t
        simp only [carryFreeTuples, tupleSet, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hsum⟩, _⟩
          ext i
          have hle : t i ≤ ∑ j, t j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        · rintro rfl
          simp [binWeight_zero]
      rw [hEq, Finset.card_singleton]
    · -- General step: split R = 2 * q + r (r = R % 2)
      set q := R / 2
      have hqlt : q < R := Nat.div_lt_self (by omega) (by omega)
      -- Helper: for t in carryFreeTuples k R, sum of (t i % 2) equals R % 2!
      have hmod_eq : ∀ t ∈ carryFreeTuples k R,
          (∑ i : Fin k, t i % 2) = R % 2 ∧
          (∑ i : Fin k, t i / 2) = q ∧
          (∑ i : Fin k, binWeight (t i / 2)) = binWeight q := by
        intro t ht
        simp only [carryFreeTuples, tupleSet, Finset.mem_filter] at ht
        have hsum : ∑ i : Fin k, t i = R := ht.1.2
        have hbw : ∑ i : Fin k, binWeight (t i) = binWeight R := ht.2
        have hsplit : ∑ i : Fin k, t i = 2 * (∑ i : Fin k, t i / 2) + ∑ i : Fin k, t i % 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => (Nat.div_add_mod (t i) 2).symm
        have hbw_split : ∑ i : Fin k, binWeight (t i) =
            (∑ i : Fin k, binWeight (t i / 2)) + ∑ i : Fin k, t i % 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => binWeight_div_add_mod (t i)
        set Sr := ∑ i : Fin k, t i % 2
        set Sq := ∑ i : Fin k, t i / 2
        have hRdiv : q = Sq + Sr / 2 := by omega
        have hRmod : R % 2 = Sr % 2 := by omega
        have hbwR : binWeight R = binWeight (Sq + Sr / 2) + Sr % 2 := by
          rw [binWeight_div_add_mod R, show R / 2 = q from rfl, hRdiv, hRmod]
        have h1 : binWeight (Sq + Sr / 2) ≤ binWeight Sq + binWeight (Sr / 2) :=
          binWeight_add_le' _ _
        have h2 : binWeight Sq ≤ ∑ i : Fin k, binWeight (t i / 2) :=
          binWeight_sum_le Finset.univ (fun i => t i / 2)
        have h3 : binWeight (Sr / 2) ≤ Sr / 2 := binWeight_le _
        have hSr_eq : Sr / 2 + Sr % 2 = Sr := by omega
        have hc0 : Sr / 2 = 0 := by omega
        have hSr_mod : Sr = R % 2 := by omega
        have hSq_eq : Sq = q := by omega
        have hbwq : ∑ i : Fin k, binWeight (t i / 2) = binWeight q := by
          rw [binWeight_div_add_mod R, show R / 2 = q from rfl] at hbw
          omega
        exact ⟨hSr_mod, hSq_eq, hbwq⟩
      rcases Nat.mod_two_eq_zero_or_one R with hR2 | hR2
      · -- Even case: bijection carryFreeTuples k q ≃ carryFreeTuples k R via s ↦ 2 * s
        have hcard : (carryFreeTuples k R).card = (carryFreeTuples k q).card := by
          refine Finset.card_bij (fun t _ => fun i => t i / 2) ?_ ?_ ?_
          · intro t ht
            obtain ⟨_, hSq, hbwq⟩ := hmod_eq t ht
            simp only [carryFreeTuples, tupleSet, Finset.mem_filter, Fintype.mem_piFinset,
              Finset.mem_range]
            refine ⟨⟨fun i => ?_, hSq⟩, hbwq⟩
            have hle : t i / 2 ≤ ∑ j : Fin k, t j / 2 :=
              Finset.single_le_sum (f := fun j : Fin k => t j / 2)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          · intro t1 ht1 t2 ht2 hEq
            obtain ⟨hSr1, _, _⟩ := hmod_eq t1 ht1
            obtain ⟨hSr2, _, _⟩ := hmod_eq t2 ht2
            ext i
            have hm1 : t1 i % 2 = 0 := by
              have := Finset.single_le_sum (f := fun j : Fin k => t1 j % 2)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            have hm2 : t2 i % 2 = 0 := by
              have := Finset.single_le_sum (f := fun j : Fin k => t2 j % 2)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega
            have hqEq : t1 i / 2 = t2 i / 2 := congrFun hEq i
            omega
          · intro s hs
            simp only [carryFreeTuples, tupleSet, Finset.mem_filter, Fintype.mem_piFinset,
              Finset.mem_range] at hs
            refine ⟨fun i => 2 * s i, ?_, by ext i; dsimp only; omega⟩
            simp only [carryFreeTuples, tupleSet, Finset.mem_filter, Fintype.mem_piFinset,
              Finset.mem_range]
            refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
            · have := hs.1.1 i; omega
            · rw [← Finset.mul_sum, hs.1.2]; omega
            · have : ∑ i : Fin k, binWeight (2 * s i) = ∑ i : Fin k, binWeight (s i) :=
                Finset.sum_congr rfl fun i _ => binWeight_two_mul (s i)
              rw [this, hs.2, binWeight_div_add_mod R, hR2, add_zero]
        rw [hcard, ih q hqlt, binWeight_div_add_mod R, hR2, add_zero]
      · -- Odd case: bijection carryFreeTuples k R ≃ Fin k × carryFreeTuples k q
        have hcard : (carryFreeTuples k R).card =
            ((Finset.univ : Finset (Fin k)) ×ˢ carryFreeTuples k q).card := by
          refine Finset.card_bij
            (fun t ht =>
              let s : Fin k → ℕ := fun i => t i / 2
              let i0 : Fin k :=
                if h : ∃ i : Fin k, t i % 2 = 1 then Classical.choose h else ⟨0, by omega⟩
              (i0, s))
            ?_ ?_ ?_
          · intro t ht
            obtain ⟨hSr, hSq, hbwq⟩ := hmod_eq t ht
            simp only [Finset.mem_product, Finset.mem_univ, true_and, carryFreeTuples, tupleSet,
              Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
            refine ⟨⟨fun i => ?_, hSq⟩, hbwq⟩
            have hle : t i / 2 ≤ ∑ j : Fin k, t j / 2 :=
              Finset.single_le_sum (f := fun j : Fin k => t j / 2)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          · intro t1 ht1 t2 ht2 hEq
            obtain ⟨hSr1, _, _⟩ := hmod_eq t1 ht1
            obtain ⟨hSr2, _, _⟩ := hmod_eq t2 ht2
            have hex1 : ∃ i : Fin k, t1 i % 2 = 1 := by
              by_contra hall; push Not at hall
              have h0 : ∑ i : Fin k, t1 i % 2 = 0 :=
                Finset.sum_eq_zero fun i _ => by have := hall i; omega
              omega
            have hex2 : ∃ i : Fin k, t2 i % 2 = 1 := by
              by_contra hall; push Not at hall
              have h0 : ∑ i : Fin k, t2 i % 2 = 0 :=
                Finset.sum_eq_zero fun i _ => by have := hall i; omega
              omega
            have hfst := congrArg Prod.fst hEq
            have hsnd := congrArg Prod.snd hEq
            simp only [dif_pos hex1, dif_pos hex2] at hfst
            set i1 := Classical.choose hex1
            set i2 := Classical.choose hex2
            have hi1 : t1 i1 % 2 = 1 := Classical.choose_spec hex1
            have hi2 : t2 i2 % 2 = 1 := Classical.choose_spec hex2
            have huniq1 : ∀ i : Fin k, i ≠ i1 → t1 i % 2 = 0 := by
              intro i hne
              have h2sum : t1 i % 2 + t1 i1 % 2 ≤ ∑ j : Fin k, t1 j % 2 := by
                have hpair : ({i, i1} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
                have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => t1 j % 2) hpair
                  (fun _ _ _ => Nat.zero_le _)
                rwa [Finset.sum_pair hne] at this
              omega
            have huniq2 : ∀ i : Fin k, i ≠ i2 → t2 i % 2 = 0 := by
              intro i hne
              have h2sum : t2 i % 2 + t2 i2 % 2 ≤ ∑ j : Fin k, t2 j % 2 := by
                have hpair : ({i, i2} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
                have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => t2 j % 2) hpair
                  (fun _ _ _ => Nat.zero_le _)
                rwa [Finset.sum_pair hne] at this
              omega
            ext i
            have hqEq : t1 i / 2 = t2 i / 2 := congrFun hsnd i
            by_cases hi : i = i1
            · subst hi; rw [← hfst] at hi2; omega
            · have hm1 := huniq1 i hi
              have hm2 := huniq2 i (by rwa [← hfst])
              omega
          · rintro ⟨i0, s⟩ hs
            simp only [Finset.mem_product, Finset.mem_univ, true_and, carryFreeTuples, tupleSet,
              Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hs
            let t : Fin k → ℕ := fun i => 2 * s i + if i = i0 then 1 else 0
            have htmem : t ∈ carryFreeTuples k R := by
              simp only [carryFreeTuples, tupleSet, Finset.mem_filter, Fintype.mem_piFinset,
                Finset.mem_range]
              refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
              · have := hs.1.1 i; dsimp [t]; split_ifs <;> omega
              · simp only [t, Finset.sum_add_distrib, ← Finset.mul_sum, hs.1.2,
                  Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                omega
              · have h1 : ∑ i : Fin k, binWeight (t i) =
                    ∑ i : Fin k, (binWeight (s i) + if i = i0 then 1 else 0) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  dsimp [t]; split_ifs
                  · exact binWeight_two_mul_add_one (s i)
                  · rw [add_zero]; exact binWeight_two_mul (s i)
                rw [h1]
                simp only [Finset.sum_add_distrib, hs.2, Finset.sum_ite_eq', Finset.mem_univ,
                  ↓reduceIte, binWeight_div_add_mod R, hR2]
                rfl
            refine ⟨t, htmem, ?_⟩
            have hex : ∃ i : Fin k, t i % 2 = 1 := ⟨i0, by simp [t]⟩
            have hch : Classical.choose hex = i0 := by
              have hspec := Classical.choose_spec hex
              by_contra hne
              dsimp only [t] at hspec
              rw [if_neg hne] at hspec
              omega
            refine Prod.ext ?_ ?_
            · simp [dif_pos hex, hch]
            · ext i; dsimp [t]; split_ifs <;> omega
        rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_fin, ih q hqlt,
          binWeight_div_add_mod R, hR2, pow_succ']

private lemma card_submasks_nonzero_odd (r : ℕ) (hr : 1 ≤ r) :
    Odd (((Finset.range (r + 1)).filter
      (fun j => 1 ≤ j ∧ binWeight j + binWeight (r - j) = binWeight r)).card) := by
  have hall :
      ((Finset.range (r + 1)).filter
        (fun j => binWeight j + binWeight (r - j) = binWeight r)).card = 2 ^ binWeight r := by
    rw [← carryFreeTuples_card 2 (by omega) r]
    refine Finset.card_bij (fun j _ => ![j, r - j]) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      simp only [carryFreeTuples, tupleSet, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      refine ⟨⟨fun i => by fin_cases i <;> dsimp <;> omega, by omega⟩, hj.2⟩
    · intro j1 _ j2 _ hEq
      have := congrFun hEq 0
      simpa using this
    · intro t ht
      simp only [carryFreeTuples, tupleSet, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_range, Fin.sum_univ_two] at ht
      refine ⟨t 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have h1 : t 1 = r - t 0 := by omega
        exact ⟨by omega, by rw [← h1]; exact ht.2⟩
      · ext i; fin_cases i
        · simp
        · simp; omega
  have hsplit :
      (Finset.range (r + 1)).filter (fun j => binWeight j + binWeight (r - j) = binWeight r) =
        insert 0 ((Finset.range (r + 1)).filter
          (fun j => 1 ≤ j ∧ binWeight j + binWeight (r - j) = binWeight r)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · intro h
      by_cases h0 : j = 0
      · exact Or.inl h0
      · exact Or.inr ⟨h.1, by omega, h.2⟩
    · rintro (rfl | ⟨h1, _, h3⟩)
      · simp [binWeight_zero]
      · exact ⟨h1, h3⟩
  have hnotmem : 0 ∉ (Finset.range (r + 1)).filter
      (fun j => 1 ≤ j ∧ binWeight j + binWeight (r - j) = binWeight r) := by
    simp
  rw [hsplit, Finset.card_insert_of_notMem hnotmem] at hall
  have hbw : 1 ≤ binWeight r := binWeight_pos hr
  have heven : Even (2 ^ binWeight r) := by
    rw [show binWeight r = (binWeight r - 1) + 1 by omega, pow_succ']
    exact ⟨2 ^ (binWeight r - 1), by ring⟩
  rcases heven with ⟨c, hc⟩
  refine ⟨c - 1, ?_⟩
  have hc1 : 1 ≤ c := by
    have : 2 ≤ 2 ^ binWeight r := by
      calc 2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ binWeight r := Nat.pow_le_pow_right (by omega) hbw
    omega
  omega

/-! ### Part 2: Dyadic rational calculus -/

private def IsDyadicLe (e : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, q = (z : ℚ) / (2 : ℚ) ^ e

private def IsDyadicExact (e : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, Odd z ∧ q = (z : ℚ) / (2 : ℚ) ^ e

private def IsDyadicStrict (e : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, Even z ∧ q = (z : ℚ) / (2 : ℚ) ^ e

private lemma IsDyadicExact.toLe {e : ℕ} {q : ℚ} (h : IsDyadicExact e q) : IsDyadicLe e q :=
  let ⟨z, _, hz⟩ := h; ⟨z, hz⟩

private lemma IsDyadicStrict.toLe {e : ℕ} {q : ℚ} (h : IsDyadicStrict e q) : IsDyadicLe e q :=
  let ⟨z, _, hz⟩ := h; ⟨z, hz⟩

private lemma isDyadicLe_zero (e : ℕ) : IsDyadicLe e 0 := ⟨0, by simp⟩

private lemma isDyadicStrict_zero (e : ℕ) : IsDyadicStrict e 0 := ⟨0, ⟨0, by ring⟩, by simp⟩

private lemma IsDyadicLe.mono {e1 e2 : ℕ} {q : ℚ} (h : IsDyadicLe e1 q) (hle : e1 ≤ e2) :
    IsDyadicLe e2 q := by
  rcases h with ⟨z, rfl⟩
  refine ⟨z * 2 ^ (e2 - e1), ?_⟩
  push_cast
  have hpow : (2 : ℚ) ^ e2 = (2 : ℚ) ^ e1 * (2 : ℚ) ^ (e2 - e1) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hpow, mul_div_mul_right _ _ (by positivity)]

private lemma IsDyadicLe.toStrict {e1 e2 : ℕ} {q : ℚ} (h : IsDyadicLe e1 q) (hlt : e1 < e2) :
    IsDyadicStrict e2 q := by
  rcases h with ⟨z, rfl⟩
  refine ⟨z * 2 ^ (e2 - e1), ?_, ?_⟩
  · have hsub : e2 - e1 = (e2 - e1 - 1) + 1 := by omega
    rw [hsub, pow_succ']
    exact ⟨z * 2 ^ (e2 - e1 - 1), by ring⟩
  · push_cast
    have hpow : (2 : ℚ) ^ e2 = (2 : ℚ) ^ e1 * (2 : ℚ) ^ (e2 - e1) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [hpow, mul_div_mul_right _ _ (by positivity)]

private lemma IsDyadicLe.neg {e : ℕ} {q : ℚ} (h : IsDyadicLe e q) : IsDyadicLe e (-q) := by
  rcases h with ⟨z, rfl⟩; exact ⟨-z, by push_cast; ring⟩

private lemma IsDyadicExact.neg {e : ℕ} {q : ℚ} (h : IsDyadicExact e q) : IsDyadicExact e (-q) := by
  rcases h with ⟨z, ⟨k, rfl⟩, rfl⟩
  exact ⟨-(2 * k + 1), ⟨-k - 1, by ring⟩, by push_cast; ring⟩

private lemma IsDyadicStrict.neg {e : ℕ} {q : ℚ} (h : IsDyadicStrict e q) : IsDyadicStrict e (-q) := by
  rcases h with ⟨z, ⟨k, rfl⟩, rfl⟩
  exact ⟨-(k + k), ⟨-k, by ring⟩, by push_cast; ring⟩

private lemma IsDyadicLe.add {e : ℕ} {q1 q2 : ℚ} (h1 : IsDyadicLe e q1) (h2 : IsDyadicLe e q2) :
    IsDyadicLe e (q1 + q2) := by
  rcases h1 with ⟨z1, rfl⟩; rcases h2 with ⟨z2, rfl⟩
  exact ⟨z1 + z2, by push_cast; ring⟩

private lemma IsDyadicStrict.add {e : ℕ} {q1 q2 : ℚ}
    (h1 : IsDyadicStrict e q1) (h2 : IsDyadicStrict e q2) : IsDyadicStrict e (q1 + q2) := by
  rcases h1 with ⟨z1, hz1, rfl⟩; rcases h2 with ⟨z2, hz2, rfl⟩
  exact ⟨z1 + z2, Even.add hz1 hz2, by push_cast; ring⟩

private lemma IsDyadicExact.add_strict {e : ℕ} {q1 q2 : ℚ}
    (h1 : IsDyadicExact e q1) (h2 : IsDyadicStrict e q2) : IsDyadicExact e (q1 + q2) := by
  rcases h1 with ⟨z1, hz1, rfl⟩; rcases h2 with ⟨z2, hz2, rfl⟩
  exact ⟨z1 + z2, hz1.add_even hz2, by push_cast; ring⟩

private lemma IsDyadicLe.mul {e1 e2 : ℕ} {q1 q2 : ℚ}
    (h1 : IsDyadicLe e1 q1) (h2 : IsDyadicLe e2 q2) : IsDyadicLe (e1 + e2) (q1 * q2) := by
  rcases h1 with ⟨z1, rfl⟩; rcases h2 with ⟨z2, rfl⟩
  exact ⟨z1 * z2, by push_cast; rw [pow_add]; ring⟩

private lemma IsDyadicExact.mul {e1 e2 : ℕ} {q1 q2 : ℚ}
    (h1 : IsDyadicExact e1 q1) (h2 : IsDyadicExact e2 q2) : IsDyadicExact (e1 + e2) (q1 * q2) := by
  rcases h1 with ⟨z1, hz1, rfl⟩; rcases h2 with ⟨z2, hz2, rfl⟩
  exact ⟨z1 * z2, hz1.mul hz2, by push_cast; rw [pow_add]; ring⟩

private lemma IsDyadicLe.mul_int {e : ℕ} {q : ℚ} (z0 : ℤ) (h : IsDyadicLe e q) :
    IsDyadicLe e ((z0 : ℚ) * q) := by
  rcases h with ⟨z, rfl⟩; exact ⟨z0 * z, by push_cast; ring⟩

private lemma IsDyadicLe.two_mul_strict {e : ℕ} {q : ℚ} (h : IsDyadicLe e q) :
    IsDyadicStrict e (2 * q) := by
  rcases h with ⟨z, rfl⟩; exact ⟨2 * z, ⟨z, by ring⟩, by push_cast; ring⟩

private lemma isDyadicLe_sum {ι : Type*} (s : Finset ι) (e : ℕ) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsDyadicLe e (f i)) : IsDyadicLe e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDyadicLe_zero e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isDyadicStrict_sum {ι : Type*} (s : Finset ι) (e : ℕ) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsDyadicStrict e (f i)) : IsDyadicStrict e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDyadicStrict_zero e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isDyadicLe_prod {ι : Type*} (s : Finset ι) (e : ι → ℕ) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsDyadicLe (e i) (f i)) : IsDyadicLe (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isDyadicExact_prod {ι : Type*} (s : Finset ι) (e : ι → ℕ) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsDyadicExact (e i) (f i)) : IsDyadicExact (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, ⟨0, by ring⟩, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sum_isDyadicExact_of_odd_dom {ι : Type*} [DecidableEq ι]
    (s s_dom : Finset ι) (hsub : s_dom ⊆ s) (e : ℕ) (f : ι → ℚ)
    (hodd : Odd s_dom.card)
    (hdom : ∀ i ∈ s_dom, IsDyadicExact e (f i))
    (hrest : ∀ i ∈ s \ s_dom, IsDyadicStrict e (f i)) :
    IsDyadicExact e (∑ i ∈ s, f i) := by
  rw [← Finset.sum_sdiff hsub]
  have h1 : IsDyadicStrict e (∑ i ∈ s \ s_dom, f i) := isDyadicStrict_sum _ _ _ hrest
  have h2 : IsDyadicExact e (∑ i ∈ s_dom, f i) := by
    -- Sum of an odd number of IsDyadicExact e terms is IsDyadicExact e
    have hgen : ∀ (t : Finset ι), (∀ i ∈ t, IsDyadicExact e (f i)) →
        (Odd t.card → IsDyadicExact e (∑ i ∈ t, f i)) ∧
        (Even t.card → IsDyadicStrict e (∑ i ∈ t, f i)) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨fun h => by simp at h, fun _ => by simpa using isDyadicStrict_zero e⟩
      | insert a t ha ih =>
        intro ht
        have ha_ex := ht a (Finset.mem_insert_self a t)
        have hih := ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
        constructor
        · intro hodd'
          have hev : Even t.card := by
            rcases hodd' with ⟨r, hr⟩; exact ⟨r, by omega⟩
          exact ha_ex.add_strict (hih.2 hev)
        · intro hev'
          have hodd_t : Odd t.card := by
            rcases hev' with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
          rcases ha_ex with ⟨z1, hz1, hf1⟩
          rcases hih.1 hodd_t with ⟨z2, hz2, hf2⟩
          refine ⟨z1 + z2, hz1.add_odd hz2, ?_⟩
          rw [hf1, hf2]; push_cast; ring
    exact (hgen s_dom hdom).1 hodd
  rw [add_comm]
  exact h2.add_strict h1

private lemma IsDyadicExact.den_eq {e : ℕ} {q : ℚ} (h : IsDyadicExact e q) : q.den = 2 ^ e := by
  rcases h with ⟨z, hz, rfl⟩
  have hcop : Nat.Coprime z.natAbs (2 ^ e) := by
    refine Nat.Coprime.pow_right e ?_
    refine Nat.coprime_two_right.mpr ?_
    rcases hz with ⟨k, rfl⟩
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk
      have : (2 * (k : ℤ) + 1).natAbs = 2 * k + 1 := by omega
      rw [this]; exact ⟨k, rfl⟩
    · have : (2 * k + 1).natAbs = 2 * (-k - 1).toNat + 1 := by omega
      rw [this]; exact ⟨(-k - 1).toNat, rfl⟩
  have hq : (z : ℚ) / (2 : ℚ) ^ e = Rat.divInt z (2 ^ e : ℕ) := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [hq, Rat.den_divInt]
  have hpos : ((2 ^ e : ℕ) : ℤ) ≠ 0 := by positivity
  rw [if_neg hpos]
  simp only [Int.natAbs_natCast]
  change 2 ^ e / Nat.gcd (2 ^ e) z.natAbs = 2 ^ e
  rw [hcop.symm.gcd_eq_one, Nat.div_one]

/-! ### Part 3: Power series coefficient expansions and algebraic identities -/

private lemma subst_one_eq {a : PowerSeries ℚ} (_ha : HasSubst a) :
    (1 : PowerSeries ℚ).subst a = 1 := by
  conv_lhs => rw [← map_one C]
  rw [subst_C]
  exact map_one C

private lemma subst_two_eq {a : PowerSeries ℚ} (_ha : HasSubst a) :
    (2 : PowerSeries ℚ).subst a = 2 := by
  conv_lhs => rw [← map_ofNat C 2]
  rw [subst_C]
  exact map_ofNat C 2

private lemma subst_three_eq {a : PowerSeries ℚ} (_ha : HasSubst a) :
    (3 : PowerSeries ℚ).subst a = 3 := by
  conv_lhs => rw [← map_ofNat C 3]
  rw [subst_C]
  exact map_ofNat C 3

private lemma subst_eight_eq {a : PowerSeries ℚ} (_ha : HasSubst a) :
    (8 : PowerSeries ℚ).subst a = 8 := by
  conv_lhs => rw [← map_ofNat C 8]
  rw [subst_C]
  exact map_ofNat C 8

private lemma coeff_two_mul (P : PowerSeries ℚ) (k : ℕ) :
    coeff k (2 * P) = 2 * coeff k P := by
  rw [← map_ofNat C 2, coeff_C_mul]

private lemma coeff_three_mul (P : PowerSeries ℚ) (k : ℕ) :
    coeff k (3 * P) = 3 * coeff k P := by
  rw [← map_ofNat C 3, coeff_C_mul]

private lemma coeff_eight_mul (P : PowerSeries ℚ) (k : ℕ) :
    coeff k (8 * P) = 8 * coeff k P := by
  rw [← map_ofNat C 8, coeff_C_mul]

private lemma coeff_mul_zero (P Q : PowerSeries ℚ) :
    coeff 0 (P * Q) = coeff 0 P * coeff 0 Q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a P * coeff b Q)]
  simp

private lemma coeff_mul_one (P Q : PowerSeries ℚ) :
    coeff 1 (P * Q) = coeff 0 P * coeff 1 Q + coeff 1 P * coeff 0 Q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a P * coeff b Q),
    Finset.sum_range_succ, Finset.sum_range_one]

private lemma coeff_mul_two (P Q : PowerSeries ℚ) :
    coeff 2 (P * Q) = coeff 0 P * coeff 2 Q + coeff 1 P * coeff 1 Q + coeff 2 P * coeff 0 Q := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a P * coeff b Q),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

private lemma coeff_pow_eq_sum_tuples (P : PowerSeries ℚ) (k n : ℕ) :
    coeff n (P ^ k) =
      ∑ t ∈ tupleSet k n, ∏ i : Fin k, coeff (t i) P := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    by_cases hn : n = 0
    · subst hn
      have hEq : tupleSet 0 0 = {Fin.elim0} := by
        ext t
        have ht : t = Fin.elim0 := Subsingleton.elim _ _
        subst ht
        simp only [tupleSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.sum_empty, Finset.mem_singleton, true_and, iff_true]
        exact ⟨fun i => Fin.elim0 i, by simp⟩
      simp [hEq]
    · have hEq : tupleSet 0 n = ∅ := by
        ext t
        simp [tupleSet, Ne.symm hn]
      simp [hEq, hn]
  | succ k ih =>
    rw [pow_succ', coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => coeff a P * coeff b (P ^ k))]
    simp_rw [ih]
    -- Biject pairs (a, t') with a + sum t' = n to tupleSet (k+1) n via Fin.cons a t'
    have h1 :
        ∑ a ∈ Finset.range (n + 1),
          coeff a P * ∑ t ∈ tupleSet k (n - a), ∏ i : Fin k, coeff (t i) P =
        ∑ a ∈ Finset.range (n + 1),
          ∑ t ∈ tupleSet k (n - a), coeff a P * ∏ i : Fin k, coeff (t i) P :=
      Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    have hsig :
        ∑ a ∈ Finset.range (n + 1),
          ∑ t ∈ tupleSet k (n - a), coeff a P * ∏ i : Fin k, coeff (t i) P =
        ∑ p ∈ (Finset.range (n + 1)).sigma (fun a => tupleSet k (n - a)),
          coeff p.1 P * ∏ i : Fin k, coeff (p.2 i) P :=
      (Finset.sum_sigma (Finset.range (n + 1)) (fun a => tupleSet k (n - a))
        (fun p => coeff p.1 P * ∏ i : Fin k, coeff (p.2 i) P)).symm
    rw [h1, hsig]
    refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨a, t⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, tupleSet, Finset.mem_filter,
        Fintype.mem_piFinset] at hp ⊢
      refine ⟨fun i => ?_, ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp [hp.1]
        · simp only [Fin.cons_succ]; have := hp.2.1 j; omega
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [hp.2.2]; omega
    · rintro ⟨a1, t1⟩ _ ⟨a2, t2⟩ _ hEq
      have ha : a1 = a2 := by simpa using congrFun hEq 0
      have ht : t1 = t2 := by
        ext i; simpa using congrFun hEq i.succ
      subst ha; subst ht; rfl
    · intro t ht
      simp only [tupleSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at ht
      have ha : t 0 ≤ n := by
        have := Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
        omega
      refine ⟨⟨t 0, Fin.tail t⟩, ?_, Fin.cons_self_tail t⟩
      simp only [Finset.mem_sigma, Finset.mem_range, tupleSet, Finset.mem_filter,
        Fintype.mem_piFinset]
      have htail : ∑ i : Fin k, Fin.tail t i = n - t 0 := by
        have hsum := ht.2
        rw [Fin.sum_univ_succ] at hsum
        change t 0 + ∑ i : Fin k, Fin.tail t i = n at hsum
        omega
      refine ⟨by omega, ⟨fun i => ?_, htail⟩⟩
      have := Finset.single_le_sum (f := Fin.tail t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · rintro ⟨a, t⟩ _
      rw [Fin.prod_univ_succ, Fin.cons_zero]
      simp

private lemma coeff_pow_of_const_zero (P : PowerSeries ℚ) (hP0 : constantCoeff P = 0)
    (k n : ℕ) :
    coeff n (P ^ k) =
      if k ≤ n then
        ∑ s ∈ tupleSet k (n - k), ∏ i : Fin k, coeff (s i + 1) P
      else 0 := by
  rw [coeff_pow_eq_sum_tuples]
  have hP0' : coeff 0 P = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact hP0
  split_ifs with hkn
  · -- Restrict to tuples with ∀ i, 1 ≤ t i
    have hfilt :
        ∑ t ∈ tupleSet k n, ∏ i : Fin k, coeff (t i) P =
        ∑ t ∈ (tupleSet k n).filter (fun t => ∀ i, 1 ≤ t i), ∏ i : Fin k, coeff (t i) P := by
      rw [← Finset.sum_filter_add_sum_filter_not (tupleSet k n) (fun t => ∀ i, 1 ≤ t i)]
      have hzero :
          ∑ t ∈ (tupleSet k n).filter (fun t => ¬ ∀ i, 1 ≤ t i), ∏ i : Fin k, coeff (t i) P = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hnot := (Finset.mem_filter.mp ht).2
        push Not at hnot
        obtain ⟨i0, hi0⟩ := hnot
        have hi0z : t i0 = 0 := by omega
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by rw [hi0z, hP0'])
      rw [hzero, add_zero]
    rw [hfilt]
    refine Finset.sum_bij (fun t _ => fun i => t i - 1) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, tupleSet, Fintype.mem_piFinset, Finset.mem_range] at ht ⊢
      have hsum : ∑ i : Fin k, (t i - 1) = n - k := by
        have hadd : (∑ i : Fin k, (t i - 1)) + k = ∑ i : Fin k, t i := by
          have hk' : k = ∑ _i : Fin k, 1 := by simp
          calc (∑ i : Fin k, (t i - 1)) + k
              = (∑ i : Fin k, (t i - 1)) + ∑ _i : Fin k, 1 := by rw [← hk']
            _ = ∑ i : Fin k, (t i - 1 + 1) := (Finset.sum_add_distrib).symm
            _ = ∑ i : Fin k, t i := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (ht.2 i)
        omega
      refine ⟨fun i => ?_, hsum⟩
      have := Finset.single_le_sum (f := fun j => t j - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · intro t1 ht1 t2 ht2 hEq
      have h1 := (Finset.mem_filter.mp ht1).2
      have h2 := (Finset.mem_filter.mp ht2).2
      ext i
      have := congrFun hEq i
      have := h1 i; have := h2 i; omega
    · intro s hs
      simp only [tupleSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hs
      refine ⟨fun i => s i + 1, ?_, by ext i; dsimp only; omega⟩
      simp only [Finset.mem_filter, tupleSet, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨⟨fun i => ?_, ?_⟩, fun i => by omega⟩
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 i
        have := hs.1 i; omega
      · rw [Finset.sum_add_distrib, hs.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp; omega
    · intro t ht
      have h1 := (Finset.mem_filter.mp ht).2
      refine Finset.prod_congr rfl fun i _ => by rw [Nat.sub_add_cancel (h1 i)]
  · refine Finset.sum_eq_zero fun t ht => ?_
    have hsum : ∑ i : Fin k, t i = n := (Finset.mem_filter.mp ht).2
    have hex : ∃ i : Fin k, t i = 0 := by
      by_contra hall; push Not at hall
      have hge : k ≤ ∑ i : Fin k, t i := by
        calc k = ∑ _i : Fin k, 1 := by simp
          _ ≤ ∑ i : Fin k, t i := Finset.sum_le_sum fun i _ => by have := hall i; omega
      omega
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by rw [hi0, hP0'])

private lemma coeff_subst_eq_sum (F B : PowerSeries ℚ) (hB0 : constantCoeff B = 0) (n : ℕ) :
    coeff n (F.subst B) = ∑ d ∈ Finset.range (n + 1), coeff d F * coeff n (B ^ d) := by
  have hB : HasSubst B := HasSubst.of_constantCoeff_zero' hB0
  rw [coeff_subst' hB]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun d _ => by simp
  · intro d hd
    simp only [Function.mem_support, smul_eq_mul, ne_eq] at hd
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    have hlt : n < d := by omega
    have h0 : coeff n (B ^ d) = 0 := by
      rw [coeff_pow_of_const_zero B hB0, if_neg (by omega)]
    exact hd (by simp [h0])

/-! ### Part 4: Catalan square root series `S_half^2 = 1 + X` -/

private def catSeries : PowerSeries ℚ :=
  PowerSeries.mk (fun m => (catalan m : ℚ))

private lemma catSeries_eq : X * catSeries ^ 2 = catSeries - 1 := by
  ext n
  cases n with
  | zero => simp [catSeries, coeff_one]
  | succ m =>
    rw [coeff_succ_X_mul, sq, coeff_mul, map_sub, coeff_one]
    simp only [catSeries, coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      sub_zero]
    rw [catalan_succ']
    push_cast
    rfl

private noncomputable def sHalf : PowerSeries ℚ :=
  1 + (C (1 / 2 : ℚ) * X) * catSeries.subst (C (-1 / 4 : ℚ) * X)

private lemma coeff_sHalf (k : ℕ) :
    coeff k sHalf =
      if k = 0 then 1
      else ((-1 : ℚ) ^ (k - 1)) * (catalan (k - 1) : ℚ) / (2 : ℚ) ^ (2 * k - 1) := by
  have hsub0 : constantCoeff (C (-1 / 4 : ℚ) * X) = 0 := by simp
  cases k with
  | zero => simp [sHalf]
  | succ m =>
    simp only [sHalf, map_add, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      zero_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    rw [coeff_subst_eq_sum _ _ hsub0 m]
    have hsingle :
        ∑ d ∈ Finset.range (m + 1),
          coeff d catSeries * coeff m ((C (-1 / 4 : ℚ) * X) ^ d) =
        coeff m catSeries * (-1 / 4 : ℚ) ^ m := by
      rw [Finset.sum_eq_single m]
      · rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow_self, mul_one]
      · intro d _ hne
        rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow, if_neg (Ne.symm hne), mul_zero, mul_zero]
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm
    rw [hsingle]
    simp only [catSeries, coeff_mk, Nat.add_sub_cancel]
    have h4 : (-1 / 4 : ℚ) ^ m = (-1 : ℚ) ^ m / (2 : ℚ) ^ (2 * m) := by
      rw [div_pow, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, pow_succ']
    ring

private lemma sHalf_sq : sHalf ^ 2 = 1 + X := by
  have hsub0 : constantCoeff (C (-1 / 4 : ℚ) * X) = 0 := by simp
  have hs : HasSubst (C (-1 / 4 : ℚ) * X : PowerSeries ℚ) := HasSubst.of_constantCoeff_zero' hsub0
  have hcat_sub := congrArg (PowerSeries.subst (C (-1 / 4 : ℚ) * X)) catSeries_eq
  rw [subst_mul hs, subst_X hs, subst_pow hs, subst_sub hs, subst_one_eq hs] at hcat_sub
  set P : PowerSeries ℚ := catSeries.subst (C (-1 / 4 : ℚ) * X)
  have h1 : (C (1 / 2 : ℚ) * X * P) ^ 2 = X - X * P := by
    have hmul := congrArg (fun q : PowerSeries ℚ => -(X * q)) hcat_sub
    have hC : (C (1 / 2 : ℚ) : PowerSeries ℚ) ^ 2 = -C (-1 / 4 : ℚ) := by
      rw [← map_pow, ← map_neg]; congr 1; norm_num
    calc (C (1 / 2 : ℚ) * X * P) ^ 2
        = C (1 / 2 : ℚ) ^ 2 * X ^ 2 * P ^ 2 := by ring
      _ = -(X * ((C (-1 / 4 : ℚ) * X) * P ^ 2)) := by rw [hC]; ring
      _ = -(X * (P - 1)) := hmul
      _ = X - X * P := by ring
  have h2 : sHalf ^ 2 = 1 + 2 * (C (1 / 2 : ℚ) * X * P) + (C (1 / 2 : ℚ) * X * P) ^ 2 := by
    simp only [sHalf]; ring
  have h2C : (2 : PowerSeries ℚ) * C (1 / 2 : ℚ) = 1 := by
    rw [show (2 : PowerSeries ℚ) = C 2 from rfl, ← map_mul]
    norm_num
  rw [h2, h1]
  calc 1 + 2 * (C (1 / 2 : ℚ) * X * P) + (X - X * P)
      = 1 + (2 * C (1 / 2 : ℚ)) * (X * P) + X - X * P := by ring
    _ = 1 + X := by rw [h2C]; ring

private lemma coeff_sHalf_dyadic (k : ℕ) (hk : 1 ≤ k) :
    IsDyadicExact (2 * k - binWeight k) (coeff k sHalf) := by
  rw [coeff_sHalf, if_neg (by omega)]
  obtain ⟨v, hv, hcat⟩ := catalan_dyadic (k - 1)
  rw [show k - 1 + 1 = k by omega] at hcat
  have hbw1 : 1 ≤ binWeight k := binWeight_pos hk
  have hbw_le : binWeight k ≤ k := binWeight_le k
  refine ⟨(-1 : ℤ) ^ (k - 1) * (v : ℤ), ?_, ?_⟩
  · refine Odd.mul ?_ ?_
    · rcases Nat.even_or_odd (k - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr, show r + r = 2 * r by omega, pow_mul]; norm_num
      · rw [hr, pow_succ, pow_mul]; norm_num
    · rcases hv with ⟨r, rfl⟩; exact ⟨r, by omega⟩
  · rw [hcat]
    push_cast
    have hpow : (2 : ℚ) ^ (2 * k - 1) = (2 : ℚ) ^ (binWeight k - 1) * (2 : ℚ) ^ (2 * k - binWeight k) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]
    have hne : (2 : ℚ) ^ (binWeight k - 1) ≠ 0 := by positivity
    field_simp [hne]

/-! ### Part 5: Structural decomposition of `G` with `G(G^2 - G^3) = X^2` -/

private lemma sol_coeff_one (G : PowerSeries ℚ) (hG : IsSol G) : coeff 1 G = 1 := by
  set H := G ^ 2 - G ^ 3
  have hG0 : coeff 0 G = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact hG.1
  have hH0 : constantCoeff H = 0 := by
    simp [H, map_sub, map_pow, hG.1]
  have hH0' : coeff 0 H = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact hH0
  have hH1 : coeff 1 H = 0 := by
    have c2 : coeff 1 (G ^ 2) = 0 := by rw [sq, coeff_mul_one, hG0]; ring
    have c3 : coeff 1 (G ^ 3) = 0 := by rw [coeff_pow_of_const_zero G hG.1, if_neg (by omega)]
    simp [H, c2, c3]
  have hH2 : coeff 2 H = (coeff 1 G) ^ 2 := by
    have hc2 : coeff 2 (G ^ 2) = (coeff 1 G) ^ 2 := by rw [sq, coeff_mul_two, hG0]; ring
    have hc3 : coeff 2 (G ^ 3) = 0 := by rw [coeff_pow_of_const_zero G hG.1, if_neg (by omega)]
    simp [H, hc2, hc3]
  have hsub2 := congrArg (coeff 2) hG.2
  rw [coeff_X_pow_self, coeff_subst_eq_sum G H hH0 2] at hsub2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsub2
  have hH2sq : coeff 2 (H ^ 2) = 0 := by rw [sq, coeff_mul_two, hH0', hH1]; ring
  simp only [hG0, zero_mul, zero_add, pow_one, hH2, hH2sq, mul_zero, add_zero] at hsub2
  have hcube : (coeff 1 G) ^ 3 = 1 := by linarith [show coeff 1 G * (coeff 1 G) ^ 2 = (coeff 1 G) ^ 3 by ring]
  have hfac : (coeff 1 G - 1) * ((coeff 1 G) ^ 2 + coeff 1 G + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith
  · exfalso
    have hpos : (0 : ℚ) < (coeff 1 G) ^ 2 + coeff 1 G + 1 := by nlinarith [sq_nonneg (2 * coeff 1 G + 1)]
    linarith

private lemma sol_H_odd_zero (G : PowerSeries ℚ) (hG : IsSol G) :
    ∀ m : ℕ, coeff (2 * m + 1) (G ^ 2 - G ^ 3) = 0 := by
  set H := G ^ 2 - G ^ 3
  have hG0 : coeff 0 G = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact hG.1
  have hG1 : coeff 1 G = 1 := sol_coeff_one G hG
  have hH0 : constantCoeff H = 0 := by
    simp [H, map_sub, map_pow, hG.1]
  have hH0' : coeff 0 H = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact hH0
  have hH1 : coeff 1 H = 0 := by
    have c2 : coeff 1 (G ^ 2) = 0 := by rw [sq, coeff_mul_one, hG0]; ring
    have c3 : coeff 1 (G ^ 3) = 0 := by rw [coeff_pow_of_const_zero G hG.1, if_neg (by omega)]
    simp [H, c2, c3]
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst hm; exact hH1
    · have hsub := congrArg (coeff (2 * m + 1)) hG.2
      rw [coeff_X_pow, if_neg (by omega), coeff_subst_eq_sum G H hH0 (2 * m + 1)] at hsub
      rw [Finset.sum_range_succ'] at hsub
      simp only [hG0, zero_mul, add_zero] at hsub
      rw [Finset.sum_range_succ'] at hsub
      simp only [hG1, one_mul] at hsub
      -- Show every d >= 2 term vanishes!
      have hrest : ∑ d ∈ Finset.range (2 * m),
          coeff (d + 2) G * coeff (2 * m + 1) (H ^ (d + 2)) = 0 := by
        refine Finset.sum_eq_zero fun d _ => ?_
        have hpow0 : coeff (2 * m + 1) (H ^ (d + 2)) = 0 := by
          rw [coeff_pow_eq_sum_tuples]
          refine Finset.sum_eq_zero fun t ht => ?_
          have hsum : ∑ i : Fin (d + 2), t i = 2 * m + 1 := (Finset.mem_filter.mp ht).2
          by_cases hle1 : ∃ i : Fin (d + 2), t i ≤ 1
          · obtain ⟨i0, hi0⟩ := hle1
            refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
            have : t i0 = 0 ∨ t i0 = 1 := by omega
            rcases this with h0 | h1
            · rw [h0]; exact hH0'
            · rw [h1]; exact hH1
          · push Not at hle1
            have hodd : ∃ i : Fin (d + 2), Odd (t i) := by
              by_contra hall; push Not at hall
              have hev : Even (∑ i : Fin (d + 2), t i) := by
                have : ∀ i : Fin (d + 2), Even (t i) := fun i =>
                  Nat.not_odd_iff_even.mp (hall i)
                clear hsum
                induction (Finset.univ : Finset (Fin (d + 2))) using Finset.induction_on with
                | empty => exact ⟨0, by ring⟩
                | insert a s ha ihs =>
                  rw [Finset.sum_insert ha]
                  exact (this a).add ihs
              rw [hsum] at hev
              rcases hev with ⟨r, hr⟩; omega
            obtain ⟨i0, r, hr⟩ := hodd
            have hj : ∃ j : Fin (d + 2), j ≠ i0 := by
              by_cases h0 : (0 : Fin (d + 2)) = i0
              · exact ⟨⟨1, by omega⟩, by intro h; rw [← h0] at h; exact absurd (congrArg Fin.val h) (by simp)⟩
              · exact ⟨0, h0⟩
            obtain ⟨j0, hj0⟩ := hj
            have hpair : t i0 + t j0 ≤ ∑ i : Fin (d + 2), t i := by
              have := Finset.sum_le_sum_of_subset_of_nonneg (f := t)
                (Finset.subset_univ ({i0, j0} : Finset (Fin (d + 2)))) (fun _ _ _ => Nat.zero_le _)
              rwa [Finset.sum_pair hj0.symm] at this
            have hj2 : 2 ≤ t j0 := hle1 j0
            have hrm : r < m := by omega
            exact Finset.prod_eq_zero (Finset.mem_univ i0) (by rw [hr]; exact ih r hrm)
        rw [hpow0, mul_zero]
      have hsub' :
          (∑ d ∈ Finset.range (2 * m), coeff (d + 1 + 1) G * coeff (2 * m + 1) (H ^ (d + 1 + 1))) +
          coeff (2 * m + 1) H = 0 := by
        simpa [add_assoc] using hsub
      have hrest' :
          ∑ d ∈ Finset.range (2 * m), coeff (d + 1 + 1) G * coeff (2 * m + 1) (H ^ (d + 1 + 1)) = 0 :=
        hrest
      linarith

private lemma coeff_subst_X_sq_even (P : PowerSeries ℚ) (n : ℕ) :
    coeff (2 * n) (P.subst (X ^ 2 : PowerSeries ℚ)) = coeff n P := by
  rw [coeff_subst_X_pow (R := ℚ) (S := ℚ) (k := 2) (by omega), if_pos (dvd_mul_right 2 n),
    Nat.mul_div_right n (by omega)]
  simp

private lemma coeff_subst_X_sq_odd (P : PowerSeries ℚ) (n : ℕ) :
    coeff (2 * n + 1) (P.subst (X ^ 2 : PowerSeries ℚ)) = 0 := by
  rw [coeff_subst_X_pow (R := ℚ) (S := ℚ) (k := 2) (by omega), if_neg]
  omega

private lemma subst_X_sq_injective {P Q : PowerSeries ℚ}
    (h : P.subst (X ^ 2 : PowerSeries ℚ) = Q.subst (X ^ 2 : PowerSeries ℚ)) : P = Q := by
  ext n
  have := congrArg (coeff (2 * n)) h
  rwa [coeff_subst_X_sq_even, coeff_subst_X_sq_even] at this

private lemma sol_decomp (G : PowerSeries ℚ) (hG : IsSol G) :
    let A : PowerSeries ℚ := PowerSeries.mk (fun m => coeff (2 * m + 1) G)
    let F : PowerSeries ℚ := PowerSeries.mk (fun m => coeff (2 * m) G)
    let Hev : PowerSeries ℚ := PowerSeries.mk (fun m => coeff (2 * m) (G ^ 2 - G ^ 3))
    X * A ^ 2 = 2 * F - 3 * F ^ 2 ∧
    Hev = 2 * F - 8 * F ^ 2 + 8 * F ^ 3 ∧
    G.subst Hev = X := by
  intro A F Hev
  set H := G ^ 2 - G ^ 3
  set O : PowerSeries ℚ := X * A.subst (X ^ 2)
  set E : PowerSeries ℚ := F.subst (X ^ 2)
  have hG_eq : G = O + E := by
    ext k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, map_add, coeff_subst_X_sq_even]
      have hO : coeff (2 * m) O = 0 := by
        cases m with
        | zero => simp [O]
        | succ m =>
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
          simp only [O, coeff_succ_X_mul]
          exact coeff_subst_X_sq_odd A m
      simp [F, hO]
    · rw [map_add, coeff_subst_X_sq_odd, add_zero]
      simp only [O, coeff_succ_X_mul, coeff_subst_X_sq_even, A, coeff_mk]
  have hH_eq : H = Hev.subst (X ^ 2) := by
    ext k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, coeff_subst_X_sq_even]
      simp [Hev, H]
    · rw [coeff_subst_X_sq_odd]
      exact sol_H_odd_zero G hG m
  have hsX2 : HasSubst (X ^ 2 : PowerSeries ℚ) := HasSubst.X_pow (by omega)
  have hOsq : O ^ 2 = (X * A ^ 2).subst (X ^ 2) := by
    rw [subst_mul hsX2, subst_X hsX2, subst_pow hsX2]
    simp only [O]; ring
  -- Separate odd and even parts of H = (O + E)^2 - (O + E)^3
  have hodd_part : 2 * O * E - O ^ 3 - 3 * O * E ^ 2 = 0 := by
    have hH_expand :
        H = (O ^ 2 + E ^ 2 - E ^ 3 - 3 * O ^ 2 * E) + (2 * O * E - O ^ 3 - 3 * O * E ^ 2) := by
      simp only [H, hG_eq]; ring
    have hev_eq : O ^ 2 + E ^ 2 - E ^ 3 - 3 * O ^ 2 * E =
        (X * A ^ 2 + F ^ 2 - F ^ 3 - 3 * (X * A ^ 2) * F).subst (X ^ 2) := by
      have h3F : ((3 : PowerSeries ℚ) * (X * A ^ 2) * F).subst (X ^ 2) =
          (3 : PowerSeries ℚ) * (X * A ^ 2).subst (X ^ 2) * F.subst (X ^ 2) := by
        rw [subst_mul hsX2, subst_mul hsX2, subst_three_eq hsX2]
      rw [subst_sub hsX2, subst_sub hsX2, subst_add hsX2, subst_pow hsX2, subst_pow hsX2,
        h3F, ← hOsq]
    have hodd_eq : 2 * O * E - O ^ 3 - 3 * O * E ^ 2 =
        X * (2 * A * F - X * A ^ 3 - 3 * A * F ^ 2).subst (X ^ 2) := by
      rw [subst_sub hsX2, subst_sub hsX2, subst_mul hsX2, subst_mul hsX2, subst_mul hsX2,
        subst_mul hsX2, subst_mul hsX2, subst_two_eq hsX2, subst_three_eq hsX2, subst_X hsX2,
        subst_pow hsX2, subst_pow hsX2]
      simp only [O, E]; ring
    ext k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega, hodd_eq]
      cases m with
      | zero => simp
      | succ m =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_succ_X_mul]
        exact coeff_subst_X_sq_odd _ m
    · have h0 := sol_H_odd_zero G hG m
      rw [show H = G ^ 2 - G ^ 3 from rfl] at hH_expand
      have hc := congrArg (coeff (2 * m + 1)) hH_expand
      rw [h0, map_add, hev_eq, coeff_subst_X_sq_odd, zero_add] at hc
      exact hc.symm
  have hO_ne : O ≠ 0 := by
    intro h0
    have h1 := congrArg (coeff 1) h0
    simp only [O, coeff_succ_X_mul, map_zero] at h1
    rw [show (0 : ℕ) = 2 * 0 by rfl, coeff_subst_X_sq_even] at h1
    simp only [A, coeff_mk, mul_zero, zero_add] at h1
    have := sol_coeff_one G hG
    linarith
  have hOsq_rel : O ^ 2 = 2 * E - 3 * E ^ 2 := by
    have hfac : O * (2 * E - O ^ 2 - 3 * E ^ 2) = 0 := by
      calc O * (2 * E - O ^ 2 - 3 * E ^ 2) = 2 * O * E - O ^ 3 - 3 * O * E ^ 2 := by ring
        _ = 0 := hodd_part
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h hO_ne
    · calc O ^ 2 = 2 * E - 3 * E ^ 2 - (2 * E - O ^ 2 - 3 * E ^ 2) := by ring
        _ = 2 * E - 3 * E ^ 2 := by rw [h, sub_zero]
  have hXA2 : X * A ^ 2 = 2 * F - 3 * F ^ 2 := by
    apply subst_X_sq_injective
    rw [← hOsq, hOsq_rel, subst_sub hsX2, subst_mul hsX2, subst_mul hsX2,
      subst_two_eq hsX2, subst_three_eq hsX2, subst_pow hsX2]
  have hHev_rel : Hev = 2 * F - 8 * F ^ 2 + 8 * F ^ 3 := by
    apply subst_X_sq_injective
    rw [← hH_eq]
    have hH_even : H = 2 * E - 8 * E ^ 2 + 8 * E ^ 3 := by
      calc H = (O ^ 2 + E ^ 2 - E ^ 3 - 3 * O ^ 2 * E) + (2 * O * E - O ^ 3 - 3 * O * E ^ 2) := by
              simp only [H, hG_eq]; ring
        _ = O ^ 2 + E ^ 2 - E ^ 3 - 3 * O ^ 2 * E := by rw [hodd_part, add_zero]
        _ = (2 * E - 3 * E ^ 2) + E ^ 2 - E ^ 3 - 3 * (2 * E - 3 * E ^ 2) * E := by rw [hOsq_rel]
        _ = 2 * E - 8 * E ^ 2 + 8 * E ^ 3 := by ring
    rw [hH_even, subst_add hsX2, subst_sub hsX2, subst_mul hsX2, subst_mul hsX2, subst_mul hsX2,
      subst_two_eq hsX2, subst_eight_eq hsX2, subst_pow hsX2, subst_pow hsX2]
  have hGHev : G.subst Hev = X := by
    apply subst_X_sq_injective
    have hHev0 : constantCoeff Hev = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      simp only [Hev, coeff_mk, mul_zero, map_sub]
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
      simp [map_pow, hG.1]
    rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hHev0) hsX2, ← hH_eq, hG.2,
      subst_X hsX2]
  exact ⟨hXA2, hHev_rel, hGHev⟩

/-! ### Part 6: Strong induction on `m` proving exact 2-adic denominators -/

private lemma main_proof :
    ∀ G : PowerSeries ℚ, IsSol G → ∀ n : ℕ, 1 ≤ n →
      (PowerSeries.coeff (2 * n - 1) G).den = 2 ^ (4 * (n - 1) - binWeight (n - 1)) ∧
      (PowerSeries.coeff (2 * n) G).den = 2 ^ (2 * (n - 1) - binWeight (n - 1) + 1) := by
  intro G hG
  set A : PowerSeries ℚ := PowerSeries.mk (fun m => coeff (2 * m + 1) G)
  set F : PowerSeries ℚ := PowerSeries.mk (fun m => coeff (2 * m) G)
  set Hev : PowerSeries ℚ := PowerSeries.mk (fun m => coeff (2 * m) (G ^ 2 - G ^ 3))
  obtain ⟨hXA2, hHev_rel, hGHev⟩ := sol_decomp G hG
  have hG0 : coeff 0 G = 0 := by rw [coeff_zero_eq_constantCoeff_apply]; exact hG.1
  have hG1 : coeff 1 G = 1 := sol_coeff_one G hG
  have hA0 : coeff 0 A = 1 := by simp [A, hG1]
  have hF0' : coeff 0 F = 0 := by simp [F, hG0]
  have hF0 : constantCoeff F = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hF0'
  have hHev0' : coeff 0 Hev = 0 := by
    simp only [Hev, coeff_mk, mul_zero, map_sub]
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
    simp [map_pow, hG.1]
  have hHev0 : constantCoeff Hev = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact hHev0'
  have hHev1 : coeff 1 Hev = 1 := by
    simp only [Hev, coeff_mk, mul_one, map_sub]
    have c2 : coeff 2 (G ^ 2) = 1 := by rw [sq, coeff_mul_two, hG0, hG1]; ring
    have c3 : coeff 2 (G ^ 3) = 0 := by rw [coeff_pow_of_const_zero G hG.1, if_neg (by omega)]
    rw [c2, c3, sub_zero]
  have hF1 : coeff 1 F = 1 / 2 := by
    have h1 := congrArg (coeff 1) hHev_rel
    rw [map_add, map_sub, coeff_two_mul, coeff_eight_mul, coeff_eight_mul, hHev1] at h1
    have cF2 : coeff 1 (F ^ 2) = 0 := by rw [coeff_pow_of_const_zero F hF0, if_neg (by omega)]
    have cF3 : coeff 1 (F ^ 3) = 0 := by rw [coeff_pow_of_const_zero F hF0, if_neg (by omega)]
    rw [cF2, cF3] at h1
    linarith
  have hHev2 : coeff 2 Hev = -1 / 2 := by
    have h2 := congrArg (coeff 2) hGHev
    rw [coeff_X, if_neg (by omega), coeff_subst_eq_sum G Hev hHev0 2] at h2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
    have hsq : coeff 2 (Hev ^ 2) = 1 := by rw [sq, coeff_mul_two, hHev0', hHev1]; ring
    have hG2 : coeff 2 G = 1 / 2 := by simpa [F] using hF1
    simp only [hG0, zero_mul, zero_add, pow_one, hG1, one_mul, hG2, hsq, mul_one] at h2
    linarith
  have hF2 : coeff 2 F = 3 / 4 := by
    have h2 := congrArg (coeff 2) hHev_rel
    rw [map_add, map_sub, coeff_two_mul, coeff_eight_mul, coeff_eight_mul, hHev2] at h2
    have cF2 : coeff 2 (F ^ 2) = 1 / 4 := by rw [sq, coeff_mul_two, hF0', hF1]; norm_num
    have cF3 : coeff 2 (F ^ 3) = 0 := by rw [coeff_pow_of_const_zero F hF0, if_neg (by omega)]
    rw [cF2, cF3] at h2
    linarith
  -- Set U = A^2 - 1 and prove A = sHalf.subst U
  set U : PowerSeries ℚ := A ^ 2 - 1
  have hU0 : constantCoeff U = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [U, map_sub, coeff_one, ↓reduceIte]
    rw [sq, coeff_mul_zero, hA0]; norm_num
  have hU_eq : ∀ j : ℕ, 1 ≤ j → coeff j U = 2 * coeff (j + 1) F - 3 * coeff (j + 1) (F ^ 2) := by
    intro j hj
    have h := congrArg (coeff (j + 1)) hXA2
    rw [coeff_succ_X_mul, map_sub, coeff_two_mul, coeff_three_mul] at h
    have hUj : coeff j U = coeff j (A ^ 2) := by
      simp [U, coeff_one, show j ≠ 0 by omega]
    rw [hUj, h]
  have hU1 : coeff 1 U = 3 / 4 := by
    rw [hU_eq 1 le_rfl, hF2]
    have cF2 : coeff 2 (F ^ 2) = 1 / 4 := by rw [sq, coeff_mul_two, hF0', hF1]; norm_num
    rw [cF2]; norm_num
  have hA_eq_sHalf : A = sHalf.subst U := by
    have hsU : HasSubst U := HasSubst.of_constantCoeff_zero' hU0
    have hsq : (sHalf.subst U) ^ 2 = A ^ 2 := by
      rw [← subst_pow hsU, sHalf_sq, subst_add hsU, subst_one_eq hsU, subst_X hsU]
      simp [U]
    have hfac : (A - sHalf.subst U) * (A + sHalf.subst U) = 0 := by
      calc (A - sHalf.subst U) * (A + sHalf.subst U) = A ^ 2 - (sHalf.subst U) ^ 2 := by ring
        _ = 0 := by rw [hsq, sub_self]
    rcases mul_eq_zero.mp hfac with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have h0 := congrArg (coeff 0) h
      rw [map_add, map_zero, hA0, coeff_subst_eq_sum sHalf U hU0 0, Finset.sum_range_one] at h0
      simp [coeff_sHalf] at h0
  -- Main strong induction on m:
  have hind : ∀ m : ℕ,
      IsDyadicExact (2 * m - binWeight m) (coeff (m + 1) Hev) ∧
      IsDyadicExact (2 * m - binWeight m + 1) (coeff (m + 1) F) ∧
      IsDyadicExact (4 * m - binWeight m) (coeff m A) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      -- Step 1: Prove IsDyadicExact (2 * m - binWeight m) (coeff (m + 1) Hev)
      have hHev_m : IsDyadicExact (2 * m - binWeight m) (coeff (m + 1) Hev) := by
        by_cases hm0 : m = 0
        · subst hm0; exact ⟨1, ⟨0, by ring⟩, by simp [binWeight_zero, hHev1]⟩
        · by_cases hm1 : m = 1
          · subst hm1; exact ⟨-1, ⟨-1, by ring⟩, by simp [binWeight_one, hHev2]⟩
          · have hm2 : 2 ≤ m := by omega
            set em : ℕ := 2 * m - binWeight m
            have hbw_le : binWeight m ≤ m := binWeight_le m
            have hsub := congrArg (coeff (m + 1)) hGHev
            rw [coeff_X, if_neg (by omega), coeff_subst_eq_sum G Hev hHev0 (m + 1)] at hsub
            rw [Finset.sum_range_succ'] at hsub
            simp only [hG0, zero_mul, add_zero] at hsub
            rw [Finset.sum_range_succ'] at hsub
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, pow_one, hG1, one_mul] at hsub
            -- Rearrange: coeff (m+1) Hev = - ∑ d ∈ range m, coeff (d+2) G * coeff (m+1) (Hev^(d+2))
            have hHev_sum :
                coeff (m + 1) Hev =
                -(∑ d ∈ Finset.range m, coeff (d + 2) G * coeff (m + 1) (Hev ^ (d + 2))) := by
              have : (∑ d ∈ Finset.range m, coeff (d + 1 + 1) G * coeff (m + 1) (Hev ^ (d + 1 + 1))) +
                  coeff (m + 1) Hev = 0 := by simpa [add_assoc] using hsub
              linarith
            rw [hHev_sum]
            apply IsDyadicExact.neg
            -- Split d ∈ range m into even (d + 2 = 2r, r ≥ 1) and odd (d + 2 = 2j + 1, j ≥ 1)!
            -- Even easier: filter d ∈ range m into Even d (so d+2 even) and Odd d (so d+2 odd)!
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun d => Odd d)]
            -- First show ALL even-d (i.e. d + 2 = 2r, r ≥ 1) terms are IsDyadicStrict em!
            have heven_strict :
                IsDyadicStrict em
                  (∑ d ∈ (Finset.range m).filter (fun d => ¬ Odd d),
                    coeff (d + 2) G * coeff (m + 1) (Hev ^ (d + 2))) := by
              refine isDyadicStrict_sum _ _ _ fun d hd => ?_
              have hd_lt : d < m := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
              have hd_ev : Even d := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hd).2
              rcases hd_ev with ⟨r0, hr0⟩
              set r := r0 + 1
              have hd2 : d + 2 = 2 * r := by omega
              rw [hd2]
              have hG2r : coeff (2 * r) G = coeff r F := by simp [F]
              rw [hG2r]
              have hr_lt : r - 1 < m := by omega
              have hFr : IsDyadicExact (2 * (r - 1) - binWeight (r - 1) + 1) (coeff r F) := by
                have := (ih (r - 1) hr_lt).2.1
                rwa [show r - 1 + 1 = r by omega] at this
              rw [coeff_pow_of_const_zero Hev hHev0 (2 * r) (m + 1)]
              split_ifs with h2r
              · rw [Finset.mul_sum]
                by_cases hr1 : r = 1
                · -- r = 1: coeff 1 F = 1/2, sum over pairs (a, b) with a + b = m - 1!
                  have hr0z : r0 = 0 := by omega
                  subst hr0z
                  rw [show r = 1 from rfl, hF1, show 2 * 1 = 2 by rfl, show m + 1 - 2 = m - 1 by omega]
                  -- Pair off (a, b) with (b, a) for a ≠ b!
                  have hpair :
                      ∑ s ∈ tupleSet 2 (m - 1), (1 / 2 : ℚ) * ∏ i : Fin 2, coeff (s i + 1) Hev =
                      ∑ a ∈ Finset.range m, (1 / 2 : ℚ) * (coeff (a + 1) Hev * coeff ((m - 1 - a) + 1) Hev) := by
                    refine Finset.sum_bij (fun s _ => s 0) ?_ ?_ ?_ ?_
                    · intro s hs
                      simp only [tupleSet, Finset.mem_filter, Fin.sum_univ_two] at hs
                      exact Finset.mem_range.mpr (by omega)
                    · intro s1 hs1 s2 hs2 hEq
                      simp only [tupleSet, Finset.mem_filter, Fin.sum_univ_two] at hs1 hs2
                      ext i; fin_cases i
                      · exact hEq
                      · change s1 1 = s2 1; omega
                    · intro a ha
                      have ham : a ≤ m - 1 := by have := Finset.mem_range.mp ha; omega
                      refine ⟨![a, m - 1 - a], ?_, by simp⟩
                      simp only [tupleSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
                        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                        Matrix.cons_val_fin_one]
                      exact ⟨fun i => by fin_cases i <;> dsimp <;> omega, by omega⟩
                    · intro s hs
                      simp only [tupleSet, Finset.mem_filter, Fin.sum_univ_two] at hs
                      rw [Fin.prod_univ_two, show s 1 = m - 1 - s 0 by omega]
                  rw [hpair]
                  -- Split range m into a < m - 1 - a, a > m - 1 - a, and a = m - 1 - a!
                  have hsym :
                      ∑ a ∈ Finset.range m,
                        (1 / 2 : ℚ) * (coeff (a + 1) Hev * coeff (m - 1 - a + 1) Hev) =
                      (∑ a ∈ (Finset.range m).filter (fun a => a < m - 1 - a),
                        coeff (a + 1) Hev * coeff (m - 1 - a + 1) Hev) +
                      ∑ a ∈ (Finset.range m).filter (fun a => a = m - 1 - a),
                        (1 / 2 : ℚ) * (coeff (a + 1) Hev * coeff (m - 1 - a + 1) Hev) := by
                    have hpart1 :
                        ∑ a ∈ Finset.range m,
                          (1 / 2 : ℚ) * (coeff (a + 1) Hev * coeff (m - 1 - a + 1) Hev) =
                        (∑ a ∈ (Finset.range m).filter (fun a => a < m - 1 - a),
                          (1 / 2 : ℚ) * (coeff (a + 1) Hev * coeff (m - 1 - a + 1) Hev)) +
                        (∑ a ∈ (Finset.range m).filter (fun a => m - 1 - a < a),
                          (1 / 2 : ℚ) * (coeff (a + 1) Hev * coeff (m - 1 - a + 1) Hev)) +
                        (∑ a ∈ (Finset.range m).filter (fun a => a = m - 1 - a),
                          (1 / 2 : ℚ) * (coeff (a + 1) Hev * coeff (m - 1 - a + 1) Hev)) := by
                      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun a => a = m - 1 - a)]
                      rw [add_comm]
                      congr 1
                      rw [← Finset.sum_filter_add_sum_filter_not _ (fun a => a < m - 1 - a)]
                      congr 1
                      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
                        ext a; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;> intro h <;> omega
                      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
                        ext a; simp only [Finset.mem_filter, Finset.mem_range]; constructor <;> intro h <;> omega
                    have hgt_eq :
                        ∑ a ∈ (Finset.range m).filter (fun a => m - 1 - a < a),
                          (1 / 2 : ℚ) * (coeff (a + 1) Hev * coeff (m - 1 - a + 1) Hev) =
                        ∑ a ∈ (Finset.range m).filter (fun a => a < m - 1 - a),
                          (1 / 2 : ℚ) * (coeff (a + 1) Hev * coeff (m - 1 - a + 1) Hev) := by
                      refine Finset.sum_bij (fun a _ => m - 1 - a) ?_ ?_ ?_ ?_
                      · intro a ha; simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢; omega
                      · intro a1 ha1 a2 ha2 hEq
                        simp only [Finset.mem_filter, Finset.mem_range] at ha1 ha2; omega
                      · intro b hb
                        simp only [Finset.mem_filter, Finset.mem_range] at hb
                        refine ⟨m - 1 - b, ?_, by omega⟩
                        simp only [Finset.mem_filter, Finset.mem_range]; omega
                      · intro a ha
                        simp only [Finset.mem_filter, Finset.mem_range] at ha
                        rw [show m - 1 - (m - 1 - a) = a by omega, mul_comm (coeff (a + 1) Hev)]
                    rw [hpart1, hgt_eq, ← Finset.sum_add_distrib]
                    congr 1
                    refine Finset.sum_congr rfl fun a _ => by ring
                  rw [hsym]
                  refine IsDyadicStrict.add ?_ ?_
                  · refine isDyadicStrict_sum _ _ _ fun a ha => ?_
                    have ham : a < m := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
                    have hbm : m - 1 - a < m := by omega
                    have hA := (ih a ham).1.toLe
                    have hB := (ih (m - 1 - a) hbm).1.toLe
                    have hmul := hA.mul hB
                    refine hmul.toStrict ?_
                    have hbw_a := binWeight_le a
                    have hbw_b := binWeight_le (m - 1 - a)
                    have hbw_ab : binWeight (m - 1) ≤ binWeight a + binWeight (m - 1 - a) := by
                      have := binWeight_add_le' a (m - 1 - a)
                      rwa [Nat.add_sub_cancel' (by omega)] at this
                    have hbw_m1 : binWeight m ≤ binWeight (m - 1) + 1 := by
                      have := binWeight_succ_le (m - 1)
                      rwa [Nat.sub_add_cancel (by omega)] at this
                    omega
                  · refine isDyadicStrict_sum _ _ _ fun a ha => ?_
                    have ha_eq : a = m - 1 - a := (Finset.mem_filter.mp ha).2
                    have hm_odd : m = 2 * a + 1 := by omega
                    have ha1 : 1 ≤ a := by omega
                    have ham : a < m := by omega
                    have hA := (ih a ham).1.toLe
                    have hhalf : IsDyadicLe 1 (1 / 2 : ℚ) := ⟨1, by norm_num⟩
                    have hprod := hhalf.mul (hA.mul hA)
                    rw [show m - 1 - a = a by omega]
                    refine hprod.toStrict ?_
                    have hbw_a1 : 1 ≤ binWeight a := binWeight_pos ha1
                    have hbw_ale : binWeight a ≤ a := binWeight_le a
                    have hbw_m : binWeight m = binWeight a + 1 := by
                      rw [hm_odd, binWeight_two_mul_add_one]
                    omega
                · -- r ≥ 2: EVERY tuple has exponent strictly < em!
                  have hr2 : 2 ≤ r := by omega
                  refine isDyadicStrict_sum _ _ _ fun s hs => ?_
                  have hsum_s : ∑ i : Fin (2 * r), s i = m + 1 - 2 * r :=
                    (Finset.mem_filter.mp hs).2
                  have hprod_le : IsDyadicLe (∑ i : Fin (2 * r), (2 * s i - binWeight (s i)))
                      (∏ i : Fin (2 * r), coeff (s i + 1) Hev) := by
                    refine isDyadicLe_prod _ _ _ fun i _ => ?_
                    have hsi : s i < m := by
                      have := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                      omega
                    exact (ih (s i) hsi).1.toLe
                  have hmul := hFr.toLe.mul hprod_le
                  refine hmul.toStrict ?_
                  -- Show (2*(r-1) - bw(r-1) + 1) + ∑ (2*s i - bw(s i)) < 2*m - bw(m)!
                  have hsum_sub :
                      (∑ i : Fin (2 * r), (2 * s i - binWeight (s i))) + ∑ i : Fin (2 * r), binWeight (s i) =
                      2 * (m + 1 - 2 * r) := by
                    rw [← Finset.sum_add_distrib]
                    have : ∑ i : Fin (2 * r), (2 * s i - binWeight (s i) + binWeight (s i)) =
                        ∑ i : Fin (2 * r), 2 * s i := by
                      refine Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (by
                        have := binWeight_le (s i); omega)
                    rw [this, ← Finset.mul_sum, hsum_s]
                  have hbw_s : binWeight (m + 1 - 2 * r) ≤ ∑ i : Fin (2 * r), binWeight (s i) := by
                    rw [← hsum_s]; exact binWeight_sum_le Finset.univ s
                  have hbw_m_le : binWeight m ≤ binWeight (m + 1 - 2 * r) + binWeight (2 * r - 1) := by
                    have := binWeight_add_le' (m + 1 - 2 * r) (2 * r - 1)
                    rwa [show m + 1 - 2 * r + (2 * r - 1) = m by omega] at this
                  have hbw_2r1 : binWeight (2 * r - 1) = binWeight (r - 1) + 1 := by
                    rw [show 2 * r - 1 = 2 * (r - 1) + 1 by omega, binWeight_two_mul_add_one]
                  have hbw_r1_le : binWeight (r - 1) ≤ r - 1 := binWeight_le (r - 1)
                  omega
              · rw [mul_zero]; exact isDyadicStrict_zero em
            -- Now show the odd-d (d + 2 = 2*j + 1, 1 ≤ j) sum is IsDyadicExact em!
            have hodd_exact :
                IsDyadicExact em
                  (∑ d ∈ (Finset.range m).filter (fun d => Odd d),
                    coeff (d + 2) G * coeff (m + 1) (Hev ^ (d + 2))) := by
              -- Rewrite as sum over j ∈ range (m/2 + 1) with 1 ≤ j: coeff j A * coeff (m+1) (Hev^(2j+1))
              have hrew :
                  ∑ d ∈ (Finset.range m).filter (fun d => Odd d),
                    coeff (d + 2) G * coeff (m + 1) (Hev ^ (d + 2)) =
                  ∑ j ∈ (Finset.range (m / 2 + 1)).filter (fun j => 1 ≤ j),
                    coeff j A *
                      ∑ s ∈ tupleSet (2 * j + 1) (m - 2 * j),
                        ∏ i : Fin (2 * j + 1), coeff (s i + 1) Hev := by
                refine Finset.sum_bij (fun d _ => (d + 1) / 2) ?_ ?_ ?_ ?_
                · intro d hd
                  simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢
                  rcases hd.2 with ⟨j0, rfl⟩; omega
                · intro d1 hd1 d2 hd2 hEq
                  rcases (Finset.mem_filter.mp hd1).2 with ⟨j1, rfl⟩
                  rcases (Finset.mem_filter.mp hd2).2 with ⟨j2, rfl⟩
                  omega
                · intro j hj
                  simp only [Finset.mem_filter, Finset.mem_range] at hj
                  refine ⟨2 * j - 1, ?_, by omega⟩
                  simp only [Finset.mem_filter, Finset.mem_range]
                  exact ⟨by omega, ⟨j - 1, by omega⟩⟩
                · intro d hd
                  rcases (Finset.mem_filter.mp hd).2 with ⟨j0, rfl⟩
                  have hd_lt : 2 * j0 + 1 < m := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
                  set j := j0 + 1
                  have h1 : (2 * j0 + 1 + 1) / 2 = j := by omega
                  have h2 : 2 * j0 + 1 + 2 = 2 * j + 1 := by omega
                  rw [h1, h2, coeff_pow_of_const_zero Hev hHev0, if_pos (by omega)]
                  simp only [A, coeff_mk, show m + 1 - (2 * j + 1) = m - 2 * j by omega]
              rw [hrew]
              -- Apply sum_isDyadicExact_of_odd_dom on j with s_dom = nonzero submasks of m / 2!
              set s_all := (Finset.range (m / 2 + 1)).filter (fun j => 1 ≤ j)
              set s_dom := (Finset.range (m / 2 + 1)).filter
                (fun j => 1 ≤ j ∧ binWeight j + binWeight (m / 2 - j) = binWeight (m / 2))
              have hsub_dom : s_dom ⊆ s_all := by
                intro j hj; simp only [s_dom, s_all, Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩
              refine sum_isDyadicExact_of_odd_dom s_all s_dom hsub_dom em _
                (card_submasks_nonzero_odd (m / 2) (by omega)) ?_ ?_
              · -- For each submask j ∈ s_dom, the inner sum over s ∈ tupleSet (2j+1) (m - 2j) is IsDyadicExact em!
                intro j hj
                simp only [s_dom, Finset.mem_filter, Finset.mem_range] at hj
                have hj_lt : j < m := by omega
                have hAj : IsDyadicExact (4 * j - binWeight j) (coeff j A) := (ih j hj_lt).2.2
                rw [Finset.mul_sum]
                have hcf_sub : carryFreeTuples (2 * j + 1) (m - 2 * j) ⊆ tupleSet (2 * j + 1) (m - 2 * j) :=
                  Finset.filter_subset _ _
                have hcf_odd : Odd (carryFreeTuples (2 * j + 1) (m - 2 * j)).card := by
                  rw [carryFreeTuples_card (2 * j + 1) (by omega)]
                  exact Odd.pow ⟨j, rfl⟩
                have hbw_split_m : binWeight j + binWeight (m - 2 * j) = binWeight m := by
                  have h1 : m - 2 * j = 2 * (m / 2 - j) + m % 2 := by omega
                  rw [h1, binWeight_div_add_mod m]
                  rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
                  · rw [hm2, add_zero, add_zero, binWeight_two_mul]; exact hj.2.2
                  · rw [hm2, binWeight_two_mul_add_one]; omega
                refine sum_isDyadicExact_of_odd_dom _ _ hcf_sub em _ hcf_odd ?_ ?_
                · intro s hs
                  simp only [carryFreeTuples, Finset.mem_filter] at hs
                  have hsum_s : ∑ i : Fin (2 * j + 1), s i = m - 2 * j :=
                    (Finset.mem_filter.mp hs.1).2
                  have hprod_ex : IsDyadicExact (∑ i : Fin (2 * j + 1), (2 * s i - binWeight (s i)))
                      (∏ i : Fin (2 * j + 1), coeff (s i + 1) Hev) := by
                    refine isDyadicExact_prod _ _ _ fun i _ => ?_
                    have hsi : s i < m := by
                      have := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                      omega
                    exact (ih (s i) hsi).1
                  have hmul := hAj.mul hprod_ex
                  have hexp : (4 * j - binWeight j) +
                      ∑ i : Fin (2 * j + 1), (2 * s i - binWeight (s i)) = em := by
                    have hsum_sub :
                        (∑ i : Fin (2 * j + 1), (2 * s i - binWeight (s i))) +
                          ∑ i : Fin (2 * j + 1), binWeight (s i) = 2 * (m - 2 * j) := by
                      rw [← Finset.sum_add_distrib]
                      have : ∑ i : Fin (2 * j + 1), (2 * s i - binWeight (s i) + binWeight (s i)) =
                          ∑ i : Fin (2 * j + 1), 2 * s i :=
                        Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (by
                          have := binWeight_le (s i); omega)
                      rw [this, ← Finset.mul_sum, hsum_s]
                    have hbw_j := binWeight_le j
                    rw [hs.2] at hsum_sub
                    omega
                  rwa [hexp] at hmul
                · intro s hs
                  simp only [Finset.mem_sdiff, carryFreeTuples, Finset.mem_filter] at hs
                  have hsum_s : ∑ i : Fin (2 * j + 1), s i = m - 2 * j :=
                    (Finset.mem_filter.mp hs.1).2
                  have hne_bw : ∑ i : Fin (2 * j + 1), binWeight (s i) ≠ binWeight (m - 2 * j) :=
                    fun h => hs.2 ⟨hs.1, h⟩
                  have hgt_bw : binWeight (m - 2 * j) < ∑ i : Fin (2 * j + 1), binWeight (s i) := by
                    have hle : binWeight (m - 2 * j) ≤ ∑ i : Fin (2 * j + 1), binWeight (s i) := by
                      rw [← hsum_s]; exact binWeight_sum_le Finset.univ s
                    omega
                  have hprod_le : IsDyadicLe (∑ i : Fin (2 * j + 1), (2 * s i - binWeight (s i)))
                      (∏ i : Fin (2 * j + 1), coeff (s i + 1) Hev) := by
                    refine isDyadicLe_prod _ _ _ fun i _ => ?_
                    have hsi : s i < m := by
                      have := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                      omega
                    exact (ih (s i) hsi).1.toLe
                  refine (hAj.toLe.mul hprod_le).toStrict ?_
                  have hsum_sub :
                      (∑ i : Fin (2 * j + 1), (2 * s i - binWeight (s i))) +
                        ∑ i : Fin (2 * j + 1), binWeight (s i) = 2 * (m - 2 * j) := by
                    rw [← Finset.sum_add_distrib]
                    have : ∑ i : Fin (2 * j + 1), (2 * s i - binWeight (s i) + binWeight (s i)) =
                        ∑ i : Fin (2 * j + 1), 2 * s i :=
                      Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (by
                        have := binWeight_le (s i); omega)
                    rw [this, ← Finset.mul_sum, hsum_s]
                  have hbw_j := binWeight_le j
                  omega
              · -- For non-submask j ∈ s_all \ s_dom, EVERY tuple has exponent strictly < em!
                intro j hj
                simp only [Finset.mem_sdiff, s_all, s_dom, Finset.mem_filter, Finset.mem_range] at hj
                have hj_lt : j < m := by omega
                have hAj : IsDyadicLe (4 * j - binWeight j) (coeff j A) := (ih j hj_lt).2.2.toLe
                have hne_sub : binWeight j + binWeight (m / 2 - j) ≠ binWeight (m / 2) :=
                  fun h => hj.2 ⟨hj.1.1, hj.1.2, h⟩
                have hgt_sub : binWeight (m / 2) < binWeight j + binWeight (m / 2 - j) := by
                  have hle : binWeight (m / 2) ≤ binWeight j + binWeight (m / 2 - j) := by
                    have := binWeight_add_le' j (m / 2 - j)
                    rwa [Nat.add_sub_cancel' (by omega)] at this
                  omega
                have hgt_m : binWeight m < binWeight j + binWeight (m - 2 * j) := by
                  have h1 : m - 2 * j = 2 * (m / 2 - j) + m % 2 := by omega
                  rw [h1, binWeight_div_add_mod m]
                  rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
                  · rw [hm2, add_zero, add_zero, binWeight_two_mul]; exact hgt_sub
                  · rw [hm2, binWeight_two_mul_add_one]; omega
                rw [Finset.mul_sum]
                refine isDyadicStrict_sum _ _ _ fun s hs => ?_
                have hsum_s : ∑ i : Fin (2 * j + 1), s i = m - 2 * j :=
                  (Finset.mem_filter.mp hs).2
                have hprod_le : IsDyadicLe (∑ i : Fin (2 * j + 1), (2 * s i - binWeight (s i)))
                    (∏ i : Fin (2 * j + 1), coeff (s i + 1) Hev) := by
                  refine isDyadicLe_prod _ _ _ fun i _ => ?_
                  have hsi : s i < m := by
                    have := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                    omega
                  exact (ih (s i) hsi).1.toLe
                refine (hAj.mul hprod_le).toStrict ?_
                have hsum_sub :
                    (∑ i : Fin (2 * j + 1), (2 * s i - binWeight (s i))) +
                      ∑ i : Fin (2 * j + 1), binWeight (s i) = 2 * (m - 2 * j) := by
                  rw [← Finset.sum_add_distrib]
                  have : ∑ i : Fin (2 * j + 1), (2 * s i - binWeight (s i) + binWeight (s i)) =
                      ∑ i : Fin (2 * j + 1), 2 * s i :=
                    Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (by
                      have := binWeight_le (s i); omega)
                  rw [this, ← Finset.mul_sum, hsum_s]
                have hbw_s : binWeight (m - 2 * j) ≤ ∑ i : Fin (2 * j + 1), binWeight (s i) := by
                  rw [← hsum_s]; exact binWeight_sum_le Finset.univ s
                have hbw_j := binWeight_le j
                omega
            exact hodd_exact.add_strict heven_strict
      -- Step 2: Prove IsDyadicExact (2 * m - binWeight m + 1) (coeff (m + 1) F) from Hev = 2F - 8F^2 + 8F^3
      have hF_m : IsDyadicExact (2 * m - binWeight m + 1) (coeff (m + 1) F) := by
        by_cases hm0 : m = 0
        · subst hm0; exact ⟨1, ⟨0, by ring⟩, by simp [binWeight_zero, hF1]⟩
        · have hrel := congrArg (coeff (m + 1)) hHev_rel
          rw [map_add, map_sub, coeff_two_mul, coeff_eight_mul, coeff_eight_mul] at hrel
          have h2F : 2 * coeff (m + 1) F =
              coeff (m + 1) Hev + (8 * coeff (m + 1) (F ^ 2) - 8 * coeff (m + 1) (F ^ 3)) := by
            linarith
          have h8F2 : IsDyadicStrict (2 * m - binWeight m) (8 * coeff (m + 1) (F ^ 2)) := by
            rw [coeff_pow_of_const_zero F hF0, if_pos (by omega), Finset.mul_sum]
            refine isDyadicStrict_sum _ _ _ fun s hs => ?_
            have hsum_s : ∑ i : Fin 2, s i = m - 1 := by
              have := (Finset.mem_filter.mp hs).2; omega
            have ha : s 0 < m := by
              rw [Fin.sum_univ_two] at hsum_s; omega
            have hb : s 1 < m := by
              rw [Fin.sum_univ_two] at hsum_s; omega
            rw [Fin.prod_univ_two]
            have hA := (ih (s 0) ha).2.1.toLe
            have hB := (ih (s 1) hb).2.1.toLe
            -- 8 = 2^3 reduces exponent by 3!
            rcases hA.mul hB with ⟨z, hz⟩
            rw [hz]
            have hbw0 := binWeight_le (s 0)
            have hbw1 := binWeight_le (s 1)
            have hbw_ab : binWeight (m - 1) ≤ binWeight (s 0) + binWeight (s 1) := by
              rw [Fin.sum_univ_two] at hsum_s
              have := binWeight_add_le' (s 0) (s 1)
              rwa [hsum_s] at this
            have hbw_m : binWeight m ≤ binWeight (m - 1) + 1 := by
              have := binWeight_succ_le (m - 1)
              rwa [Nat.sub_add_cancel (by omega)] at this
            have hsum2 : s 0 + s 1 = m - 1 := by rw [Fin.sum_univ_two] at hsum_s; exact hsum_s
            set e_ab := (2 * s 0 - binWeight (s 0) + 1) + (2 * s 1 - binWeight (s 1) + 1)
            have he_cmp : e_ab ≤ 2 * m - binWeight m + 1 := by omega
            -- Multiply by 8 = 2^3: 8 * (z / 2^e_ab) = (z * 2^(2m - bw m + 3 - e_ab)) / 2^(2m - bw m)
            refine ⟨z * 2 ^ (2 * m - binWeight m + 3 - e_ab), ?_, ?_⟩
            · have hpos : 1 ≤ 2 * m - binWeight m + 3 - e_ab := by omega
              rw [show 2 * m - binWeight m + 3 - e_ab = (2 * m - binWeight m + 2 - e_ab) + 1 by omega,
                pow_succ']
              exact ⟨z * 2 ^ (2 * m - binWeight m + 2 - e_ab), by ring⟩
            · push_cast
              have hpow1 : (2 : ℚ) ^ e_ab * (2 : ℚ) ^ (2 * m - binWeight m + 3 - e_ab) =
                  8 * (2 : ℚ) ^ (2 * m - binWeight m) := by
                rw [← pow_add, show e_ab + (2 * m - binWeight m + 3 - e_ab) = (2 * m - binWeight m) + 3 by omega,
                  pow_add]
                norm_num; ring
              have hne1 : (2 : ℚ) ^ e_ab ≠ 0 := by positivity
              have hne2 : (2 : ℚ) ^ (2 * m - binWeight m) ≠ 0 := by positivity
              field_simp [hne1, hne2]
              calc 8 * (z : ℚ) * (2 : ℚ) ^ (2 * m - binWeight m)
                  = (z : ℚ) * (8 * (2 : ℚ) ^ (2 * m - binWeight m)) := by ring
                _ = (z : ℚ) * ((2 : ℚ) ^ e_ab * (2 : ℚ) ^ (2 * m - binWeight m + 3 - e_ab)) := by rw [← hpow1]
                _ = (z : ℚ) * (2 : ℚ) ^ e_ab * (2 : ℚ) ^ (2 * m - binWeight m + 3 - e_ab) := by ring
          have h8F3 : IsDyadicStrict (2 * m - binWeight m) (8 * coeff (m + 1) (F ^ 3)) := by
            rw [coeff_pow_of_const_zero F hF0]
            split_ifs with hm2
            · rw [Finset.mul_sum]
              refine isDyadicStrict_sum _ _ _ fun s hs => ?_
              have hsum_s : ∑ i : Fin 3, s i = m - 2 := by
                have := (Finset.mem_filter.mp hs).2; omega
              have hprod_le : IsDyadicLe (∑ i : Fin 3, (2 * s i - binWeight (s i) + 1))
                  (∏ i : Fin 3, coeff (s i + 1) F) := by
                refine isDyadicLe_prod _ _ _ fun i _ => ?_
                have hsi : s i < m := by
                  have := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                  omega
                exact (ih (s i) hsi).2.1.toLe
              rcases hprod_le with ⟨z, hz⟩
              rw [hz]
              set e3 := ∑ i : Fin 3, (2 * s i - binWeight (s i) + 1)
              have hsum_sub : e3 + ∑ i : Fin 3, binWeight (s i) = 2 * (m - 2) + 3 := by
                simp only [e3, ← Finset.sum_add_distrib]
                have : ∑ i : Fin 3, (2 * s i - binWeight (s i) + 1 + binWeight (s i)) =
                    ∑ i : Fin 3, (2 * s i + 1) :=
                  Finset.sum_congr rfl fun i _ => by have := binWeight_le (s i); omega
                rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_s]
                simp
              have hbw_s : binWeight (m - 2) ≤ ∑ i : Fin 3, binWeight (s i) := by
                rw [← hsum_s]; exact binWeight_sum_le Finset.univ s
              have hbw_m : binWeight m ≤ binWeight (m - 2) + 2 := by
                have h1 := binWeight_succ_le (m - 2)
                have h2 := binWeight_succ_le (m - 1)
                rw [show m - 2 + 1 = m - 1 by omega] at h1
                rw [show m - 1 + 1 = m by omega] at h2
                omega
              have he3_le : e3 ≤ 2 * m - binWeight m + 1 := by omega
              refine ⟨z * 2 ^ (2 * m - binWeight m + 3 - e3), ?_, ?_⟩
              · rw [show 2 * m - binWeight m + 3 - e3 = (2 * m - binWeight m + 2 - e3) + 1 by omega,
                  pow_succ']
                exact ⟨z * 2 ^ (2 * m - binWeight m + 2 - e3), by ring⟩
              · push_cast
                have hpow1 : (2 : ℚ) ^ e3 * (2 : ℚ) ^ (2 * m - binWeight m + 3 - e3) =
                    8 * (2 : ℚ) ^ (2 * m - binWeight m) := by
                  rw [← pow_add, show e3 + (2 * m - binWeight m + 3 - e3) = (2 * m - binWeight m) + 3 by omega,
                    pow_add]
                  norm_num; ring
                have hne1 : (2 : ℚ) ^ e3 ≠ 0 := by positivity
                have hne2 : (2 : ℚ) ^ (2 * m - binWeight m) ≠ 0 := by positivity
                field_simp [hne1, hne2]
                calc 8 * (z : ℚ) * (2 : ℚ) ^ (2 * m - binWeight m)
                    = (z : ℚ) * (8 * (2 : ℚ) ^ (2 * m - binWeight m)) := by ring
                  _ = (z : ℚ) * ((2 : ℚ) ^ e3 * (2 : ℚ) ^ (2 * m - binWeight m + 3 - e3)) := by rw [← hpow1]
                  _ = (z : ℚ) * (2 : ℚ) ^ e3 * (2 : ℚ) ^ (2 * m - binWeight m + 3 - e3) := by ring
            · rw [mul_zero]; exact isDyadicStrict_zero _
          have h2F_ex : IsDyadicExact (2 * m - binWeight m) (2 * coeff (m + 1) F) := by
            rw [h2F, sub_eq_add_neg]
            exact hHev_m.add_strict (h8F2.add h8F3.neg)
          rcases h2F_ex with ⟨z, hz, hzEq⟩
          refine ⟨z, hz, ?_⟩
          rw [pow_succ']
          linarith [show (z : ℚ) / (2 * (2 : ℚ) ^ (2 * m - binWeight m)) =
              ((z : ℚ) / (2 : ℚ) ^ (2 * m - binWeight m)) / 2 by ring]
      -- Step 3: Prove IsDyadicExact (4 * m - binWeight m) (coeff m A) from A = sHalf.subst U
      have hA_m : IsDyadicExact (4 * m - binWeight m) (coeff m A) := by
        by_cases hm0 : m = 0
        · subst hm0; exact ⟨1, ⟨0, by ring⟩, by simp [binWeight_zero, hA0]⟩
        · -- First bound coeff j U for all 1 ≤ j ≤ m!
          have hF_le : ∀ r : ℕ, r ≤ m → IsDyadicLe (2 * r - binWeight r + 1) (coeff (r + 1) F) := by
            intro r hr
            rcases lt_or_eq_of_le hr with hlt | rfl
            · exact (ih r hlt).2.1.toLe
            · exact hF_m.toLe
          have hU_bound : ∀ j : ℕ, 1 ≤ j → j ≤ m →
              IsDyadicLe (if j = 1 then 2 else 2 * j - 1) (coeff j U) := by
            intro j hj1 hjm
            split_ifs with h1
            · subst h1; exact ⟨3, by rw [hU1]; norm_num⟩
            · have hj2 : 2 ≤ j := by omega
              rw [hU_eq j hj1]
              have h2Fj : IsDyadicLe (2 * j - 1) (2 * coeff (j + 1) F) := by
                rcases hF_le j hjm with ⟨z, hz⟩
                have hbw1 : 1 ≤ binWeight j := binWeight_pos hj1
                have hbw_le : binWeight j ≤ j := binWeight_le j
                have hbase : IsDyadicLe (2 * j - binWeight j) (2 * coeff (j + 1) F) := by
                  refine ⟨z, ?_⟩
                  rw [hz, pow_succ']; ring
                exact hbase.mono (by omega)
              have h3F2 : IsDyadicLe (2 * j - 1) (-(3 * coeff (j + 1) (F ^ 2))) := by
                apply IsDyadicLe.neg
                rw [coeff_pow_of_const_zero F hF0, if_pos (by omega), Finset.mul_sum]
                refine isDyadicLe_sum _ _ _ fun s hs => ?_
                have hsum_s : ∑ i : Fin 2, s i = j - 1 := by
                  have := (Finset.mem_filter.mp hs).2; omega
                rw [Fin.sum_univ_two] at hsum_s
                rw [Fin.prod_univ_two]
                have hA := hF_le (s 0) (by omega)
                have hB := hF_le (s 1) (by omega)
                have hmul := (hA.mul hB).mul_int 3
                have hbw0 := binWeight_le (s 0)
                have hbw1 := binWeight_le (s 1)
                have hbw_ab : 1 ≤ binWeight (s 0) + binWeight (s 1) := by
                  have h1 := binWeight_pos (show 1 ≤ j - 1 by omega)
                  have h2 := binWeight_add_le' (s 0) (s 1)
                  rw [hsum_s] at h2
                  omega
                refine hmul.mono (by omega)
              simpa [sub_eq_add_neg] using h2Fj.add h3F2
          -- Now expand coeff m A = coeff m (sHalf.subst U) = ∑ k ∈ range (m+1), coeff k sHalf * coeff m (U^k)
          rw [hA_eq_sHalf, coeff_subst_eq_sum sHalf U hU0 m, Finset.sum_range_succ]
          -- Dominant term is k = m: coeff m sHalf * (coeff 1 U)^m
          have hdom : IsDyadicExact (4 * m - binWeight m) (coeff m sHalf * coeff m (U ^ m)) := by
            rw [coeff_pow_of_const_zero U hU0, if_pos le_rfl, Nat.sub_self]
            have hT0 : tupleSet m 0 = {fun _ => 0} := by
              ext s
              simp only [tupleSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
                Finset.mem_singleton]
              constructor
              · rintro ⟨_, hsum⟩
                ext i
                have := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                omega
              · rintro rfl; simp
            rw [hT0, Finset.sum_singleton]
            simp only [zero_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hS := coeff_sHalf_dyadic m (by omega)
            have hU1_ex : IsDyadicExact 2 (coeff 1 U) := ⟨3, ⟨1, by ring⟩, by rw [hU1]; norm_num⟩
            have hU1_pow : IsDyadicExact (2 * m) ((coeff 1 U) ^ m) := by
              have := isDyadicExact_prod (Finset.univ : Finset (Fin m)) (fun _ => 2) (fun _ => coeff 1 U)
                (fun _ _ => hU1_ex)
              simpa [mul_comm] using this
            have hmul := hS.mul hU1_pow
            have hexp : (2 * m - binWeight m) + 2 * m = 4 * m - binWeight m := by
              have := binWeight_le m; omega
            rwa [hexp] at hmul
          -- Every k < m term is IsDyadicStrict (4 * m - binWeight m)!
          have hrest : IsDyadicStrict (4 * m - binWeight m)
              (∑ k ∈ Finset.range m, coeff k sHalf * coeff m (U ^ k)) := by
            refine isDyadicStrict_sum _ _ _ fun k hk => ?_
            have hkm : k < m := Finset.mem_range.mp hk
            by_cases hk0 : k = 0
            · subst hk0
              rw [pow_zero, coeff_one, if_neg (by omega), mul_zero]
              exact isDyadicStrict_zero _
            · have hk1 : 1 ≤ k := by omega
              have hSk := (coeff_sHalf_dyadic k hk1).toLe
              rw [coeff_pow_of_const_zero U hU0, if_pos hkm.le, Finset.mul_sum]
              refine isDyadicStrict_sum _ _ _ fun s hs => ?_
              have hsum_s : ∑ i : Fin k, s i = m - k := (Finset.mem_filter.mp hs).2
              -- Since ∑ s i = m - k ≥ 1, at least one i0 has s i0 ≥ 1 (so s i0 + 1 ≥ 2)!
              have hex : ∃ i0 : Fin k, 1 ≤ s i0 := by
                by_contra hall; push Not at hall
                have h0 : ∑ i : Fin k, s i = 0 := Finset.sum_eq_zero fun i _ => by have := hall i; omega
                omega
              obtain ⟨i0, hi0⟩ := hex
              have hprod_le : IsDyadicLe
                  (∑ i : Fin k, if s i + 1 = 1 then 2 else 2 * (s i + 1) - 1)
                  (∏ i : Fin k, coeff (s i + 1) U) := by
                refine isDyadicLe_prod _ _ _ fun i _ => ?_
                have hsi : s i + 1 ≤ m := by
                  have := Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                  omega
                exact hU_bound (s i + 1) (by omega) hsi
              refine (hSk.mul hprod_le).toStrict ?_
              -- Bound the sum of exponents!
              have hsum_exp :
                  ∑ i : Fin k, (if s i + 1 = 1 then 2 else 2 * (s i + 1) - 1) ≤ 2 * m - 1 := by
                have hpoint : ∀ i : Fin k,
                    (if s i + 1 = 1 then 2 else 2 * (s i + 1) - 1) + (if i = i0 then 1 else 0) ≤
                    2 * (s i + 1) := by
                  intro i
                  by_cases hi : i = i0
                  · subst hi; rw [if_neg (by omega), if_pos rfl]; omega
                  · rw [if_neg hi, add_zero]; split_ifs <;> omega
                have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpoint i
                simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                  ↓reduceIte] at hle
                have hrhs : ∑ i : Fin k, 2 * (s i + 1) = 2 * m := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_s]
                  simp; omega
                omega
              have hbw_diff : binWeight m ≤ binWeight k + (m - k) := by
                have h1 := binWeight_add_le' k (m - k)
                rw [Nat.add_sub_cancel' hkm.le] at h1
                have h2 := binWeight_le (m - k)
                omega
              have hbw_k := binWeight_le k
              have hbw_m := binWeight_le m
              omega
          rw [add_comm]
          exact hdom.add_strict hrest
      exact ⟨hHev_m, hF_m, hA_m⟩
  intro n hn
  obtain ⟨_, hF, hA⟩ := hind (n - 1)
  have h1 : coeff (2 * n - 1) G = coeff (n - 1) A := by
    simp [A, show 2 * (n - 1) + 1 = 2 * n - 1 by omega]
  have h2 : coeff (2 * n) G = coeff (n - 1 + 1) F := by
    simp [F, show 2 * (n - 1 + 1) = 2 * n by omega]
  rw [h1, h2]
  exact ⟨hA.den_eq, hF.den_eq⟩

end OMA.P_oeis_a273926

theorem OMA.solution : type_of% @OMA.S_oeis_a273926.main := OMA.P_oeis_a273926.main_proof
