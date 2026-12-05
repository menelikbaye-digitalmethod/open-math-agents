import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2

/-!
We apply Graham's path bound to factors discounted by their powers of three.
The weight table contains upward-rounded rational bounds for the short paths
starting at small primes. The kernel checks every entry and transition.
We use the saturated balance and the eleven-or-twenty-three obstruction from
OMA.E1052.Thirteen.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_step B_anti one_add_le_B two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_child mersenne_bound zleaf_form)

private def excluded : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 103, 617, 398581}
private def banned : Finset ℕ := {5, 7, 11, 13, 17, 19, 103, 617, 398581}
private def cutoff : ℕ := 16000
private def penalty : ℚ := 251 / 250

private theorem penalty_pos : 0 < penalty := by norm_num [penalty]

private def v (p : ℕ) : ℕ := padicValNat 3 (p + 1)
private def abundancy (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private theorem abundancy_nonneg (p : ℕ) : 0 ≤ abundancy p := by
  unfold abundancy
  positivity

private def tail (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def discounted (p : ℕ) : ℚ := abundancy p / penalty ^ v p
private def defaultWeight (p : ℕ) : ℚ := tail p / penalty ^ v p

private def admissible (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ∉ excluded ∧ (∀ q ∈ banned, ¬ q ∣ p + 1) ∧ ¬ 23 ^ 2 ∣ p + 1

private def trialBases : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private def passes (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≠ 2 ∧ p ∉ excluded ∧ (∀ q ∈ banned, ¬ q ∣ p + 1) ∧ ¬ 23 ^ 2 ∣ p + 1) &&
    trialBases.all (fun q => q == p || p % q != 0)

private theorem passes_of_admissible {p : ℕ} (h : admissible p) : passes p = true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨h.1.two_le, h.2⟩, List.all_eq_true.mpr ?_⟩
  intro q hq
  have hq' : q ≠ 1 := by
    intro e
    subst q
    simp [trialBases] at hq
  by_cases hdiv : q ∣ p
  · have he := (h.1.eq_one_or_self_of_dvd q hdiv).resolve_left hq'
    simp [he]
  · have nz : p % q ≠ 0 := fun hz => hdiv (Nat.dvd_of_mod_eq_zero hz)
    simp [nz]

private def adjustments : List (ℕ × ℕ) :=
  [(31, 10514699), (47, 10188594), (53, 10140395), (61, 10186114), (71, 10097014),
  (107, 9974803), (127, 10081282), (137, 10061658), (191, 10013586), (211, 10072519),
  (281, 10005757), (283, 10036591), (317, 9992829), (367, 10042184), (383, 9999219),
  (421, 10025007), (431, 9910867), (487, 10021821), (547, 10028702), (557, 9939531),
  (563, 9983532), (641, 9976945), (733, 10014895), (743, 9978170), (751, 10016236),
  (761, 9974495), (821, 9973538), (953, 9932129), (991, 10012606), (1093, 10010401),
  (1097, 9930762), (1123, 10010156), (1277, 9931433), (1283, 9969169), (1487, 9968104),
  (1523, 9969583), (1697, 9967275), (1723, 10007055), (1901, 9967956), (1907, 9926921),
  (1951, 10006408), (2161, 10005879), (2251, 10005694), (2293, 10005612), (2297, 9966666),
  (2437, 10005354), (2531, 9965341), (2543, 9965322), (2851, 10006514), (2861, 9886136),
  (2927, 9964808), (2971, 10004617), (3347, 9885142), (3371, 9964360), (3391, 10005675),
  (3407, 9964546), (3797, 9924398), (3803, 9964024), (3833, 9884821), (3851, 9924294),
  (3853, 10003846), (3967, 10005033), (4153, 10003659), (4391, 9923978), (4397, 9963670),
  (4457, 9963640), (4463, 9923941), (4513, 10003467), (4583, 9963579), (4931, 9923730),
  (5021, 9844778), (5051, 9963377), (5087, 9963363), (5107, 10003209), (5171, 9963331),
  (5393, 9963252), (5701, 10003005), (5717, 9963147), (5821, 10002969), (5827, 10002967),
  (5843, 9963110), (6007, 10002916), (6091, 10002893), (6563, 9962923), (6571, 10002773),
  (6581, 9962919), (6673, 10002749), (6737, 9962884), (6781, 10002725), (6791, 9962872),
  (6857, 9883631), (7577, 9923028), (7603, 10002566), (7607, 9962714), (7691, 9962700),
  (7703, 9923006), (7757, 9922997), (7873, 10002521), (7927, 10002512), (7933, 10002511)]

private def rounded (n : ℕ) : ℚ := n / 10000000

private def weight (p : ℕ) : ℚ :=
  match adjustments.find? (fun row => row.1 == p) with
  | none => defaultWeight p
  | some row => rounded row.2

private def checkRow (row : ℕ × ℕ) : Bool :=
  decide (discounted row.1 ≤ rounded row.2 ∧ rounded row.2 ≤ defaultWeight row.1 ∧
    discounted row.1 * tail (max cutoff (2 * row.1 - 1)) ≤ rounded row.2) &&
  (List.range (cutoff / row.1 + 1)).all fun k =>
    let p := row.1 * k - 1
    !(decide (p < cutoff) && passes p) || decide (discounted row.1 * weight p ≤ rounded row.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rowCertificate : adjustments.all checkRow = true := by
  decide +kernel

private theorem certifiedRow {row : ℕ × ℕ} (hm : row ∈ adjustments) :
    discounted row.1 ≤ rounded row.2 ∧ rounded row.2 ≤ defaultWeight row.1 ∧
    discounted row.1 * tail (max cutoff (2 * row.1 - 1)) ≤ rounded row.2 ∧
    ∀ k ∈ List.range (cutoff / row.1 + 1),
      let p := row.1 * k - 1
      p < cutoff → admissible p → discounted row.1 * weight p ≤ rounded row.2 := by
  obtain ⟨fixed, each⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rowCertificate row hm)
  obtain ⟨hl, hu, ht⟩ := of_decide_eq_true fixed
  refine ⟨hl, hu, ht, fun k hk hs hp => ?_⟩
  have h := List.all_eq_true.mp each k hk
  simpa only [decide_eq_true hs, passes_of_admissible hp, Bool.and_self,
    Bool.not_true, Bool.false_or, decide_eq_true_eq] using h

private theorem weightBounds {p : ℕ} (hp : 2 ≤ p) :
    discounted p ≤ weight p ∧ weight p ≤ defaultWeight p := by
  unfold weight
  cases h : adjustments.find? (fun row => row.1 == p) with
  | none =>
    exact ⟨div_le_div_of_nonneg_right (one_add_le_B hp) (pow_pos penalty_pos _).le, le_rfl⟩
  | some row =>
    have hm := List.mem_of_find?_eq_some h
    have hp' : row.1 = p := beq_iff_eq.mp (List.find?_some (p := fun r : ℕ × ℕ => r.1 == p) h)
    have cert := certifiedRow hm
    rw [← hp']
    exact ⟨cert.1, cert.2.1⟩

private theorem discounted_pos (p : ℕ) : 0 < discounted p := by
  unfold discounted abundancy penalty
  positivity

private theorem weight_le_tail {p : ℕ} (hp : 2 ≤ p) : weight p ≤ tail p := by
  apply (weightBounds hp).2.trans
  have h1 : (1 : ℚ) ≤ penalty ^ v p := one_le_pow₀ (by norm_num [penalty])
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have ht : 0 ≤ tail p := div_nonneg (by positivity) (by linarith)
  exact div_le_self ht h1

private theorem weightStep {c p : ℕ} (hc : 2 ≤ c) (hp : admissible p)
    (hd : c ∣ p + 1) (hg : 2 * c ≤ p + 1) :
    discounted c * weight p ≤ weight c := by
  have hp2 := hp.1.two_le
  unfold weight at ⊢
  cases h : adjustments.find? (fun row => row.1 == c) with
  | none =>
    change discounted c * weight p ≤ defaultWeight c
    unfold discounted defaultWeight
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (pow_pos penalty_pos _).le
    exact (mul_le_mul_of_nonneg_left (weight_le_tail hp2) (abundancy_nonneg _)).trans
      (B_step hc hg)
  | some row =>
    have eq : row.1 = c := beq_iff_eq.mp (List.find?_some (p := fun r : ℕ × ℕ => r.1 == c) h)
    have cert := certifiedRow (List.mem_of_find?_eq_some h)
    by_cases hsmall : p < cutoff
    · obtain ⟨k, hk⟩ := hd
      have hk' : k ≤ cutoff / c := (Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr (by
        rw [Nat.mul_comm k c, ← hk]
        omega)
      have hm : k ∈ List.range (cutoff / row.1 + 1) := by
        rw [List.mem_range, eq]
        omega
      have he := cert.2.2.2 k hm
      dsimp only at he
      rw [show row.1 * k - 1 = p by rw [eq]; omega] at he
      change discounted c * weight p ≤ rounded row.2
      simpa only [eq] using he hsmall hp
    · have hmax : max cutoff (2 * c - 1) ≤ p := max_le (by omega) (by omega)
      have hb : tail p ≤ tail (max cutoff (2 * c - 1)) :=
        B_anti ((by decide : 2 ≤ cutoff).trans (le_max_left _ _)) hmax
      exact (mul_le_mul_of_nonneg_left ((weight_le_tail hp2).trans hb) (discounted_pos c).le).trans
        (by simpa only [eq] using cert.2.2.1)

-- The deletion argument of the merged path_bound, with a general multiplier.
private theorem weightedPaths (g : ℕ → ℕ) (w β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < w p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, w p ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (w (g p)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (w p) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp =>
      (hpos p hp).trans_le (hβ p hp)
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : 0 ≤ w q := (hpos q hqP).le
    have key : w q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (w p)
        = w q * ∏ p ∈ P.erase q, (w p) :=
          (Finset.mul_prod_erase P w hqP).symm
      _ ≤ w q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private def exceptional : Finset ℕ := {47, 53, 71, 191}
private def bound23 : ℚ := 100617 / 100000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallSmooth :
    ∀ k : Fin 10, ∀ j : Fin 7,
      let p := 2 ^ k.val * 3 ^ j.val - 1
      0 < k.val → 0 < j.val → p < 501 → passes p = true →
      p ∈ exceptional ∨ weight p ≤ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem smallWith23 :
    ∀ k : Fin 22,
      let p := 23 * k.val - 1
      p < 501 → passes p = true → weight p ≤ bound23 := by
  decide +kernel

private theorem largeSmooth {p : ℕ} (hp : 501 ≤ p) (hv : 1 ≤ v p) : weight p ≤ 1 := by
  have h := (weightBounds (by omega : 2 ≤ p)).2
  apply h.trans
  unfold defaultWeight
  rw [div_le_one (pow_pos penalty_pos _)]
  calc
    tail p ≤ tail 501 := B_anti (by decide) hp
    _ = penalty := by norm_num [tail, penalty]
    _ ≤ penalty ^ v p := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num [penalty] : 1 ≤ penalty) hv

private theorem smoothBound {p : ℕ} (hp : admissible p)
    (hodd : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ ({3} : Finset ℕ))
    (hnm : ¬ ∃ k : ℕ, p + 1 = 2 ^ k) :
    p ∈ exceptional ∨ weight p ≤ 1 := by
  obtain ⟨k, j, hk, hj, eq⟩ := zleaf_form Nat.prime_three (by decide) hp.1 hp.2.1 hodd hnm
  by_cases hlarge : 501 ≤ p
  · right
    have vd : 3 ^ j ∣ p + 1 := eq ▸ dvd_mul_left _ _
    have hv := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p + 1 ≠ 0)).mp vd
    rw [Nat.factorization_def _ Nat.prime_three] at hv
    exact largeSmooth hlarge (hj.trans hv)
  · have hk' : k < 10 := by
      by_contra! hk'
      have hp2 := Nat.pow_le_pow_right (by decide : 0 < 2) hk'
      have := Nat.le_mul_of_pos_right (2 ^ k) (by positivity : 0 < 3 ^ j)
      omega
    have hj' : j < 7 := by
      by_contra! hj'
      have hp3 := Nat.pow_le_pow_right (by decide : 0 < 3) hj'
      have := Nat.le_mul_of_pos_left (3 ^ j) (by positivity : 0 < 2 ^ k)
      omega
    simpa only [← eq, Nat.add_sub_cancel] using smallSmooth ⟨k, hk'⟩ ⟨j, hj'⟩ hk hj
      (by simpa only [← eq, Nat.add_sub_cancel] using (by omega : p < 501))
      (by simpa only [← eq, Nat.add_sub_cancel] using passes_of_admissible hp)

private theorem with23Bound {p : ℕ} (hp : admissible p) (hd : 23 ∣ p + 1) :
    weight p ≤ bound23 := by
  by_cases hlarge : 501 ≤ p
  · exact (weight_le_tail hp.1.two_le).trans
      ((show tail p ≤ tail 501 from B_anti (by decide) hlarge).trans (by norm_num [tail, bound23]))
  · obtain ⟨k, hk⟩ := hd
    have hk' : k < 22 := by omega
    simpa only [← hk, Nat.add_sub_cancel] using smallWith23 ⟨k, hk'⟩
      (by simpa only [← hk, Nat.add_sub_cancel] using (by omega : p < 501))
      (by simpa only [← hk, Nat.add_sub_cancel] using passes_of_admissible hp)

private theorem budget23 {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ∉ excluded)
    (balance : (2 ^ a + 1) * 2 ^ 18 * ∏ p ∈ Q, (p + 1) =
      2 ^ (a + 1) * 3 ^ 8 * 23 * ∏ p ∈ Q, p) :
    (∑ p ∈ Q, (p + 1).factorization 23) ≤ 1 := by
  have dp : (∏ p ∈ Q, (p + 1)) ∣ 2 ^ (a + 1) * 3 ^ 8 * 23 * ∏ p ∈ Q, p :=
    balance ▸ dvd_mul_left _ _
  have hnq (p) (hp : p ∈ Q) : p ≠ 0 := (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hne (p : ℕ) (_ : p ∈ Q) : p + 1 ≠ 0 := by omega
  have h := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hne) (by positivity)).mpr dp 23
  have p23 : Nat.Prime 23 := by norm_num
  have zeroSum : ∑ p ∈ Q, p.factorization 23 = 0 := sum_eq_zero fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      (hQ p hp).2.2 ((Nat.prime_dvd_prime_iff_eq p23 (hQ p hp).1).mp hd ▸ (by decide : 23 ∈ excluded))
  have two : (2 ^ (a + 1)).factorization 23 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd => (by decide : ¬ 23 ∣ 2) (p23.dvd_of_dvd_pow hd)
  have three : (3 ^ 8).factorization 23 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_prod_apply hne, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by decide),
    Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_prod_apply hnq,
    two, three, zeroSum, Nat.Prime.factorization_self p23] at h
  simpa using h

private theorem normalizedMass {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime)
    (balance : (2 ^ a + 1) * 2 ^ 18 * ∏ p ∈ Q, (p + 1) =
      2 ^ (a + 1) * 3 ^ 8 * 23 * ∏ p ∈ Q, p) :
    (1 + 1 / (2 : ℚ) ^ a) * (((2 : ℚ) ^ 18) / (3 ^ 8 * 23)) *
        ∏ p ∈ Q, abundancy p = 2 := by
  have hY : (0 : ℚ) < ∏ p ∈ Q, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hQ p hp).pos
  have hcast := congrArg (Nat.cast : ℕ → ℚ) balance
  push_cast at hcast
  have e : ∏ p ∈ Q, abundancy p = (∏ p ∈ Q, ((p : ℚ) + 1)) / ∏ p ∈ Q, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast (hQ p hp).pos
    unfold abundancy
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

set_option maxRecDepth 100000 in
private theorem arithmeticCertificate :
    (1 + 1 / (2 : ℚ) ^ 17) * (((2 : ℚ) ^ 18) / (3 ^ 8 * 23)) *
      (penalty ^ 8 *
        ((weight 31 * weight 127 * (2048 / 2047)) *
          ((∏ q ∈ exceptional, weight q) * bound23))) < 2 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
private theorem normalizedContradiction {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ∉ excluded)
    (ha : 17 ≤ a)
    (balance : (2 ^ a + 1) * 2 ^ 18 * ∏ p ∈ Q, (p + 1) =
      2 ^ (a + 1) * 3 ^ 8 * 23 * ∏ p ∈ Q, p)
    (budget : (∑ p ∈ Q, (p + 1).factorization 3) ≤ 8) : False := by
  classical
  let N : Finset ℕ := {3, 23}
  have hK (c : ℕ) (hc : c.Prime) (hd : c ∣ 3 ^ 8 * 23) : c ∈ N := by
    rcases hc.dvd_mul.mp hd with h | h
    · have e := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)
      simp [N, e]
    · have e := (Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 23)).mp h
      simp [N, e]
  obtain ⟨closed, _, unique, _, _, _, _, _⟩ :=
    facts (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩) hK
      (show (2 ^ a + 1) * 2 ^ 18 * ∏ p ∈ Q, (p + 1) =
        2 ^ (a + 1) * (3 ^ 8 * 23) * ∏ p ∈ Q, p by simpa only [mul_assoc] using balance)
  have ba := budget23 hQ balance
  have ok (p : ℕ) (hp : p ∈ Q) : admissible p := by
    refine ⟨(hQ p hp).1, (hQ p hp).2.1, (hQ p hp).2.2, ?_, ?_⟩
    · intro b hb hdiv
      have check : ∀ b ∈ banned, b.Prime ∧ b ≠ 2 ∧ b ∉ ({3, 23} : Finset ℕ) ∧ b ∈ excluded := by
        norm_num [banned, excluded]
      obtain ⟨bp, b2, bN, bex⟩ := check b hb
      exact (hQ b (closed b bp b2 bN p hp hdiv)).2.2 bex
    · intro hd
      have hv := ((by norm_num : Nat.Prime 23).pow_dvd_iff_le_factorization
        (by omega : p + 1 ≠ 0)).mp hd
      have ht := Finset.single_le_sum (f := fun x => (x + 1).factorization 23)
        (fun x hx => Nat.zero_le _) hp
      omega
  obtain ⟨g, hg⟩ := exists_child N
  have valid {p : ℕ} (hp : p ∈ Q) (hne : g p ≠ 1) : g p ∈ Q := by
    obtain ⟨gp, g2, gN⟩ := (hg p).2.2.1 hne
    exact closed _ gp g2 gN p hp (hg p).1
  have step {p : ℕ} (hp : p ∈ Q) (hgQ : g p ∈ Q) : 2 * g p ≤ p + 1 :=
    two_mul_le (hQ _ hgQ).1 (hQ _ hgQ).2.1 (hQ p hp).1 (hQ p hp).2.1 (hg p).1
  let L := Q.filter (fun p => g p ∉ Q)
  have lSub : L ⊆ Q := Finset.filter_subset _ _
  have lPrime (p : ℕ) (hp : p ∈ L) : p.Prime := (hQ p (lSub hp)).1
  have lWeight (p : ℕ) (hp : p ∈ L) : 0 < weight p :=
    (discounted_pos p).trans_le (weightBounds (lPrime p hp).two_le).1
  have lSupport (p : ℕ) (hp : p ∈ L) :
      ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N :=
    (hg p).2.1 (by
      by_contra hne
      exact (Finset.mem_filter.mp hp).2 (valid (lSub hp) hne))
  have path : (∏ p ∈ Q, discounted p) ≤ ∏ p ∈ L, weight p := by
    apply weightedPaths g discounted weight Q.card Q rfl
    · exact fun p _ => discounted_pos p
    · intro p hp h
      have := step hp h
      have := (hQ _ h).1.two_le
      omega
    · intro p hp q hq hgQ eq
      have gne : g p ≠ 1 := (hQ _ hgQ).1.ne_one
      obtain ⟨gp, g2, gN⟩ := (hg p).2.2.1 gne
      exact unique _ gp g2 gN p hp q hq (hg p).1 (eq ▸ (hg q).1)
    · exact fun p hp => (weightBounds (hQ p hp).1.two_le).1
    · intro p hp hgQ
      exact weightStep (hQ _ hgQ).1.two_le (ok p hp) (hg p).1 (step hp hgQ)
  let M := L.filter (fun p => ∃ k : ℕ, p + 1 = 2 ^ k)
  let R := L.filter (fun p => ¬ ∃ k : ℕ, p + 1 = 2 ^ k)
  let T := R.filter (fun p => ¬ 23 ∣ p + 1)
  let U := R.filter (fun p => 23 ∣ p + 1)
  have rSub : R ⊆ L := Finset.filter_subset _ _
  have tSub : T ⊆ L := (Finset.filter_subset ..).trans rSub
  have uSub : U ⊆ L := (Finset.filter_subset ..).trans rSub
  have mer : (∏ p ∈ M, weight p) ≤ weight 31 * weight 127 * (2048 / 2047) := by
    let test (p : ℕ) : ℚ := if p = 3 ∨ p = 7 then 1 else weight p
    have eval (p : ℕ) (hp : p ∈ M) : test p = weight p := by
      have avoid := (hQ p (lSub (Finset.mem_filter.mp hp).1)).2.2
      have hno : ¬ (p = 3 ∨ p = 7) := by
        rintro (rfl | rfl) <;> exact avoid (by decide)
      simp [test, hno]
    rw [← Finset.prod_congr rfl eval]
    have b := mersenne_bound test M
      (fun p hp => lPrime p (Finset.mem_filter.mp hp).1) (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => by
        rw [eval p hp]
        exact ⟨lWeight p (Finset.mem_filter.mp hp).1,
          weight_le_tail (lPrime p (Finset.mem_filter.mp hp).1).two_le⟩)
      (by
        have numeric : 1 ≤ weight 31 ∧ 1 ≤ weight 127 := by decide +kernel
        norm_num [test]
        exact numeric)
    norm_num [test] at b
    exact b
  have finitePositive : ∀ p ∈ exceptional, (1 : ℚ) ≤ weight p := by decide +kernel
  have regular : (∏ p ∈ T, weight p) ≤ ∏ p ∈ exceptional, weight p := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => p ∈ exceptional) weight]
    have first : (∏ p ∈ T.filter (fun p => p ∈ exceptional), weight p) ≤
        ∏ p ∈ exceptional, weight p :=
      Finset.prod_le_prod_of_subset_of_one_le (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p hp => (lWeight p (tSub (Finset.mem_filter.mp hp).1)).le)
        (fun p hp _ => finitePositive p hp)
    have second : (∏ p ∈ T.filter (fun p => p ∉ exceptional), weight p) ≤ 1 := by
      calc
        _ ≤ ∏ _p ∈ T.filter (fun p => p ∉ exceptional), (1 : ℚ) := by
          apply Finset.prod_le_prod (fun p hp => (lWeight p (tSub (Finset.mem_filter.mp hp).1)).le)
          intro p hp
          obtain ⟨ht, hex⟩ := Finset.mem_filter.mp hp
          obtain ⟨hr, h23⟩ := Finset.mem_filter.mp ht
          refine (smoothBound (ok p (lSub (tSub ht))) ?_ (Finset.mem_filter.mp hr).2).resolve_left hex
          intro c cp c2 cd
          have hh := lSupport p (tSub ht) c cp c2 cd
          simp only [N, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          exact hh.resolve_right (fun e => h23 (e ▸ cd))
        _ = 1 := by simp
    exact (mul_le_mul first second
      (Finset.prod_nonneg (fun p hp => (lWeight _ (tSub (Finset.mem_filter.mp hp).1)).le))
      (Finset.prod_nonneg (fun p hp => (finitePositive p hp).trans' (by norm_num)))).trans_eq (mul_one _)
  have last : (∏ p ∈ U, weight p) ≤ bound23 := by
    have card : U.card ≤ 1 := calc
      U.card = ∑ _p ∈ U, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ U, (p + 1).factorization 23 := by
        apply Finset.sum_le_sum
        intro p hp
        exact ((by norm_num : Nat.Prime 23).dvd_iff_one_le_factorization
          (by omega : p + 1 ≠ 0)).mp (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p ∈ Q, (p + 1).factorization 23 := Finset.sum_le_sum_of_subset (uSub.trans lSub)
      _ ≤ 1 := ba
    calc
      _ ≤ ∏ _p ∈ U, bound23 :=
        Finset.prod_le_prod (fun p hp => (lWeight p (uSub hp)).le)
          (fun p hp => with23Bound (ok p (lSub (uSub hp))) (Finset.mem_filter.mp hp).2)
      _ = bound23 ^ U.card := by rw [Finset.prod_const]
      _ ≤ bound23 := by
        simpa only [pow_one] using pow_le_pow_right₀ (by norm_num [bound23] : 1 ≤ bound23) card
  have combined : (∏ p ∈ L, weight p) ≤
      (weight 31 * weight 127 * (2048 / 2047)) * ((∏ p ∈ exceptional, weight p) * bound23) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => ∃ k : ℕ, p + 1 = 2 ^ k) weight]
    change (∏ p ∈ M, weight p) * (∏ p ∈ R, weight p) ≤ _
    rw [← Finset.prod_filter_mul_prod_filter_not R (fun p => 23 ∣ p + 1) weight, mul_comm
      (∏ p ∈ U, weight p) (∏ p ∈ T, weight p)]
    refine mul_le_mul mer (mul_le_mul regular last
      (Finset.prod_nonneg (fun p hp => (lWeight p (uSub hp)).le))
      (Finset.prod_nonneg (fun p hp => (finitePositive p hp).trans' (by norm_num))))
      (mul_nonneg (Finset.prod_nonneg (fun p hp => (lWeight p (tSub hp)).le))
        (Finset.prod_nonneg (fun p hp => (lWeight p (uSub hp)).le))) (by decide +kernel)
  have vBudget : (∑ p ∈ Q, v p) ≤ 8 := by
    simpa only [v, ← Nat.factorization_def _ Nat.prime_three] using budget
  have unscale : (∏ p ∈ Q, abundancy p) =
      penalty ^ (∑ p ∈ Q, v p) * ∏ p ∈ Q, discounted p := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    unfold discounted
    have nz : penalty ^ v p ≠ 0 := (pow_pos penalty_pos _).ne'
    field_simp
  have bound := mul_le_mul
    (pow_le_pow_right₀ (by norm_num [penalty] : 1 ≤ penalty) vBudget)
    (path.trans combined) (Finset.prod_nonneg (fun p _ => (discounted_pos p).le))
    (pow_pos penalty_pos _).le
  have A : (2 : ℚ) ^ 17 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have B := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2 ^ 17) A
  have hc : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 17 := by linarith only [B]
  have C := mul_le_mul_of_nonneg_right hc
    (by norm_num : (0 : ℚ) ≤ 2 ^ 18 / (3 ^ 8 * 23))
  rw [← unscale] at bound
  have final := mul_le_mul C bound
    (Finset.prod_nonneg (fun p _ => abundancy_nonneg p)) (by norm_num)
  rw [normalizedMass (fun p hp => (hQ p hp).1) balance] at final
  exact (not_lt_of_ge final) arithmeticCertificate

private theorem exponentLower {a d K : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (oddK : ¬ 2 ∣ K)
    (divisibility : 2 ^ d ∣ 2 ^ (a + 1) * K * ∏ p ∈ P, p) : d ≤ a + 1 := by
  have K0 : K ≠ 0 := fun h => oddK (h ▸ dvd_zero 2)
  have hnq (q : ℕ) (hq : q ∈ P) : q ≠ 0 := (hP q hq).1.ne_zero
  have hnp : (∏ q ∈ P, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ d ≠ 0) (by positivity)).mpr divisibility 2
  have hz : ∑ q ∈ P, q.factorization 2 = 0 := Finset.sum_eq_zero fun q hq =>
    Nat.factorization_eq_zero_of_not_dvd fun h => (hP q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP q hq).1).mp h).symm
  rw [Nat.factorization_pow_self Nat.prime_two, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) K0, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hnq, Nat.factorization_pow_self Nat.prime_two, hz,
    Nat.factorization_eq_zero_of_not_dvd oddK] at v
  simpa using v

namespace OMA.ChainCertificate

theorem eleven_dvd_of_exponent_thirteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) : 11 ∣ n := by
  classical
  by_contra missing
  obtain ⟨P, sub, primes, E, budget⟩ := OMA.E1052.Thirteen.saturated hn unique he
  let a := padicValNat 2 n
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(primes p hp).1, (primes p hp).2.1⟩
  have d : 2 ^ 15 ∣ 2 ^ (a + 1) * 3 ^ 9 * ∏ p ∈ P, p := by
    rw [← E]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hLo := exponentLower hP (by decide : ¬ 2 ∣ 3 ^ 9) d
  have h23 : 23 ∈ P :=
    (OMA.E1052.Thirteen.residual_obstruction (by omega) primes E budget).resolve_left
      (fun h => missing (Nat.dvd_of_mem_primeFactors (sub h)))
  let Q := P.erase 23
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ p ≠ 2 ∧ p ∉ excluded := by
    have pm := Finset.mem_of_mem_erase hp
    have hx := (primes p pm).2.2
    have h11 : p ≠ 11 := fun e => missing (e ▸ Nat.dvd_of_mem_primeFactors (sub pm))
    have h23' : p ≠ 23 := (Finset.mem_erase.mp hp).1
    have split : excluded = insert 11 (insert 23 ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ)) := by
      decide
    refine ⟨(primes p pm).1, (primes p pm).2.1, ?_⟩
    simpa only [split, Finset.mem_insert, not_or] using And.intro h11 (And.intro h23' hx)
  have left : (∏ p ∈ P, (p + 1)) = 24 * ∏ p ∈ Q, (p + 1) :=
    (Finset.mul_prod_erase P (fun p => p + 1) h23).symm
  have right : (∏ p ∈ P, p) = 23 * ∏ p ∈ Q, p :=
    (Finset.mul_prod_erase P id h23).symm
  rw [left, right] at E
  have newBalance : (2 ^ a + 1) * 2 ^ 18 * ∏ p ∈ Q, (p + 1) =
      2 ^ (a + 1) * 3 ^ 8 * 23 * ∏ p ∈ Q, p := by
    change (2 ^ a + 1) * 2 ^ 15 * (24 * ∏ p ∈ Q, (p + 1)) =
      2 ^ (a + 1) * 3 ^ 9 * (23 * ∏ p ∈ Q, p) at E
    nlinarith only [E]
  have d' : 2 ^ 18 ∣ 2 ^ (a + 1) * (3 ^ 8 * 23) * ∏ p ∈ Q, p := by
    rw [← mul_assoc, ← newBalance]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hLo' := exponentLower (fun p hp => ⟨(hQ p hp).1, (hQ p hp).2.1⟩)
    (by decide : ¬ 2 ∣ 3 ^ 8 * 23) d'
  have budgetStep := Finset.sum_erase_add P (fun p => (p + 1).factorization 3) h23
  have v24 : (24 : ℕ).factorization 3 = 1 := by
    rw [Nat.factorization_def _ Nat.prime_three]
    decide +kernel
  change (∑ p ∈ Q, (p + 1).factorization 3) + (24 : ℕ).factorization 3 =
    ∑ p ∈ P, (p + 1).factorization 3 at budgetStep
  rw [v24] at budgetStep
  exact normalizedContradiction hQ (by omega) newBalance (by omega)

end OMA.ChainCertificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n hn huniq he _ _ _ _ missing
  exact (missing (OMA.ChainCertificate.eleven_dvd_of_exponent_thirteen hn huniq he)).elim
