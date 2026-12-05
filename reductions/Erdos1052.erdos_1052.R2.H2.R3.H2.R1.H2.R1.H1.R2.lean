import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1

/-!
# Exact 2-adic upgrade, mod-7 elimination, and mod-120 CRT split for dyadic successors

Orthogonal reduction `Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H1.R2` of
`OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.H1` (independent of `.R1` Cunningham vs
four-prime chain split).

We unconditionally prove:
1. From `32 ∣ 1 + q` and `(1 + q).factorization 2 % 4 = 3`, necessarily `7 ≤ (1 + q).factorization 2`
   and `128 ∣ 1 + q`, locking `q % 8 = 7` and `127 ≤ q`.
2. Any `q ∈ S` whose odd predecessor `r = ordCompl[2] (1 + q) ∈ S` satisfies `r = 7` or `7 ∣ 1 + r`
   is bounded uniformly in count by `c.factorization 7 + 2` via `demand_inj` and `demand_budget`.
3. For all remaining qualifying `(q, r, s, j)` with `1 + s = 2 ^ j * q`, exact mod-15 / mod-120
   arithmetic forces `s % 15 = 13` and `s % 7 ≠ 0`, and splits the branch into two CRT classes:
   - `H1`: `r % 30 = 1`, `q % 120 = 7`, `j % 4 = 1`.
   - `H2`: `r % 30 = 13`, `q % 120 = 103`, `j % 4 = 3`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R2

open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_inj demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1 (odd_demands_divide two_pow_mod_five)

lemma high_jump_128 {q : ℕ} (h32 : 32 ∣ 1 + q) (hv3 : (1 + q).factorization 2 % 4 = 3) :
    128 ∣ 1 + q ∧ 127 ≤ q ∧ q % 8 = 7 := by
  have h5_dvd : 2 ^ 5 ∣ 1 + q := by simpa using h32
  have h5_le : 5 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + q ≠ 0)).mp h5_dvd
  have h7_le : 7 ≤ (1 + q).factorization 2 := by omega
  have h128 : 128 ∣ 1 + q := by
    simpa [show (2 ^ 7 : ℕ) = 128 by norm_num] using
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + q ≠ 0)).mpr h7_le
  have hle : 128 ≤ 1 + q := Nat.le_of_dvd (by omega) h128
  refine ⟨h128, by omega, ?_⟩
  have h8 : 8 ∣ 1 + q := dvd_trans (by decide : 8 ∣ 128) h128
  omega

lemma two_pow_mod_fifteen (j : ℕ) :
    (j % 4 = 1 → 2 ^ j % 15 = 2) ∧ (j % 4 = 3 → 2 ^ j % 15 = 8) := by
  have hall : ∀ n : ℕ, 2 ^ n % 15 = match n % 4 with
      | 0 => 1
      | 1 => 2
      | 2 => 4
      | _ => 8 := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases h4 with h | h | h | h
      · have h' : (n + 1) % 4 = 1 := by omega
        simp [h, h']
      · have h' : (n + 1) % 4 = 2 := by omega
        simp [h, h']
      · have h' : (n + 1) % 4 = 3 := by omega
        simp [h, h']
      · have h' : (n + 1) % 4 = 0 := by omega
        simp [h, h']
  exact ⟨fun h => by rw [hall, h]; rfl, fun h => by rw [hall, h]; rfl⟩

lemma mod_seven_exceptional_le {a c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hdiv : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ c * ∏ p ∈ S, p) :
    (S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧
      (ordCompl[2] (1 + q) = 7 ∨ 7 ∣ 1 + ordCompl[2] (1 + q)))).card ≤
      c.factorization 7 + 2 := by
  let d (q : ℕ) := ordCompl[2] (1 + q)
  have hd_ne : ∀ q ∈ S, d q ≠ 0 := fun q _ => (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne'
  have hp1 : ∀ q ∈ S, q.Prime := fun q hq => (hp q hq).1
  have hout : ∀ q ∈ S, ¬ q ∣ c := fun q hq h => (hp q hq).2 (dvd_mul_of_dvd_right h _)
  let E7 := S.filter (fun q => d q ∈ S ∧ (d q = 7 ∨ 7 ∣ 1 + d q))
  let B7 := insert 7 (S.filter (fun r => 7 ∣ d r))
  have hmaps : Set.MapsTo d (E7 : Set ℕ) (B7 : Set ℕ) := by
    intro q hq
    obtain ⟨_, hrS, h7⟩ := Finset.mem_filter.mp hq
    rcases h7 with h7eq | h7d
    · exact Finset.mem_coe.mpr (h7eq ▸ Finset.mem_insert_self 7 _)
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨hrS, Nat.dvd_ordCompl_of_dvd_not_dvd h7d (by decide : ¬ 2 ∣ 7)⟩))
  have hinj : Set.InjOn d (E7 : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ he
    obtain ⟨hq₁S, hr₁S, _⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂S, _, _⟩ := Finset.mem_filter.mp hq₂
    exact demand_inj hc.pos.ne' hp1 hout hd_ne hdiv hq₁S hq₂S hr₁S he
  have hcard : E7.card ≤ B7.card := Finset.card_le_card_of_injOn d hmaps hinj
  have hbud := demand_budget hc.pos.ne' hp1 hd_ne hdiv (by decide : Nat.Prime 7)
  have hB7 : B7.card ≤ (S.filter (fun r => 7 ∣ d r)).card + 1 := Finset.card_insert_le _ _
  have hbud' : (S.filter (fun r => 7 ∣ d r)).card ≤ c.factorization 7 + 1 := by
    by_cases h7S : 7 ∈ S
    · simp only [if_pos h7S] at hbud
      exact hbud
    · simp only [if_neg h7S, add_zero] at hbud
      exact hbud.trans (Nat.le_succ _)
  exact hcard.trans (hB7.trans (Nat.add_le_add_right hbud' 1))

lemma crt_15_7 {q : ℕ} (h3 : q % 3 = 1) (h5 : q % 5 = 2) : q % 15 = 7 := by omega
lemma crt_15_13 {q : ℕ} (h3 : q % 3 = 1) (h5 : q % 5 = 3) : q % 15 = 13 := by omega
lemma crt_30_1 {r : ℕ} (h2 : r % 2 = 1) (h3 : r % 3 = 1) (h5 : r % 5 = 1) : r % 30 = 1 := by omega
lemma crt_30_13 {r : ℕ} (h2 : r % 2 = 1) (h3 : r % 3 = 1) (h5 : r % 5 = 3) : r % 30 = 13 := by omega
lemma crt_120_7 {q : ℕ} (h8 : q % 8 = 7) (h3 : q % 3 = 1) (h5 : q % 5 = 2) : q % 120 = 7 := by omega
lemma crt_120_103 {q : ℕ} (h8 : q % 8 = 7) (h3 : q % 3 = 1) (h5 : q % 5 = 3) : q % 120 = 103 := by omega
lemma succ_15_of_mod {s : ℕ} (h : (1 + s) % 15 = 14) : s % 15 = 13 := by omega
lemma r5_of_q5_2 {q r : ℕ} (hmod : (1 + q) % 5 = (3 * (r % 5)) % 5) (hq : q % 5 = 2) (hr : r % 5 = 1 ∨ r % 5 = 3) : r % 5 = 1 := by rcases hr with h | h <;> omega
lemma r5_of_q5_3 {q r : ℕ} (hmod : (1 + q) % 5 = (3 * (r % 5)) % 5) (hq : q % 5 = 3) (hr : r % 5 = 1 ∨ r % 5 = 3) : r % 5 = 3 := by rcases hr with h | h <;> omega
lemma gt_zero_of_mod4 {j : ℕ} (h : j % 4 = 1 ∨ j % 4 = 3) : 1 ≤ j := by omega
lemma ge_253_of_mul {s j q : ℕ} (heq : 1 + s = 2 ^ j * q) (hmul : 2 * 127 ≤ 2 ^ j * q) : 253 ≤ s := by omega
lemma dvd7_of_mod6 {r : ℕ} (h : r % 7 = 6) : 7 ∣ 1 + r := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
lemma mod2_of_prime_ge3 {r : ℕ} (hp : r.Prime) (h3 : 3 ≤ r) : r % 2 = 1 := by
  rcases hp.eq_two_or_odd with rfl | h
  · omega
  · exact h

lemma crt_classify_dyadic {q r v s j : ℕ} (hs_prime : s.Prime)
    (hr_prime : r.Prime) (hr3_ge : 3 ≤ r)
    (hq_split : 2 ^ v * r = 1 + q) (h128 : 128 ∣ 1 + q) (hq127 : 127 ≤ q) (hq8 : q % 8 = 7)
    (hv3 : v % 4 = 3)
    (hr3 : r % 3 = 1) (hq3 : q % 3 = 1)
    (hr5 : r % 5 = 1 ∨ r % 5 = 3)
    (hr_ne7 : r ≠ 7) (hr_not7 : ¬ 7 ∣ 1 + r)
    (heq : 1 + s = 2 ^ j * q)
    (hpat : (q % 5 = 2 ∧ j % 4 = 1) ∨ (q % 5 = 3 ∧ j % 4 = 3)) :
    128 ∣ 1 + q ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6 ∧
    s % 15 = 13 ∧ s % 7 ≠ 0 ∧
    ((r % 30 = 1 ∧ q % 120 = 7 ∧ j % 4 = 1) ∨
     (r % 30 = 13 ∧ q % 120 = 103 ∧ j % 4 = 3)) := by
  have hr2 : r % 2 = 1 := mod2_of_prime_ge3 hr_prime hr3_ge
  have hr7_0 : r % 7 ≠ 0 := fun h =>
    hr_ne7 ((hr_prime.dvd_iff_eq (by decide : 7 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hr7_6 : r % 7 ≠ 6 := fun h => hr_not7 (dvd7_of_mod6 h)
  have h2j_pos : 2 ≤ 2 ^ j := by
    have hj_pos : 1 ≤ j := gt_zero_of_mod4 (by rcases hpat with ⟨_, hj⟩ | ⟨_, hj⟩ <;> [left; right] <;> exact hj)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) hj_pos
  have hs_big : 253 ≤ s := ge_253_of_mul heq (Nat.mul_le_mul h2j_pos hq127)
  have hs7 : s % 7 ≠ 0 := fun h => by
    have hd : s = 7 := (hs_prime.dvd_iff_eq (by decide : 7 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    have : 253 ≤ 7 := hd ▸ hs_big
    contradiction
  have h2v5 : 2 ^ v % 5 = 3 := (two_pow_mod_five v).2 hv3
  have hq5_mod : (1 + q) % 5 = (3 * (r % 5)) % 5 := by
    rw [← hq_split, Nat.mul_mod, h2v5]
  have hs15_mod : (1 + s) % 15 = ((2 ^ j % 15) * (q % 15)) % 15 := by
    rw [heq, Nat.mul_mod]
  refine ⟨h128, hr7_0, hr7_6, ?_, hs7, ?_⟩
  · rcases hpat with ⟨hq5, hj1⟩ | ⟨hq5, hj3⟩
    · rw [(two_pow_mod_fifteen j).1 hj1, crt_15_7 hq3 hq5] at hs15_mod
      norm_num at hs15_mod
      exact succ_15_of_mod hs15_mod
    · rw [(two_pow_mod_fifteen j).2 hj3, crt_15_13 hq3 hq5] at hs15_mod
      norm_num at hs15_mod
      exact succ_15_of_mod hs15_mod
  · rcases hpat with ⟨hq5, hj1⟩ | ⟨hq5, hj3⟩
    · left
      have hr5_1 : r % 5 = 1 := r5_of_q5_2 hq5_mod hq5 hr5
      exact ⟨crt_30_1 hr2 hr3 hr5_1, crt_120_7 hq8 hq3 hq5, hj1⟩
    · right
      have hr5_3 : r % 5 = 3 := r5_of_q5_3 hq5_mod hq5 hr5
      exact ⟨crt_30_13 hr2 hr3 hr5_3, crt_120_103 hq8 hq3 hq5, hj3⟩

/-- Mod-120 class `r % 30 = 1, q % 120 = 7` dyadic successors with `128 ∣ 1 + q`, `s % 15 = 13`, and mod-7 locks. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        128 ∣ 1 + q ∧ r % 30 = 1 ∧ q % 120 = 7 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6 ∧
        ∃ s ∈ S, ∃ j : ℕ, j % 4 = 1 ∧ s % 15 = 13 ∧ s % 7 ≠ 0 ∧ 1 + s = 2 ^ j * q)).card ≤ K

/-- Mod-120 class `r % 30 = 13, q % 120 = 103` dyadic successors with `128 ∣ 1 + q`, `s % 15 = 13`, and mod-7 locks. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        128 ∣ 1 + q ∧ r % 30 = 13 ∧ q % 120 = 103 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6 ∧
        ∃ s ∈ S, ∃ j : ℕ, j % 4 = 3 ∧ s % 15 = 13 ∧ s % 7 ≠ 0 ∧ 1 + s = 2 ^ j * q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨K1, hK1⟩ := h1 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  refine ⟨c.factorization 7 + 2 + K1 + K2, ?_⟩
  intro a S b u T ha hS hsub hprimes hbal
  have hp : ∀ t ∈ S, t.Prime := fun t ht => (hprimes t ht).1
  have hdiv := odd_demands_divide hbal
  let A := T.filter (fun q => ∃ s ∈ S, ∃ j : ℕ,
    1 + s = 2 ^ j * q ∧ ((q % 5 = 2 ∧ j % 4 = 1) ∨ (q % 5 = 3 ∧ j % 4 = 3)))
  let E7 := S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧
    (ordCompl[2] (1 + q) = 7 ∨ 7 ∣ 1 + ordCompl[2] (1 + q)))
  let B1 := T.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    128 ∣ 1 + q ∧ r % 30 = 1 ∧ q % 120 = 7 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6 ∧
    ∃ s ∈ S, ∃ j : ℕ, j % 4 = 1 ∧ s % 15 = 13 ∧ s % 7 ≠ 0 ∧ 1 + s = 2 ^ j * q)
  let B2 := T.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    128 ∣ 1 + q ∧ r % 30 = 13 ∧ q % 120 = 103 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6 ∧
    ∃ s ∈ S, ∃ j : ℕ, j % 4 = 3 ∧ s % 15 = 13 ∧ s % 7 ≠ 0 ∧ 1 + s = 2 ^ j * q)
  have hcover : A ⊆ E7 ∪ B1 ∪ B2 := by
    intro q hqA
    obtain ⟨hqT, s, hsS, j, heq, hpat⟩ := Finset.mem_filter.mp hqA
    obtain ⟨hqS, hrS, h32, hv3, hr3, hq3, hr5⟩ := Finset.mem_filter.mp hqT
    by_cases h7 : ordCompl[2] (1 + q) = 7 ∨ 7 ∣ 1 + ordCompl[2] (1 + q)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hqS, hrS, h7⟩))
    · push Not at h7
      have hr_ge : 3 ≤ ordCompl[2] (1 + q) := by
        have hmem := hsub hrS
        rw [Finset.mem_Icc] at hmem
        exact hmem.1
      obtain ⟨h128, hq127, hq8⟩ := high_jump_128 h32 hv3
      have hq_split : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
        Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
      obtain ⟨h128', hr7_0, hr7_6, hs15, hs7, hcls⟩ :=
        crt_classify_dyadic (hp s hsS) (hp _ hrS) hr_ge hq_split h128 hq127 hq8 hv3
          hr3 hq3 hr5 h7.1 h7.2 heq hpat
      rcases hcls with ⟨hr30, hq120, hj1⟩ | ⟨hr30, hq120, hj3⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hqT, h128', hr30, hq120, hr7_0, hr7_6, s, hsS, j, hj1, hs15, hs7, heq⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hqT, h128', hr30, hq120, hr7_0, hr7_6, s, hsS, j, hj3, hs15, hs7, heq⟩)
  have hE7 : E7.card ≤ c.factorization 7 + 2 := mod_seven_exceptional_le hc hprimes hdiv
  have hB1 : B1.card ≤ K1 := hK1 a S ha hS hsub hprimes hbal
  have hB2 : B2.card ≤ K2 := hK2 a S ha hS hsub hprimes hbal
  have hle : A.card ≤ E7.card + B1.card + B2.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  exact hle.trans (Nat.add_le_add (Nat.add_le_add hE7 hB1) hB2)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R2
