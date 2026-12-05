import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

/-!
The complementary 11-absent, 13-absent, and 17-present cases remain open here.
The sparse and dense 17-absent trunks share the exact leaf-gap equation and the
surviving valuation bands. The dense case uses the proved finite frontier.

The no-5/no-7 argument is replayed from merged #71556 because the checker requires
the exact registered parent import. The leaf cancellation, modular bands, and
finite frontier come from the Carbon proof. The A=122 band is excluded by the
forced chain 1591582393 → 419 → 7, which repeats the 13 → 7 label.
The complete window A=124–126 is excluded using eight repeated-label obstructions
and one ternary-budget obstruction verified by a divisor congruent to 2 modulo 3.
-/


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R3

open Finset

def H1 : Prop := ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    (∑ p ∈ P, (p + 1).factorization 3) ≤ 4 ∧
    ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) →
    23 ∉ P → 137 ∉ P → 547 ∉ P →
    5 ∈ P → 7 ∈ P → (11 ∉ P ∨ 13 ∉ P ∨ 17 ∈ P) →
    let S := 128 * ∏ p ∈ P, (p + 1)
    let K := 243 * ∏ p ∈ P, p
    S < K → (2 ^ 128 + 1) * S < 2 ^ 128 * K

def H2 : Prop := ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    (∑ p ∈ P, (p + 1).factorization 3) ≤ 4 ∧
    ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) →
    23 ∉ P → 137 ∉ P → 547 ∉ P →
    5 ∈ P → 7 ∈ P → 11 ∈ P → 13 ∈ P → 17 ∉ P →
    ¬ (19 ∈ P ∧ 31 ∈ P ∧ 37 ∈ P ∧ 43 ∈ P) →
    let A := ∑ p ∈ P, (p + 1).factorization 2
    let B := ∑ p ∈ P, (p + 1).factorization 3
    let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
    let M := 3 ^ (5 - B) * ∏ q ∈ leaf, q
    let D := M - 2 ^ (A + 7)
    ((B = 2 ∧ 128 ≤ A) ∨ (B = 3 ∧ 127 ≤ A) ∨ (B = 4 ∧ 127 ≤ A)) →
    7 ∉ leaf →
    (3 ^ (5 - B) ∣ M ∧ ¬ 3 ^ (6 - B) ∣ M ∧ D % 2 = 1 ∧
      ¬ 7 ∣ M ∧ ¬ 17 ∣ M ∧ ¬ 23 ∣ M ∧ ¬ 137 ∣ M ∧ ¬ 547 ∣ M) →
    2 ^ (A + 7) < M →
    2 ^ (A + 7) < 2 ^ 128 * D

def H3 : Prop := ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3 < p) ∧
    (∑ p ∈ P, (p + 1).factorization 3) ≤ 4 ∧
    ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) →
    23 ∉ P → 137 ∉ P → 547 ∉ P →
    5 ∈ P → 7 ∈ P → 11 ∈ P → 13 ∈ P → 17 ∉ P →
    19 ∈ P → 31 ∈ P → 37 ∈ P → 43 ∈ P →
    (¬ (47 ∈ P ∧ 61 ∈ P) ∧
    ¬ (47 ∈ P ∧ 71 ∈ P) ∧
    ¬ (47 ∈ P ∧ 73 ∈ P ∧ 103 ∈ P) ∧
    ¬ (47 ∈ P ∧ 73 ∈ P ∧ 127 ∈ P) ∧
    ¬ (47 ∈ P ∧ 103 ∈ P ∧ 127 ∈ P) ∧
    ¬ (61 ∈ P ∧ 71 ∈ P ∧ 73 ∈ P) ∧
    ¬ (61 ∈ P ∧ 71 ∈ P ∧ 103 ∈ P) ∧
    ¬ (61 ∈ P ∧ 71 ∈ P ∧ 127 ∈ P) ∧
    ¬ (61 ∈ P ∧ 73 ∈ P ∧ 103 ∈ P) ∧
    ¬ (61 ∈ P ∧ 73 ∈ P ∧ 127 ∈ P) ∧
    ¬ (61 ∈ P ∧ 103 ∈ P ∧ 127 ∈ P) ∧
    ¬ (71 ∈ P ∧ 73 ∈ P ∧ 103 ∈ P) ∧
    ¬ (71 ∈ P ∧ 103 ∈ P ∧ 127 ∈ P)) →
    let A := ∑ p ∈ P, (p + 1).factorization 2
    let B := ∑ p ∈ P, (p + 1).factorization 3
    let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
    let M := 3 ^ (5 - B) * ∏ q ∈ leaf, q
    let D := M - 2 ^ (A + 7)
    ((B = 2 ∧ 128 ≤ A) ∨ (B = 3 ∧ 127 ≤ A) ∨ (B = 4 ∧ 127 ≤ A)) →
    7 ∉ leaf →
    (3 ^ (5 - B) ∣ M ∧ ¬ 3 ^ (6 - B) ∣ M ∧ D % 2 = 1 ∧
      ¬ 7 ∣ M ∧ ¬ 17 ∣ M ∧ ¬ 23 ∣ M ∧ ¬ 137 ∣ M ∧ ¬ 547 ∣ M) →
    2 ^ (A + 7) < M →
    2 ^ (A + 7) < 2 ^ 128 * D


section

private lemma label_facts {P : Finset ℕ}
    (h : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) :
    (∀ p ∈ P, r ∣ p + 1 → r ∈ P) ∧
    (∀ p ∈ P, ∀ q ∈ P, r ∣ p + 1 → r ∣ q + 1 → p = q) := by
  have hb := h r hr3
  have cap : (∑ p ∈ P, (p + 1).factorization r) ≤ 1 := hb.trans (by split_ifs <;> decide)
  have pos : ∀ {p : ℕ}, r ∣ p + 1 → 0 < (p + 1).factorization r := fun hd =>
    hr.factorization_pos_of_dvd (by omega) hd
  refine ⟨?_, ?_⟩
  · intro p hp hd
    by_contra hn
    rw [if_neg hn] at hb
    have hle := single_le_sum (f := fun t : ℕ => (t + 1).factorization r) (fun _ _ => Nat.zero_le _) hp
    have := pos hd
    omega
  · intro p hp q hq hdp hdq
    by_contra hne
    have hsub : ({p, q} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc := (sum_le_sum_of_subset_of_nonneg (f := fun t => (t + 1).factorization r) hsub
      (fun _ _ _ => Nat.zero_le _)).trans cap
    rw [sum_pair hne] at hc
    have := pos hdp
    have := pos hdq
    omega

private lemma two_mul_le_succ {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ p + 1) : 2 * r ≤ p + 1 := by
  have hp2 : p ≠ 2 := by omega
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
    exact ⟨m + 1, by omega⟩
  have hcop : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (by omega)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd h2p hd)

private lemma graham_leaf_bound (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r ∣ p + 1 → r ∣ q + 1 → p = q) :
    (∏ p ∈ T, (((p : ℚ) + 1) / p)) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1), (((p : ℚ) + 1) / (p - 1)) := by
  classical
  let L := T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1)
  let U := T \ L
  have hLT : L ⊆ T := filter_subset _ _
  have hUT : U ⊆ T := sdiff_subset
  have hchoice : ∀ p, ∃ r, p ∈ U → r ∈ T ∧ r ∣ p + 1 := by
    intro p
    by_cases h : p ∈ U
    · obtain ⟨hT, hnotL⟩ := mem_sdiff.mp h
      have hn : ¬ ∀ r ∈ T, ¬ r ∣ p + 1 := fun H => hnotL (mem_filter.mpr ⟨hT, H⟩)
      push Not at hn
      obtain ⟨r, hr, hd⟩ := hn
      exact ⟨r, fun _ => ⟨hr, hd⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using hchoice
  have hinj : Set.InjOn f (U : Set ℕ) := by
    intro p hpu q hqu heq
    exact uniq (f p) (hf p hpu).1 p (hUT hpu) q (hUT hqu) (hf p hpu).2 (heq ▸ (hf q hqu).2)
  have himg : U.image f ⊆ T := by
    intro r hr
    obtain ⟨p, hpu, rfl⟩ := mem_image.mp hr
    exact (hf p hpu).1
  have hstep : ∀ p ∈ U, (((p : ℚ) + 1) / p) * ((p : ℚ) / (p - 1)) ≤ (f p : ℚ) / ((f p : ℚ) - 1) := by
    intro p hpu
    have hpT := hUT hpu
    have hrT := (hf p hpu).1
    have h2r := two_mul_le_succ (hp p hpT).1 (hp p hpT).2 (hp (f p) hrT).1 (hp (f p) hrT).2 (hf p hpu).2
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hp p hpT).2
    have hr3 : (3 : ℚ) < f p := by exact_mod_cast (hp (f p) hrT).2
    have h2rq : 2 * (f p : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast h2r
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    have hr1 : (0 : ℚ) < (f p : ℚ) - 1 := by linarith
    rw [show (((p : ℚ) + 1) / p) * ((p : ℚ) / (p - 1)) = ((p : ℚ) + 1) / (p - 1) by field_simp]
    rw [div_le_div_iff₀ hp1 hr1]
    nlinarith
  have hA1 : ∀ r ∈ T, (1 : ℚ) ≤ (r : ℚ) / (r - 1) := by
    intro r hr
    have hr3 : (3 : ℚ) < r := by exact_mod_cast (hp r hr).2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hApos : ∀ r ∈ T, (0 : ℚ) < (r : ℚ) / (r - 1) := fun r hr =>
    lt_of_lt_of_le zero_lt_one (hA1 r hr)
  have hU_nonneg : ∀ p ∈ U, (0 : ℚ) ≤ (((p : ℚ) + 1) / p) * ((p : ℚ) / (p - 1)) := by
    intro p hpu
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hp p (hUT hpu)).2
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
  have hprod1 : (∏ p ∈ U, (((p : ℚ) + 1) / p)) * (∏ p ∈ U, ((p : ℚ) / (p - 1))) ≤
      ∏ r ∈ T, ((r : ℚ) / (r - 1)) := by
    rw [← prod_mul_distrib]
    calc ∏ p ∈ U, ((((p : ℚ) + 1) / p) * ((p : ℚ) / (p - 1)))
        ≤ ∏ p ∈ U, ((f p : ℚ) / (f p - 1)) := prod_le_prod hU_nonneg hstep
      _ = ∏ r ∈ U.image f, ((r : ℚ) / (r - 1)) :=
          (prod_image (f := fun r : ℕ => (r : ℚ) / (r - 1)) fun a ha b hb h => hinj ha hb h).symm
      _ ≤ ∏ r ∈ T, ((r : ℚ) / (r - 1)) := by
          rw [← prod_sdiff himg]
          have hrest : (1 : ℚ) ≤ ∏ r ∈ T \ U.image f, ((r : ℚ) / (r - 1)) :=
            one_le_prod fun r hr => hA1 r (sdiff_subset hr)
          have himg0 : (0 : ℚ) ≤ ∏ r ∈ U.image f, ((r : ℚ) / (r - 1)) :=
            prod_nonneg fun r hr => le_of_lt (hApos r (himg hr))
          nlinarith
  have hsplitA : (∏ p ∈ U, ((p : ℚ) / (p - 1))) * (∏ p ∈ L, ((p : ℚ) / (p - 1))) =
      ∏ r ∈ T, ((r : ℚ) / (r - 1)) := prod_sdiff hLT
  have hsplitP : (∏ p ∈ U, (((p : ℚ) + 1) / p)) * (∏ p ∈ L, (((p : ℚ) + 1) / p)) =
      ∏ r ∈ T, (((r : ℚ) + 1) / r) := prod_sdiff hLT
  have hAU_pos : (0 : ℚ) < ∏ p ∈ U, ((p : ℚ) / (p - 1)) := prod_pos fun p hpU => hApos p (hUT hpU)
  have hU_le : ∏ p ∈ U, (((p : ℚ) + 1) / p) ≤ ∏ p ∈ L, ((p : ℚ) / (p - 1)) := by
    rw [← hsplitA, mul_comm (∏ p ∈ U, ((p : ℚ) / (p - 1)))] at hprod1
    exact le_of_mul_le_mul_right hprod1 hAU_pos
  have hL_nonneg : (0 : ℚ) ≤ ∏ p ∈ L, (((p : ℚ) + 1) / p) := prod_nonneg fun p hpL => by
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hp p (hLT hpL)).2
    exact div_nonneg (by linarith) (by linarith)
  have hL_eq : (∏ p ∈ L, ((p : ℚ) / (p - 1))) * (∏ p ∈ L, (((p : ℚ) + 1) / p)) =
      ∏ p ∈ L, (((p : ℚ) + 1) / (p - 1)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hpL => ?_
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hp p (hLT hpL)).2
    field_simp
  rw [← hsplitP, ← hL_eq]
  exact mul_le_mul_of_nonneg_right hU_le hL_nonneg

private lemma B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (((b : ℚ) + 1) / (b - 1)) ≤ ((a : ℚ) + 1) / (a - 1) := by
  have haq : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma B_ge_one {a : ℕ} (ha : 2 ≤ a) : (1 : ℚ) ≤ ((a : ℚ) + 1) / (a - 1) := by
  have haq : (2 : ℚ) ≤ a := by exact_mod_cast ha
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma mersenne_tail_aux :
    ∀ (n : ℕ) (S : Finset ℕ) (M : ℕ), S.card = n → 5 ≤ M →
      (∀ p ∈ S, M ≤ p ∧ ∃ k : ℕ, p + 1 = 2 ^ k) →
      (∏ p ∈ S, (((p : ℚ) + 1) / (p - 1))) ≤ ((M : ℚ) + 1) / (M - 3)
  | 0, S, M, hcard, hM, _ => by
      rw [Finset.card_eq_zero.mp hcard, prod_empty]
      have hMq : (5 : ℚ) ≤ M := by exact_mod_cast hM
      rw [le_div_iff₀ (by linarith)]
      linarith
  | n + 1, S, M, hcard, hM, hS => by
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      set m := S.min' hne
      have hmS : m ∈ S := min'_mem S hne
      obtain ⟨hMm, km, hkm⟩ := hS m hmS
      have hcard' : (S.erase m).card = n := by
        rw [card_erase_of_mem hmS, hcard]
        omega
      have hS' : ∀ q ∈ S.erase m, 2 * m + 1 ≤ q ∧ ∃ k : ℕ, q + 1 = 2 ^ k := by
        intro q hq
        have hqS := mem_of_mem_erase hq
        have hne_qm : q ≠ m := ne_of_mem_erase hq
        have hmq : m < q := lt_of_le_of_ne (min'_le S q hqS) hne_qm.symm
        obtain ⟨_, kq, hkq⟩ := hS q hqS
        have hlt_k : km < kq := by
          by_contra hge
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hge)
          omega
        have hpow : 2 ^ (km + 1) ≤ 2 ^ kq := Nat.pow_le_pow_right (by decide : 0 < 2) hlt_k
        rw [pow_succ'] at hpow
        exact ⟨by omega, kq, hkq⟩
      have ih := mersenne_tail_aux n (S.erase m) (2 * m + 1) hcard' (by omega) hS'
      rw [← mul_prod_erase S _ hmS]
      have hmq : (5 : ℚ) ≤ m := by exact_mod_cast le_trans hM hMm
      have hMq : (5 : ℚ) ≤ M := by exact_mod_cast hM
      have hMmq : (M : ℚ) ≤ m := by exact_mod_cast hMm
      have hm_pos : (0 : ℚ) ≤ ((m : ℚ) + 1) / (m - 1) := div_nonneg (by linarith) (by linarith)
      have h1 : (((m : ℚ) + 1) / (m - 1)) * (∏ q ∈ S.erase m, (((q : ℚ) + 1) / (q - 1))) ≤
          (((m : ℚ) + 1) / (m - 1)) * ((((2 * m + 1 : ℕ) : ℚ) + 1) / (((2 * m + 1 : ℕ) : ℚ) - 3)) :=
        mul_le_mul_of_nonneg_left ih hm_pos
      have h2 : (((m : ℚ) + 1) / (m - 1)) * ((((2 * m + 1 : ℕ) : ℚ) + 1) / (((2 * m + 1 : ℕ) : ℚ) - 3)) ≤
          ((m : ℚ) + 1) / (m - 3) := by
        push_cast
        have e : (2 * (m : ℚ) + 1 + 1) / (2 * (m : ℚ) + 1 - 3) = ((m : ℚ) + 1) / (m - 1) := by
          rw [div_eq_div_iff (by linarith) (by linarith)]
          ring
        rw [e, div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
        nlinarith
      have h3 : ((m : ℚ) + 1) / (m - 3) ≤ ((M : ℚ) + 1) / (M - 3) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact h1.trans (h2.trans h3)

private lemma mersenne_ge_8191 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h7 : p ≠ 7) (h31 : p ≠ 31) (h127 : p ≠ 127) (hk : ∃ k : ℕ, p + 1 = 2 ^ k) :
    8191 ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hk
  have hk13 : k < 13 := by
    by_contra hge
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hge)
    omega
  interval_cases k <;> norm_num at hk <;> try omega
  · have h : p = 15 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 63 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 255 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 511 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 1023 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 2047 := by omega
    exact absurd (h ▸ hp) (by norm_num)
  · have h : p = 4095 := by omega
    exact absurd (h ▸ hp) (by norm_num)

private lemma mersenne_set_bound (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ ∃ k : ℕ, p + 1 = 2 ^ k) :
    (∏ p ∈ S, (((p : ℚ) + 1) / (p - 1))) ≤
      (if 7 ∈ S then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047)) := by
  classical
  let R := ((S.erase 7).erase 31).erase 127
  have hR8191 : ∀ p ∈ R, 8191 ≤ p ∧ ∃ k : ℕ, p + 1 = 2 ^ k := by
    intro p hp
    have h127 : p ≠ 127 := ne_of_mem_erase hp
    have hp1 := mem_of_mem_erase hp
    have h31 : p ≠ 31 := ne_of_mem_erase hp1
    have hp2 := mem_of_mem_erase hp1
    have h7 : p ≠ 7 := ne_of_mem_erase hp2
    have hpS := mem_of_mem_erase hp2
    obtain ⟨hpp, hp3, hk⟩ := hS p hpS
    exact ⟨mersenne_ge_8191 hpp hp3 h7 h31 h127 hk, hk⟩
  have hR_le : (∏ p ∈ R, (((p : ℚ) + 1) / (p - 1))) ≤ (2048 / 2047 : ℚ) := by
    have h := mersenne_tail_aux R.card R 8191 rfl (by decide) hR8191
    exact h.trans (by norm_num)
  have hstep1 : ∏ p ∈ S, (((p : ℚ) + 1) / (p - 1)) ≤
      (if 7 ∈ S then (4 / 3 : ℚ) else 1) * ∏ p ∈ S.erase 7, (((p : ℚ) + 1) / (p - 1)) := by
    by_cases h7 : 7 ∈ S
    · rw [if_pos h7, ← mul_prod_erase S _ h7]
      have : (((7 : ℕ) : ℚ) + 1) / ((7 : ℕ) - 1) = 4 / 3 := by norm_num
      rw [this]
    · rw [if_neg h7, erase_eq_of_notMem h7, one_mul]
  have hstep2 : ∏ p ∈ S.erase 7, (((p : ℚ) + 1) / (p - 1)) ≤
      (16 / 15 : ℚ) * ∏ p ∈ (S.erase 7).erase 31, (((p : ℚ) + 1) / (p - 1)) := by
    by_cases h31 : 31 ∈ S.erase 7
    · rw [← mul_prod_erase (S.erase 7) _ h31]
      have : (((31 : ℕ) : ℚ) + 1) / ((31 : ℕ) - 1) = 16 / 15 := by norm_num
      rw [this]
    · rw [erase_eq_of_notMem h31]
      have hnn : (0 : ℚ) ≤ ∏ p ∈ S.erase 7, (((p : ℚ) + 1) / (p - 1)) :=
        prod_nonneg fun p hp => by
          have : (3 : ℚ) < p := by exact_mod_cast (hS p (mem_of_mem_erase hp)).2.1
          exact div_nonneg (by linarith) (by linarith)
      nlinarith
  have hstep3 : ∏ p ∈ (S.erase 7).erase 31, (((p : ℚ) + 1) / (p - 1)) ≤
      (64 / 63 : ℚ) * ∏ p ∈ R, (((p : ℚ) + 1) / (p - 1)) := by
    by_cases h127 : 127 ∈ (S.erase 7).erase 31
    · rw [← mul_prod_erase ((S.erase 7).erase 31) _ h127]
      have : (((127 : ℕ) : ℚ) + 1) / ((127 : ℕ) - 1) = 64 / 63 := by norm_num
      rw [this]
    · change ∏ p ∈ (S.erase 7).erase 31, _ ≤ (64 / 63 : ℚ) * ∏ p ∈ ((S.erase 7).erase 31).erase 127, _
      rw [erase_eq_of_notMem h127]
      have hnn : (0 : ℚ) ≤ ∏ p ∈ (S.erase 7).erase 31, (((p : ℚ) + 1) / (p - 1)) :=
        prod_nonneg fun p hp => by
          have : (3 : ℚ) < p := by exact_mod_cast (hS p (mem_of_mem_erase (mem_of_mem_erase hp))).2.1
          exact div_nonneg (by linarith) (by linarith)
      nlinarith
  have h7pos : (0 : ℚ) ≤ if 7 ∈ S then (4 / 3 : ℚ) else 1 := by split_ifs <;> norm_num
  have h23 : ∏ p ∈ S.erase 7, (((p : ℚ) + 1) / (p - 1)) ≤ (16 / 15 : ℚ) * (64 / 63) * (2048 / 2047) := by
    have h3' := mul_le_mul_of_nonneg_left hR_le (by norm_num : (0 : ℚ) ≤ 64 / 63)
    have h2' := mul_le_mul_of_nonneg_left (hstep3.trans h3') (by norm_num : (0 : ℚ) ≤ 16 / 15)
    linarith [hstep2.trans h2']
  exact hstep1.trans (mul_le_mul_of_nonneg_left h23 h7pos)

private lemma l3_ge_47 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h5 : p ≠ 5) (h11 : p ≠ 11) (h17 : p ≠ 17) (h23 : p ≠ 23)
    (h3d : 3 ∣ p + 1) (hno : ∀ r, r.Prime → 3 < r → ¬ r ∣ p + 1) : 47 ≤ p := by
  by_contra hlt
  interval_cases p
  all_goals
    try omega
    try exact absurd hp (by decide)
    try exact absurd h3d (by decide)
    try exact absurd (by decide : 5 ∣ 29 + 1) (hno 5 (by decide) (by decide))
    try exact absurd (by decide : 7 ∣ 41 + 1) (hno 7 (by decide) (by decide))

private lemma child_ge_19 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h5 : 5 ∣ p + 1) : 19 ≤ p := by
  have h10 : 10 ∣ p + 1 := by
    have h2 : 2 ∣ p + 1 := by
      obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
      exact ⟨m + 1, by omega⟩
    exact (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2 h5
  obtain ⟨t, ht⟩ := h10
  rcases t with _ | _ | t
  · omega
  · have : p = 9 := by omega
    subst this; exact absurd hp (by decide)
  · omega

private lemma child_ge_43 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h11 : 11 ∣ p + 1) : 43 ≤ p := by
  have h22 : 22 ∣ p + 1 := by
    have h2 : 2 ∣ p + 1 := by
      obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
      exact ⟨m + 1, by omega⟩
    exact (by decide : Nat.Coprime 2 11).mul_dvd_of_dvd_of_dvd h2 h11
  obtain ⟨t, ht⟩ := h22
  rcases t with _ | _ | t
  · omega
  · have : p = 21 := by omega
    subst this; exact absurd hp (by decide)
  · omega

private lemma child_ge_67 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h17 : 17 ∣ p + 1) : 67 ≤ p := by
  have h34 : 34 ∣ p + 1 := by
    have h2 : 2 ∣ p + 1 := by
      obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
      exact ⟨m + 1, by omega⟩
    exact (by decide : Nat.Coprime 2 17).mul_dvd_of_dvd_of_dvd h2 h17
  obtain ⟨t, ht⟩ := h34
  rcases t with _ | _ | t
  · omega
  · have : p = 33 := by omega
    subst this; exact absurd hp (by decide)
  · omega

private lemma two_pow_of_only_two {n : ℕ} (hn : 0 < n)
    (h : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ n) : ∃ k : ℕ, n = 2 ^ k := by
  have hord : ordCompl[2] n = 1 := by
    by_contra hne
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne
    have hr2 : r ≠ 2 := fun h2 => Nat.not_dvd_ordCompl Nat.prime_two hn.ne' (h2 ▸ hrd)
    exact h r hrp hr2 (hrd.trans (Nat.ordCompl_dvd n 2))
  refine ⟨n.factorization 2, ?_⟩
  have hmul := Nat.ordProj_mul_ordCompl_eq_self n 2
  rw [hord, mul_one] at hmul
  exact hmul.symm

private lemma peel_product_bound {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h3 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 4)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    (h23 : 23 ∉ P) :
    (∏ p ∈ P, (((p : ℚ) + 1) / p)) ≤
      (if 7 ∈ P then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047)) *
      (if 5 ∈ P then (4 / 3 : ℚ) else 1) *
      (if 11 ∈ P then (8 / 7 : ℚ) else 1) *
      (if 17 ∈ P then (12 / 11 : ℚ) else 1) *
      (24 / 23 : ℚ) ^ (4 - (if 5 ∈ P then 1 else 0) - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0)) := by
  classical
  let A : Finset ℕ := P.filter (fun p => p = 5 ∨ p = 11 ∨ p = 17)
  let T : Finset ℕ := P \ A
  have hAP : A ⊆ P := filter_subset _ _
  have hTP : T ⊆ P := sdiff_subset
  have hsplitPT : (∏ p ∈ T, (((p : ℚ) + 1) / p)) * (∏ a ∈ A, (((a : ℚ) + 1) / a)) =
      ∏ p ∈ P, (((p : ℚ) + 1) / p) := prod_sdiff hAP
  have huniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r ∣ p + 1 → r ∣ q + 1 → p = q := fun r hr p hp q hq =>
    (label_facts hlab (hP r (hTP hr)).1 (hP r (hTP hr)).2).2 p (hTP hp) q (hTP hq)
  have hT_le := graham_leaf_bound T (fun p hp => hP p (hTP hp)) huniq
  let L := T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1)
  let N := L.filter (fun p => ∃ a ∈ A, a ∣ p + 1)
  let R := L \ N
  let M := R.filter (fun p => ¬ 3 ∣ p + 1)
  let L3 := R.filter (fun p => 3 ∣ p + 1)
  have hL_split : (∏ p ∈ L, (((p : ℚ) + 1) / (p - 1))) =
      (∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))) *
      (∏ p ∈ M, (((p : ℚ) + 1) / (p - 1))) *
      (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1))) := by
    have h1 : (∏ p ∈ R, (((p : ℚ) + 1) / (p - 1))) * (∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))) =
        ∏ p ∈ L, (((p : ℚ) + 1) / (p - 1)) := prod_sdiff (filter_subset _ _)
    have h2 : (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1))) * (∏ p ∈ M, (((p : ℚ) + 1) / (p - 1))) =
        ∏ p ∈ R, (((p : ℚ) + 1) / (p - 1)) := prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p + 1) _
    rw [← h1, ← h2]
    ring
  -- Bound on N: inject each p ∈ N to a chosen a ∈ A dividing p + 1.
  let boundA : ℕ → ℚ := fun a => if a = 5 then 10 / 9 else if a = 11 then 22 / 21 else 34 / 33
  have hchoice : ∀ p, ∃ a, p ∈ N → a ∈ A ∧ a ∣ p + 1 := by
    intro p
    by_cases h : p ∈ N
    · obtain ⟨a, haA, had⟩ := (mem_filter.mp h).2
      exact ⟨a, fun _ => ⟨haA, had⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose g hg using hchoice
  have hginj : Set.InjOn g (N : Set ℕ) := by
    intro p hp q hq heq
    have haA := (hg p hp).1
    have hpT : p ∈ T := (mem_filter.mp (mem_filter.mp hp).1).1
    have hqT : q ∈ T := (mem_filter.mp (mem_filter.mp hq).1).1
    exact (label_facts hlab (hP _ (hAP haA)).1 (hP _ (hAP haA)).2).2 p (hTP hpT) q (hTP hqT)
      (hg p hp).2 (heq ▸ (hg q hq).2)
  have hgimg : N.image g ⊆ A := by
    intro a ha
    obtain ⟨p, hpN, rfl⟩ := mem_image.mp ha
    exact (hg p hpN).1
  have hN_le : (∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))) ≤ ∏ a ∈ A, boundA a := by
    have hterm : ∀ p ∈ N, (((p : ℚ) + 1) / (p - 1)) ≤ boundA (g p) := by
      intro p hpN
      have hpP : p ∈ P := hTP (mem_filter.mp (mem_filter.mp hpN).1).1
      have haA := (hg p hpN).1
      have had := (hg p hpN).2
      have ha_cases := (mem_filter.mp haA).2
      rcases ha_cases with h5 | h11 | h17
      · rw [h5] at had ⊢
        simp only [boundA, ite_true]
        have h19 := child_ge_19 (hP p hpP).1 (hP p hpP).2 had
        exact (B_anti (by decide) h19).trans (by norm_num)
      · rw [h11] at had ⊢
        simp only [boundA, show (11 : ℕ) ≠ 5 by decide, ite_false, ite_true]
        have h43 := child_ge_43 (hP p hpP).1 (hP p hpP).2 had
        exact (B_anti (by decide) h43).trans (by norm_num)
      · rw [h17] at had ⊢
        simp only [boundA, show (17 : ℕ) ≠ 5 by decide, show (17 : ℕ) ≠ 11 by decide, ite_false]
        have h67 := child_ge_67 (hP p hpP).1 (hP p hpP).2 had
        exact (B_anti (by decide) h67).trans (by norm_num)
    have hN0 : ∀ p ∈ N, (0 : ℚ) ≤ (((p : ℚ) + 1) / (p - 1)) := fun p hpN => by
      have hp3 : (3 : ℚ) < p := by exact_mod_cast (hP p (hTP (mem_filter.mp (mem_filter.mp hpN).1).1)).2
      exact div_nonneg (by linarith) (by linarith)
    have hB1 : ∀ a ∈ A, (1 : ℚ) ≤ boundA a := fun a _ => by
      dsimp only [boundA]; split_ifs <;> norm_num
    calc ∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))
        ≤ ∏ p ∈ N, boundA (g p) := prod_le_prod hN0 hterm
      _ = ∏ a ∈ N.image g, boundA a := (prod_image fun x hx y hy h => hginj hx hy h).symm
      _ ≤ ∏ a ∈ A, boundA a := by
          rw [← prod_sdiff hgimg]
          have h1 : (1 : ℚ) ≤ ∏ a ∈ A \ N.image g, boundA a :=
            one_le_prod fun a ha => hB1 a (sdiff_subset ha)
          have h0 : (0 : ℚ) ≤ ∏ a ∈ N.image g, boundA a :=
            prod_nonneg fun a ha => le_trans zero_le_one (hB1 a (hgimg ha))
          nlinarith
  -- Combine A and boundA over {5, 11, 17}.
  have hA_comb : (∏ a ∈ A, (((a : ℚ) + 1) / a)) * (∏ a ∈ A, boundA a) =
      (if 5 ∈ P then (4 / 3 : ℚ) else 1) *
      (if 11 ∈ P then (8 / 7 : ℚ) else 1) *
      (if 17 ∈ P then (12 / 11 : ℚ) else 1) := by
    rw [← prod_mul_distrib]
    have hA_eq : A = ({5, 11, 17} : Finset ℕ).filter (fun p => p ∈ P) := by
      ext x; simp [A, and_comm]
    rw [hA_eq, prod_filter]
    simp only [prod_insert (by decide : (5 : ℕ) ∉ ({11, 17} : Finset ℕ)),
      prod_insert (by decide : (11 : ℕ) ∉ ({17} : Finset ℕ)), prod_singleton, boundA]
    norm_num
  -- Every p ∈ R has no prime divisor r > 3 of p + 1!
  have hR_no : ∀ p ∈ R, ∀ r : ℕ, r.Prime → 3 < r → ¬ r ∣ p + 1 := by
    intro p hpR r hrp hr3 hrd
    obtain ⟨hpL, hpnotN⟩ := mem_sdiff.mp hpR
    obtain ⟨hpT, hpnoT⟩ := mem_filter.mp hpL
    have hrP : r ∈ P := (label_facts hlab hrp hr3).1 p (hTP hpT) hrd
    by_cases hrA : r ∈ A
    · exact hpnotN (mem_filter.mpr ⟨hpL, r, hrA, hrd⟩)
    · exact hpnoT r (mem_sdiff.mpr ⟨hrP, hrA⟩) hrd
  -- Bound on M: Mersenne primes.
  have hM_spec : ∀ p ∈ M, p.Prime ∧ 3 < p ∧ ∃ k : ℕ, p + 1 = 2 ^ k := by
    intro p hpM
    obtain ⟨hpR, hno3⟩ := mem_filter.mp hpM
    have hpP : p ∈ P := hTP (mem_filter.mp (mem_sdiff.mp hpR).1).1
    refine ⟨(hP p hpP).1, (hP p hpP).2, two_pow_of_only_two (by omega) fun r hrp hr2 hrd => ?_⟩
    by_cases hr3 : r = 3
    · exact hno3 (hr3 ▸ hrd)
    · have := hrp.two_le
      exact hR_no p hpR r hrp (by omega) hrd
  have hM_le : (∏ p ∈ M, (((p : ℚ) + 1) / (p - 1))) ≤
      (if 7 ∈ P then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047)) := by
    have hm := mersenne_set_bound M hM_spec
    have h7imp : 7 ∈ M → 7 ∈ P := fun h => hTP (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1
    have hc : (if 7 ∈ M then (4 / 3 : ℚ) else 1) ≤ if 7 ∈ P then (4 / 3 : ℚ) else 1 := by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h7imp h1) h2
      · norm_num
      · exact le_rfl
    exact hm.trans (mul_le_mul_of_nonneg_right hc (by norm_num))
  -- Bound on L3: every p ∈ L3 satisfies 47 ≤ p, and L3.card ≤ remaining 3-budget.
  have hL3_47 : ∀ p ∈ L3, 47 ≤ p := by
    intro p hpL3
    obtain ⟨hpR, h3d⟩ := mem_filter.mp hpL3
    have hpT : p ∈ T := (mem_filter.mp (mem_sdiff.mp hpR).1).1
    have hpP : p ∈ P := hTP hpT
    have hpnotA : p ∉ A := (mem_sdiff.mp hpT).2
    have h5 : p ≠ 5 := fun h => hpnotA (mem_filter.mpr ⟨hpP, Or.inl h⟩)
    have h11 : p ≠ 11 := fun h => hpnotA (mem_filter.mpr ⟨hpP, Or.inr (Or.inl h)⟩)
    have h17 : p ≠ 17 := fun h => hpnotA (mem_filter.mpr ⟨hpP, Or.inr (Or.inr h)⟩)
    have h23' : p ≠ 23 := fun h => h23 (h ▸ hpP)
    exact l3_ge_47 (hP p hpP).1 (hP p hpP).2 h5 h11 h17 h23' h3d (hR_no p hpR)
  have hA_v3 : ∑ a ∈ A, (a + 1).factorization 3 =
      (if 5 ∈ P then 1 else 0) + (if 11 ∈ P then 1 else 0) + (if 17 ∈ P then 2 else 0) := by
    have hA_eq : A = ({5, 11, 17} : Finset ℕ).filter (fun p => p ∈ P) := by
      ext x; simp [A, and_comm]
    rw [hA_eq, sum_filter]
    simp only [sum_insert (by decide : (5 : ℕ) ∉ ({11, 17} : Finset ℕ)),
      sum_insert (by decide : (11 : ℕ) ∉ ({17} : Finset ℕ)), sum_singleton]
    have e5 : (5 + 1 : ℕ).factorization 3 = 1 := by
      rw [show (5 + 1 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization]
      simp
    have e11 : (11 + 1 : ℕ).factorization 3 = 1 := by
      rw [show (11 + 1 : ℕ) = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Nat.prime_three.factorization]
      simp
    have e17 : (17 + 1 : ℕ).factorization 3 = 2 := by
      rw [show (17 + 1 : ℕ) = 2 * 3 ^ 2 by decide, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization_pow]
      simp
    rw [e5, e11, e17]
    omega
  have hL3_card : L3.card ≤ 4 - (if 5 ∈ P then 1 else 0) - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0) := by
    have hL3_sub : L3 ⊆ T := fun p hp => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1
    have hdisj : Disjoint L3 A := disjoint_left.mpr fun p hp => (mem_sdiff.mp (hL3_sub hp)).2
    have hsubP : L3 ∪ A ⊆ P := union_subset (hL3_sub.trans hTP) hAP
    have hsum := (sum_le_sum_of_subset_of_nonneg (f := fun p => (p + 1).factorization 3) hsubP
      (fun _ _ _ => Nat.zero_le _)).trans h3
    rw [sum_union hdisj, hA_v3] at hsum
    have hcard_le : L3.card ≤ ∑ p ∈ L3, (p + 1).factorization 3 := by
      calc L3.card = ∑ _p ∈ L3, 1 := by simp
        _ ≤ ∑ p ∈ L3, (p + 1).factorization 3 :=
            sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2
    omega
  have hL3_le : (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1))) ≤
      (24 / 23 : ℚ) ^ (4 - (if 5 ∈ P then 1 else 0) - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0)) := by
    have h1 : (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1))) ≤ ∏ _p ∈ L3, (24 / 23 : ℚ) := by
      refine prod_le_prod (fun p hp => by
        have : (47 : ℚ) ≤ p := by exact_mod_cast hL3_47 p hp
        exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
      exact (B_anti (by decide) (hL3_47 p hp)).trans (by norm_num)
    rw [prod_const] at h1
    exact h1.trans (pow_le_pow_right₀ (by norm_num) hL3_card)
  -- Assemble all four factors.
  have hA0 : (0 : ℚ) ≤ ∏ a ∈ A, (((a : ℚ) + 1) / a) := prod_nonneg fun a ha => by
    have : (3 : ℚ) < a := by exact_mod_cast (hP a (hAP ha)).2
    exact div_nonneg (by linarith) (by linarith)
  have hN0 : (0 : ℚ) ≤ ∏ p ∈ N, (((p : ℚ) + 1) / (p - 1)) := prod_nonneg fun p hp => by
    have : (3 : ℚ) < p := by exact_mod_cast (hP p (hTP (mem_filter.mp (mem_filter.mp hp).1).1)).2
    exact div_nonneg (by linarith) (by linarith)
  have hM0 : (0 : ℚ) ≤ ∏ p ∈ M, (((p : ℚ) + 1) / (p - 1)) := prod_nonneg fun p hp => by
    have : (3 : ℚ) < p := by exact_mod_cast (hP p (hTP (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).1)).2
    exact div_nonneg (by linarith) (by linarith)
  have hL30 : (0 : ℚ) ≤ ∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1)) := prod_nonneg fun p hp => by
    have : (47 : ℚ) ≤ p := by exact_mod_cast hL3_47 p hp
    exact div_nonneg (by linarith) (by linarith)
  have hN_bound0 : (0 : ℚ) ≤ ∏ a ∈ A, boundA a := prod_nonneg fun a _ => by
    dsimp only [boundA]; split_ifs <;> norm_num
  have hM_bound0 : (0 : ℚ) ≤ (if 7 ∈ P then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047)) := by
    split_ifs <;> norm_num
  rw [← hsplitPT]
  calc (∏ p ∈ T, (((p : ℚ) + 1) / p)) * (∏ a ∈ A, (((a : ℚ) + 1) / a))
      ≤ (∏ p ∈ L, (((p : ℚ) + 1) / (p - 1))) * (∏ a ∈ A, (((a : ℚ) + 1) / a)) :=
        mul_le_mul_of_nonneg_right hT_le hA0
    _ = ((∏ p ∈ N, (((p : ℚ) + 1) / (p - 1))) * (∏ p ∈ M, (((p : ℚ) + 1) / (p - 1))) *
          (∏ p ∈ L3, (((p : ℚ) + 1) / (p - 1)))) * (∏ a ∈ A, (((a : ℚ) + 1) / a)) := by
        rw [hL_split]
    _ ≤ ((∏ a ∈ A, boundA a) *
          ((if 7 ∈ P then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047))) *
          (24 / 23 : ℚ) ^ (4 - (if 5 ∈ P then 1 else 0) - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0))) *
          (∏ a ∈ A, (((a : ℚ) + 1) / a)) := by
        refine mul_le_mul_of_nonneg_right ?_ hA0
        exact mul_le_mul (mul_le_mul hN_le hM_le hM0 hN_bound0) hL3_le hL30 (mul_nonneg hN_bound0 hM_bound0)
    _ = (if 7 ∈ P then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047)) *
          ((∏ a ∈ A, (((a : ℚ) + 1) / a)) * (∏ a ∈ A, boundA a)) *
          (24 / 23 : ℚ) ^ (4 - (if 5 ∈ P then 1 else 0) - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0)) := by
        ring
    _ = (if 7 ∈ P then (4 / 3 : ℚ) else 1) * ((16 / 15 : ℚ) * (64 / 63) * (2048 / 2047)) *
          (if 5 ∈ P then (4 / 3 : ℚ) else 1) *
          (if 11 ∈ P then (8 / 7 : ℚ) else 1) *
          (if 17 ∈ P then (12 / 11 : ℚ) else 1) *
          (24 / 23 : ℚ) ^ (4 - (if 5 ∈ P then 1 else 0) - (if 11 ∈ P then 1 else 0) - (if 17 ∈ P then 2 else 0)) := by
        rw [hA_comb]; ring

private lemma gap_of_prod_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hprod : (∏ p ∈ P, (((p : ℚ) + 1) / p)) ≤ 189 / 100) :
    (2 ^ 128 + 1) * (128 * ∏ p ∈ P, (p + 1)) < 2 ^ 128 * (243 * ∏ p ∈ P, p) := by
  have hPpos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := prod_pos fun p hp => by
    have : (3 : ℚ) < p := by exact_mod_cast (hP p hp).2
    linarith
  have hdiv : ((∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ)) ≤ 189 / 100 := by
    rwa [← prod_div_distrib]
  have hq : (∏ p ∈ P, ((p : ℚ) + 1)) ≤ (189 / 100 : ℚ) * ∏ p ∈ P, (p : ℚ) :=
    (div_le_iff₀ hPpos).mp hdiv
  have hstrict : ((2 : ℚ) ^ 128 + 1) * (128 * ∏ p ∈ P, ((p : ℚ) + 1)) <
      (2 : ℚ) ^ 128 * (243 * ∏ p ∈ P, (p : ℚ)) := by
    have hcoeff : ((2 : ℚ) ^ 128 + 1) * 128 * (189 / 100) < (2 : ℚ) ^ 128 * 243 := by norm_num
    nlinarith
  exact_mod_cast (show (((2 ^ 128 + 1) * (128 * ∏ p ∈ P, (p + 1)) : ℕ) : ℚ) <
      ((2 ^ 128 * (243 * ∏ p ∈ P, p) : ℕ) : ℚ) by push_cast; norm_num at hstrict ⊢; exact hstrict)

private lemma close_no_five_or_no_seven {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (h3 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 4)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    (h23 : 23 ∉ P) (hmiss : 5 ∉ P ∨ 7 ∉ P) :
    (2 ^ 128 + 1) * (128 * ∏ p ∈ P, (p + 1)) < 2 ^ 128 * (243 * ∏ p ∈ P, p) := by
  apply gap_of_prod_le hP
  have hb := peel_product_bound hP h3 hlab h23
  rcases hmiss with h5 | h7
  · refine hb.trans ?_
    by_cases h7' : 7 ∈ P <;> by_cases h11 : 11 ∈ P <;> by_cases h17 : 17 ∈ P <;>
      simp only [h5, h7', h11, h17, ite_true, ite_false] <;> norm_num
  · refine hb.trans ?_
    by_cases h5' : 5 ∈ P <;> by_cases h11 : 11 ∈ P <;> by_cases h17 : 17 ∈ P <;>
      simp only [h7, h5', h11, h17, ite_true, ite_false] <;> norm_num


end

section

private lemma two_pow_pos : ∀ n : ℕ, 0 < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      rw [pow_succ']
      have := two_pow_pos n
      omega

private lemma three_pow_pos : ∀ n : ℕ, 0 < 3 ^ n
  | 0 => by decide
  | n + 1 => by
      rw [pow_succ']
      have := three_pow_pos n
      omega

private lemma two_pow_add : ∀ a b : ℕ, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | _, 0 => by simp
  | a, b + 1 => by
      change 2 ^ ((a + b) + 1) = 2 ^ a * 2 ^ (b + 1)
      rw [pow_succ', pow_succ', two_pow_add a b]
      ring

private lemma three_pow_add : ∀ a b : ℕ, 3 ^ (a + b) = 3 ^ a * 3 ^ b
  | _, 0 => by simp
  | a, b + 1 => by
      change 3 ^ ((a + b) + 1) = 3 ^ a * 3 ^ (b + 1)
      rw [pow_succ', pow_succ', three_pow_add a b]
      ring

private lemma mem_of_prime_dvd_succ {P : Finset ℕ}
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    {r p : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hp : p ∈ P) (hd : r ∣ p + 1) : r ∈ P := by
  have hb := hlab r hr3
  by_contra hn
  rw [if_neg hn] at hb
  have hle := single_le_sum (f := fun t : ℕ => (t + 1).factorization r)
    (fun _ _ => Nat.zero_le _) hp
  have hpos := hr.factorization_pos_of_dvd (by omega) hd
  omega

private lemma notMem_of_dvd_succ {P : Finset ℕ}
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    {r p : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hnr : r ∉ P) (hd : r ∣ p + 1) : p ∉ P :=
  fun hp => hnr (mem_of_prime_dvd_succ hlab hr hr3 hp hd)

private lemma factorization_prod_pos {S : Finset ℕ} (f : ℕ → ℕ) (r : ℕ) :
    (∀ x ∈ S, 0 < f x) →
    (∏ x ∈ S, f x).factorization r = ∑ x ∈ S, (f x).factorization r := by
  refine Finset.induction_on S ?_ ?_
  · intro _; simp
  · intro a s ha ih hf
    have ha0 : f a ≠ 0 := (hf a (by simp)).ne'
    have hs : ∀ x ∈ s, 0 < f x := fun x hx => hf x (by simp [hx])
    have hsp : (∏ x ∈ s, f x) ≠ 0 := (prod_pos hs).ne'
    rw [prod_insert ha, sum_insert ha, Nat.factorization_mul ha0 hsp, Finsupp.add_apply, ih hs]

private lemma sum_ite_eq_one (S : Finset ℕ) (q : ℕ) :
    (∑ x ∈ S, if x = q then 1 else 0) = if q ∈ S then 1 else 0 := by
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro a s ha ih
    rw [sum_insert ha, ih]
    by_cases h1 : a = q
    · subst h1
      simp [ha]
    · have hmem : (q ∈ insert a s) ↔ q ∈ s := by simp [Ne.symm h1]
      simp [h1, hmem]

private lemma factorization_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  have hpos : ∀ p ∈ S, 0 < p := fun p hp => by
    have := (hS p hp).two_le
    omega
  rw [factorization_prod_pos (fun p => p) q hpos]
  have hcongr : (∑ p ∈ S, p.factorization q) = ∑ p ∈ S, if p = q then 1 else 0 := by
    refine sum_congr rfl fun p hp => ?_
    rw [(hS p hp).factorization]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  rw [hcongr, sum_ite_eq_one]

private lemma dvd_of_factorization_pos {n p : ℕ} (hpos : 0 < n.factorization p) : p ∣ n :=
  Nat.dvd_of_factorization_pos hpos.ne'

private lemma prod_succ_cancellation {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) :
    let A := ∑ p ∈ P, (p + 1).factorization 2
    let B := ∑ p ∈ P, (p + 1).factorization 3
    let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
    (∏ p ∈ P, (p + 1)) = 2 ^ A * 3 ^ B * ∏ r ∈ P \ leaf, r := by
  dsimp only
  let A := ∑ p ∈ P, (p + 1).factorization 2
  let B := ∑ p ∈ P, (p + 1).factorization 3
  let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
  let used := P \ leaf
  have husedP : ∀ r ∈ used, r.Prime ∧ 3 < r := fun r hr => hP r (sdiff_subset hr)
  have hXpos : 0 < ∏ p ∈ P, (p + 1) := prod_pos fun _ _ => by omega
  have hUpos : 0 < ∏ r ∈ used, r := prod_pos fun r hr => by
    have := (husedP r hr).2; omega
  have h2pos : 0 < 2 ^ A := by positivity
  have h3pos : 0 < 3 ^ B := by positivity
  have h23pos : 0 < 2 ^ A * 3 ^ B := Nat.mul_pos h2pos h3pos
  have hYpos : 0 < 2 ^ A * 3 ^ B * ∏ r ∈ used, r := Nat.mul_pos h23pos hUpos
  suffices hfac : ∀ q : ℕ, q.Prime → (∏ p ∈ P, (p + 1)).factorization q =
      (2 ^ A * 3 ^ B * ∏ r ∈ used, r).factorization q by
    exact Nat.dvd_antisymm
      ((Nat.factorization_prime_le_iff_dvd hXpos.ne' hYpos.ne').mp fun q hq => (hfac q hq).le)
      ((Nat.factorization_prime_le_iff_dvd hYpos.ne' hXpos.ne').mp fun q hq => (hfac q hq).ge)
  intro q hq
  rw [factorization_prod_pos (fun p => p + 1) q (fun _ _ => by omega),
    Nat.factorization_mul h23pos.ne' hUpos.ne',
    Nat.factorization_mul h2pos.ne' h3pos.ne',
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    factorization_prod_primes (fun r hr => (husedP r hr).1) q]
  have hq2_ge : 2 ≤ q := hq.two_le
  by_cases hq2 : q = 2
  · subst hq2
    have h2not : 2 ∉ used := fun h => by have := (husedP 2 h).2; omega
    have hs2 : (Finsupp.single 2 A) 2 = A := by simp
    have hs3 : (Finsupp.single 3 B) 2 = 0 := by simp
    rw [hs2, hs3, if_neg h2not]
    dsimp only [A]
    omega
  · by_cases hq3 : q = 3
    · subst hq3
      have h3not : 3 ∉ used := fun h => by have := (husedP 3 h).2; omega
      have hs2 : (Finsupp.single 2 A) 3 = 0 := by simp
      have hs3 : (Finsupp.single 3 B) 3 = B := by simp
      rw [hs2, hs3, if_neg h3not]
      dsimp only [B]
      omega
    · have hq_gt3 : 3 < q := by omega
      have hs2 : (Finsupp.single 2 A) q = 0 := by simp [hq2]
      have hs3 : (Finsupp.single 3 B) q = 0 := by simp [hq3]
      rw [hs2, hs3, zero_add, zero_add]
      have hb := hlab q hq_gt3
      by_cases hqu : q ∈ used
      · obtain ⟨hqP, hqnotL⟩ := mem_sdiff.mp hqu
        rw [if_pos hqu]
        rw [if_pos hqP] at hb
        have hnall : ¬ ∀ p ∈ P, ¬ q ∣ p + 1 := fun hall =>
          hqnotL (mem_filter.mpr ⟨hqP, hall⟩)
        push Not at hnall
        obtain ⟨p, hpP, hqd⟩ := hnall
        have hle := single_le_sum (f := fun t : ℕ => (t + 1).factorization q)
          (fun _ _ => Nat.zero_le _) hpP
        have hpos := hq.factorization_pos_of_dvd (by omega) hqd
        omega
      · rw [if_neg hqu]
        by_cases hqP : q ∈ P
        · have hqL : q ∈ leaf := by
            by_contra hnl
            exact hqu (mem_sdiff.mpr ⟨hqP, hnl⟩)
          have hall := (mem_filter.mp hqL).2
          have hzero : ∀ p ∈ P, (p + 1).factorization q = 0 := by
            intro p hpP
            by_contra hnz
            exact hall p hpP (dvd_of_factorization_pos (by omega))
          exact sum_eq_zero hzero
        · rw [if_neg hqP] at hb
          exact Nat.le_zero.mp hb

private lemma cancel_SK_and_gap {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hB4 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 4)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) :
    let A := ∑ p ∈ P, (p + 1).factorization 2
    let B := ∑ p ∈ P, (p + 1).factorization 3
    let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
    let M := 3 ^ (5 - B) * ∏ q ∈ leaf, q
    let D := M - 2 ^ (A + 7)
    let S := 128 * ∏ p ∈ P, (p + 1)
    let K := 243 * ∏ p ∈ P, p
    (S < K → 2 ^ (A + 7) < M ∧ 1 ≤ D ∧ M = 2 ^ (A + 7) + D) ∧
    (S < K → 2 ^ (A + 7) < 2 ^ 128 * D → (2 ^ 128 + 1) * S < 2 ^ 128 * K) := by
  dsimp only
  let A := ∑ p ∈ P, (p + 1).factorization 2
  let B := ∑ p ∈ P, (p + 1).factorization 3
  let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
  let used := P \ leaf
  let C := 3 ^ B * ∏ r ∈ used, r
  let M := 3 ^ (5 - B) * ∏ q ∈ leaf, q
  let D := M - 2 ^ (A + 7)
  have hcan : (∏ p ∈ P, (p + 1)) = 2 ^ A * 3 ^ B * ∏ r ∈ used, r :=
    prod_succ_cancellation hP hlab
  have hsplitP : (∏ r ∈ used, r) * (∏ q ∈ leaf, q) = ∏ p ∈ P, p :=
    prod_sdiff (filter_subset _ P)
  have h128 : 128 * 2 ^ A = 2 ^ (A + 7) := by
    rw [two_pow_add A 7, show (2 : ℕ) ^ 7 = 128 by decide]
    ring
  have h243 : 3 ^ (5 - B) * 3 ^ B = 243 := by
    have hB : B ≤ 4 := hB4
    interval_cases B <;> norm_num
  have hS_eq : 128 * (∏ p ∈ P, (p + 1)) = 2 ^ (A + 7) * C := by
    dsimp only [C]
    rw [hcan]
    calc 128 * (2 ^ A * 3 ^ B * ∏ r ∈ used, r)
        = (128 * 2 ^ A) * (3 ^ B * ∏ r ∈ used, r) := by ring
      _ = 2 ^ (A + 7) * (3 ^ B * ∏ r ∈ used, r) := by rw [h128]
  have hK_eq : 243 * (∏ p ∈ P, p) = M * C := by
    dsimp only [M, C]
    rw [← hsplitP, ← h243]
    ring
  have hC_pos : 0 < C := by
    refine Nat.mul_pos (three_pow_pos B) (prod_pos fun r hr => ?_)
    have := (hP r (sdiff_subset hr)).2
    omega
  refine ⟨?_, ?_⟩
  · intro hSK
    rw [hS_eq, hK_eq] at hSK
    have hlt := Nat.lt_of_mul_lt_mul_right hSK
    change 2 ^ (A + 7) < M ∧ 1 ≤ D ∧ M = 2 ^ (A + 7) + D
    dsimp only [D]
    exact ⟨hlt, by omega, by omega⟩
  · intro hSK hgap
    rw [hS_eq, hK_eq] at hSK ⊢
    change 2 ^ (A + 7) < 2 ^ 128 * D at hgap
    have hlt := Nat.lt_of_mul_lt_mul_right hSK
    have hM_eq : M = 2 ^ (A + 7) + D := by
      dsimp only [D]
      omega
    have hsmall : (2 ^ 128 + 1) * 2 ^ (A + 7) < 2 ^ 128 * M := by
      rw [Nat.add_mul, one_mul, hM_eq, Nat.mul_add]
      exact Nat.add_lt_add_left hgap _
    simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right hsmall hC_pos

private lemma two_le_v3_sum {P : Finset ℕ} (h5 : 5 ∈ P) (h11 : 11 ∈ P) :
    2 ≤ ∑ p ∈ P, (p + 1).factorization 3 := by
  have hsub : ({5, 11} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun t : ℕ => (t + 1).factorization 3) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair (by decide : (5 : ℕ) ≠ 11)] at hle
  have e5 : (5 + 1 : ℕ).factorization 3 = 1 := by
    rw [show (5 + 1 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  have e11 : (11 + 1 : ℕ).factorization 3 = 1 := by
    rw [show (11 + 1 : ℕ) = 2 ^ 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Nat.prime_three.factorization]
    simp
  omega

private lemma seven_notMem_leaf {P : Finset ℕ} (h13 : 13 ∈ P) :
    7 ∉ P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1) := by
  intro hmem
  exact (mem_filter.mp hmem).2 13 h13 (by decide)

private lemma not_dvd_M_of_notMem_leaf {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p) (B : ℕ)
    {r : ℕ} (hr : r.Prime) (hr3 : r ≠ 3)
    (hnf : r ∉ P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)) :
    ¬ r ∣ 3 ^ (5 - B) * ∏ q ∈ P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1), q := by
  let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
  have hleafP : ∀ q ∈ leaf, q.Prime := fun q hq => (hP q (mem_filter.mp hq).1).1
  have hleaf_pos : 0 < ∏ q ∈ leaf, q := prod_pos fun q hq => by
    have := (hleafP q hq).two_le; omega
  have h3_pos : 0 < 3 ^ (5 - B) := three_pow_pos (5 - B)
  intro hdvd
  have hpos : 0 < (3 ^ (5 - B) * ∏ q ∈ leaf, q).factorization r :=
    hr.factorization_pos_of_dvd (Nat.mul_pos h3_pos hleaf_pos).ne' hdvd
  rw [Nat.factorization_mul h3_pos.ne' hleaf_pos.ne', Finsupp.add_apply,
    Nat.prime_three.factorization_pow, factorization_prod_primes hleafP r,
    if_neg hnf] at hpos
  have h3r : (Finsupp.single 3 (5 - B)) r = 0 := by simp [hr3, Ne.symm hr3]
  omega

private lemma not_three_pow_succ_dvd_M {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p) {B : ℕ} (hB : B ≤ 4) :
    ¬ 3 ^ (6 - B) ∣ 3 ^ (5 - B) * ∏ q ∈ P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1), q := by
  let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
  have hleafP : ∀ q ∈ leaf, q.Prime := fun q hq => (hP q (mem_filter.mp hq).1).1
  have h3not : 3 ∉ leaf := fun h3m => by
    have := (hP 3 (mem_filter.mp h3m).1).2; omega
  have hleaf_pos : 0 < ∏ q ∈ leaf, q := prod_pos fun q hq => by
    have := (hleafP q hq).two_le; omega
  have h3_pos : 0 < 3 ^ (5 - B) := three_pow_pos (5 - B)
  rintro ⟨t, ht⟩
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at ht
    exact (Nat.mul_pos h3_pos hleaf_pos).ne' ht
  have h36 : 3 ^ (6 - B) ≠ 0 := (three_pow_pos (6 - B)).ne'
  have hf := congr_arg (fun n : ℕ => n.factorization 3) ht
  rw [Nat.factorization_mul h3_pos.ne' hleaf_pos.ne',
    Nat.factorization_mul h36 ht0,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_three.factorization_pow, Nat.prime_three.factorization_pow,
    factorization_prod_primes hleafP 3, if_neg h3not] at hf
  simp at hf
  omega

private lemma small_A_bands_elim {A B D : ℕ}
    (hB2 : 2 ≤ B) (hB4 : B ≤ 4)
    (hD1 : 1 ≤ D) (hodd : D % 2 = 1)
    (hdvd3 : 3 ^ (5 - B) ∣ 2 ^ (A + 7) + D)
    (hndvd3 : ¬ 3 ^ (6 - B) ∣ 2 ^ (A + 7) + D)
    (hfail : ¬ 2 ^ (A + 7) < 2 ^ 128 * D) :
    (B = 2 ∧ 126 ≤ A ∧ A ≠ 127) ∨
    (B = 3 ∧ ((A = 122 ∧ D = 1) ∨ 126 ≤ A)) ∨
    (B = 4 ∧ 124 ≤ A) := by
  have hA121 : 121 ≤ A := by
    by_contra hlt
    have hle : 2 ^ (A + 7) ≤ 2 ^ 127 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hpow : (2 : ℕ) ^ 127 < 2 ^ 128 := by norm_num
    have hmul : (2 : ℕ) ^ 128 ≤ 2 ^ 128 * D := by nlinarith
    exact hfail (by omega)
  have hD_ub : D ≤ 2 ^ (A - 121) := by
    have hexp : A + 7 = 128 + (A - 121) := by omega
    have hsplit : 2 ^ (A + 7) = 2 ^ 128 * 2 ^ (A - 121) := by
      rw [hexp, two_pow_add 128 (A - 121)]
    have h2pos : (0 : ℕ) < 2 ^ 128 := by norm_num
    have hge : 2 ^ 128 * D ≤ 2 ^ (A + 7) := by omega
    rw [hsplit] at hge
    nlinarith
  obtain ⟨q, hq⟩ : ∃ q : ℕ, 2 ^ 128 = 81 * q + 31 := ⟨2 ^ 128 / 81, by norm_num⟩
  interval_cases B
  · change 27 ∣ 2 ^ (A + 7) + D at hdvd3
    change ¬ 81 ∣ 2 ^ (A + 7) + D at hndvd3
    obtain ⟨t, ht⟩ := hdvd3
    refine Or.inl ⟨rfl, ?_, ?_⟩
    · by_contra hlt
      interval_cases A
      · change 2 ^ 128 + D = 27 * t at ht
        change D ≤ 1 at hD_ub
        rw [hq] at ht
        omega
      · change 2 ^ (128 + 1) + D = 27 * t at ht
        change D ≤ 2 at hD_ub
        rw [two_pow_add 128 1, hq, show (2 : ℕ) ^ 1 = 2 by decide] at ht
        omega
      · change 2 ^ (128 + 2) + D = 27 * t at ht
        change D ≤ 4 at hD_ub
        rw [two_pow_add 128 2, hq, show (2 : ℕ) ^ 2 = 4 by decide] at ht
        omega
      · change 2 ^ (128 + 3) + D = 27 * t at ht
        change D ≤ 8 at hD_ub
        rw [two_pow_add 128 3, hq, show (2 : ℕ) ^ 3 = 8 by decide] at ht
        omega
      · change 2 ^ (128 + 4) + D = 27 * t at ht
        change D ≤ 16 at hD_ub
        rw [two_pow_add 128 4, hq, show (2 : ℕ) ^ 4 = 16 by decide] at ht
        omega
    · rintro rfl
      change 2 ^ (128 + 6) + D = 27 * t at ht
      change ¬ 81 ∣ 2 ^ (128 + 6) + D at hndvd3
      change D ≤ 64 at hD_ub
      rw [two_pow_add 128 6, hq, show (2 : ℕ) ^ 6 = 64 by decide] at ht hndvd3
      exact hndvd3 ⟨64 * q + 25, by omega⟩
  · change 9 ∣ 2 ^ (A + 7) + D at hdvd3
    obtain ⟨t, ht⟩ := hdvd3
    by_cases h126 : 126 ≤ A
    · exact Or.inr (Or.inl ⟨rfl, Or.inr h126⟩)
    · refine Or.inr (Or.inl ⟨rfl, Or.inl ?_⟩)
      interval_cases A
      · change 2 ^ 128 + D = 9 * t at ht
        change D ≤ 1 at hD_ub
        rw [hq] at ht
        omega
      · change D ≤ 2 at hD_ub
        exact ⟨rfl, by omega⟩
      · change 2 ^ (128 + 2) + D = 9 * t at ht
        change D ≤ 4 at hD_ub
        rw [two_pow_add 128 2, hq, show (2 : ℕ) ^ 2 = 4 by decide] at ht
        omega
      · change 2 ^ (128 + 3) + D = 9 * t at ht
        change D ≤ 8 at hD_ub
        rw [two_pow_add 128 3, hq, show (2 : ℕ) ^ 3 = 8 by decide] at ht
        omega
      · change 2 ^ (128 + 4) + D = 9 * t at ht
        change D ≤ 16 at hD_ub
        rw [two_pow_add 128 4, hq, show (2 : ℕ) ^ 4 = 16 by decide] at ht
        omega
  · change 3 ∣ 2 ^ (A + 7) + D at hdvd3
    change ¬ 9 ∣ 2 ^ (A + 7) + D at hndvd3
    obtain ⟨t, ht⟩ := hdvd3
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    by_contra hlt
    interval_cases A
    · change 2 ^ 128 + D = 3 * t at ht
      change D ≤ 1 at hD_ub
      rw [hq] at ht
      omega
    · change ¬ 9 ∣ 2 ^ (128 + 1) + D at hndvd3
      change D ≤ 2 at hD_ub
      rw [two_pow_add 128 1, hq, show (2 : ℕ) ^ 1 = 2 by decide] at hndvd3
      exact hndvd3 ⟨18 * q + 7, by omega⟩
    · change 2 ^ (128 + 2) + D = 3 * t at ht
      change D ≤ 4 at hD_ub
      rw [two_pow_add 128 2, hq, show (2 : ℕ) ^ 2 = 4 by decide] at ht
      omega

private lemma of_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp at h ⊢

private lemma of_or_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp at h ⊢

private lemma foldr_mul_pos : ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → 0 < l.foldr (· * ·) 1
  | [], _ => by decide
  | a :: as, h => by
      have ha : 0 < a := h a (by simp)
      have has : 0 < as.foldr (· * ·) 1 := foldr_mul_pos as (fun x hx => h x (by simp [hx]))
      change 0 < a * as.foldr (· * ·) 1
      exact Nat.mul_pos ha has

private lemma filter_ne_of_notMem :
    ∀ (l : List ℕ) (r : ℕ), r ∉ l → l.filter (fun x => !(x == r)) = l
  | [], _, _ => rfl
  | b :: bs, r, hnot => by
      have hbr : b ≠ r := fun h => hnot (by simp [h])
      have hbs : r ∉ bs := fun h => hnot (by simp [h])
      simp [hbr, filter_ne_of_notMem bs r hbs]

private lemma mem_of_mem_filter {l : List ℕ} {p : ℕ → Bool} {x : ℕ}
    (h : x ∈ l.filter p) : x ∈ l :=
  (List.mem_filter.mp h).1

private lemma nodup_filter (l : List ℕ) (p : ℕ → Bool) (hnd : l.Nodup) :
    (l.filter p).Nodup :=
  hnd.filter p

private lemma mul_foldr_filter_ne :
    ∀ (l : List ℕ) (r : ℕ), l.Nodup → r ∈ l →
      r * (l.filter (fun x => !(x == r))).foldr (· * ·) 1 = l.foldr (· * ·) 1
  | [], _, _, hr => by cases hr
  | a :: as, r, hnd, hr => by
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hanot, hnd'⟩
      by_cases har : a = r
      · subst har
        have hfilt : (a :: as).filter (fun x => !(x == a)) = as := by
          simp [filter_ne_of_notMem as a hanot]
        rw [hfilt]
        rfl
      · simp only [List.mem_cons] at hr
        have hrmem : r ∈ as := by
          rcases hr with rfl | hras
          · exact (har rfl).elim
          · exact hras
        have ih := mul_foldr_filter_ne as r hnd' hrmem
        have hfilt : (a :: as).filter (fun x => !(x == r)) =
            a :: as.filter (fun x => !(x == r)) := by
          simp [har]
        rw [hfilt]
        change r * (a * (as.filter (fun x => !(x == r))).foldr (· * ·) 1) =
          a * as.foldr (· * ·) 1
        rw [← ih]
        ring

private lemma foldr_opt_append_mem {α β : Type} (f : α → Option (List β)) :
    ∀ (l : List α) (out : List β) (x : α),
      l.foldr (fun u acc => (f u).bind (fun xs => acc.map (xs ++ ·))) (some []) = some out →
      x ∈ l →
      ∃ l1 : List β, f x = some l1 ∧ ∀ y ∈ l1, y ∈ out
  | [], _, _, _, hx => by cases hx
  | u :: us, out, x, hfold, hx => by
      change (f u).bind (fun xs =>
        Option.map (xs ++ ·)
          (us.foldr (fun v acc => (f v).bind (fun ys => acc.map (ys ++ ·))) (some []))) =
        some out at hfold
      cases hfu : f u with
      | none => rw [hfu] at hfold; simp at hfold
      | some l1 =>
          rw [hfu] at hfold
          cases hfus : us.foldr (fun v acc => (f v).bind (fun xs => acc.map (xs ++ ·))) (some []) with
          | none => rw [hfus] at hfold; simp at hfold
          | some l2 =>
              rw [hfus] at hfold
              change some (l1 ++ l2) = some out at hfold
              injection hfold with hfold
              subst hfold
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hxus
              · exact ⟨l1, hfu, fun y hy => by simp [hy]⟩
              · obtain ⟨lx, hfx, hsub⟩ := foldr_opt_append_mem f us l2 x hfus hxus
                exact ⟨lx, hfx, fun y hy => by simp [hsub y hy]⟩

private lemma foldr_and_mem {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α),
      l.foldr (fun u acc => p u && acc) true = true → x ∈ l → p x = true
  | [], _, _, hx => by cases hx
  | a :: as, x, hall, hx => by
      change (p a && as.foldr (fun u acc => p u && acc) true) = true at hall
      obtain ⟨hpa, hpas⟩ := of_and_true hall
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxt
      · exact hpa
      · exact foldr_and_mem p as x hpas hxt

private lemma core_prune_contradiction {P Q : Finset ℕ}
    (hQP : Q ⊆ P)
    (h3 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 4)
    (hSK : 128 * (∏ p ∈ P, (p + 1)) < 243 * (∏ p ∈ P, p))
    {A₁ B₁ : ℕ} {F₁ : List ℕ}
    (hFpos : ∀ u ∈ F₁, 0 < u)
    (hB₁ : B₁ ≤ ∑ q ∈ Q, (q + 1).factorization 3)
    (heq : (∏ q ∈ Q, (q + 1)) * F₁.foldr (· * ·) 1 = 2 ^ A₁ * 3 ^ B₁ * (∏ q ∈ Q, q))
    (hprune : 5 ≤ B₁ ∨ 3 ^ (5 - B₁) * F₁.foldr (· * ·) 1 ≤ 2 ^ (A₁ + 7)) :
    False := by
  have hQ_v3 : (∑ q ∈ Q, (q + 1).factorization 3) ≤ 4 :=
    (sum_le_sum_of_subset_of_nonneg hQP (fun _ _ _ => Nat.zero_le _)).trans h3
  rcases hprune with h5 | hov
  · omega
  · have hB4 : B₁ ≤ 4 := by omega
    have h243 : 3 ^ (5 - B₁) * 3 ^ B₁ = 243 := by interval_cases B₁ <;> norm_num
    have h128 : 2 ^ (A₁ + 7) = 128 * 2 ^ A₁ := by
      rw [two_pow_add A₁ 7, show (2 : ℕ) ^ 7 = 128 by decide]
      ring
    have hFp : 0 < F₁.foldr (· * ·) 1 := foldr_mul_pos F₁ hFpos
    have hmul : (3 ^ (5 - B₁) * F₁.foldr (· * ·) 1) * (3 ^ B₁ * ∏ q ∈ Q, q) ≤
        2 ^ (A₁ + 7) * (3 ^ B₁ * ∏ q ∈ Q, q) :=
      Nat.mul_le_mul_right _ hov
    have hlhs : (3 ^ (5 - B₁) * F₁.foldr (· * ·) 1) * (3 ^ B₁ * ∏ q ∈ Q, q) =
        (243 * ∏ q ∈ Q, q) * F₁.foldr (· * ·) 1 := by
      calc (3 ^ (5 - B₁) * F₁.foldr (· * ·) 1) * (3 ^ B₁ * ∏ q ∈ Q, q)
          = (3 ^ (5 - B₁) * 3 ^ B₁) * (∏ q ∈ Q, q) * F₁.foldr (· * ·) 1 := by ring
        _ = (243 * ∏ q ∈ Q, q) * F₁.foldr (· * ·) 1 := by rw [h243]
    have hrhs : 2 ^ (A₁ + 7) * (3 ^ B₁ * ∏ q ∈ Q, q) =
        (128 * ∏ q ∈ Q, (q + 1)) * F₁.foldr (· * ·) 1 := by
      rw [h128]
      calc (128 * 2 ^ A₁) * (3 ^ B₁ * ∏ q ∈ Q, q)
          = 128 * (2 ^ A₁ * 3 ^ B₁ * ∏ q ∈ Q, q) := by ring
        _ = 128 * ((∏ q ∈ Q, (q + 1)) * F₁.foldr (· * ·) 1) := by rw [← heq]
        _ = (128 * ∏ q ∈ Q, (q + 1)) * F₁.foldr (· * ·) 1 := by ring
    rw [hlhs, hrhs] at hmul
    have hQ_le : 243 * (∏ q ∈ Q, q) ≤ 128 * (∏ q ∈ Q, (q + 1)) := by nlinarith
    have hrest_le : (∏ q ∈ P \ Q, q) ≤ ∏ q ∈ P \ Q, (q + 1) :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
    have hP_le : (∏ q ∈ P \ Q, q) * (243 * ∏ q ∈ Q, q) ≤
        (∏ q ∈ P \ Q, (q + 1)) * (128 * ∏ q ∈ Q, (q + 1)) :=
      Nat.mul_le_mul hrest_le hQ_le
    have hsp1 : (∏ q ∈ P \ Q, q) * (∏ q ∈ Q, q) = ∏ p ∈ P, p := prod_sdiff hQP
    have hsp2 : (∏ q ∈ P \ Q, (q + 1)) * (∏ q ∈ Q, (q + 1)) = ∏ p ∈ P, (p + 1) := prod_sdiff hQP
    have hK_le_S : 243 * (∏ p ∈ P, p) ≤ 128 * (∏ p ∈ P, (p + 1)) := by
      calc 243 * (∏ p ∈ P, p)
          = 243 * ((∏ q ∈ P \ Q, q) * (∏ q ∈ Q, q)) := by rw [← hsp1]
        _ = (∏ q ∈ P \ Q, q) * (243 * ∏ q ∈ Q, q) := by ring
        _ ≤ (∏ q ∈ P \ Q, (q + 1)) * (128 * ∏ q ∈ Q, (q + 1)) := hP_le
        _ = 128 * ((∏ q ∈ P \ Q, (q + 1)) * (∏ q ∈ Q, (q + 1))) := by ring
        _ = 128 * (∏ p ∈ P, (p + 1)) := by rw [hsp2]
    omega

private lemma core_extend_take {P Q : Finset ℕ}
    (hQP : Q ⊆ P)
    {maxP A₀ B₀ : ℕ} {F₀ : List ℕ}
    (hQmax : ∀ q ∈ Q, q ≤ maxP)
    (hnd : F₀.Nodup)
    (hF₀ : ∀ u ∈ F₀, 0 < u ∧ u ≤ maxP)
    (hB₀ : B₀ ≤ ∑ q ∈ Q, (q + 1).factorization 3)
    (heq : (∏ q ∈ Q, (q + 1)) * F₀.foldr (· * ·) 1 = 2 ^ A₀ * 3 ^ B₀ * (∏ q ∈ Q, q))
    {p a b r : ℕ}
    (hpP : p ∈ P) (hgt : maxP < p)
    (hp1 : p + 1 = 2 ^ a * 3 ^ b * r) (hr : r = 1 ∨ r ∈ F₀) :
    let Q' := insert p Q
    let F₁ := if r = 1 then p :: F₀ else p :: F₀.filter (fun x => !(x == r))
    Q' ⊆ P ∧
    (∀ q ∈ Q', q ≤ p) ∧
    F₁.Nodup ∧
    (∀ u ∈ F₁, 0 < u ∧ u ≤ p) ∧
    B₀ + b ≤ (∑ q ∈ Q', (q + 1).factorization 3) ∧
    (∏ q ∈ Q', (q + 1)) * F₁.foldr (· * ·) 1 = 2 ^ (A₀ + a) * 3 ^ (B₀ + b) * (∏ q ∈ Q', q) := by
  dsimp only
  have hpnotQ : p ∉ Q := fun hpQ => by have := hQmax p hpQ; omega
  have hpnotF : p ∉ F₀ := fun hpF => by have := (hF₀ p hpF).2; omega
  have hp_pos : 0 < p := by omega
  have hQ'P : insert p Q ⊆ P := by
    intro q hq
    simp only [mem_insert] at hq
    rcases hq with rfl | hqQ
    · exact hpP
    · exact hQP hqQ
  have hQ'max : ∀ q ∈ insert p Q, q ≤ p := by
    intro q hq
    simp only [mem_insert] at hq
    rcases hq with rfl | hqQ
    · exact le_rfl
    · have := hQmax q hqQ; omega
  have hr_pos : 0 < r := by
    rcases hr with rfl | hrF
    · decide
    · exact (hF₀ r hrF).1
  have hv3 : b ≤ (p + 1).factorization 3 := by
    have h2ar : 2 ^ a * r ≠ 0 := (Nat.mul_pos (two_pow_pos a) hr_pos).ne'
    have h3b : 3 ^ b ≠ 0 := (three_pow_pos b).ne'
    have hp1' : p + 1 = 3 ^ b * (2 ^ a * r) := by rw [hp1]; ring
    rw [hp1', Nat.factorization_mul h3b h2ar, Finsupp.add_apply, Nat.prime_three.factorization_pow]
    simp
  have hB₁ : B₀ + b ≤ ∑ q ∈ insert p Q, (q + 1).factorization 3 := by
    rw [sum_insert hpnotQ]
    omega
  by_cases hr1 : r = 1
  · subst hr1
    rw [if_pos rfl]
    refine ⟨hQ'P, hQ'max, List.nodup_cons.mpr ⟨hpnotF, hnd⟩, ?_, hB₁, ?_⟩
    · intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | huF
      · exact ⟨hp_pos, le_rfl⟩
      · exact ⟨(hF₀ u huF).1, by have := (hF₀ u huF).2; omega⟩
    · rw [prod_insert hpnotQ, prod_insert hpnotQ, hp1, two_pow_add A₀ a, three_pow_add B₀ b]
      change (2 ^ a * 3 ^ b * 1 * ∏ q ∈ Q, (q + 1)) * (p * F₀.foldr (· * ·) 1) =
        2 ^ A₀ * 2 ^ a * (3 ^ B₀ * 3 ^ b) * (p * ∏ q ∈ Q, q)
      calc (2 ^ a * 3 ^ b * 1 * ∏ q ∈ Q, (q + 1)) * (p * F₀.foldr (· * ·) 1)
          = 2 ^ a * 3 ^ b * p * ((∏ q ∈ Q, (q + 1)) * F₀.foldr (· * ·) 1) := by ring
        _ = 2 ^ a * 3 ^ b * p * (2 ^ A₀ * 3 ^ B₀ * ∏ q ∈ Q, q) := by rw [heq]
        _ = 2 ^ A₀ * 2 ^ a * (3 ^ B₀ * 3 ^ b) * (p * ∏ q ∈ Q, q) := by ring
  · rw [if_neg hr1]
    have hrF : r ∈ F₀ := by
      rcases hr with rfl | hrF
      · exact (hr1 rfl).elim
      · exact hrF
    have hpnotF' : p ∉ F₀.filter (fun x => !(x == r)) := fun h => hpnotF (mem_of_mem_filter h)
    refine ⟨hQ'P, hQ'max, List.nodup_cons.mpr ⟨hpnotF', nodup_filter F₀ _ hnd⟩, ?_, hB₁, ?_⟩
    · intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | huF'
      · exact ⟨hp_pos, le_rfl⟩
      · have huF := mem_of_mem_filter huF'
        exact ⟨(hF₀ u huF).1, by have := (hF₀ u huF).2; omega⟩
    · have hmulF := mul_foldr_filter_ne F₀ r hnd hrF
      rw [prod_insert hpnotQ, prod_insert hpnotQ, hp1, two_pow_add A₀ a, three_pow_add B₀ b]
      change (2 ^ a * 3 ^ b * r * ∏ q ∈ Q, (q + 1)) *
          (p * (F₀.filter (fun x => !(x == r))).foldr (· * ·) 1) =
        2 ^ A₀ * 2 ^ a * (3 ^ B₀ * 3 ^ b) * (p * ∏ q ∈ Q, q)
      calc (2 ^ a * 3 ^ b * r * ∏ q ∈ Q, (q + 1)) *
            (p * (F₀.filter (fun x => !(x == r))).foldr (· * ·) 1)
          = 2 ^ a * 3 ^ b * p * (∏ q ∈ Q, (q + 1)) *
              (r * (F₀.filter (fun x => !(x == r))).foldr (· * ·) 1) := by ring
        _ = 2 ^ a * 3 ^ b * p * ((∏ q ∈ Q, (q + 1)) * F₀.foldr (· * ·) 1) := by
            rw [hmulF]; ring
        _ = 2 ^ a * 3 ^ b * p * (2 ^ A₀ * 3 ^ B₀ * ∏ q ∈ Q, q) := by rw [heq]
        _ = 2 ^ A₀ * 2 ^ a * (3 ^ B₀ * 3 ^ b) * (p * ∏ q ∈ Q, q) := by ring

set_option maxHeartbeats 1000000 in
private lemma main_trunk_certified {P : Finset ℕ}
    (h3 : (∑ p ∈ P, (p + 1).factorization 3) ≤ 4)
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (h19 : 19 ∈ P) (h31 : 31 ∈ P) (h37 : 37 ∈ P) (h43 : 43 ∈ P)
    (hSK : 128 * (∏ p ∈ P, (p + 1)) < 243 * (∏ p ∈ P, p)) :
    ¬ (47 ∈ P ∧ 61 ∈ P) ∧
    ¬ (47 ∈ P ∧ 71 ∈ P) ∧
    ¬ (47 ∈ P ∧ 73 ∈ P ∧ 103 ∈ P) ∧
    ¬ (47 ∈ P ∧ 73 ∈ P ∧ 127 ∈ P) ∧
    ¬ (47 ∈ P ∧ 103 ∈ P ∧ 127 ∈ P) ∧
    ¬ (61 ∈ P ∧ 71 ∈ P ∧ 73 ∈ P) ∧
    ¬ (61 ∈ P ∧ 71 ∈ P ∧ 103 ∈ P) ∧
    ¬ (61 ∈ P ∧ 71 ∈ P ∧ 127 ∈ P) ∧
    ¬ (61 ∈ P ∧ 73 ∈ P ∧ 103 ∈ P) ∧
    ¬ (61 ∈ P ∧ 73 ∈ P ∧ 127 ∈ P) ∧
    ¬ (61 ∈ P ∧ 103 ∈ P ∧ 127 ∈ P) ∧
    ¬ (71 ∈ P ∧ 73 ∈ P ∧ 103 ∈ P) ∧
    ¬ (71 ∈ P ∧ 103 ∈ P ∧ 127 ∈ P) := by
  let stepOne : (Bool × ℕ × ℕ × ℕ × ℕ) → (List ℕ × ℕ × ℕ × ℕ × List ℕ) →
      Option (List (List ℕ × ℕ × ℕ × ℕ × List ℕ)) :=
    fun e st =>
      let req := e.1
      let p := e.2.1
      let a := e.2.2.1
      let b := e.2.2.2.1
      let r := e.2.2.2.2
      let chosen := st.1
      let maxP := st.2.1
      let A₀ := st.2.2.1
      let B₀ := st.2.2.2.1
      let F₀ := st.2.2.2.2
      if (decide (maxP < p) && decide (p + 1 = 2 ^ a * 3 ^ b * r) &&
          (decide (r = 1) || decide (r ∈ F₀))) then
        let A₁ := A₀ + a
        let B₁ := B₀ + b
        let F₁ := if r = 1 then p :: F₀ else p :: F₀.filter (fun x => !(x == r))
        let pruned := decide (5 ≤ B₁) ||
          decide (3 ^ (5 - B₁) * F₁.foldr (· * ·) 1 ≤ 2 ^ (A₁ + 7))
        let takeChild := if pruned then [] else [(p :: chosen, p, A₁, B₁, F₁)]
        let skipChild := if req then [] else [(chosen, p, A₀, B₀, F₀)]
        some (takeChild ++ skipChild)
      else
        none
  let stepFront : Option (List (List ℕ × ℕ × ℕ × ℕ × List ℕ)) →
      (Bool × ℕ × ℕ × ℕ × ℕ) → Option (List (List ℕ × ℕ × ℕ × ℕ × List ℕ)) :=
    fun mfront e =>
      match mfront with
      | none => none
      | some front =>
          front.foldr (fun st acc => (stepOne e st).bind (fun xs => acc.map (xs ++ ·))) (some [])
  let sched : List (Bool × ℕ × ℕ × ℕ × ℕ) :=
    [(true, 5, 1, 1, 1), (true, 7, 3, 0, 1), (true, 11, 2, 1, 1), (true, 13, 1, 0, 7),
     (true, 19, 2, 0, 5), (true, 31, 5, 0, 1), (true, 37, 1, 0, 19), (true, 43, 2, 0, 11),
     (false, 47, 4, 1, 1), (false, 61, 1, 0, 31), (false, 71, 3, 2, 1),
     (false, 73, 1, 0, 37), (false, 103, 3, 0, 13), (false, 127, 7, 0, 1)]
  let goodChosen : List ℕ → Bool := fun c =>
    decide (¬ (47 ∈ c ∧ 61 ∈ c)) &&
    decide (¬ (47 ∈ c ∧ 71 ∈ c)) &&
    decide (¬ (47 ∈ c ∧ 73 ∈ c ∧ 103 ∈ c)) &&
    decide (¬ (47 ∈ c ∧ 73 ∈ c ∧ 127 ∈ c)) &&
    decide (¬ (47 ∈ c ∧ 103 ∈ c ∧ 127 ∈ c)) &&
    decide (¬ (61 ∈ c ∧ 71 ∈ c ∧ 73 ∈ c)) &&
    decide (¬ (61 ∈ c ∧ 71 ∈ c ∧ 103 ∈ c)) &&
    decide (¬ (61 ∈ c ∧ 71 ∈ c ∧ 127 ∈ c)) &&
    decide (¬ (61 ∈ c ∧ 73 ∈ c ∧ 103 ∈ c)) &&
    decide (¬ (61 ∈ c ∧ 73 ∈ c ∧ 127 ∈ c)) &&
    decide (¬ (61 ∈ c ∧ 103 ∈ c ∧ 127 ∈ c)) &&
    decide (¬ (71 ∈ c ∧ 73 ∈ c ∧ 103 ∈ c)) &&
    decide (¬ (71 ∈ c ∧ 103 ∈ c ∧ 127 ∈ c))
  have hcert : (match sched.foldl stepFront (some [([], 0, 0, 0, [])]) with
      | none => false
      | some out => out.foldr (fun st acc => goodChosen st.1 && acc) true) = true := by
    dsimp only [sched, stepFront, stepOne, goodChosen]
    decide
  let Inv : List ℕ → (List ℕ × ℕ × ℕ × ℕ × List ℕ) → Prop := fun seen st =>
    (∀ s ∈ seen, s ≤ st.2.1 ∧ (s ∈ st.1 ↔ s ∈ P)) ∧
    (∀ c ∈ st.1, c ≤ st.2.1) ∧
    st.2.2.2.2.Nodup ∧
    (∀ u ∈ st.2.2.2.2, 0 < u ∧ u ≤ st.2.1) ∧
    ∃ Q : Finset ℕ, Q ⊆ P ∧
      (∀ q ∈ Q, q ≤ st.2.1) ∧
      st.2.2.2.1 ≤ (∑ q ∈ Q, (q + 1).factorization 3) ∧
      (∏ q ∈ Q, (q + 1)) * st.2.2.2.2.foldr (· * ·) 1 =
        2 ^ st.2.2.1 * 3 ^ st.2.2.2.1 * (∏ q ∈ Q, q)
  have hfold_none : ∀ es : List (Bool × ℕ × ℕ × ℕ × ℕ),
      es.foldl stepFront none = none := by
    intro es
    induction es with
    | nil => rfl
    | cons _ tl ih => exact ih
  have hsound : ∀ (es : List (Bool × ℕ × ℕ × ℕ × ℕ)) (seen : List ℕ)
      (front out' : List (List ℕ × ℕ × ℕ × ℕ × List ℕ)),
      es.foldl stepFront (some front) = some out' →
      (∀ e ∈ es, e.1 = true → e.2.1 ∈ P) →
      (∃ st ∈ front, Inv seen st) →
      ∃ st ∈ out', Inv (es.foldl (fun acc e => if e.1 then acc else e.2.1 :: acc) seen) st := by
    intro es
    induction es with
    | nil =>
        intro seen front out' hfl _ hex
        change some front = some out' at hfl
        injection hfl with hfl
        subst hfl
        exact hex
    | cons e tl ih =>
        intro seen front out' hfl hreq hex
        cases hsf : stepFront (some front) e with
        | none =>
            change tl.foldl stepFront (stepFront (some front) e) = some out' at hfl
            rw [hsf, hfold_none tl] at hfl
            simp at hfl
        | some front' =>
            change tl.foldl stepFront (stepFront (some front) e) = some out' at hfl
            rw [hsf] at hfl
            obtain ⟨st, hst_mem, hinv⟩ := hex
            obtain ⟨l1, hstep1, hl1_sub⟩ :=
              foldr_opt_append_mem (stepOne e) front front' st
                (by simpa only [stepFront] using hsf) hst_mem
            rcases e with ⟨req, p, a, b, r⟩
            rcases st with ⟨chosen, maxP, A₀, B₀, F₀⟩
            dsimp only [stepOne] at hstep1
            by_cases hguard : (decide (maxP < p) && decide (p + 1 = 2 ^ a * 3 ^ b * r) &&
                (decide (r = 1) || decide (r ∈ F₀))) = true
            · rw [if_pos hguard] at hstep1
              injection hstep1 with hl1
              subst hl1
              obtain ⟨hg12, hr_b⟩ := of_and_true hguard
              obtain ⟨hg1, hg2⟩ := of_and_true hg12
              have hgt : maxP < p := of_decide_eq_true hg1
              have hp1 : p + 1 = 2 ^ a * 3 ^ b * r := of_decide_eq_true hg2
              have hr : r = 1 ∨ r ∈ F₀ := by
                rcases of_or_true hr_b with h1 | h2
                · exact Or.inl (of_decide_eq_true h1)
                · exact Or.inr (of_decide_eq_true h2)
              obtain ⟨hseen, hchosen, hnd, hF₀, Q, hQP, hQmax, hB₀, heq⟩ := hinv
              dsimp only at hseen hchosen hF₀ hQmax
              have hreq_tl : ∀ e' ∈ tl, e'.1 = true → e'.2.1 ∈ P :=
                fun e' he' ht' => hreq e' (by simp [he']) ht'
              by_cases hpP : p ∈ P
              · obtain ⟨hQ'P, hQ'max, hnd1, hF1, hB1, heq1⟩ :=
                  core_extend_take hQP hQmax hnd hF₀ hB₀ heq hpP hgt hp1 hr
                let F₁ := if r = 1 then p :: F₀ else p :: F₀.filter (fun x => !(x == r))
                by_cases hpr : (decide (5 ≤ B₀ + b) ||
                    decide (3 ^ (5 - (B₀ + b)) * F₁.foldr (· * ·) 1 ≤ 2 ^ (A₀ + a + 7))) = true
                · have hpr_prop : 5 ≤ B₀ + b ∨
                      3 ^ (5 - (B₀ + b)) * F₁.foldr (· * ·) 1 ≤ 2 ^ (A₀ + a + 7) := by
                    rcases of_or_true hpr with h1 | h2
                    · exact Or.inl (of_decide_eq_true h1)
                    · exact Or.inr (of_decide_eq_true h2)
                  exact (core_prune_contradiction hQ'P h3 hSK
                    (fun u hu => (hF1 u hu).1) hB1 heq1 hpr_prop).elim
                · have hmem_front' : (p :: chosen, p, A₀ + a, B₀ + b, F₁) ∈ front' := by
                    apply hl1_sub
                    dsimp only [F₁] at hpr ⊢
                    rw [if_neg hpr]
                    simp
                  refine ih (if req then seen else p :: seen) front' out' hfl hreq_tl
                    ⟨(p :: chosen, p, A₀ + a, B₀ + b, F₁), hmem_front', ?_⟩
                  refine ⟨?_, ?_, hnd1, hF1, insert p Q, hQ'P, hQ'max, hB1, heq1⟩
                  all_goals dsimp only
                  · cases req
                    · intro s hs
                      rw [if_neg (by decide)] at hs
                      simp only [List.mem_cons] at hs
                      rcases hs with rfl | hs_old
                      · exact ⟨le_rfl, by simp [hpP]⟩
                      · obtain ⟨hs_le, hs_iff⟩ := hseen s hs_old
                        have hsne : s ≠ p := by omega
                        exact ⟨by omega, by simp [hsne, hs_iff]⟩
                    · intro s hs
                      rw [if_pos rfl] at hs
                      obtain ⟨hs_le, hs_iff⟩ := hseen s hs
                      have hsne : s ≠ p := by omega
                      exact ⟨by omega, by simp [hsne, hs_iff]⟩
                  · intro c hc
                    simp only [List.mem_cons] at hc
                    rcases hc with rfl | hc_old
                    · exact le_rfl
                    · have := hchosen c hc_old; omega
              · cases req
                · have hmem_front' : (chosen, p, A₀, B₀, F₀) ∈ front' := by
                    apply hl1_sub
                    exact List.mem_append.mpr (Or.inr (by simp))
                  refine ih (p :: seen) front' out' hfl hreq_tl
                    ⟨(chosen, p, A₀, B₀, F₀), hmem_front', ?_⟩
                  refine ⟨?_, ?_, hnd, ?_, Q, hQP, ?_, hB₀, heq⟩
                  all_goals dsimp only
                  · intro s hs
                    simp only [List.mem_cons] at hs
                    rcases hs with rfl | hs_old
                    · have hpnc : s ∉ chosen := fun hpc => by have := hchosen s hpc; omega
                      exact ⟨le_rfl, by simp [hpnc, hpP]⟩
                    · obtain ⟨hs_le, hs_iff⟩ := hseen s hs_old
                      exact ⟨by omega, hs_iff⟩
                  · intro c hc
                    have := hchosen c hc; omega
                  · intro u hu
                    exact ⟨(hF₀ u hu).1, by have := (hF₀ u hu).2; omega⟩
                  · intro q hq
                    have := hQmax q hq; omega
                · exact (hpP (hreq (true, p, a, b, r) (by simp) rfl)).elim
            · rw [if_neg hguard] at hstep1
              simp at hstep1
  cases hrun : sched.foldl stepFront (some [([], 0, 0, 0, [])]) with
  | none =>
      rw [hrun] at hcert
      simp at hcert
  | some out =>
      rw [hrun] at hcert
      change out.foldr (fun st acc => goodChosen st.1 && acc) true = true at hcert
      have hsched_req : sched.foldr (fun e acc =>
          (!e.1 || decide (e.2.1 = 5 ∨ e.2.1 = 7 ∨ e.2.1 = 11 ∨ e.2.1 = 13 ∨
            e.2.1 = 19 ∨ e.2.1 = 31 ∨ e.2.1 = 37 ∨ e.2.1 = 43)) && acc) true = true := by
        dsimp only [sched]
        decide
      have hreq_P : ∀ e ∈ sched, e.1 = true → e.2.1 ∈ P := by
        intro e he htrue
        have hok := foldr_and_mem _ sched e hsched_req he
        rw [htrue] at hok
        rcases of_or_true hok with hfalse | hmem8
        · simp at hfalse
        · rcases of_decide_eq_true hmem8 with h | h | h | h | h | h | h | h <;>
            rw [h] <;> assumption
      have hinit : Inv [] ([], 0, 0, 0, []) := by
        refine ⟨?_, ?_, by simp, ?_, ∅, by simp, by simp, by simp, by simp⟩
        all_goals simp
      obtain ⟨st, hst_out, hinv_out⟩ :=
        hsound sched [] [([], 0, 0, 0, [])] out hrun hreq_P ⟨([], 0, 0, 0, []), by simp, hinit⟩
      have hgood : goodChosen st.1 = true := by
        exact @foldr_and_mem (List ℕ × ℕ × ℕ × ℕ × List ℕ)
          (fun s => goodChosen s.1) out st hcert hst_out
      let seenFinal := sched.foldl (fun acc e => if e.1 then acc else e.2.1 :: acc) []
      have hs47 : 47 ∈ seenFinal := by dsimp only [seenFinal, sched]; decide
      have hs61 : 61 ∈ seenFinal := by dsimp only [seenFinal, sched]; decide
      have hs71 : 71 ∈ seenFinal := by dsimp only [seenFinal, sched]; decide
      have hs73 : 73 ∈ seenFinal := by dsimp only [seenFinal, sched]; decide
      have hs103 : 103 ∈ seenFinal := by dsimp only [seenFinal, sched]; decide
      have hs127 : 127 ∈ seenFinal := by dsimp only [seenFinal, sched]; decide
      have hm47 : 47 ∈ st.1 ↔ 47 ∈ P := (hinv_out.1 47 hs47).2
      have hm61 : 61 ∈ st.1 ↔ 61 ∈ P := (hinv_out.1 61 hs61).2
      have hm71 : 71 ∈ st.1 ↔ 71 ∈ P := (hinv_out.1 71 hs71).2
      have hm73 : 73 ∈ st.1 ↔ 73 ∈ P := (hinv_out.1 73 hs73).2
      have hm103 : 103 ∈ st.1 ↔ 103 ∈ P := (hinv_out.1 103 hs103).2
      have hm127 : 127 ∈ st.1 ↔ 127 ∈ P := (hinv_out.1 127 hs127).2
      dsimp only [goodChosen] at hgood
      obtain ⟨hg12, b13⟩ := of_and_true hgood
      obtain ⟨hg11, b12⟩ := of_and_true hg12
      obtain ⟨hg10, b11⟩ := of_and_true hg11
      obtain ⟨hg9, b10⟩ := of_and_true hg10
      obtain ⟨hg8, b9⟩ := of_and_true hg9
      obtain ⟨hg7, b8⟩ := of_and_true hg8
      obtain ⟨hg6, b7⟩ := of_and_true hg7
      obtain ⟨hg5, b6⟩ := of_and_true hg6
      obtain ⟨hg4, b5⟩ := of_and_true hg5
      obtain ⟨hg3, b4⟩ := of_and_true hg4
      obtain ⟨hg2, b3⟩ := of_and_true hg3
      obtain ⟨b1, b2⟩ := of_and_true hg2
      have c1 := of_decide_eq_true b1
      have c2 := of_decide_eq_true b2
      have c3 := of_decide_eq_true b3
      have c4 := of_decide_eq_true b4
      have c5 := of_decide_eq_true b5
      have c6 := of_decide_eq_true b6
      have c7 := of_decide_eq_true b7
      have c8 := of_decide_eq_true b8
      have c9 := of_decide_eq_true b9
      have c10 := of_decide_eq_true b10
      have c11 := of_decide_eq_true b11
      have c12 := of_decide_eq_true b12
      have c13 := of_decide_eq_true b13
      rw [hm47, hm61] at c1
      rw [hm47, hm71] at c2
      rw [hm47, hm73, hm103] at c3
      rw [hm47, hm73, hm127] at c4
      rw [hm47, hm103, hm127] at c5
      rw [hm61, hm71, hm73] at c6
      rw [hm61, hm71, hm103] at c7
      rw [hm61, hm71, hm127] at c8
      rw [hm61, hm73, hm103] at c9
      rw [hm61, hm73, hm127] at c10
      rw [hm61, hm103, hm127] at c11
      rw [hm71, hm73, hm103] at c12
      rw [hm71, hm103, hm127] at c13
      exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem large_prime : Nat.Prime 1591582393 := by norm_num

private lemma dvd_of_prod_primes {r : ℕ} (hr : r.Prime) (s : Finset ℕ) :
    r ∣ ∏ q ∈ s, q → ∃ q ∈ s, r ∣ q := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using hr.not_dvd_one
  | @insert a s ha ih =>
      rw [prod_insert ha]
      intro hd
      rcases hr.dvd_mul.mp hd with h | h
      · exact ⟨a, mem_insert_self _ _, h⟩
      · obtain ⟨q, hq, hqd⟩ := ih h
        exact ⟨q, mem_insert_of_mem hq, hqd⟩

private theorem no_gap_122 {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    (h13 : 13 ∈ P) :
    let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
    3 ^ 2 * (∏ q ∈ leaf, q) ≠ 2 ^ 129 + 1 := by
  intro leaf hM
  have hdiv : 1591582393 ∣ 3 ^ 2 * (∏ q ∈ leaf, q) := by
    rw [hM]
    decide
  have hprod : 1591582393 ∣ ∏ q ∈ leaf, q := by
    rcases large_prime.dvd_mul.mp hdiv with h | h
    · exact ((by decide : ¬ 1591582393 ∣ 3 ^ 2) h).elim
    · exact h
  obtain ⟨q, hq, hqdvd⟩ := dvd_of_prod_primes large_prime leaf hprod
  have hqP : q ∈ P := (mem_filter.mp hq).1
  have hqeq : q = 1591582393 :=
    (((hP q hqP).1.eq_one_or_self_of_dvd _ hqdvd).resolve_left (by decide)).symm
  have hp : 1591582393 ∈ P := hqeq ▸ hqP
  have h419 : 419 ∈ P :=
    mem_of_prime_dvd_succ hlab (by norm_num) (by decide) hp (by decide)
  have hsub : ({13, 419} : Finset ℕ) ⊆ P := by simp [insert_subset_iff, h13, h419]
  have hlo := sum_le_sum_of_subset_of_nonneg
    (f := fun p : ℕ => (p + 1).factorization 7) hsub (fun _ _ _ => Nat.zero_le _)
  have htwo : 2 ≤ ∑ p ∈ ({13, 419} : Finset ℕ), (p + 1).factorization 7 := by
    rw [sum_pair (by decide : (13 : ℕ) ≠ 419)]
    have h13 := (show Nat.Prime 7 by decide).factorization_pos_of_dvd
      (by decide : 13 + 1 ≠ 0) (by decide : 7 ∣ 13 + 1)
    have h419 := (show Nat.Prime 7 by decide).factorization_pos_of_dvd
      (by decide : 419 + 1 ≠ 0) (by decide : 7 ∣ 419 + 1)
    omega
  have hhi := hlab 7 (by decide)
  split at hhi <;> omega


private lemma prime_mem_of_dvd_leaf_product {P L : Finset ℕ} {p B : ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hL : L ⊆ P)
    (hp : p.Prime) (hp3 : p ≠ 3)
    (hdvd : p ∣ 3 ^ (5 - B) * ∏ q ∈ L, q) : p ∈ P := by
  have hprod : p ∣ ∏ q ∈ L, q := by
    rcases hp.dvd_mul.mp hdvd with h | h
    · have hd3 : p ∣ 3 := hp.dvd_of_dvd_pow h
      exact (hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p hd3).resolve_left hp.ne_one)).elim
    · exact h
  obtain ⟨q, hq, hqd⟩ := dvd_of_prod_primes hp L hprod
  have hqP := hL hq
  have heq := ((hP q hqP).eq_one_or_self_of_dvd p hqd).resolve_left hp.ne_one
  exact heq ▸ hqP

private lemma repeated_label {P : Finset ℕ} {p q r : ℕ}
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
    (hr : r.Prime) (hr3 : 3 < r) (hdp : r ∣ p + 1) (hdq : r ∣ q + 1) : False := by
  have hsub : ({p, q} : Finset ℕ) ⊆ P := by simp [insert_subset_iff, hp, hq]
  have hlo := sum_le_sum_of_subset_of_nonneg
    (f := fun p : ℕ => (p + 1).factorization r) hsub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hpq] at hlo
  have hfp := hr.factorization_pos_of_dvd (by omega) hdp
  have hfq := hr.factorization_pos_of_dvd (by omega) hdq
  have hhi := hlab r hr3
  split at hhi <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
private theorem residue_table :
    let admissible := fun A B D : ℕ =>
      2 ≤ B ∧ 1 ≤ D ∧ D % 2 = 1 ∧ D ≤ 2 ^ (A - 121) ∧
      3 ^ (5 - B) ∣ 2 ^ (A + 7) + D ∧
      ¬ 3 ^ (6 - B) ∣ 2 ^ (A + 7) + D ∧
      ¬ 7 ∣ 2 ^ (A + 7) + D ∧ ¬ 17 ∣ 2 ^ (A + 7) + D ∧
      ¬ 23 ∣ 2 ^ (A + 7) + D ∧ ¬ 137 ∣ 2 ^ (A + 7) + D ∧
      ¬ 547 ∣ 2 ^ (A + 7) + D
    ∀ (B : Fin 5) (D : Fin 33),
    (admissible 124 B.val D.val → B.val = 4 ∧ (D.val = 1 ∨ D.val = 7)) ∧
    (admissible 125 B.val D.val → B.val = 4 ∧ (D.val = 5 ∨ D.val = 11)) ∧
    (admissible 126 B.val D.val →
      (B.val = 2 ∧ D.val = 7) ∨ (B.val = 3 ∧ D.val = 25) ∨
      (B.val = 4 ∧ (D.val = 1 ∨ D.val = 13 ∨ D.val = 31))) := by
  dsimp only
  decide +kernel

/-- In the window 124–126, every candidate is impossible except possibly (125,4,11). -/
private theorem gap_124_to_126_only_candidate {A B D : ℕ} {P L : Finset ℕ}
    (hAlo : 124 ≤ A) (hAhi : A ≤ 126) (hBhi : B ≤ 4)
    (hP : ∀ p ∈ P, p.Prime) (hL : L ⊆ P) (h13 : 13 ∈ P)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    (hM : 3 ^ (5 - B) * (∏ q ∈ L, q) = 2 ^ (A + 7) + D)
    (hAdm :
      2 ≤ B ∧ 1 ≤ D ∧ D % 2 = 1 ∧ D ≤ 2 ^ (A - 121) ∧
      3 ^ (5 - B) ∣ 2 ^ (A + 7) + D ∧
      ¬ 3 ^ (6 - B) ∣ 2 ^ (A + 7) + D ∧
      ¬ 7 ∣ 2 ^ (A + 7) + D ∧ ¬ 17 ∣ 2 ^ (A + 7) + D ∧
      ¬ 23 ∣ 2 ^ (A + 7) + D ∧ ¬ 137 ∣ 2 ^ (A + 7) + D ∧
      ¬ 547 ∣ 2 ^ (A + 7) + D) :
    A = 125 ∧ B = 4 ∧ D = 11 := by
  have hDb : D ≤ 32 := hAdm.2.2.2.1.trans
    (show 2 ^ (A - 121) ≤ (2 : ℕ) ^ 5 from
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega))
  have tab := residue_table ⟨B, by omega⟩ ⟨D, by omega⟩
  dsimp only at tab
  have from_leaf {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
      (hd : p ∣ 2 ^ (A + 7) + D) : p ∈ P := by
    rw [← hM] at hd
    exact prime_mem_of_dvd_leaf_product hP hL hp hp3 hd
  interval_cases A
  · obtain ⟨_, hD | hD⟩ := tab.1 hAdm
    · subst D
      have h1049 : 1049 ∈ P := from_leaf (by norm_num) (by decide) (by decide)
      exact (repeated_label hlab h13 h1049 (by decide)
        (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide)).elim
    · subst D
      have h83 : 83 ∈ P := from_leaf (by norm_num) (by decide) (by decide)
      exact (repeated_label hlab h13 h83 (by decide)
        (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide)).elim
  · obtain ⟨hB, hD | hD⟩ := tab.2.1 hAdm
    · subst D
      have h14401 : 14401 ∈ P := from_leaf (by norm_num) (by decide) (by decide)
      have h379 : 379 ∈ P :=
        mem_of_prime_dvd_succ hlab (by norm_num) (by decide) h14401 (by decide)
      exact (repeated_label hlab h14401 h379 (by decide)
        (by norm_num : Nat.Prime 19) (by decide) (by decide) (by decide)).elim
    · exact ⟨rfl, hB, hD⟩
  · obtain (⟨_, hD⟩ | ⟨_, hD⟩ | ⟨_, hD | hD | hD⟩) := tab.2.2 hAdm
    · subst D
      have h2477 : 2477 ∈ P := from_leaf (by norm_num) (by decide) (by decide)
      exact (repeated_label hlab h13 h2477 (by decide)
        (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide)).elim
    · subst D
      have h79657 : 79657 ∈ P := from_leaf (by norm_num) (by decide) (by decide)
      have h39829 : 39829 ∈ P :=
        mem_of_prime_dvd_succ hlab (by norm_num) (by decide) h79657 (by decide)
      exact (repeated_label hlab h13 h39829 (by decide)
        (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide)).elim
    · subst D
      have h43 : 43 ∈ P := from_leaf (by norm_num) (by decide) (by decide)
      have h174763 : 174763 ∈ P := from_leaf (by norm_num) (by decide) (by decide)
      have h43691 : 43691 ∈ P :=
        mem_of_prime_dvd_succ hlab (by norm_num) (by decide) h174763 (by decide)
      exact (repeated_label hlab h43 h43691 (by decide)
        (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide)).elim
    · subst D
      have h139 : 139 ∈ P := from_leaf (by norm_num) (by decide) (by decide)
      exact (repeated_label hlab h13 h139 (by decide)
        (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide)).elim
    · subst D
      have h214031 : 214031 ∈ P := from_leaf (by norm_num) (by decide) (by decide)
      exact (repeated_label hlab h13 h214031 (by decide)
        (by norm_num : Nat.Prime 7) (by decide) (by decide) (by decide)).elim

private lemma exists_prime_dvd_mod_three_eq_two (n : ℕ) (hn : n % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      obtain ⟨p, hp, m, hm⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      by_cases hp2 : p % 3 = 2
      · exact ⟨p, hp, ⟨m, hm⟩, hp2⟩
      · have hp1 : p % 3 = 1 := by
          have hmul := hn
          rw [hm, Nat.mul_mod] at hmul
          by_contra h
          have hp0 : p % 3 = 0 := by omega
          simp [hp0] at hmul
        have hm2 : m % 3 = 2 := by
          simpa [hm, Nat.mul_mod, hp1] using hn
        have hmlt : m < n := by
          have hpge := hp.two_le
          have hmpos : 0 < m := by
            by_contra h
            have hm0 : m = 0 := by omega
            simp [hm0] at hm2
          nlinarith
        obtain ⟨q, hq, hqd, hq2⟩ := ih m hmlt hm2
        exact ⟨q, hq, hm ▸ (dvd_mul_of_dvd_right hqd p), hq2⟩

private theorem no_gap_125_4_11 {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hL : L ⊆ P) (h5 : 5 ∈ P) (h11 : 11 ∈ P)
    (hbudget : ∑ p ∈ P, (p + 1).factorization 3 ≤ 4)
    (hM : 3 * (∏ q ∈ L, q) = 2 ^ 132 + 11) : False := by
  have from_leaf {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
      (hd : p ∣ 2 ^ 132 + 11) : p ∈ P := by
    rw [← hM] at hd
    exact prime_mem_of_dvd_leaf_product (B := 4) hP hL hp hp3 hd
  have h47 : 47 ∈ P := from_leaf (by norm_num) (by decide) (by decide)
  have h20639 : 20639 ∈ P := from_leaf (by norm_num) (by decide) (by decide)
  obtain ⟨r, hr, hrd, hr2⟩ :=
    exists_prime_dvd_mod_three_eq_two 1236617609987387 (by decide)
  have hdiv : 1236617609987387 ∣ 2 ^ 132 + 11 := by decide
  have hrP : r ∈ P := from_leaf hr (by omega) (hrd.trans hdiv)
  let F : Finset ℕ := {5, 11, 47, 20639}
  have hF : F ⊆ P := by simp [F, insert_subset_iff, h5, h11, h47, h20639]
  have hrF : r ∉ F := by
    intro hm
    simp only [F, mem_insert, mem_singleton] at hm
    rcases hm with h | h | h | h <;> rw [h] at hrd <;> exact (by decide : ¬ _) hrd
  have hinsert := insert_subset_iff.mpr ⟨hrP, hF⟩
  have hc : (insert r F).card = 5 := by
    rw [card_insert_of_notMem hrF]
    decide
  have hr_three : 3 ∣ r + 1 := by omega
  have hterm : ∀ q ∈ insert r F, 1 ≤ (q + 1).factorization 3 := by
    intro q hq
    have hd : 3 ∣ q + 1 := by
      simp only [F, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact hr_three
      all_goals decide
    exact Nat.prime_three.factorization_pos_of_dvd (by omega) hd
  have hlow := sum_le_sum hterm
  have hlarge := sum_le_sum_of_subset_of_nonneg
    (f := fun q : ℕ => (q + 1).factorization 3) hinsert (fun _ _ _ => Nat.zero_le _)
  have hfive : (∑ _q ∈ insert r F, 1 : ℕ) = 5 := by simp [hc]
  omega

/-- No failed leaf-gap comparison survives the entire exponent window 124 through 126. -/
private theorem no_gap_124_to_126 {A B D : ℕ} {P L : Finset ℕ}
    (hAlo : 124 ≤ A) (hAhi : A ≤ 126) (hBhi : B ≤ 4)
    (hP : ∀ p ∈ P, p.Prime) (hL : L ⊆ P) (h5 : 5 ∈ P) (h11 : 11 ∈ P) (h13 : 13 ∈ P)
    (hlab : ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0)
    (hbudget : ∑ p ∈ P, (p + 1).factorization 3 ≤ 4)
    (hM : 3 ^ (5 - B) * (∏ q ∈ L, q) = 2 ^ (A + 7) + D)
    (hAdm :
      2 ≤ B ∧ 1 ≤ D ∧ D % 2 = 1 ∧ D ≤ 2 ^ (A - 121) ∧
      3 ^ (5 - B) ∣ 2 ^ (A + 7) + D ∧
      ¬ 3 ^ (6 - B) ∣ 2 ^ (A + 7) + D ∧
      ¬ 7 ∣ 2 ^ (A + 7) + D ∧ ¬ 17 ∣ 2 ^ (A + 7) + D ∧
      ¬ 23 ∣ 2 ^ (A + 7) + D ∧ ¬ 137 ∣ 2 ^ (A + 7) + D ∧
      ¬ 547 ∣ 2 ^ (A + 7) + D) : False := by
  obtain ⟨rfl, rfl, rfl⟩ :=
    gap_124_to_126_only_candidate hAlo hAhi hBhi hP hL h13 hlab hM hAdm
  exact no_gap_125_4_11 hP hL h5 h11 hbudget hM


end

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro hComplement hSparse hDense P ⟨hP, h3b, hlab⟩ h23 h137 h547
  dsimp only
  intro hSK
  by_cases h57 : 5 ∈ P ∧ 7 ∈ P
  swap
  · exact close_no_five_or_no_seven hP h3b hlab h23 (by tauto)
  obtain ⟨hp5, hp7⟩ := h57
  by_cases hhard : 11 ∈ P ∧ 13 ∈ P ∧ 17 ∉ P
  · obtain ⟨hp11, hp13, hn17⟩ := hhard
    let A := ∑ p ∈ P, (p + 1).factorization 2
    let B := ∑ p ∈ P, (p + 1).factorization 3
    let leaf := P.filter (fun q => ∀ p ∈ P, ¬ q ∣ p + 1)
    let M := 3 ^ (5 - B) * ∏ q ∈ leaf, q
    let D := M - 2 ^ (A + 7)
    have hcan := cancel_SK_and_gap hP h3b hlab
    obtain ⟨h2M, hD1, hMeq⟩ := hcan.1 hSK
    refine hcan.2 hSK ?_
    by_contra hfail
    have hB2 : 2 ≤ B := two_le_v3_sum hp5 hp11
    have hdvd3 : 3 ^ (5 - B) ∣ M := ⟨∏ q ∈ leaf, q, rfl⟩
    have hndvd3 : ¬ 3 ^ (6 - B) ∣ M := not_three_pow_succ_dvd_M hP h3b
    have hn2M : ¬ 2 ∣ M := not_dvd_M_of_notMem_leaf hP B Nat.prime_two (by decide)
      (fun hm => by have := (hP 2 (mem_filter.mp hm).1).2; omega)
    have h7nl : 7 ∉ leaf := seven_notMem_leaf hp13
    have hn7M : ¬ 7 ∣ M := not_dvd_M_of_notMem_leaf hP B (by decide) (by decide) h7nl
    have hn17M : ¬ 17 ∣ M := not_dvd_M_of_notMem_leaf hP B (by decide) (by decide)
      (fun hm => hn17 (mem_filter.mp hm).1)
    have hn23M : ¬ 23 ∣ M := not_dvd_M_of_notMem_leaf hP B (by decide) (by decide)
      (fun hm => h23 (mem_filter.mp hm).1)
    have hn137M : ¬ 137 ∣ M := not_dvd_M_of_notMem_leaf hP B (by decide) (by decide)
      (fun hm => h137 (mem_filter.mp hm).1)
    have hn547M : ¬ 547 ∣ M := not_dvd_M_of_notMem_leaf hP B (by norm_num) (by decide)
      (fun hm => h547 (mem_filter.mp hm).1)
    have hodd : D % 2 = 1 := by
      by_contra heven
      have h2A : 2 ^ (A + 7) = 2 * (64 * 2 ^ A) := by
        rw [two_pow_add A 7, show (2 : ℕ) ^ 7 = 128 by decide]
        ring
      change M = 2 ^ (A + 7) + D at hMeq
      rw [h2A] at hMeq
      exact hn2M ⟨64 * 2 ^ A + D / 2, by omega⟩
    have hdvd3' : 3 ^ (5 - B) ∣ 2 ^ (A + 7) + D := by rw [← hMeq]; exact hdvd3
    have hndvd3' : ¬ 3 ^ (6 - B) ∣ 2 ^ (A + 7) + D := by rw [← hMeq]; exact hndvd3
    have hAbands := small_A_bands_elim hB2 h3b hD1 hodd hdvd3' hndvd3' hfail
    have hmodInv : 3 ^ (5 - B) ∣ M ∧ ¬ 3 ^ (6 - B) ∣ M ∧ D % 2 = 1 ∧
        ¬ 7 ∣ M ∧ ¬ 17 ∣ M ∧ ¬ 23 ∣ M ∧ ¬ 137 ∣ M ∧ ¬ 547 ∣ M :=
      ⟨hdvd3, hndvd3, hodd, hn7M, hn17M, hn23M, hn137M, hn547M⟩
    have hAbands' : (B = 2 ∧ 126 ≤ A ∧ A ≠ 127) ∨ (B = 3 ∧ 126 ≤ A) ∨
        (B = 4 ∧ 124 ≤ A) := by
      rcases hAbands with hB | ⟨hB, hshort | hlong⟩ | hB
      · exact Or.inl hB
      · rcases hshort with ⟨ha, hd⟩
        change M = 2 ^ (A + 7) + D at hMeq
        change D = 1 at hd
        rw [hd] at hMeq
        have hm : 3 ^ 2 * (∏ q ∈ leaf, q) = 2 ^ 129 + 1 := by
          simpa only [M, hB, ha] using hMeq
        exact (no_gap_122 hP hlab hp13 hm).elim
      · exact Or.inr (Or.inl ⟨hB, hlong⟩)
      · exact Or.inr (Or.inr hB)
    have hwindow : ¬ (124 ≤ A ∧ A ≤ 126) := by
      rintro ⟨hAlo, hAhi⟩
      change ¬ 2 ^ (A + 7) < 2 ^ 128 * D at hfail
      change M = 2 ^ (A + 7) + D at hMeq
      have hD_ub : D ≤ 2 ^ (A - 121) := by
        have hexp : A + 7 = 128 + (A - 121) := by omega
        have hge : 2 ^ 128 * D ≤ 2 ^ (A + 7) := Nat.le_of_not_gt hfail
        rw [hexp, pow_add] at hge
        have hpow : (0 : ℕ) < 2 ^ 128 := by positivity
        nlinarith
      refine no_gap_124_to_126 hAlo hAhi h3b (fun p hp => (hP p hp).1)
        (filter_subset _ _) hp5 hp11 hp13 hlab h3b hMeq
        ⟨hB2, hD1, hodd, hD_ub, hdvd3', hndvd3', ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hMeq]; exact hn7M
      · rw [← hMeq]; exact hn17M
      · rw [← hMeq]; exact hn23M
      · rw [← hMeq]; exact hn137M
      · rw [← hMeq]; exact hn547M
    have hfinalBands : (B = 2 ∧ 128 ≤ A) ∨ (B = 3 ∧ 127 ≤ A) ∨
        (B = 4 ∧ 127 ≤ A) := by
      rcases hAbands' with ⟨hB, hA, hne⟩ | ⟨hB, hA⟩ | ⟨hB, hA⟩
      · exact Or.inl ⟨hB, by omega⟩
      · exact Or.inr (Or.inl ⟨hB, by omega⟩)
      · exact Or.inr (Or.inr ⟨hB, by omega⟩)
    by_cases hTrunk : 19 ∈ P ∧ 31 ∈ P ∧ 37 ∈ P ∧ 43 ∈ P
    · obtain ⟨h19, h31, h37, h43⟩ := hTrunk
      have hfront := main_trunk_certified h3b hp5 hp7 hp11 hp13 h19 h31 h37 h43 hSK
      exact hfail (hDense P ⟨hP, h3b, hlab⟩ h23 h137 h547 hp5 hp7 hp11 hp13 hn17
        h19 h31 h37 h43 hfront hfinalBands h7nl hmodInv h2M)
    · exact hfail (hSparse P ⟨hP, h3b, hlab⟩ h23 h137 h547 hp5 hp7 hp11 hp13 hn17
        hTrunk hfinalBands h7nl hmodInv h2M)
  · exact hComplement P ⟨hP, h3b, hlab⟩ h23 h137 h547 hp5 hp7 (by tauto) hSK


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R3
