import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1
-- Credit: @cole-dexter

/-!
Path-weight forcing for unitary perfect n = 2 ^ a * 3 ^ 7 * (simple odd primes), a >= 20.

Proved here without hypotheses (lemma `core7`, used by `main`): if a >= 20 then 5 and 7 divide n,
whatever the parity of a. The kernel gives 3 ^ 7 + 1 = 4 * 547, 547 + 1 = 4 * 137,
137 + 1 = 2 * 3 * 23, so the simple primes other than 23 and 137 carry at most five units of 3 in
their p + 1. The Graham path bound `master_gen` is applied with the exact weights of the closed
chain 23 <- 137 <- 547, with weight 4/3 at 5, 8/7 at 11, (18/17)(68/66) at 17,
(8/7)(14/13)(104/102) at 7, (14/13)(104/102) at 13, and every other unit of 3 spent on a leaf
costing at most 2089/2000. If 7 or 5 is missing the total abundancy is at most 1.9833 < 2.
In the step a = 2 ^ 20 * u with u odd, so a >= 20. The remaining family is split on 13.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen mersenne_bound one_add_le_B B_anti
  two_pow_of_no_odd_prime kernel_balance_one two_dvd_of_isUnitaryPerfect)

-- H1: the family of the step with 5, 7 and 13 dividing n.
def H1 : Prop := ∃ B : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) →
    n.factorization 3=7 → Odd u → padicValNat 2 n=1048576*u →
    5 ∣ n → 7 ∣ n → 13 ∣ n →
    ∀ q : ℕ, q.Prime → 1373<q → q ∣ u → q≤B

-- H2: the family of the step with 5 and 7 dividing n and 13 not dividing n.
def H2 : Prop := ∃ B : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) →
    n.factorization 3=7 → Odd u → padicValNat 2 n=1048576*u →
    5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    ∀ q : ℕ, q.Prime → 1373<q → q ∣ u → q≤B

lemma hK3 (e : ℕ) : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) := by
  intro c hc hd
  exact Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow hd))

lemma ge_of_dvd5 {p : ℕ} (hp : p.Prime) (h : 5 ∣ p + 1) : 19 ≤ p := by
  by_contra hlt
  have h' : p = 4 ∨ p = 9 ∨ p = 14 := by omega
  rcases h' with rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd7 {p : ℕ} (hp : p.Prime) (h : 7 ∣ p + 1) (h13 : p ≠ 13) : 41 ≤ p := by
  by_contra hlt
  have h' : p = 6 ∨ p = 20 ∨ p = 27 ∨ p = 34 := by omega
  rcases h' with rfl | rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd11 {p : ℕ} (hp : p.Prime) (h : 11 ∣ p + 1) : 43 ≤ p := by
  by_contra hlt
  have h' : p = 10 ∨ p = 21 ∨ p = 32 := by omega
  rcases h' with rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd13 {p : ℕ} (hp : p.Prime) (h : 13 ∣ p + 1) : 103 ≤ p := by
  by_contra hlt
  have h' : p = 12 ∨ p = 25 ∨ p = 38 ∨ p = 51 ∨ p = 64 ∨ p = 77 ∨ p = 90 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd17 {p : ℕ} (hp : p.Prime) (h : 17 ∣ p + 1) : 67 ≤ p := by
  by_contra hlt
  have h' : p = 16 ∨ p = 33 ∨ p = 50 := by omega
  rcases h' with rfl | rfl | rfl <;> norm_num at hp

lemma ge_of_dvd23 {p : ℕ} (hp : p.Prime) (h : 23 ∣ p + 1) : 137 ≤ p := by
  by_contra hlt
  have h' : p = 22 ∨ p = 45 ∨ p = 68 ∨ p = 91 ∨ p = 114 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp

lemma pay_cases {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h3 : 3 ∣ q + 1)
    (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3} : Finset ℕ)) :
    q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 23 ∨ 47 ≤ q := by
  have h29 : q ≠ 29 := by
    rintro rfl
    have := hleaf 5 (by norm_num) (by norm_num) (by norm_num)
    simp at this
  have h41 : q ≠ 41 := by
    rintro rfl
    have := hleaf 7 (by norm_num) (by norm_num) (by norm_num)
    simp at this
  by_contra h
  rw [not_or, not_or, not_or, not_or, not_le] at h
  obtain ⟨h5, h11, h17, h23, hlt⟩ := h
  have h' : q = 8 ∨ q = 14 ∨ q = 20 ∨ q = 26 ∨ q = 32 ∨ q = 35 ∨ q = 38 ∨ q = 44 := by omega
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hq

lemma prod_le_of_subset {s t : Finset ℕ} {f : ℕ → ℚ} (h : s ⊆ t) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff h]
  have hone : (1 : ℚ) ≤ ∏ i ∈ t \ s, f i := by
    refine Finset.prod_induction f (fun x => (1 : ℚ) ≤ x) ?_ (le_refl 1) ?_
    · intro a b ha hb
      exact one_le_mul_of_one_le_of_one_le ha hb
    · intro i hi
      exact h1 i (Finset.mem_sdiff.mp hi).1
  calc ∏ i ∈ s, f i = 1 * ∏ i ∈ s, f i := (one_mul _).symm
    _ ≤ (∏ i ∈ t \ s, f i) * ∏ i ∈ s, f i :=
      mul_le_mul_of_nonneg_right hone (Finset.prod_nonneg h0)

lemma fprod3 (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s, f x).factorization 3 = ∑ x ∈ s, (f x).factorization 3 := by
  rw [Nat.factorization_prod hf, Finsupp.finsetSum_apply]

lemma sum_v3_le {e m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    (2 ^ m + 1).factorization 3 + ∑ p ∈ P, (p + 1).factorization 3 ≤ e := by
  have hcon := congrArg (fun x => x.factorization 3) E
  have hl1 : 2 ^ m + 1 ≠ 0 := by positivity
  have hl2 : (1 + 3 ^ e : ℕ) ≠ 0 := by positivity
  have hl3 : (∏ p ∈ P, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hr1 : (2 ^ (m + 1) : ℕ) ≠ 0 := by positivity
  have hr2 : (3 ^ e : ℕ) ≠ 0 := by positivity
  have hr3 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  rw [Nat.factorization_mul (mul_ne_zero hl1 hl2) hl3, Nat.factorization_mul hl1 hl2,
    Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
    fprod3 P (fun p => p + 1) (fun p _ => by omega)] at hcon
  rw [Nat.factorization_mul (mul_ne_zero hr1 hr2) hr3, Nat.factorization_mul hr1 hr2,
    Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
    fprod3 P (fun p => p) (fun p hp => (hP p hp).1.ne_zero)] at hcon
  have hz_2pow : ((2 ^ (m + 1) : ℕ)).factorization 3 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have := Nat.prime_three.dvd_of_dvd_pow hd
    norm_num at this
  have hz_3e : ((3 ^ e : ℕ)).factorization 3 = e := by
    rw [Nat.Prime.factorization_pow Nat.prime_three]
    simp
  have hz_prodP : ∑ p ∈ P, p.factorization 3 = 0 := Finset.sum_eq_zero fun p hp =>
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      h3P (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd) ▸ hp)
  rw [hz_2pow, hz_3e, hz_prodP] at hcon
  omega

lemma core7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hm : 20 ≤ m)
    (hbad : 7 ∉ P ∨ 5 ∉ P) : False := by
  classical
  obtain ⟨S1, S2, S3, S4, -, -, S7, S8⟩ := facts hP (hK3 7) E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' =>
    h (Finset.mem_singleton.mp h')
  have h547P : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
  have h137P : 137 ∈ P :=
    S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P : 23 ∈ P :=
    S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  have hbud : ∑ q ∈ P \ {23, 137}, (q + 1).factorization 3 ≤ 5 := by
    have hsub : ({23, 137} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h23P
      · exact h137P
    have hsum := Finset.sum_sdiff hsub (f := fun q => (q + 1).factorization 3)
    have h := sum_v3_le hP h3P E
    rw [Finset.sum_insert (by norm_num), Finset.sum_singleton] at hsum
    have hf23 : 1 ≤ ((23 + 1 : ℕ)).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by norm_num) (by norm_num)
    have hf137 : 1 ≤ ((137 + 1 : ℕ)).factorization 3 :=
      Nat.prime_three.factorization_pos_of_dvd (by norm_num) (by norm_num)
    omega
  obtain ⟨b7, hb7P, hb7N⟩ : ∃ b : ℚ, (7 ∈ P → b = 8 / 7 * (14 / 13 * (104 / 102))) ∧
      (7 ∉ P → b = 1) := by
    by_cases h : 7 ∈ P
    · exact ⟨8 / 7 * (14 / 13 * (104 / 102)), fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨1, fun h' => absurd h' h, fun _ => rfl⟩
  obtain ⟨c5, hc5P, hc5N⟩ : ∃ c : ℚ, (5 ∈ P → c = 4 / 3) ∧ (5 ∉ P → c = 2089 / 2000) := by
    by_cases h : 5 ∈ P
    · exact ⟨4 / 3, fun _ => rfl, fun h' => absurd h h'⟩
    · exact ⟨2089 / 2000, fun h' => absurd h' h, fun _ => rfl⟩
  have hb7 : 1 ≤ b7 ∧ b7 ≤ 8 / 7 * (14 / 13 * (104 / 102)) := by
    by_cases h : 7 ∈ P
    · rw [hb7P h]; norm_num
    · rw [hb7N h]; norm_num
  have hc5 : 2089 / 2000 ≤ c5 ∧ c5 ≤ 4 / 3 := by
    by_cases h : 5 ∈ P
    · rw [hc5P h]; norm_num
    · rw [hc5N h]; norm_num
  have hbc : b7 * c5 ≤ 4 / 3 := by
    rcases hbad with h | h
    · rw [hb7N h]; linarith [hc5.2]
    · rw [hc5N h]
      have := hb7.2
      have e : (8 : ℚ) / 7 * (14 / 13 * (104 / 102)) * (2089 / 2000) ≤ 4 / 3 := by norm_num
      nlinarith
  let β : ℕ → ℚ := fun p =>
    if p = 3 then 1 else if p = 5 then 4 / 3 else if p = 7 then b7
    else if p = 13 then 14 / 13 * (104 / 102)
    else if p = 11 then 8 / 7
    else if p = 17 then 18 / 17 * (68 / 66)
    else if p = 23 then 24 / 23 * (138 / 137 * (548 / 547))
    else if p = 137 then 138 / 137 * (548 / 547)
    else if p = 547 then 548 / 547
    else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have hβ3 : β 3 = 1 := by simp [β]
  have hβ5 : β 5 = 4 / 3 := by simp [β]
  have hβ7 : β 7 = b7 := by simp [β]
  have hβ13 : β 13 = 14 / 13 * (104 / 102) := by simp [β]
  have hβ11 : β 11 = 8 / 7 := by simp [β]
  have hβ17 : β 17 = 18 / 17 * (68 / 66) := by simp [β]
  have hβ23 : β 23 = 24 / 23 * (138 / 137 * (548 / 547)) := by simp [β]
  have hβ137 : β 137 = 138 / 137 * (548 / 547) := by simp [β]
  have hβ547 : β 547 = 548 / 547 := by simp [β]
  have hβB : ∀ p : ℕ, p ≠ 3 → p ≠ 5 → p ≠ 7 → p ≠ 13 → p ≠ 11 → p ≠ 17 → p ≠ 23 → p ≠ 137 → p ≠ 547 →
      β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h3 h5 h7 h13 h11 h17 h23 h137 h547 => by
      simp [β, h3, h5, h7, h13, h11, h17, h23, h137, h547]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases h3 : p = 3
    · exact absurd (h3 ▸ hp) h3P
    by_cases h5 : p = 5
    · subst h5; rw [hβ5]; norm_num
    by_cases h7 : p = 7
    · subst h7; rw [hβ7, hb7P hp]; norm_num
    by_cases h13 : p = 13
    · subst h13; rw [hβ13]; norm_num
    by_cases h11 : p = 11
    · subst h11; rw [hβ11]; norm_num
    by_cases h17 : p = 17
    · subst h17; rw [hβ17]; norm_num
    by_cases h23 : p = 23
    · subst h23; rw [hβ23]; norm_num
    by_cases h137 : p = 137
    · subst h137; rw [hβ137]; norm_num
    by_cases h547 : p = 547
    · subst h547; rw [hβ547]; norm_num
    · rw [hβB p h3 h5 h7 h13 h11 h17 h23 h137 h547]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen (N := {3}) hP (hK3 7) (by positivity) E β hB
    (fun p hp c hc hcd _ hne => by
      have hpp := (hP p hp).1
      have hup := (hB p hp).2
      by_cases h3 : c = 3
      · exact absurd (h3 ▸ hc) h3P
      by_cases h5 : c = 5
      · subst h5
        have hge := ge_of_dvd5 hpp hcd
        have h19 : β p ≤ 10 / 9 := hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
        rw [hβ5]
        have e : (1 + 1 / ((5 : ℕ) : ℚ)) = 6 / 5 := by norm_num
        rw [e]; linarith
      by_cases h7 : c = 7
      · subst h7
        rw [hβ7, hb7P hc]
        have e : (1 + 1 / ((7 : ℕ) : ℚ)) = 8 / 7 := by norm_num
        rw [e]
        by_cases hp13 : p = 13
        · subst hp13
          rw [hβ13]
        · have hge := ge_of_dvd7 hpp hcd hp13
          have h41 : β p ≤ 21 / 20 :=
            hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
          have e2 : (8 : ℚ) / 7 * (21 / 20) ≤ 8 / 7 * (14 / 13 * (104 / 102)) := by norm_num
          linarith
      by_cases h13 : c = 13
      · subst h13
        have hge := ge_of_dvd13 hpp hcd
        have h103 : β p ≤ 104 / 102 :=
          hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
        rw [hβ13]
        have e : (1 + 1 / ((13 : ℕ) : ℚ)) = 14 / 13 := by norm_num
        rw [e]; linarith
      by_cases h11 : c = 11
      · subst h11
        have hge := ge_of_dvd11 hpp hcd
        have h43 : β p ≤ 44 / 42 := hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
        rw [hβ11]
        have e : (1 + 1 / ((11 : ℕ) : ℚ)) = 12 / 11 := by norm_num
        rw [e]; linarith
      by_cases h17 : c = 17
      · subst h17
        have hge := ge_of_dvd17 hpp hcd
        have h67 : β p ≤ 68 / 66 := hup.trans ((B_anti (by norm_num) hge).trans (by norm_num))
        rw [hβ17]
        have e : (1 + 1 / ((17 : ℕ) : ℚ)) = 18 / 17 := by norm_num
        rw [e]; linarith
      by_cases h23 : c = 23
      · subst h23
        have hp137 : p = 137 := S3 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 137
          h137P hcd (by norm_num)
        subst hp137
        rw [hβ23, hβ137]; norm_num
      by_cases h137 : c = 137
      · subst h137
        have hp547 : p = 547 := S3 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 547
          h547P hcd (by norm_num)
        subst hp547
        rw [hβ137, hβ547]; norm_num
      by_cases h547 : c = 547
      · subst h547
        exact absurd hcd
          (S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num) p hp)
      · exact absurd (hβB c h3 h5 h7 h13 h11 h17 h23 h137 h547) hne)
  have hβpos : ∀ q ∈ P, 0 < β q := fun q hq =>
    lt_of_lt_of_le (by positivity) (hB q hq).1
  -- the Mersenne leaves
  have hβ31' : β 31 = 32 / 30 := by
    rw [hβB 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hβ127 : β 127 = 128 / 126 := by
    rw [hβB 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hM : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_of_mem_filter q hq))).1)
      (fun q hq => ?_) (fun q hq => ?_) ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
      refine two_pow_of_no_odd_prime (fun c hc hc2 hcd => ?_)
      have hc3 : c = 3 := Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)
      rw [hc3] at hcd
      exact hq3 hcd
    · have hqP := hLP (Finset.mem_of_mem_filter q hq)
      exact ⟨hβpos q hqP, (hB q hqP).2⟩
    · exact hβ3.ge
    · rw [hβ7]; exact hb7.1
    · rw [hβ31']; norm_num
    · rw [hβ127]; norm_num
  rw [hβ3, hβ7, hβ31', hβ127] at hM
  -- the paying leaf 23
  have hA : ∏ q ∈ (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => q ∈ ({23} : Finset ℕ)),
      β q ≤ 24 / 23 * (138 / 137 * (548 / 547)) := by
    have hsub : (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => q ∈ ({23} : Finset ℕ)) ⊆
        ({23} : Finset ℕ) := fun q hq => (Finset.mem_filter.mp hq).2
    have h1 : ∀ i ∈ ({23} : Finset ℕ), 1 ≤ β i := by
      intro i hi
      rw [Finset.mem_singleton.mp hi, hβ23]
      norm_num
    refine (prod_le_of_subset hsub (fun q hq => (hβpos q (hLP (Finset.mem_of_mem_filter q
      (Finset.mem_of_mem_filter q hq)))).le) h1).trans ?_
    rw [Finset.prod_singleton, hβ23]
  -- the other paying leaves
  set L' := (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => ¬ q ∈ ({23} : Finset ℕ))
    with hL'
  have hL'mem' : ∀ q ∈ L', q ∈ L ∧ 3 ∣ q + 1 ∧ q ≠ 23 := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq1
    exact ⟨hqL, hq3, fun h => hq2 (Finset.mem_singleton.mpr h)⟩
  have hL'mem : ∀ q ∈ L', q ∈ L ∧ 3 ∣ q + 1 := fun q hq =>
    ⟨(hL'mem' q hq).1, (hL'mem' q hq).2.1⟩
  have hL'sub : L' ⊆ P \ {23, 137} := by
    intro q hq
    obtain ⟨hqL, hq3, h23⟩ := hL'mem' q hq
    refine Finset.mem_sdiff.mpr ⟨hLP hqL, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨h23, ?_⟩
    rintro rfl
    have := hLleaf 137 hqL 23 (by norm_num) (by norm_num) (by norm_num)
    simp at this
  have hL'sum : ∑ q ∈ L', (q + 1).factorization 3 ≤ 5 :=
    (Finset.sum_le_sum_of_subset hL'sub).trans hbud
  have hval : ∀ q ∈ L', 1 ≤ (q + 1).factorization 3 := fun q hq =>
    Nat.prime_three.factorization_pos_of_dvd (by omega) (hL'mem q hq).2
  have hw : ∀ q ∈ L', q ≠ 5 → q ≠ 11 →
      0 ≤ β q ∧ β q ≤ (2089 / 2000 : ℚ) ^ (q + 1).factorization 3 := by
    intro q hq h5 h11
    obtain ⟨hqL, hq3, h23⟩ := hL'mem' q hq
    have hqP := hLP hqL
    refine ⟨(hβpos q hqP).le, ?_⟩
    rcases pay_cases (hP q hqP).1 (hP q hqP).2 hq3 (hLleaf q hqL) with h | h | h | h | hge
    · exact absurd h h5
    · exact absurd h h11
    · subst h
      have hf17 : 2 ≤ ((17 + 1 : ℕ)).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
      rw [hβ17]
      refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) hf17)
      norm_num
    · exact absurd h h23
    · refine ((hB q hqP).2.trans ((B_anti (by norm_num) hge).trans ?_)).trans
        (pow_le_pow_right₀ (by norm_num) (hval q hq))
      norm_num
  have key3 : ∀ S : Finset ℕ, S ⊆ L' → 5 ∉ S → 11 ∉ S →
      ∏ q ∈ S, β q ≤ (2089 / 2000 : ℚ) ^ (∑ q ∈ S, (q + 1).factorization 3) := by
    intro S hS h5 h11
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod
      (fun q hq => (hw q (hS hq) (fun h => h5 (h ▸ hq)) (fun h => h11 (h ▸ hq))).1)
      (fun q hq => (hw q (hS hq) (fun h => h5 (h ▸ hq)) (fun h => h11 (h ▸ hq))).2)
  have hBp : ∏ q ∈ L', β q ≤ c5 * (8 / 7) * (2089 / 2000) ^ 3 := by
    have hc5a := hc5.1
    by_cases h5 : 5 ∈ L'
    · have h5P : 5 ∈ P := hLP (hL'mem 5 h5).1
      have e5 := Finset.mul_prod_erase L' β h5
      have hs5 := Finset.add_sum_erase L' (fun q => (q + 1).factorization 3) h5
      have hv5 := hval 5 h5
      rw [← e5, hβ5, hc5P h5P]
      by_cases h11 : 11 ∈ L'.erase 5
      · have e11 := Finset.mul_prod_erase (L'.erase 5) β h11
        have hs11 := Finset.add_sum_erase (L'.erase 5) (fun q => (q + 1).factorization 3) h11
        have hv11 := hval 11 (Finset.mem_of_mem_erase h11)
        have hS := key3 ((L'.erase 5).erase 11)
          (fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
          (fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl)
          (fun h => (Finset.mem_erase.mp h).1 rfl)
        have hpow : (2089 / 2000 : ℚ) ^
            (∑ q ∈ (L'.erase 5).erase 11, (q + 1).factorization 3) ≤ (2089 / 2000 : ℚ) ^ 3 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rw [← e11, hβ11]
        have := hS.trans hpow
        nlinarith
      · have hS := key3 (L'.erase 5) (fun x hx => Finset.mem_of_mem_erase hx)
          (fun h => (Finset.mem_erase.mp h).1 rfl) h11
        have hpow : (2089 / 2000 : ℚ) ^ (∑ q ∈ L'.erase 5, (q + 1).factorization 3) ≤
            (2089 / 2000 : ℚ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        have e3 : (2089 / 2000 : ℚ) ^ 4 ≤ 8 / 7 * (2089 / 2000) ^ 3 := by norm_num
        have := (hS.trans hpow).trans e3
        nlinarith
    · by_cases h11 : 11 ∈ L'
      · have e11 := Finset.mul_prod_erase L' β h11
        have hs11 := Finset.add_sum_erase L' (fun q => (q + 1).factorization 3) h11
        have hv11 := hval 11 h11
        have hS := key3 (L'.erase 11) (fun x hx => Finset.mem_of_mem_erase hx)
          (fun h => h5 (Finset.mem_of_mem_erase h)) (fun h => (Finset.mem_erase.mp h).1 rfl)
        have hpow : (2089 / 2000 : ℚ) ^ (∑ q ∈ L'.erase 11, (q + 1).factorization 3) ≤
            (2089 / 2000 : ℚ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        have e3 : (2089 / 2000 : ℚ) ^ 4 = 2089 / 2000 * (2089 / 2000) ^ 3 := by norm_num
        rw [← e11, hβ11]
        have h1 := hS.trans hpow
        rw [e3] at h1
        have h2 : (2089 / 2000 : ℚ) * (2089 / 2000) ^ 3 ≤ c5 * (2089 / 2000) ^ 3 :=
          mul_le_mul_of_nonneg_right hc5a (by norm_num)
        nlinarith
      · have hS := key3 L' (fun x hx => hx) h5 h11
        have hpow : (2089 / 2000 : ℚ) ^ (∑ q ∈ L', (q + 1).factorization 3) ≤
            (2089 / 2000 : ℚ) ^ 5 := pow_le_pow_right₀ (by norm_num) hL'sum
        have e4 : (2089 / 2000 : ℚ) ^ 5 ≤ 2089 / 2000 * (8 / 7) * (2089 / 2000) ^ 3 := by norm_num
        have h2 : (2089 / 2000 : ℚ) * (8 / 7) * (2089 / 2000) ^ 3 ≤
            c5 * (8 / 7) * (2089 / 2000) ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc5a (by norm_num)) (by norm_num)
        linarith
  -- assembling
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β
  have hB0 : 0 ≤ ∏ q ∈ L', β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (hLP (hL'mem q hq).1)).le
  have hM0 : 0 ≤ ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (hLP (Finset.mem_of_mem_filter q hq))).le
  have hc50 : (0 : ℚ) ≤ c5 := by linarith [hc5.1]
  have hb70 : (0 : ℚ) ≤ b7 := by linarith [hb7.1]
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => 3 ∣ q + 1))
    (fun q => q ∈ ({23} : Finset ℕ)) β
  have hT : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤
      24 / 23 * (138 / 137 * (548 / 547)) * (c5 * (8 / 7) * (2089 / 2000) ^ 3) := by
    rw [← hsplit2]
    exact mul_le_mul hA hBp hB0 (by norm_num)
  have hLb : ∏ q ∈ L, β q ≤
      24 / 23 * (138 / 137 * (548 / 547)) * (c5 * (8 / 7) * (2089 / 2000) ^ 3) *
        (1 * b7 * (32 / 30) * (128 / 126) * (2048 / 2047)) := by
    rw [← hsplit]
    exact mul_le_mul hT hM hM0
      (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hc50 (by norm_num)) (by norm_num)))
  have hLb2 : ∏ q ∈ L, β q ≤
      24 / 23 * (138 / 137 * (548 / 547)) * (8 / 7 * (2089 / 2000) ^ 3) *
        (32 / 30 * (128 / 126) * (2048 / 2047)) * (4 / 3) := by
    refine hLb.trans ?_
    have e : (24 / 23 * (138 / 137 * (548 / 547)) * (c5 * (8 / 7) * (2089 / 2000) ^ 3) : ℚ) *
        (1 * b7 * (32 / 30) * (128 / 126) * (2048 / 2047)) =
        24 / 23 * (138 / 137 * (548 / 547)) * (8 / 7 * (2089 / 2000) ^ 3) *
        (32 / 30 * (128 / 126) * (2048 / 2047)) * (b7 * c5) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hbc (by norm_num)
  have hL0 : 0 ≤ ∏ q ∈ L, β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (hLP hq)).le
  have he : (1 : ℚ) + 1 / 2 ^ m ≤ 1 + 1 / 2 ^ 20 := by
    have : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
    linarith
  have hk : (((1 + 3 ^ 7 : ℕ) : ℚ)) / ((3 ^ 7 : ℕ) : ℚ) = 2188 / 2187 := by norm_num
  rw [hk] at hmain
  have hfin : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ q ∈ L, β q ≤
      (1 + 1 / 2 ^ 20) * (2188 / 2187) *
        (24 / 23 * (138 / 137 * (548 / 547)) * (8 / 7 * (2089 / 2000) ^ 3) *
        (32 / 30 * (128 / 126) * (2048 / 2047)) * (4 / 3)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right he (by norm_num)) hLb2 hL0 (by norm_num)
  have hnum : (1 + 1 / (2 : ℚ) ^ 20) * (2188 / 2187) *
        (24 / 23 * (138 / 137 * (548 / 547)) * (8 / 7 * (2089 / 2000) ^ 3) *
        (32 / 30 * (128 / 126) * (2048 / 2047)) * (4 / 3)) < 2 := by
    norm_num
  linarith

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩
  refine ⟨max B1 B2, fun n u hn hiff he hu hau q hq hq1 hqu => ?_⟩
  have hu1 : 1 ≤ u := by
    rcases hu with ⟨k, rfl⟩
    omega
  have hm20 : 20 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt2 : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨hpr, hr2, (hpr.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by rw [he]; decide), hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) with hP_def
  have hP_eq : P = (n.primeFactors.erase 2).erase 3 := by
    ext x
    simp [hP_def, Finset.mem_erase, and_comm]
  have h3P : 3 ∉ P := by
    rw [hP_eq]
    exact fun h => (Finset.mem_erase.mp h).1 rfl
  have memP_iff_dvd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → (p ∈ P ↔ p ∣ n) := by
    intro p hpp hp2 hp3
    rw [hP_eq, Finset.mem_erase, Finset.mem_erase, Nat.mem_primeFactors]
    exact ⟨fun ⟨_, _, _, hdn, _⟩ => hdn, fun hdn => ⟨hp3, hp2, hpp, hdn, hn0⟩⟩
  have key : (7 ∉ P ∨ 5 ∉ P) → False := core7 hP h3P E hm20
  have h7 : 7 ∣ n := by
    by_contra h
    exact key (Or.inl fun hmem =>
      h ((memP_iff_dvd 7 (by norm_num) (by norm_num) (by norm_num)).mp hmem))
  have h5 : 5 ∣ n := by
    by_contra h
    exact key (Or.inr fun hmem =>
      h ((memP_iff_dvd 5 (by norm_num) (by norm_num) (by norm_num)).mp hmem))
  by_cases h13 : 13 ∣ n
  · exact (h1 n u hn hiff he hu hau h5 h7 h13 q hq hq1 hqu).trans (le_max_left _ _)
  · exact (h2 n u hn hiff he hu hau h5 h7 h13 q hq hq1 hqu).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
