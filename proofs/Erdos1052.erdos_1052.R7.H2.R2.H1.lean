import OMAReductions.R_Erdos1052_erdos_1052_R7_H2_R2
import Mathlib

/-! Proof of `OMA.R_Erdos1052_erdos_1052_R7_H2_R2.H1`. -/

open Finset

private lemma factor2_ge_one {p : ℕ} (hp6 : p % 6 = 1) : 1 ≤ (1 + p).factorization 2 :=
  (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp (by omega)

private lemma factor2_eq {n k m : ℕ} (h : n = 2 ^ k * m) (hm : ¬ 2 ∣ m) (hm0 : m ≠ 0) :
    n.factorization 2 = k := by
  rw [h, Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

private lemma prod_le_prod_subset {s t : Finset ℕ} {f : ℕ → ℚ} (h : s ⊆ t)
    (hf : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← prod_sdiff h]
  have h1 : ∀ u : Finset ℕ, (∀ x ∈ u, (1 : ℚ) ≤ f x) → 1 ≤ ∏ x ∈ u, f x := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro _; simp
    | @insert a u ha ih =>
      intro hu
      rw [prod_insert ha]
      have ha1 := hu a (mem_insert_self a u)
      have hu1 := ih fun x hx => hu x (mem_insert_of_mem hx)
      nlinarith
  have h1' := h1 (t \ s) fun x hx => hf x (mem_sdiff.mp hx).1
  have h0' := h1 s fun x hx => hf x (h hx)
  nlinarith

private lemma prod_ico_tele (k : ℕ) :
    ∏ n ∈ Ico 10 (10 + k), (((n : ℚ) / (n - 1)) / (((n + 1 : ℕ) : ℚ) / n)) =
      ((10 : ℚ) / 9) / (((10 + k : ℕ) : ℚ) / ((10 + k : ℕ) - 1)) := by
  induction k with
  | zero => simp; norm_num
  | succ k ih =>
    have hins : Ico 10 (10 + (k + 1)) = insert (10 + k) (Ico 10 (10 + k)) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    rw [hins, prod_insert (by simp), ih, mul_comm]
    have h1 : (((10 + k : ℕ) : ℚ) / ((10 + k : ℕ) - 1)) ≠ 0 := by
      have : (10 : ℚ) ≤ (10 + k : ℕ) := by exact_mod_cast (by omega : 10 ≤ 10 + k)
      exact div_ne_zero (by linarith) (by linarith)
    have h3 : ((((10 + (k + 1) : ℕ) : ℚ) - 1)) = ((10 + k : ℕ) : ℚ) := by push_cast; ring
    have h4 : (((10 + (k + 1) : ℕ) : ℚ)) = (((10 + k + 1 : ℕ) : ℚ)) := by push_cast; ring
    rw [h3, h4]
    exact div_mul_div_cancel₀ h1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R7_H2_R2.H1 := by
  refine ⟨?_, ?_⟩
  · intro R e hR
    let M := R.sup id + 10
    let h : ℕ → ℚ := fun n =>
      if n = 5 then 26 / 25 else if n = 7 then 50 / 49 else
        ((n : ℚ) / (n - 1)) / (((n + 1 : ℕ) : ℚ) / n)
    have hge1 : ∀ n ∈ insert 5 (insert 7 (Ico 10 M)), (1 : ℚ) ≤ h n := by
      intro n hn
      simp only [mem_insert, mem_Ico] at hn
      rcases hn with rfl | rfl | ⟨hn10, _⟩
      · norm_num [h]
      · norm_num [h]
      · have hne5 : n ≠ 5 := by omega
        have hne7 : n ≠ 7 := by omega
        simp only [h, hne5, hne7, ↓reduceIte]
        have hnQ : (10 : ℚ) ≤ n := by exact_mod_cast hn10
        have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
        have h2 : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) / n := by positivity
        rw [le_div_iff₀ h2, one_mul, div_le_div_iff₀ (by linarith) h1]
        push_cast; nlinarith
    have hle : ∀ q ∈ R, 1 + 1 / ((q ^ e q : ℕ) : ℚ) ≤ h q := by
      intro q hq
      obtain ⟨hqp, hq5, hqe⟩ := hR q hq
      have hpow : q ^ 2 ≤ q ^ e q := Nat.pow_le_pow_right (by omega) hqe
      have hsq : 1 + 1 / ((q ^ e q : ℕ) : ℚ) ≤ 1 + 1 / ((q ^ 2 : ℕ) : ℚ) := by
        have hpos : (0 : ℚ) < ((q ^ 2 : ℕ) : ℚ) := by positivity
        have hleQ : ((q ^ 2 : ℕ) : ℚ) ≤ ((q ^ e q : ℕ) : ℚ) := by exact_mod_cast hpow
        linarith [one_div_le_one_div_of_le hpos hleQ]
      refine hsq.trans ?_
      by_cases h5 : q = 5
      · subst h5; norm_num [h]
      · by_cases h7 : q = 7
        · subst h7; norm_num [h]
        · have hq10 : 10 ≤ q := by
            by_contra hlt
            have : q = 6 ∨ q = 8 ∨ q = 9 := by omega
            rcases this with rfl | rfl | rfl <;> norm_num at hqp
          simp only [h, h5, h7, ↓reduceIte]
          have hqQ : (10 : ℚ) ≤ q := by exact_mod_cast hq10
          push_cast
          have hd1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
          have hd2 : (0 : ℚ) < ((q : ℚ) + 1) / q := by positivity
          rw [le_div_iff₀ hd2]
          field_simp [hd1.ne', (by linarith : (q : ℚ) ≠ 0)]
          nlinarith
    have hsub : R ⊆ insert 5 (insert 7 (Ico 10 M)) := by
      intro q hq
      obtain ⟨hqp, hq5, _⟩ := hR q hq
      simp only [mem_insert, mem_Ico]
      by_cases h5 : q = 5
      · exact Or.inl h5
      · by_cases h7 : q = 7
        · exact Or.inr (Or.inl h7)
        · right; right
          have hq10 : 10 ≤ q := by
            by_contra hlt
            have : q = 6 ∨ q = 8 ∨ q = 9 := by omega
            rcases this with rfl | rfl | rfl <;> norm_num at hqp
          have hqle : q ≤ R.sup id := le_sup (f := id) hq
          omega
    calc
      ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ))
          ≤ ∏ q ∈ R, h q := prod_le_prod (fun q _ => by positivity) hle
      _ ≤ ∏ q ∈ insert 5 (insert 7 (Ico 10 M)), h q := prod_le_prod_subset hsub hge1
      _ = (26 / 25 : ℚ) * ((50 / 49 : ℚ) * ∏ n ∈ Ico 10 M, h n) := by
          rw [prod_insert (by simp), prod_insert (by simp)]
          norm_num [h]
      _ = (26 / 25 : ℚ) * ((50 / 49 : ℚ) *
            ∏ n ∈ Ico 10 (10 + R.sup id),
              (((n : ℚ) / (n - 1)) / (((n + 1 : ℕ) : ℚ) / n))) := by
          congr 2
          rw [show M = 10 + R.sup id by omega]
          refine prod_congr rfl fun n hn => ?_
          have hn10 : 10 ≤ n := (mem_Ico.mp hn).1
          have h5 : n ≠ 5 := by omega
          have h7 : n ≠ 7 := by omega
          simp only [h, h5, h7, ↓reduceIte]
      _ = (26 / 25 : ℚ) * ((50 / 49 : ℚ) *
            (((10 : ℚ) / 9) / (((10 + R.sup id : ℕ) : ℚ) / ((10 + R.sup id : ℕ) - 1)))) := by
          rw [prod_ico_tele]
      _ ≤ (26 / 25 : ℚ) * ((50 / 49 : ℚ) * (10 / 9 : ℚ)) := by
          have hM : (10 : ℚ) ≤ (10 + R.sup id : ℕ) := by exact_mod_cast (by omega : 10 ≤ 10 + R.sup id)
          have hge : (1 : ℚ) ≤ ((10 + R.sup id : ℕ) : ℚ) / ((10 + R.sup id : ℕ) - 1) := by
            rw [le_div_iff₀ (by linarith)]; linarith
          have hdiv : ((10 : ℚ) / 9) / (((10 + R.sup id : ℕ) : ℚ) / ((10 + R.sup id : ℕ) - 1)) ≤ 10 / 9 :=
            div_le_self (by norm_num) hge
          nlinarith
      _ = 520 / 441 := by norm_num
  · intro S hS
    have hv7 : (1 + 7 : ℕ).factorization 2 = 3 := factor2_eq (m := 1) (by norm_num) (by norm_num) (by norm_num)
    have hv13 : (1 + 13 : ℕ).factorization 2 = 1 := factor2_eq (m := 7) (by norm_num) (by norm_num) (by norm_num)
    have hv19 : (1 + 19 : ℕ).factorization 2 = 2 := factor2_eq (m := 5) (by norm_num) (by norm_num) (by norm_num)
    have hv31 : (1 + 31 : ℕ).factorization 2 = 5 := factor2_eq (m := 1) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨?_, ?_⟩
    · rw [← prod_pow_eq_pow_sum]
      refine prod_le_prod (fun p _ => by positivity) fun p hp => ?_
      obtain ⟨_, hp7, hp6⟩ := hS p hp
      by_cases h13 : 13 ≤ p
      · have hk := factor2_ge_one hp6
        have h1 : 1 + 1 / (p : ℚ) ≤ (14 / 13 : ℚ) ^ 1 := by
          have hpQ : (13 : ℚ) ≤ p := by exact_mod_cast h13
          have : (1 : ℚ) / p ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) hpQ
          linarith
        exact h1.trans (pow_le_pow_right₀ (by norm_num) hk)
      · have h7 : p = 7 := by omega
        subst h7; rw [hv7]; norm_num
    · intro hB
      let f : ℕ → ℚ := fun p =>
        if p = 7 then (8 / 7) / (38 / 37) ^ 3 else
        if p = 13 then (14 / 13) / (38 / 37) else 1
      have hterm : ∀ p ∈ S,
          1 + 1 / (p : ℚ) ≤ f p * (38 / 37 : ℚ) ^ (1 + p).factorization 2 := by
        intro p hp
        obtain ⟨hpp, hp7, hp6⟩ := hS p hp
        by_cases h7 : p = 7
        · subst h7; rw [hv7]; norm_num [f]
        · by_cases h13 : p = 13
          · subst h13; rw [hv13]; norm_num [f]
          · by_cases h19 : p = 19
            · subst h19; rw [hv19]; norm_num [f]
            · by_cases h31 : p = 31
              · subst h31; rw [hv31]; norm_num [f]
              · have hp37 : 37 ≤ p := by
                  by_contra hlt
                  have : p = 25 := by omega
                  subst this; norm_num at hpp
                simp only [f, h7, h13, ↓reduceIte, one_mul]
                have hk := factor2_ge_one hp6
                have h1 : 1 + 1 / (p : ℚ) ≤ (38 / 37 : ℚ) ^ 1 := by
                  have hpQ : (37 : ℚ) ≤ p := by exact_mod_cast hp37
                  have : (1 : ℚ) / p ≤ 1 / 37 := one_div_le_one_div_of_le (by norm_num) hpQ
                  linarith
                exact h1.trans (pow_le_pow_right₀ (by norm_num) hk)
      have hf1 : ∀ p, (1 : ℚ) ≤ f p := by
        intro p; dsimp only [f]; split_ifs <;> norm_num
      have hfprod : ∏ p ∈ S, f p ≤ f 7 * f 13 := by
        have hsub : ∏ p ∈ S, f p = ∏ p ∈ S ∩ ({7, 13} : Finset ℕ), f p := by
          symm
          refine prod_subset inter_subset_left fun p hpS hpnot => ?_
          have hne : p ≠ 7 ∧ p ≠ 13 := by
            constructor <;> (rintro rfl; exact hpnot (mem_inter.mpr ⟨hpS, by simp⟩))
          simp [f, hne.1, hne.2]
        rw [hsub]
        calc
          ∏ p ∈ S ∩ ({7, 13} : Finset ℕ), f p
              ≤ ∏ p ∈ ({7, 13} : Finset ℕ), f p :=
                prod_le_prod_subset inter_subset_right fun p _ => hf1 p
          _ = f 7 * f 13 := by simp
      calc
        ∏ p ∈ S, (1 + 1 / (p : ℚ))
            ≤ ∏ p ∈ S, (f p * (38 / 37 : ℚ) ^ (1 + p).factorization 2) :=
              prod_le_prod (fun p _ => by positivity) hterm
        _ = (∏ p ∈ S, f p) * (38 / 37 : ℚ) ^ (∑ p ∈ S, (1 + p).factorization 2) := by
              rw [prod_mul_distrib, prod_pow_eq_pow_sum]
        _ ≤ (f 7 * f 13) * (38 / 37 : ℚ) ^ 15 :=
              mul_le_mul hfprod (pow_le_pow_right₀ (by norm_num) hB) (by positivity) (by norm_num [f])
        _ < 7056 / 4225 := by norm_num [f]
