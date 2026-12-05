import FormalConjectures.ErdosProblems.«305»

open Finset Erdos305

private lemma exists_rep : ∀ a b : ℕ, a < b →
    ∃ E : Finset ℕ, (∀ n ∈ E, b ≤ a * n ∧ 0 < n) ∧ ∑ n ∈ E, (1 : ℚ) / n = a / b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b ha
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · exact ⟨∅, by simp, by simp⟩
    have hb0 : (0 : ℚ) < b := by exact_mod_cast ha0.trans ha
    by_cases h : a ∣ b
    · obtain ⟨q, rfl⟩ := h
      have hq : 0 < q := by nlinarith
      exact ⟨{q}, by simp [hq], by simp; field_simp⟩
    · let q := b / a + 1
      have hq0 : 0 < q := Nat.succ_pos _
      have hba : b < a * q := by dsimp [q]; linarith [Nat.div_add_mod b a, Nat.mod_lt b ha0]
      have hrem : a * q - b < a := by
        have : 0 < b % a := Nat.pos_of_ne_zero fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        have := Nat.div_add_mod b a; dsimp [q]; rw [Nat.mul_add, Nat.mul_one]; omega
      obtain ⟨E, hE, hsum⟩ := ih (a * q - b) hrem (b * q) (by nlinarith)
      have hlt : ∀ n ∈ E, q < n := fun n hn => by nlinarith [(hE n hn).1, (hE n hn).2]
      refine ⟨insert q E, fun n hn => ?_, ?_⟩
      · rcases mem_insert.mp hn with rfl | hn
        · exact ⟨hba.le, hq0⟩
        · exact ⟨by nlinarith [hlt n hn], (hE n hn).2⟩
      · rw [sum_insert (fun hqE => (hlt q hqE).false), hsum, Nat.cast_sub hba.le]
        push_cast
        have hq' : (0 : ℚ) < q := by exact_mod_cast hq0
        field_simp; ring

theorem OMA.solution : type_of% @Erdos305.erdos_305.variants.prime_lower_bound := by
  classical
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with p hp3 hp
  set B := Dmax p
  have hrep : ∀ a ∈ Ico 1 p, ∃ E : Finset ℕ, 0 ∉ E ∧ (∀ n ∈ E, n ≤ B) ∧
      ∑ n ∈ E, (1 : ℚ) / n = a / p := fun a ha => by
    obtain ⟨E, hE, hs⟩ := exists_rep a p (mem_Ico.mp ha).2
    have hne : {B' | ∃ E : Finset ℕ, 0 ∉ E ∧ (∀ n ∈ E, n ≤ B') ∧
        ∑ n ∈ E, (1 : ℚ) / n = a / p}.Nonempty :=
      ⟨E.sup id, E, fun h0 => (hE 0 h0).2.false, fun n hn => le_sup (f := id) hn, hs⟩
    obtain ⟨E', h0, hb, hs'⟩ := Nat.sInf_mem hne
    exact ⟨E', h0, fun n hn => (hb n hn).trans (le_sup (f := fun a ↦ D a p) ha), hs'⟩
  choose! g hg0 hgb hgs using hrep
  have hcard := card_le_card_of_injOn (fun a => (g a).filter (p ∣ ·))
    (t := ((Ioc 0 B).filter (p ∣ ·)).powerset)
    (fun a ha => mem_powerset.mpr fun n hn => by
      obtain ⟨hng, hnd⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero fun h => hg0 a ha (h ▸ hng),
        hgb a ha n hng⟩, hnd⟩)
    (fun a ha a' ha' hφ => by
      have ha1 := mem_coe.mp ha; have ha1' := mem_coe.mp ha'
      set E := (g a).filter (¬ p ∣ ·); set E' := (g a').filter (¬ p ∣ ·)
      have hdiff : (a : ℚ) / p - a' / p = ∑ n ∈ E, (1 : ℚ) / n - ∑ n ∈ E', (1 : ℚ) / n := by
        have h1 := hgs a ha1; have h2 := hgs a' ha1'
        rw [← sum_filter_add_sum_filter_not (g a) (p ∣ ·)] at h1
        rw [← sum_filter_add_sum_filter_not (g a') (p ∣ ·)] at h2
        rw [← h1, ← h2, show (g a).filter (p ∣ ·) = (g a').filter (p ∣ ·) from hφ]; ring
      set M := ∏ n ∈ E ∪ E', n
      have hmul : ∀ S ⊆ E ∪ E', (M : ℚ) * ∑ n ∈ S, (1 : ℚ) / n = ((∑ n ∈ S, M / n : ℕ) : ℚ) :=
        fun S hS => by
          rw [mul_sum, Nat.cast_sum]
          refine sum_congr rfl fun n hn => ?_
          have hnd : ¬ p ∣ n := by
            rcases mem_union.mp (hS hn) with h | h <;> exact (mem_filter.mp h).2
          have hn0 : n ≠ 0 := fun h => hnd (h ▸ dvd_zero p)
          rw [Nat.cast_div (dvd_prod_of_mem _ (hS hn)) (by exact_mod_cast hn0), mul_one_div]
      have hq : ((a : ℚ) - a') * M = p * (((∑ n ∈ E, M / n : ℕ) : ℚ) - (∑ n ∈ E', M / n : ℕ)) := by
        rw [← hmul E subset_union_left, ← hmul E' subset_union_right, ← mul_sub, ← hdiff]
        have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp
      have hz : ((a : ℤ) - a') * M = p * ((∑ n ∈ E, M / n : ℕ) - (∑ n ∈ E', M / n : ℕ)) := by
        exact_mod_cast hq
      have hM : ¬ p ∣ M := fun hd => by
        obtain ⟨n, hn, hdn⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
        rcases mem_union.mp hn with h | h <;> exact (mem_filter.mp h).2 hdn
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ⟨_, hz⟩ with h | h
      · have := Int.eq_zero_of_abs_lt_dvd h
          (by rw [abs_lt]; constructor <;> linarith [(mem_Ico.mp ha1).2, (mem_Ico.mp ha1').2])
        omega
      · exact absurd (Int.natCast_dvd_natCast.mp h) hM)
  rw [card_powerset, Nat.Ioc_filter_dvd_card_eq_div, Nat.card_Ico] at hcard
  set K := B / p
  have hle : (p : ℝ) ≤ (2 : ℝ) ^ (2 * K) := by
    have : p ≤ 2 ^ (2 * K) := calc
      p ≤ 2 * (p - 1) := by omega
      _ ≤ (p - 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 ^ K) ^ 2 := Nat.pow_le_pow_left hcard 2
      _ = 2 ^ (2 * K) := by rw [← pow_mul, mul_comm]
    exact_mod_cast this
  have hlog : Real.log p ≤ 2 * (K : ℝ) := by
    have := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at this; push_cast at this
    nlinarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num), Nat.cast_nonneg (α := ℝ) K]
  have hKp : (K : ℝ) * p ≤ B := by exact_mod_cast Nat.div_mul_le_self B p
  nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast (by omega : 1 ≤ p))]
