import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4

open Finset

namespace OMA.E396R4H2

/-- A set of naturals below `T` whose elements are pairwise congruent modulo `q`
has at most `T / q + 1` elements (the quotient map `t ↦ t / q` is injective on it). -/
lemma card_le_of_mod_eq (S : Finset ℕ) (T q : ℕ) (hS : S ⊆ range T)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, a % q = b % q) : S.card ≤ T / q + 1 := by
  have h := Finset.card_le_card_of_injOn (s := S) (fun t => t / q) (t := range (T / q + 1)) ?_ ?_
  · simpa using h
  · intro a ha
    have haT : a < T := mem_range.mp (hS ha)
    simp only [coe_range, Set.mem_Iio]
    have : a / q ≤ T / q := Nat.div_le_div_right haT.le
    omega
  · intro a ha b hb hab
    have h1 := Nat.div_add_mod a q
    have h2 := Nat.div_add_mod b q
    have h3 := hmod a ha b hb
    simp only at hab
    rw [← h1, ← h2, hab, h3]

/-- The `t < T` with `q ∣ M * (t + 1) - c` form one residue class modulo `q` when `q` is
coprime to `M` and `c ≤ M`; hence there are at most `T / q + 1` of them. -/
lemma count_res (M c q T : ℕ) (hcop : Nat.Coprime q M) (hc : c ≤ M) :
    ((range T).filter (fun t => q ∣ M * (t + 1) - c)).card ≤ T / q + 1 := by
  apply card_le_of_mod_eq _ T q (filter_subset _ _)
  intro a ha b hb
  rw [mem_filter] at ha hb
  have hMa : c ≤ M * (a + 1) := le_trans hc (Nat.le_mul_of_pos_right M (Nat.succ_pos a))
  have hMb : c ≤ M * (b + 1) := le_trans hc (Nat.le_mul_of_pos_right M (Nat.succ_pos b))
  have ea : c ≡ M * (a + 1) [MOD q] := (Nat.modEq_iff_dvd' hMa).mpr ha.2
  have eb : c ≡ M * (b + 1) [MOD q] := (Nat.modEq_iff_dvd' hMb).mpr hb.2
  have eab : M * (a + 1) ≡ M * (b + 1) [MOD q] := ea.symm.trans eb
  have e1 : a + 1 ≡ b + 1 [MOD q] := Nat.ModEq.cancel_left_of_coprime hcop eab
  exact Nat.ModEq.add_right_cancel' 1 e1

/-- `T / n^2 + T / n ≤ T / (n - 1)` for `n ≥ 2` (natural-number telescoping step). -/
lemma step_ineq (T n : ℕ) (hn : 2 ≤ n) : T / n ^ 2 + T / n ≤ T / (n - 1) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hn' : 0 < n' := by omega
  simp only [Nat.add_sub_cancel]
  rw [Nat.le_div_iff_mul_le hn']
  have hq : T / (n' + 1) * (n' + 1) ≤ T := Nat.div_mul_le_self T (n' + 1)
  have hm0 : T / (n' + 1) ^ 2 = T / (n' + 1) / (n' + 1) := by
    rw [Nat.div_div_eq_div_mul, sq]
  have hm : T / (n' + 1) ^ 2 * (n' + 1) ≤ T / (n' + 1) := by
    rw [hm0]; exact Nat.div_mul_le_self _ _
  set q := T / (n' + 1)
  set m := T / (n' + 1) ^ 2
  have : m * n' ≤ q := le_trans (Nat.mul_le_mul_left m (Nat.le_succ n')) hm
  nlinarith

lemma tele (T B : ℕ) (hB : 1 ≤ B) :
    ∀ N : ℕ, (∑ n ∈ Ioc B (B + N), T / n ^ 2) + T / (B + N) ≤ T / B := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (by omega)]
    have := step_ineq T (B + N + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    omega

lemma sum_div_sq_le (T B S : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ Ioc B S, T / n ^ 2) ≤ T / B := by
  rcases le_or_gt S B with h | h
  · rw [Finset.Ioc_eq_empty (by omega)]
    simp
  · obtain ⟨N, rfl⟩ : ∃ N, S = B + N := ⟨S - B, by omega⟩
    exact le_trans (Nat.le_add_right _ _) (tele T B hB N)

lemma sum_bound (T B S : ℕ) (hB : 1 ≤ B) :
    (∑ n ∈ Ioc B S, (T / n ^ 2 + 1)) ≤ T / B + S := by
  rw [Finset.sum_add_distrib]
  have h1 := sum_div_sq_le T B S hB
  simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Ioc]
  omega

end OMA.E396R4H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4.H2 := by
  intro k B M T hB hkM hsmooth
  classical
  set S := Nat.sqrt (M * T) with hSdef
  set P : ℕ → Prop :=
    fun t => ∃ i, i ≤ k + 1 ∧ ∃ p, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (t + 1) - 1 - i with hPdef
  refine ⟨(range T).filter P, filter_subset _ _, ?_, ?_⟩
  · have hsub : (range T).filter P ⊆ (range (k + 2)).biUnion (fun i => (Ioc B S).biUnion
        (fun p => (range T).filter (fun t => p.Prime ∧ p ^ 2 ∣ M * (t + 1) - (1 + i)))) := by
      intro t ht
      rw [mem_filter, mem_range] at ht
      obtain ⟨htT, i, hi, p, hp, hBp, hdvd⟩ := ht
      have hpos : 0 < M * (t + 1) - 1 - i := by
        have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        omega
      have hle : p ^ 2 ≤ M * (t + 1) - 1 - i := Nat.le_of_dvd hpos hdvd
      have hMT : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M htT
      have hpS : p ≤ S := by
        rw [hSdef, Nat.le_sqrt]
        rw [sq] at hle
        omega
      rw [mem_biUnion]
      refine ⟨i, mem_range.mpr (by omega), ?_⟩
      rw [mem_biUnion]
      refine ⟨p, mem_Ioc.mpr ⟨hBp, hpS⟩, ?_⟩
      rw [mem_filter, mem_range]
      refine ⟨htT, hp, ?_⟩
      rwa [Nat.sub_sub] at hdvd
    have hinner : ∀ i ∈ range (k + 2), ∀ p ∈ Ioc B S,
        ((range T).filter (fun t => p.Prime ∧ p ^ 2 ∣ M * (t + 1) - (1 + i))).card
          ≤ T / p ^ 2 + 1 := by
      intro i hi p hpI
      rw [mem_range] at hi
      rw [mem_Ioc] at hpI
      by_cases hp : p.Prime
      · have hcop : Nat.Coprime (p ^ 2) M := by
          apply Nat.Coprime.pow_left
          rw [Nat.Prime.coprime_iff_not_dvd hp]
          intro hpM
          have := hsmooth p hp hpM
          omega
        calc ((range T).filter (fun t => p.Prime ∧ p ^ 2 ∣ M * (t + 1) - (1 + i))).card
            ≤ ((range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - (1 + i))).card := by
              apply card_le_card
              intro t ht
              rw [mem_filter] at ht ⊢
              exact ⟨ht.1, ht.2.2⟩
          _ ≤ T / p ^ 2 + 1 := OMA.E396R4H2.count_res M (1 + i) (p ^ 2) T hcop (by omega)
      · have : (range T).filter (fun t => p.Prime ∧ p ^ 2 ∣ M * (t + 1) - (1 + i)) = ∅ := by
          apply filter_false_of_mem
          intro t _ h
          exact hp h.1
        rw [this]
        simp
    calc ((range T).filter P).card
        ≤ ((range (k + 2)).biUnion (fun i => (Ioc B S).biUnion
            (fun p => (range T).filter
              (fun t => p.Prime ∧ p ^ 2 ∣ M * (t + 1) - (1 + i))))).card := card_le_card hsub
      _ ≤ ∑ i ∈ range (k + 2), ((Ioc B S).biUnion
            (fun p => (range T).filter
              (fun t => p.Prime ∧ p ^ 2 ∣ M * (t + 1) - (1 + i)))).card := card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 2), ∑ p ∈ Ioc B S,
            ((range T).filter (fun t => p.Prime ∧ p ^ 2 ∣ M * (t + 1) - (1 + i))).card := by
          apply sum_le_sum
          intro i _
          exact card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 2), ∑ p ∈ Ioc B S, (T / p ^ 2 + 1) := by
          apply sum_le_sum
          intro i hi
          apply sum_le_sum
          intro p hp
          exact hinner i hi p hp
      _ ≤ ∑ i ∈ range (k + 2), (T / B + S + 1) := by
          apply sum_le_sum
          intro i _
          have := OMA.E396R4H2.sum_bound T B S (by omega)
          omega
      _ = (k + 2) * (T / B + Nat.sqrt (M * T) + 1) := by
          rw [sum_const, card_range, smul_eq_mul]
  · intro t ht hnot p hp hBp i hi hdvd
    exact hnot (mem_filter.mpr ⟨mem_range.mpr ht, i, hi, p, hp, hBp, hdvd⟩)

