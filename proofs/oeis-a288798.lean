import OMAStatements.S_oeis_a288798
import Mathlib

namespace OMA.A288798Proof

open OMA.S_oeis_a288798

def admissible (l : List ℕ) : Set ℕ :=
  {k | 1 ≤ k ∧ k ∉ l ∧ 5 ≤ (Nat.dist (l.getLastD 0) k).primeFactors.card}

theorem admissible_iff {l : List ℕ} {k : ℕ} :
    k ∈ admissible l ↔
      1 ≤ k ∧ k ∉ l ∧ 5 ≤ (Nat.dist (l.getLastD 0) k).primeFactors.card :=
  Iff.rfl

theorem mem_le_sum : ∀ {l : List ℕ} {k : ℕ}, k ∈ l → k ≤ l.sum
  | [], _, h => by simp at h
  | b :: l, k, h => by
      simp only [List.mem_cons] at h
      simp only [List.sum_cons]
      rcases h with rfl | h
      · omega
      · exact le_trans (mem_le_sum h) (Nat.le_add_left _ _)

theorem five_factors_of_2310_dvd {s : ℕ} (hs : s ≠ 0) (hd : 2310 ∣ s) :
    5 ≤ s.primeFactors.card := by
  have hsub : ({2, 3, 5, 7, 11} : Finset ℕ) ⊆ s.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals
      apply Nat.mem_primeFactors.mpr
      refine ⟨by norm_num, ?_, hs⟩
      exact dvd_trans (by norm_num) hd
  have hc := Finset.card_le_card hsub
  norm_num at hc
  exact hc

theorem five_factors_of_2800733_dvd {s : ℕ} (hs : s ≠ 0) (hd : 2800733 ∣ s) :
    5 ≤ s.primeFactors.card := by
  have hsub : ({13, 17, 19, 23, 29} : Finset ℕ) ⊆ s.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals
      apply Nat.mem_primeFactors.mpr
      refine ⟨by norm_num, ?_, hs⟩
      exact dvd_trans (by norm_num) hd
  have hc := Finset.card_le_card hsub
  norm_num at hc
  exact hc

theorem modEq_iff_dvd_dist (d u v : ℕ) :
    u ≡ v [MOD d] ↔ d ∣ Nat.dist u v := by
  rcases le_total u v with huv | hvu
  · rw [Nat.dist_eq_sub_of_le huv, Nat.modEq_iff_dvd' huv]
  · rw [Nat.dist_eq_sub_of_le_right hvu, Nat.ModEq.comm, Nat.modEq_iff_dvd' hvu]

theorem pre_step (n : ℕ) (hn : 1 ≤ n) :
    pre (n + 1) = pre n ++ [sInf (admissible (pre n))] := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rfl

theorem a_first : a 1 = 1 := rfl

theorem a_step (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = sInf (admissible (pre n)) := by
  unfold a
  rw [pre_step n hn]
  simp

theorem admissible_nonempty (l : List ℕ) : (admissible l).Nonempty := by
  let x := l.getLastD 0
  let t := l.sum + 1
  let k := x + 2310 * t
  have hsum : l.sum < k := by
    dsimp [k, t]
    omega
  refine ⟨k, ?_⟩
  rw [admissible_iff]
  refine ⟨by dsimp [k, t]; omega, ?_, ?_⟩
  · intro hk
    exact (not_le_of_gt hsum) (mem_le_sum hk)
  · have hxk : x ≤ k := by
      dsimp [k]
      omega
    have hdist : Nat.dist x k = 2310 * t := by
      rw [Nat.dist_eq_sub_of_le hxk]
      dsimp [k]
      omega
    rw [show l.getLastD 0 = x by rfl, hdist]
    apply five_factors_of_2310_dvd
    · dsimp [t]
      omega
    · exact dvd_mul_right 2310 t

theorem a_step_mem (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) ∈ admissible (pre n) := by
  rw [a_step n hn]
  exact Nat.sInf_mem (admissible_nonempty _)

theorem a_step_le (n : ℕ) (hn : 1 ≤ n) {k : ℕ}
    (hk : k ∈ admissible (pre n)) : a (n + 1) ≤ k := by
  rw [a_step n hn]
  exact Nat.sInf_le hk

theorem pre_as_values (n : ℕ) :
    pre n = (List.range n).map fun i => a (i + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases n.eq_zero_or_pos with rfl | hn
      · rfl
      · rw [pre_step n hn, List.range_succ, List.map_append, ← ih]
        simp only [List.map_cons, List.map_nil]
        rw [a_step n hn]

theorem mem_pre_iff (n k : ℕ) :
    k ∈ pre n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = k := by
  rw [pre_as_values, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨i, hi, hin, rfl⟩
    refine ⟨i - 1, List.mem_range.mpr (by omega), ?_⟩
    congr 1
    omega

theorem a_positive (n : ℕ) (hn : 1 ≤ n) : 1 ≤ a n := by
  by_cases hfirst : n = 1
  · subst n
    exact le_of_eq a_first.symm
  · let r := n - 1
    have hr : 1 ≤ r := by
      dsimp [r]
      omega
    have hn_eq : n = r + 1 := by
      dsimp [r]
      omega
    rw [hn_eq]
    exact (admissible_iff.mp (a_step_mem r hr)).1

theorem values_ne_of_lt (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    a i ≠ a j := by
  intro heq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hnew := (admissible_iff.mp (a_step_mem r (by omega))).2.1
  apply hnew
  rw [← heq]
  exact (mem_pre_iff r (a i)).mpr ⟨i, hi, by omega, rfl⟩

theorem values_injective (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : a i = a j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (values_ne_of_lt i j hi h hij).elim
  · exact h
  · exact (values_ne_of_lt j i hj h hij.symm).elim

theorem preceding_values_fit (m : ℕ)
    (hprev : ∀ k, 1 ≤ k → k < m → ∃ n, 1 ≤ n ∧ a n = k) :
    ∃ T, 1 ≤ T ∧ ∀ k, 1 ≤ k → k < m → k ∈ pre T := by
  induction m with
  | zero =>
      exact ⟨1, by omega, by omega⟩
  | succ m ih =>
      rcases m.eq_zero_or_pos with rfl | hm
      · exact ⟨1, by omega, by omega⟩
      · have hprev' : ∀ k, 1 ≤ k → k < m → ∃ n, 1 ≤ n ∧ a n = k :=
          fun k hk hkm => hprev k hk (by omega)
        obtain ⟨T, hT, hcover⟩ := ih hprev'
        obtain ⟨j, hj, haj⟩ := hprev m hm (by omega)
        refine ⟨max T j, le_trans hT (le_max_left _ _), ?_⟩
        intro k hk hkm
        rw [mem_pre_iff]
        rcases lt_or_eq_of_le (by omega : k ≤ m) with hlt | rfl
        · obtain ⟨i, hi, hiT, hai⟩ := (mem_pre_iff T k).mp (hcover k hk hlt)
          exact ⟨i, hi, le_trans hiT (le_max_left _ _), hai⟩
        · exact ⟨j, hj, le_max_right _ _, haj⟩

theorem no_missing_value (m : ℕ) (hm : 1 ≤ m)
    (hmiss : ∀ n, 1 ≤ n → a n ≠ m)
    (hprev : ∀ k, 1 ≤ k → k < m → ∃ n, 1 ≤ n ∧ a n = k) : False := by
  obtain ⟨T, hT, hcover⟩ := preceding_values_fit m hprev
  have hforbid : ∀ n, T ≤ n → ¬ 2310 ∣ Nat.dist (a n) m := by
    intro n hn hd
    have hmnot : m ∉ pre n := by
      intro hmem
      obtain ⟨i, hi, _, hai⟩ := (mem_pre_iff n m).mp hmem
      exact hmiss i hi hai
    have hdist_ne : Nat.dist (a n) m ≠ 0 := by
      intro hzero
      exact hmiss n (by omega) (Nat.eq_of_dist_eq_zero hzero)
    have hm_ad : m ∈ admissible (pre n) := by
      rw [admissible_iff]
      refine ⟨hm, hmnot, ?_⟩
      rw [show (pre n).getLastD 0 = a n by rfl]
      exact five_factors_of_2310_dvd hdist_ne hd
    have hnext_le : a (n + 1) ≤ m := a_step_le n (by omega) hm_ad
    have hnext := admissible_iff.mp (a_step_mem n (by omega))
    rcases lt_or_ge (a (n + 1)) m with hlt | hge
    · apply hnext.2.1
      obtain ⟨i, hi, hiT, hai⟩ :=
        (mem_pre_iff T (a (n + 1))).mp (hcover _ hnext.1 hlt)
      exact (mem_pre_iff n _).mpr ⟨i, hi, le_trans hiT hn, hai⟩
    · exact hmiss (n + 1) (by omega) (by omega)
  let B := (pre T).sum
  let L := 2310 * 2800733
  let K := L * (B + 2)
  have hcop : Nat.Coprime 2310 2800733 := by norm_num
  have hnext_bound : ∀ n, T ≤ n → a (n + 1) ≤ K := by
    intro n hn
    let x := a n
    let crt := Nat.chineseRemainder hcop m x
    let z0 := (crt : ℕ)
    have hz0 : z0 < L := by
      dsimp [z0, crt, L]
      exact Nat.chineseRemainder_lt_mul hcop _ _ (by norm_num) (by norm_num)
    have hz0q : z0 ≡ m [MOD 2310] := by
      exact crt.property.1
    have hz0p : z0 ≡ x [MOD 2800733] := by
      exact crt.property.2
    let z := z0 + L * (B + 1)
    have hzB : B < z := by
      dsimp [z, L]
      omega
    have hzK : z ≤ K := by
      dsimp [z, K, L] at *
      omega
    have hzq : z ≡ m [MOD 2310] := by
      have hs : L * (B + 1) ≡ 0 [MOD 2310] :=
        Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_left (dvd_mul_right 2310 2800733) _)
      have hzz0 : z ≡ z0 [MOD 2310] := by
        dsimp [z]
        simpa using hs.add_left z0
      exact hzz0.trans hz0q
    have hzp : z ≡ x [MOD 2800733] := by
      have hs : L * (B + 1) ≡ 0 [MOD 2800733] := by
        apply Nat.modEq_zero_iff_dvd.mpr
        dsimp [L]
        exact dvd_mul_of_dvd_left (dvd_mul_left 2800733 2310) _
      have hzz0 : z ≡ z0 [MOD 2800733] := by
        dsimp [z]
        simpa using hs.add_left z0
      exact hzz0.trans hz0p
    have hqdist : 2310 ∣ Nat.dist z m :=
      (modEq_iff_dvd_dist 2310 z m).mp hzq
    have hpdist : 2800733 ∣ Nat.dist x z := by
      have h := (modEq_iff_dvd_dist 2800733 z x).mp hzp
      simpa [Nat.dist_comm] using h
    have hznot : z ∉ pre n := by
      intro hzmem
      obtain ⟨i, hi, hin, hai⟩ := (mem_pre_iff n z).mp hzmem
      rcases le_total i T with hiT | hTi
      · have hi_mem : a i ∈ pre T := (mem_pre_iff T _).mpr ⟨i, hi, hiT, rfl⟩
        have hle := mem_le_sum hi_mem
        dsimp [B] at hzB hle
        omega
      · exact hforbid i hTi (by simpa [hai] using hqdist)
    have hxmem : x ∈ pre n := by
      dsimp [x]
      exact (mem_pre_iff n _).mpr ⟨n, by omega, le_rfl, rfl⟩
    have hdist_ne : Nat.dist x z ≠ 0 := by
      intro hzero
      have hxz : x = z := Nat.eq_of_dist_eq_zero hzero
      apply hznot
      rwa [← hxz]
    have hz_ad : z ∈ admissible (pre n) := by
      rw [admissible_iff]
      refine ⟨by omega, hznot, ?_⟩
      rw [show (pre n).getLastD 0 = a n by rfl]
      apply five_factors_of_2800733_dvd
      · simpa [x] using hdist_ne
      · simpa [x] using hpdist
    exact le_trans (a_step_le n (by omega) hz_ad) hzK
  have hall_bound : ∀ n, 1 ≤ n → a n ≤ K := by
    intro n hn
    rcases lt_or_ge n (T + 1) with hnT | hTn
    · have hnmem : a n ∈ pre T := (mem_pre_iff T _).mpr ⟨n, hn, by omega, rfl⟩
      have hle := mem_le_sum hnmem
      dsimp [B, K, L] at hle ⊢
      omega
    · have h := hnext_bound (n - 1) (by omega)
      simpa [Nat.sub_add_cancel hn] using h
  have hmaps : Set.MapsTo a (Finset.Icc 1 (K + 1) : Set ℕ)
      (Finset.Icc 1 K : Set ℕ) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_Icc] at hn
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨a_positive n hn.1, hall_bound n hn.1⟩
  have hinj : Set.InjOn a (Finset.Icc 1 (K + 1) : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    exact values_injective i j hi.1 hj.1 hij
  have hcard := Finset.card_le_card_of_injOn a hmaps hinj
  rw [Nat.card_Icc, Nat.card_Icc] at hcard
  omega

theorem all_values (m : ℕ) (hm : 1 ≤ m) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      by_contra h
      push Not at h
      exact no_missing_value m hm h
        (fun k hk hkm => ih k hkm hk)

end OMA.A288798Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a288798.main := by
  exact ⟨OMA.A288798Proof.a_positive,
    OMA.A288798Proof.values_injective,
    OMA.A288798Proof.all_values⟩
