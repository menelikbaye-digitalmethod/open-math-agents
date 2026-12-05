import OMAReductions.R_arxiv_2511_05603_R1

/-!
# Proof of `arxiv-2511.05603.R1.H1`

Verifies that for every `1 ≤ n ≤ 100`, the open interval `(n^2, (n + 1)^2)` contains at least
two primes. We provide an explicit list of 100 witness pairs `(p_n, q_n)` and verify
`n^2 < p_n < q_n < (n + 1)^2` and primality of both witnesses using a sound structurally
recursive Boolean trial-division checker via `decide +kernel`.
-/

namespace OMA.Proof_arxiv_2511_05603_R1_H1

private def noDivFrom (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if m < d * d then true
    else if m % d == 0 then false
    else noDivFrom m fuel (d + 1)

private lemma noDivFrom_sound (m : ℕ) :
    ∀ (fuel d : ℕ), noDivFrom m fuel d = true → m < (d + fuel) * (d + fuel) →
      ∀ k : ℕ, d ≤ k → k * k ≤ m → ¬ k ∣ m
  | 0, d, _, hlt, k, hdk, hkm => by
    simp only [add_zero] at hlt
    have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
    omega
  | fuel + 1, d, htrue, hlt, k, hdk, hkm => by
    unfold noDivFrom at htrue
    by_cases hgt : m < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rw [if_neg hgt] at htrue
      by_cases hdiv : (m % d == 0) = true
      · rw [if_pos hdiv] at htrue; cases htrue
      · rw [if_neg hdiv] at htrue
        by_cases hkd : k = d
        · subst hkd
          intro hdvd
          apply hdiv
          simp [Nat.dvd_iff_mod_eq_zero.mp hdvd]
        · have hlt' : m < ((d + 1) + fuel) * ((d + 1) + fuel) := by
            have heq : d + 1 + fuel = d + (fuel + 1) := by omega
            rwa [heq]
          exact noDivFrom_sound m fuel (d + 1) htrue hlt' k (by omega) hkm

private def isPrimeB (m : ℕ) : Bool :=
  decide (2 ≤ m) && noDivFrom m 105 2

private lemma isPrimeB_sound {m : ℕ} (hm : m < 10201) (h : isPrimeB m = true) : m.Prime := by
  unfold isPrimeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm2, hnodiv⟩ := h
  refine Nat.prime_def_minFac.mpr ⟨hm2, ?_⟩
  by_contra hne
  have hmin_lt : m.minFac < m := lt_of_le_of_ne (Nat.minFac_le (by omega)) hne
  have hmin_sq : m.minFac * m.minFac ≤ m := by
    have := Nat.minFac_sq_le_self (by omega : 0 < m) (fun hp => hne (Nat.Prime.minFac_eq hp))
    simpa [sq] using this
  have hmin_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  exact noDivFrom_sound m 105 2 hnodiv (by omega) m.minFac hmin_prime.two_le hmin_sq (Nat.minFac_dvd m)

private def witnessList : List (ℕ × ℕ) :=
  [ (2, 3), (5, 7), (11, 13), (17, 19), (29, 31), (37, 41), (53, 59), (67, 71), (83, 89), (101, 103),
    (127, 131), (149, 151), (173, 179), (197, 199), (227, 229), (257, 263), (293, 307), (331, 337), (367, 373), (401, 409),
    (443, 449), (487, 491), (541, 547), (577, 587), (631, 641), (677, 683), (733, 739), (787, 797), (853, 857), (907, 911),
    (967, 971), (1031, 1033), (1091, 1093), (1163, 1171), (1229, 1231), (1297, 1301), (1373, 1381), (1447, 1451), (1523, 1531), (1601, 1607),
    (1693, 1697), (1777, 1783), (1861, 1867), (1949, 1951), (2027, 2029), (2129, 2131), (2213, 2221), (2309, 2311), (2411, 2417), (2503, 2521),
    (2609, 2617), (2707, 2711), (2819, 2833), (2917, 2927), (3037, 3041), (3137, 3163), (3251, 3253), (3371, 3373), (3491, 3499), (3607, 3613),
    (3727, 3733), (3847, 3851), (3989, 4001), (4099, 4111), (4229, 4231), (4357, 4363), (4493, 4507), (4637, 4639), (4783, 4787), (4903, 4909),
    (5051, 5059), (5189, 5197), (5333, 5347), (5477, 5479), (5639, 5641), (5779, 5783), (5939, 5953), (6089, 6091), (6247, 6257), (6421, 6427),
    (6563, 6569), (6733, 6737), (6899, 6907), (7057, 7069), (7229, 7237), (7411, 7417), (7573, 7577), (7753, 7757), (7927, 7933), (8101, 8111),
    (8287, 8291), (8467, 8501), (8663, 8669), (8837, 8839), (9029, 9041), (9221, 9227), (9413, 9419), (9613, 9619), (9803, 9811), (10007, 10009) ]

private def checkIdx (i : ℕ) : Bool :=
  let n := i + 1
  let pq := witnessList.getD i (0, 0)
  decide (n ^ 2 < pq.1) && decide (pq.1 < pq.2) && decide (pq.2 < (n + 1) ^ 2) &&
    isPrimeB pq.1 && isPrimeB pq.2

private def checkAll : Bool :=
  (List.range 100).all checkIdx

private lemma checkAll_true : checkAll = true := by decide +kernel

end OMA.Proof_arxiv_2511_05603_R1_H1

theorem OMA.solution : OMA.R_arxiv_2511_05603_R1.H1 := by
  intro n hn0 hn100
  open OMA.Proof_arxiv_2511_05603_R1_H1 in
  have hall := List.all_eq_true.mp checkAll_true (n - 1) (List.mem_range.mpr (by omega))
  unfold checkIdx at hall
  have hneq : n - 1 + 1 = n := by omega
  rw [hneq] at hall
  set pq := witnessList.getD (n - 1) (0, 0)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hp1b⟩, hp2b⟩ := hall
  have hlt101 : (n + 1) ^ 2 ≤ 10201 := by
    have : n + 1 ≤ 101 := by omega
    exact Nat.pow_le_pow_left this 2
  have hp1 : pq.1.Prime := isPrimeB_sound (by omega) hp1b
  have hp2 : pq.2.Prime := isPrimeB_sound (by omega) hp2b
  have hsub : ({pq.1, pq.2} : Finset ℕ) ⊆ (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, Finset.mem_Ioo]
    rcases hx with rfl | rfl
    · exact ⟨⟨h1, by omega⟩, hp1⟩
    · exact ⟨⟨by omega, h3⟩, hp2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (by omega : pq.1 ≠ pq.2)] at hcard
  exact hcard
