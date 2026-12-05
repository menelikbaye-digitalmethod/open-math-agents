import OMAReductions.R_oeis_a092842_R1

open OMA.S_oeis_a092842

private def preList : List Nat := [1, 2, 3, 4, 7, 6, 5, 8, 9, 12, 13, 10, 15, 14, 17, 18, 11, 30, 19, 22, 16, 21, 20, 23, 26, 33, 34, 27, 28, 24, 25, 42, 31, 36, 32, 29, 38, 39, 48, 37, 40, 43, 46, 51, 50, 45, 52, 49, 54, 44, 47, 56, 41, 62, 59, 60, 53, 66, 35, 68, 57, 58, 55, 70, 61, 76, 63, 74, 69, 72, 71, 98, 75, 64, 67, 78, 77, 84, 73, 82, 85, 88, 81, 80, 87, 94, 90, 65, 86, 95, 92, 99, 100, 79, 102, 83, 114, 97, 108, 89, 104, 119, 120, 93, 96, 91]
private def smallPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private def isPrimeFast (n : Nat) : Bool :=
  Nat.ble 2 n && smallPrimes.all (fun p => Nat.ble n p || !Nat.beq (n % p) 0)

private lemma isPrimeFast_iff {n : Nat} (hn : n < 15000) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  rw [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true]
  constructor
  · rintro ⟨hn2, hdiv⟩
    by_contra hnp
    have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_d : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_le : n.minFac ≤ 122 := by nlinarith
    have hmf_lt : n.minFac < n := by nlinarith [hmf_p.two_le]
    have hall : ∀ q < 123, q.Prime → q ∈ smallPrimes := by decide +kernel
    have hmem : n.minFac ∈ smallPrimes := hall _ (by omega) hmf_p
    have h1 := hdiv n.minFac hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
    rcases h1 with hle | hne
    · exact absurd (Nat.ble_eq.mp hle) (by omega)
    · have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmf_d
      rw [h0] at hne; exact absurd hne (by decide)
  · intro hp
    refine ⟨hp.two_le, fun p hp_mem => ?_⟩
    have hsp : ∀ q ∈ smallPrimes, 2 ≤ q := by decide +kernel
    have hp2 : 2 ≤ p := hsp p hp_mem
    simp only [Bool.or_eq_true, Bool.not_eq_true']
    by_cases hle : n ≤ p
    · exact Or.inl (Nat.ble_eq.mpr hle)
    · right
      have hne0 : n % p ≠ 0 := by
        intro h0; rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega
      cases hb : Nat.beq (n % p) 0 with
      | false => rfl
      | true => exact absurd (Nat.beq_eq.mp hb) hne0

private def checkStep (k : Nat) : Bool :=
  let pref := preList.take (k + 1)
  let last := pref.getLastD 1
  let m := preList.getD (k + 1) 0
  Nat.ble 1 m && Nat.blt (last * m + 1) 15000 && !pref.contains m && isPrimeFast (last * m + 1) &&
    (List.range m).all (fun t => Nat.beq t 0 || pref.contains t || !isPrimeFast (last * t + 1))

private lemma all_steps_ok : (List.range 105).all checkStep = true := by decide +kernel

private lemma take_succ_eq_append {l : List Nat} {k : Nat} (hk : k + 1 < l.length) :
    l.take (k + 2) = l.take (k + 1) ++ [l.getD (k + 1) 0] := by
  rw [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.getD_eq_getElem _ _ hk]

private lemma pre_eq_take (k : Nat) (hk : k < 106) : pre k = preList.take (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk1 : k < 105 := by omega
    have hlen : k + 1 < preList.length := by
      have : preList.length = 106 := by decide
      omega
    rw [pre, ih (by omega), take_succ_eq_append hlen]
    congr 2
    have hstep := List.all_eq_true.mp all_steps_ok k (List.mem_range.mpr hk1)
    simp only [checkStep, Bool.and_eq_true, Bool.not_eq_true'] at hstep
    set pref := preList.take (k + 1)
    set last := pref.getLastD 1
    set m := preList.getD (k + 1) 0
    have hm1 : 0 < m := Nat.ble_eq.mp hstep.1.1.1.1
    have hlt15 : last * m + 1 < 15000 := Nat.blt_eq.mp hstep.1.1.1.2
    have hnotmem : m ∉ pref := by
      intro hm; have := List.contains_iff_mem.mpr hm; rw [this] at hstep; exact absurd hstep.1.1.2 (by decide)
    have hprime : (last * m + 1).Prime := (isPrimeFast_iff hlt15).mp hstep.1.2
    have hleast : IsLeast {t : ℕ | 0 < t ∧ t ∉ pref ∧ (last * t + 1).Prime} m := by
      refine ⟨⟨hm1, hnotmem, hprime⟩, fun t ht => ?_⟩
      by_contra hlt
      push Not at hlt
      have ht_all := List.all_eq_true.mp hstep.2 t (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at ht_all
      rcases ht_all with (ht0 | htmem) | htnotp
      · have h0 := Nat.beq_eq.mp ht0
        have htpos := ht.1
        omega
      · exact ht.2.1 (List.contains_iff_mem.mp htmem)
      · have hlt_t : last * t + 1 < 15000 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left last hlt.le) 1) hlt15
        have htp : isPrimeFast (last * t + 1) = true := (isPrimeFast_iff hlt_t).mpr ht.2.2
        rw [htp] at htnotp; exact absurd htnotp (by decide)
    exact hleast.csInf_eq

private def findIdx (n : Nat) : Nat := preList.idxOf n

private lemma all_found : (List.range 101).all (fun n =>
    Nat.beq n 0 || (Nat.blt (findIdx n) 106 && Nat.beq (preList.getD (findIdx n) 0) n)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a092842_R1.H1 := by
  intro n hn100 hn1
  have h := List.all_eq_true.mp all_found n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h0 | ⟨hlt, heq⟩
  · have := Nat.beq_eq.mp h0; omega
  · have hlt' : findIdx n < 106 := Nat.blt_eq.mp hlt
    have heq' : preList.getD (findIdx n) 0 = n := Nat.beq_eq.mp heq
    refine ⟨findIdx n + 1, by omega, ?_⟩
    unfold b
    simp only [Nat.add_sub_cancel]
    rw [pre_eq_take (findIdx n) hlt']
    have hlen : findIdx n < preList.length := by
      have : preList.length = 106 := by decide
      omega
    have hlen2 : findIdx n < (preList.take (findIdx n + 1)).length := by
      rw [List.length_take]; omega
    rw [List.getD_eq_getElem _ _ hlen2, List.getElem_take, ← List.getD_eq_getElem _ _ hlen]
    exact heq'
