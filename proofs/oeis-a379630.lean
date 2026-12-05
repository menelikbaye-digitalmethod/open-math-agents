import OMAStatements.S_oeis_a379630
import Mathlib

/-!
Proof of the conjecture in OEIS A379630: the first A001227(n) terms of row n are the absolute
values of row n of A341971.

* A partition of n into k = j+1 consecutive parts with smallest part m is the same as
  2n = (j+1)(2m+j) with m >= 1 (`valid_of`, `of_valid`, `smallest_eq`).
* Sending k to its corresponding odd divisor is a bijection from the admissible k onto the odd
  divisors of n (the inverse sends d to min(d, 2n/d)); so row n starts with exactly A001227(n)
  smallest parts (`length_parts`).
* A003056(n) is the largest r with r(r+1)/2 <= n (`le_r_iff`), so A341970(n) lists the same k as
  `parts n` (`A341970_eq`), and |A341971(n,k)| = A235791(n,k) = (n - k(k-1)/2)/k is the smallest
  part.
-/

namespace OMA.A379630Proof

open OMA.S_oeis_a379630

theorem tri (j : ℕ) : (j + 1) * j / 2 * 2 = (j + 1) * j := by
  apply Nat.div_mul_cancel
  have := Nat.even_mul_pred_self (j + 1)
  simpa using this.two_dvd

theorem tri' (j : ℕ) : (j + 1) * (j + 1 + 1) / 2 = (j + 1) * j / 2 + (j + 1) := by
  have : (j + 1) * (j + 1 + 1) = (j + 1) * j + (j + 1) * 2 := by ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num)]

/-- From an admissible k = j+1 to the equation 2n = k(2m+k-1). -/
theorem of_valid (n j : ℕ) (h1 : (j + 1) * (j + 1 + 1) / 2 ≤ n)
    (h2 : j + 1 ∣ n - (j + 1) * j / 2) :
    1 ≤ smallest n (j + 1) ∧ 2 * n = (j + 1) * (2 * smallest n (j + 1) + j) := by
  obtain ⟨c, hc⟩ := h2
  have hs : smallest n (j + 1) = c := by
    unfold smallest
    simp only [Nat.add_sub_cancel]
    rw [hc, Nat.mul_div_cancel_left _ (by omega)]
  rw [hs]
  have ht := tri j
  rw [tri'] at h1
  generalize (j + 1) * j / 2 = T at ht h1 hc
  constructor
  · rcases Nat.eq_zero_or_pos c with h | h
    · subst h; omega
    · exact h
  · have : n = T + (j + 1) * c := by omega
    subst this
    nlinarith

theorem smallest_eq (n j m : ℕ) (h : 2 * n = (j + 1) * (2 * m + j)) : smallest n (j + 1) = m := by
  unfold smallest
  simp only [Nat.add_sub_cancel]
  have ht := tri j
  generalize (j + 1) * j / 2 = T at ht
  have : n - T = (j + 1) * m := by
    have : 2 * n = T * 2 + (j + 1) * m * 2 := by rw [h, ht]; ring
    omega
  rw [this, Nat.mul_div_cancel_left _ (by omega)]

theorem valid_of (n j m : ℕ) (hm : 1 ≤ m) (h : 2 * n = (j + 1) * (2 * m + j)) :
    (j + 1) * (j + 1 + 1) / 2 ≤ n ∧ j + 1 ∣ n - (j + 1) * j / 2 := by
  rw [tri']
  have ht := tri j
  generalize (j + 1) * j / 2 = T at ht
  have hn : n = T + (j + 1) * m := by
    have : 2 * n = T * 2 + (j + 1) * m * 2 := by rw [h, ht]; ring
    omega
  subst hn
  constructor
  · nlinarith
  · exact ⟨m, by omega⟩

theorem mem_parts (n k : ℕ) :
    k ∈ parts n ↔ 1 ≤ k ∧ k < 1 + n ∧ k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k - 1) / 2 := by
  unfold parts
  simp [List.mem_filter, List.mem_range'_1, and_assoc]

/-- The inverse map: an odd divisor d goes to min(d, 2n/d). -/
def back (n d : ℕ) : ℕ := if d * d < 2 * n then d else 2 * n / d

theorem odd_of_mod (k : ℕ) (h : k % 2 = 1) : Odd k := Nat.odd_iff.mpr h

theorem dvd_of_two (k n : ℕ) (hk : k % 2 = 1) (h : k ∣ 2 * n) : k ∣ n := by
  have hc : Nat.Coprime k 2 := Nat.coprime_two_right.mpr (odd_of_mod k hk)
  have h' : k ∣ n * 2 := by rwa [Nat.mul_comm] at h
  first
  | exact hc.dvd_of_dvd_mul_right h'
  | exact hc.dvd_of_dvd_mul_left h'
  | exact hc.dvd_of_dvd_mul_right h
  | exact hc.dvd_of_dvd_mul_left h

theorem length_parts (n : ℕ) (hn : 1 ≤ n) : (parts n).length = A001227 n := by
  have hnd : (parts n).Nodup := List.Nodup.filter _ List.nodup_range'
  rw [← List.toFinset_card_of_nodup hnd, A001227]
  apply Finset.card_bij' (fun k _ => oddDivisorOf n k) (fun d _ => back n d)
  · intro k hk
    rw [List.mem_toFinset, mem_parts] at hk
    obtain ⟨hk1, -, h1, h2⟩ := hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h2
    obtain ⟨hm, he⟩ := of_valid n j h1 h2
    generalize smallest n (j + 1) = m at hm he
    simp only [Finset.mem_filter, Nat.mem_divisors, oddDivisorOf]
    rw [smallest_eq n j m he]
    split_ifs with hp
    · refine ⟨⟨dvd_of_two _ _ hp ⟨2 * m + j, he⟩, by omega⟩, hp⟩
    · have hL : (m + (m + (j + 1) - 1)) % 2 = 1 := by omega
      refine ⟨⟨dvd_of_two _ _ hL ⟨j + 1, ?_⟩, by omega⟩, hL⟩
      have hL' : m + (m + (j + 1) - 1) = 2 * m + j := by omega
      rw [hL', he]; ring
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨e', he'⟩, -⟩, hodd⟩ := hd
    rw [List.mem_toFinset, mem_parts]
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have h2n : 2 * n / d = 2 * e' := by
      rw [he', show 2 * (d * e') = d * (2 * e') by ring, Nat.mul_div_cancel_left _ hd0]
    unfold back
    split_ifs with hlt
    · -- k = d, smallest part (2e' - d + 1)/2
      obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
      have hlt' : j + 1 < 2 * e' := by
        by_contra hc
        push Not at hc
        have := Nat.mul_le_mul_left (j + 1) hc
        rw [he'] at hlt
        nlinarith
      obtain ⟨m, hm⟩ : ∃ m, 2 * e' = 2 * m + (j + 1) - 1 := ⟨(2 * e' - j) / 2, by omega⟩
      have h2e : 2 * e' = 2 * m + j := by omega
      have hv := valid_of n j m (by omega)
        (by rw [he', show 2 * ((j + 1) * e') = (j + 1) * (2 * e') by ring, h2e])
      refine ⟨by omega, ?_, hv.1, by simpa using hv.2⟩
      have : j + 1 ≤ n := Nat.le_of_dvd (by omega) ⟨e', he'⟩
      omega
    · rw [h2n]
      have hge : 2 * e' < d := by
        push Not at hlt
        rw [he'] at hlt
        have h1 : 2 * e' ≤ d := by
          by_contra hc; push Not at hc
          nlinarith
        rcases h1.lt_or_eq with h | h
        · exact h
        · omega
      have he0 : 1 ≤ e' := by
        rcases Nat.eq_zero_or_pos e' with h | h
        · subst h; omega
        · exact h
      obtain ⟨j, hj⟩ : ∃ j, 2 * e' = j + 1 := ⟨2 * e' - 1, by omega⟩
      rw [hj]
      obtain ⟨m, hm⟩ : ∃ m, d = 2 * m + j := ⟨(d - j) / 2, by omega⟩
      have hv := valid_of n j m (by omega) (by rw [he', ← hj, hm]; ring)
      refine ⟨by omega, ?_, hv.1, by simpa using hv.2⟩
      have : d ≤ n := Nat.le_of_dvd (by omega) ⟨e', he'⟩
      omega
  · intro k hk
    rw [List.mem_toFinset, mem_parts] at hk
    obtain ⟨hk1, -, h1, h2⟩ := hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h2
    obtain ⟨hm, he⟩ := of_valid n j h1 h2
    generalize smallest n (j + 1) = m at hm he
    unfold oddDivisorOf back
    rw [smallest_eq n j m he]
    split_ifs with hp hlt hlt
    · rfl
    · exfalso; apply hlt; rw [he]; nlinarith
    · exfalso
      have : m + (m + (j + 1) - 1) = 2 * m + j := by omega
      rw [this, he] at hlt
      nlinarith
    · have : m + (m + (j + 1) - 1) = 2 * m + j := by omega
      rw [this, he, Nat.mul_div_cancel _ (by omega)]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨⟨e', he'⟩, -⟩, hodd⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have h2n : 2 * n / d = 2 * e' := by
      rw [he', show 2 * (d * e') = d * (2 * e') by ring, Nat.mul_div_cancel_left _ hd0]
    unfold back
    split_ifs with hlt
    · unfold oddDivisorOf; rw [if_pos hodd]
    · rw [h2n]
      have hge : 2 * e' < d := by
        push Not at hlt
        rw [he'] at hlt
        have h1 : 2 * e' ≤ d := by
          by_contra hc; push Not at hc
          nlinarith
        rcases h1.lt_or_eq with h | h
        · exact h
        · omega
      obtain ⟨j, hj⟩ : ∃ j, 2 * e' = j + 1 := ⟨2 * e' - 1, by
        rcases Nat.eq_zero_or_pos e' with h | h
        · subst h; omega
        · omega⟩
      obtain ⟨m, hm⟩ : ∃ m, d = 2 * m + j := ⟨(d - j) / 2, by omega⟩
      rw [hj]
      unfold oddDivisorOf
      rw [if_neg (by omega), smallest_eq n j m (by rw [he', ← hj, hm]; ring)]
      omega

/-- The defining predicate of A003056. -/
theorem le_r_iff (n k : ℕ) : k ≤ A003056 n ↔ k * (k + 1) / 2 ≤ n := by
  set P : ℕ → Prop := fun k => k * (k + 1) / 2 ≤ n with hP
  have mono : ∀ i k, i ≤ k → P k → P i := fun i k hik hk =>
    le_trans (Nat.div_le_div_right (Nat.mul_le_mul hik (by omega))) hk
  have bound : ∀ k, P k → k ≤ n := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h | h
    · omega
    · refine le_trans ?_ hk
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
  set L := (List.range (n + 1)).filter (fun k => decide (k * (k + 1) / 2 ≤ n)) with hL
  have hnd : L.Nodup := List.Nodup.filter _ List.nodup_range
  have hmem : ∀ i, i ∈ L ↔ P i := by
    intro i
    rw [hL, List.mem_filter, List.mem_range]
    simp only [decide_eq_true_eq, hP]
    exact ⟨fun h => h.2, fun h => ⟨by have := bound i h; omega, h⟩⟩
  have hc : A003056 n = L.length - 1 := rfl
  have key : ∀ k, P k ↔ k + 1 ≤ L.length := by
    intro k
    rw [← List.toFinset_card_of_nodup hnd]
    constructor
    · intro hk
      have : Finset.range (k + 1) ⊆ L.toFinset := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [List.mem_toFinset, hmem]
        exact mono i k (by omega) hk
      simpa using Finset.card_le_card this
    · intro hk
      by_contra hn
      have : L.toFinset ⊆ Finset.range k := by
        intro i hi
        rw [List.mem_toFinset, hmem] at hi
        rw [Finset.mem_range]
        by_contra hik
        exact hn (mono k i (by omega) hi)
      have := Finset.card_le_card this
      simp at this
      omega
  have h0 : 1 ≤ L.length := (key 0).mp (by simp [hP])
  rw [hc]
  show k ≤ L.length - 1 ↔ P k
  rw [key]
  omega

theorem A341970_eq (n : ℕ) : A341970 n = parts n := by
  have hr : A003056 n ≤ n := by
    have h := (le_r_iff n (A003056 n)).mp le_rfl
    rcases Nat.eq_zero_or_pos (A003056 n) with h0 | h0
    · omega
    · refine le_trans ?_ h
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      nlinarith
  unfold A341970 parts
  have hsplit : List.range' 1 n = List.range' 1 (A003056 n) ++
      List.range' (1 + 1 * A003056 n) (n - A003056 n) := by
    rw [List.range'_append]; congr 1; omega
  rw [hsplit, List.filter_append]
  have hnil : (List.range' (1 + 1 * A003056 n) (n - A003056 n)).filter
      (fun k => decide (k * (k + 1) / 2 ≤ n ∧ k ∣ n - k * (k - 1) / 2)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    rw [List.mem_range'_1] at hk
    have : ¬ k ≤ A003056 n := by omega
    rw [le_r_iff] at this
    simp [this]
  rw [hnil, List.append_nil]
  apply List.filter_congr
  intro k hk
  rw [List.mem_range'_1] at hk
  have hP := (le_r_iff n k).mp (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold A237048
  rw [tri'] at hP ⊢
  have ht := tri j
  simp only [Nat.add_sub_cancel]
  generalize (j + 1) * j / 2 = T at hP ht
  have : n - T = (n - (T + (j + 1))) + (j + 1) := by omega
  rw [this]
  simp only [Nat.dvd_iff_mod_eq_zero, Nat.add_mod_right]
  by_cases h : (n - (T + (j + 1))) % (j + 1) = 0 <;> simp [h, hP]

theorem absA341971 (n : ℕ) : (A341971 n).map Int.natAbs = (parts n).map (smallest n) := by
  unfold A341971
  rw [A341970_eq, List.map_map]
  apply List.map_congr_left
  intro k hk
  rw [mem_parts] at hk
  obtain ⟨hk1, -, h1, -⟩ := hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Function.comp, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
    one_pow, one_mul, Int.natAbs_natCast]
  unfold A235791 smallest
  rw [tri'] at h1 ⊢
  simp only [Nat.add_sub_cancel]
  generalize (j + 1) * j / 2 = T at h1
  have : n - T = (n - (T + (j + 1))) + (j + 1) := by omega
  rw [this, Nat.add_div_right _ (by omega)]

end OMA.A379630Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a379630.main := by
  intro n hn
  rw [OMA.A379630Proof.absA341971, OMA.S_oeis_a379630.row, ← OMA.A379630Proof.length_parts n hn,
    List.take_left' (by simp)]
