import OMAStatements.S_oeis_a306652
import Mathlib

/-!
# A306652: `A306652(n) ≠ A147848(n)` exactly when `16 ∣ n`

`S c n = ∑_{k ∈ [1, n]} F c n k`, where `F c n k` counts the `m ∈ [1, n]` with `k ∣ n`,
`n / k ∣ m` and `k ∣ m + c`. Fix `k ∣ n` and put `g = gcd(k, n / k)`.
* If `g ∤ c`, then `F c n k = 0`: `g` divides both `m` and `m + c` (`F_zero`).
* If `g ∣ 2`, then `F 4 n k = F 2 n k`. The Chinese remainder theorem gives `δ ≡ 0 (mod n / k)`,
  `δ ≡ 2 (mod k)`, and `m ↦ m + δ` carries the `c = 4` condition to the `c = 2` condition. Both
  conditions have period `n`, so their counts over `[1, n]` agree (`F_four_eq_two`).
* If `g = 4`, then `F 2 n k = 0 < F 4 n k` (`F_four_pos`).
Since `g ∣ 4` and `g ∤ 2` force `g = 4`, every term satisfies `F 2 ≤ F 4`, with strict inequality
exactly when `g = 4`. Finally, some `k ∣ n` has `gcd(k, n / k) = 4` iff `16 ∣ n`: one way,
`4 ∣ k` and `4 ∣ n / k`; the other way, with `n = 2^e o`, `o` odd and `e ≥ 4`, take `k = 4 o`.
-/

namespace OMA.P306652

open OMA.S_oeis_a306652 Finset

/-- The condition counted by the `k`-th inner sum. -/
def P (c n k m : ℕ) : Prop := k ∣ n ∧ n / k ∣ m ∧ k ∣ m + c

instance (c n k : ℕ) : DecidablePred (P c n k) := fun m => by unfold P; infer_instance

/-- The `k`-th inner sum. -/
def F (c n k : ℕ) : ℕ := #{m ∈ Icc 1 n | P c n k m}

lemma S_eq (c n : ℕ) : S c n = ∑ k ∈ Icc 1 n, F c n k := by
  unfold S F
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_filter]
  rfl

lemma F_zero {c n k : ℕ} (h : ¬ Nat.gcd k (n / k) ∣ c) : F c n k = 0 := by
  unfold F
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro m - ⟨-, h1, h2⟩
  apply h
  have hm : Nat.gcd k (n / k) ∣ m := (Nat.gcd_dvd_right _ _).trans h1
  exact (Nat.dvd_add_right hm).1 ((Nat.gcd_dvd_left _ _).trans h2)

lemma P_periodic (c n k : ℕ) (hk : k ∣ n) : Function.Periodic (P c n k) n := by
  intro m
  unfold P
  have hl : n / k ∣ n := Nat.div_dvd_of_dvd hk
  apply propext
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, (Nat.dvd_add_left hl).1 h1,
      (Nat.dvd_add_left hk).1 (by rwa [show m + c + n = m + n + c by ring])⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, (Nat.dvd_add_left hl).2 h1,
      by rw [show m + n + c = m + c + n by ring]; exact (Nat.dvd_add_left hk).2 h2⟩

lemma F_eq_count (c n k : ℕ) (hk : k ∣ n) : F c n k = Nat.count (P c n k) n := by
  unfold F
  rw [← Nat.filter_Ico_card_eq_of_periodic 1 n _ (P_periodic c n k hk), add_comm]
  rfl

lemma modEq_dvd_iff {k a b : ℕ} (h : a ≡ b [MOD k]) : k ∣ a ↔ k ∣ b := by
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun ha => h.symm.trans ha, fun hb => h.trans hb⟩

lemma F_four_eq_two {n k : ℕ} (hk : k ∣ n) (hg : Nat.gcd k (n / k) ∣ 2) :
    F 4 n k = F 2 n k := by
  have h02 : 0 ≡ 2 [MOD Nat.gcd (n / k) k] := by
    rw [Nat.modEq_iff_dvd' (by norm_num), Nat.gcd_comm]
    simpa using hg
  obtain ⟨δ, hδl, hδk⟩ := Nat.chineseRemainder' h02
  have hl : n / k ∣ δ := (Nat.modEq_zero_iff_dvd).1 hδl
  have key : ∀ m, P 4 n k m ↔ P 2 n k (m + δ) := by
    intro m
    unfold P
    have e : m + δ + 2 ≡ m + 4 [MOD k] := by
      have := (hδk.add_right 2).add_left m
      simpa [add_assoc] using this
    rw [Nat.dvd_add_left hl, modEq_dvd_iff e]
  rw [F_eq_count _ _ _ hk, F_eq_count _ _ _ hk, Nat.count_eq_card_filter_range,
    Nat.count_eq_card_filter_range]
  have hshift : #{m ∈ range n | P 4 n k m} = #{m ∈ Ico δ (δ + n) | P 2 n k m} := by
    rw [show Ico δ (δ + n) = (range n).map (addRightEmbedding δ) by
      rw [Finset.range_eq_Ico, Finset.map_add_right_Ico, zero_add, add_comm]]
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    exact Finset.filter_congr fun m _ => key m
  rw [hshift, Nat.filter_Ico_card_eq_of_periodic δ n _ (P_periodic 2 n k hk),
    Nat.count_eq_card_filter_range]

lemma F_four_pos {n k : ℕ} (hn : 0 < n) (hk : k ∣ n) (hg : Nat.gcd k (n / k) = 4) :
    0 < F 4 n k := by
  have hk4 : 4 ∣ k := hg ▸ Nat.gcd_dvd_left k (n / k)
  have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hk hn
  have h0b : 0 ≡ 4 * k - 4 [MOD Nat.gcd (n / k) k] := by
    rw [Nat.modEq_iff_dvd' (Nat.zero_le _), Nat.gcd_comm, hg, Nat.sub_zero,
      show 4 * k - 4 = 4 * (k - 1) by omega]
    exact dvd_mul_right 4 _
  obtain ⟨x, hxl, hxk⟩ := Nat.chineseRemainder' h0b
  have hPx : P 4 n k x := by
    refine ⟨hk, (Nat.modEq_zero_iff_dvd).1 hxl, ?_⟩
    have e : x + 4 ≡ 4 * k - 4 + 4 [MOD k] := hxk.add_right 4
    rw [modEq_dvd_iff e, show 4 * k - 4 + 4 = k * 4 by omega]
    exact dvd_mul_right k 4
  have hper := P_periodic 4 n k hk
  have hPmod : P 4 n k (x % n) := by
    have := (hper.nat_mul (x / n)) (x % n)
    rw [Nat.cast_id, show x % n + x / n * n = x by rw [mul_comm]; exact Nat.mod_add_div x n] at this
    rw [← this]
    exact hPx
  rw [F_eq_count _ _ _ hk, Nat.count_eq_card_filter_range]
  exact Finset.card_pos.2 ⟨x % n, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt x hn), hPmod⟩⟩

lemma gcd_cases {g : ℕ} (h4 : g ∣ 4) (h2 : ¬ g ∣ 2) : g = 4 := by
  have : g ≤ 4 := Nat.le_of_dvd (by norm_num) h4
  interval_cases g <;> simp_all

lemma F_not_dvd {c n k : ℕ} (hk : ¬ k ∣ n) : F c n k = 0 := by
  unfold F
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro m - ⟨h0, -, -⟩
  exact hk h0

lemma term_le (n k : ℕ) : F 2 n k ≤ F 4 n k := by
  by_cases hk : k ∣ n
  · by_cases hg : Nat.gcd k (n / k) ∣ 2
    · exact (F_four_eq_two hk hg).ge
    · rw [F_zero hg]; exact Nat.zero_le _
  · rw [F_not_dvd hk]; exact Nat.zero_le _

lemma term_eq {n k : ℕ} (h : k ∣ n → Nat.gcd k (n / k) ≠ 4) : F 4 n k = F 2 n k := by
  by_cases hk : k ∣ n
  · by_cases hg : Nat.gcd k (n / k) ∣ 2
    · exact F_four_eq_two hk hg
    · have h4 : ¬ Nat.gcd k (n / k) ∣ 4 := fun h4 => h hk (gcd_cases h4 hg)
      rw [F_zero hg, F_zero h4]
  · rw [F_not_dvd hk, F_not_dvd hk]

lemma sixteen_of {n k : ℕ} (hk : k ∣ n) (hg : Nat.gcd k (n / k) = 4) : 16 ∣ n := by
  have h1 : 4 ∣ k := hg ▸ Nat.gcd_dvd_left k (n / k)
  have h2 : 4 ∣ n / k := hg ▸ Nat.gcd_dvd_right k (n / k)
  rw [← Nat.mul_div_cancel' hk, show (16 : ℕ) = 4 * 4 by norm_num]
  exact Nat.mul_dvd_mul h1 h2

lemma exists_of_sixteen {n : ℕ} (hn : 0 < n) (h16 : 16 ∣ n) :
    ∃ k ∈ Icc 1 n, k ∣ n ∧ Nat.gcd k (n / k) = 4 := by
  obtain ⟨e, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hco2 : Nat.Coprime 2 o := Nat.coprime_two_left.2 ho
  have he : 4 ≤ e := by
    have h16' : 2 ^ 4 ∣ 2 ^ e * o := by simpa using h16
    have : 2 ^ 4 ∣ 2 ^ e := (Nat.Coprime.pow_left 4 hco2).dvd_of_dvd_mul_right h16'
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 this
  have ho1 : 1 ≤ o := ho.pos
  have hn' : 2 ^ e * o = (4 * o) * (4 * 2 ^ (e - 4)) := by
    rw [show e = 4 + (e - 4) by omega, pow_add]
    simp only [show 4 + (e - 4) - 4 = e - 4 by omega]
    ring
  have hdiv : 2 ^ e * o / (4 * o) = 4 * 2 ^ (e - 4) := by
    rw [hn', Nat.mul_div_cancel_left _ (by omega)]
  refine ⟨4 * o, Finset.mem_Icc.2 ⟨by omega, ?_⟩, ⟨4 * 2 ^ (e - 4), hn'⟩, ?_⟩
  · rw [hn']
    exact Nat.le_mul_of_pos_right _ (by positivity)
  · rw [hdiv, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one, mul_one]
    exact Nat.Coprime.pow_right _ hco2.symm

theorem main' : ∀ n : ℕ, 1 ≤ n → (a306652 n ≠ a147848 n ↔ 16 ∣ n) := by
  intro n hn
  unfold a306652 a147848
  rw [S_eq, S_eq]
  constructor
  · intro hne
    by_contra h16
    apply hne
    exact Finset.sum_congr rfl fun k _ => term_eq fun hk hg => h16 (sixteen_of hk hg)
  · intro h16
    obtain ⟨k, hkI, hk, hg⟩ := exists_of_sixteen hn h16
    refine (Finset.sum_lt_sum (fun j _ => term_le n j) ⟨k, hkI, ?_⟩).ne'
    rw [F_zero (c := 2) (by rw [hg]; norm_num)]
    exact F_four_pos hn hk hg

end OMA.P306652

theorem OMA.solution : type_of% @OMA.S_oeis_a306652.main := OMA.P306652.main'
