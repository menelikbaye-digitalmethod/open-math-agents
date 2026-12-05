import OMAStatements.S_oeis_a367342
import Mathlib

open OMA.S_oeis_a367342

private lemma p10 {a b : ℕ} (h : a ≤ b) : 10 ^ a ≤ 10 ^ b := Nat.pow_le_pow_right (by omega) h

private lemma msd_eq {m c e : ℕ} (hc1 : 1 ≤ c) (hc9 : c ≤ 9) (h1 : c * 10 ^ e ≤ m)
    (h2 : m < (c + 1) * 10 ^ e) : msd m = c := by
  have hpos : 0 < 10 ^ e := by positivity
  have hm : m ≠ 0 := by intro h; subst h; nlinarith
  have hlog : Nat.log 10 m = e := (Nat.log_eq_iff (Or.inr ⟨by omega, hm⟩)).mpr
    ⟨by nlinarith, lt_of_lt_of_le h2 (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega))⟩
  unfold msd; rw [hlog]; exact Nat.div_eq_of_lt_le h1 h2

private lemma msd_spec {m : ℕ} (hm : 0 < m) :
    1 ≤ msd m ∧ msd m ≤ 9 ∧ msd m * 10 ^ Nat.log 10 m ≤ m ∧
      m < (msd m + 1) * 10 ^ Nat.log 10 m := by
  set e := Nat.log 10 m with he
  have hlo : 10 ^ e ≤ m := Nat.pow_log_le_self 10 (by omega)
  have hhi : m < 10 * 10 ^ e := by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by omega) m
  have hpos : 0 < 10 ^ e := by positivity
  have hdm := Nat.div_add_mod m (10 ^ e)
  have hmod := Nat.mod_lt m hpos
  unfold msd; rw [← he]
  refine ⟨(Nat.le_div_iff_mul_le hpos).mpr (by omega), ?_, Nat.div_mul_le_self m (10 ^ e), by nlinarith⟩
  have : m / 10 ^ e < 10 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
  omega

private lemma char (k : ℕ) (hk : 0 < k) :
    ¬ HasCommaSuccessor k ↔ ∃ L d : ℕ, 2 ≤ L ∧ 1 ≤ d ∧ d ≤ 8 ∧ k = 10 ^ L - 10 - 9 * d := by
  constructor
  · intro hno
    have hsucc (y : ℕ) (h1 : 1 ≤ y) (h9 : y ≤ 9) : msd (k + 10 * (k % 10) + y) ≠ y :=
      fun h => hno ⟨y, h1, h9, h⟩
    set s := k + 10 * (k % 10)
    have hs10 : 10 ≤ s := by omega
    obtain ⟨hD1, hD9, hDlo, hDhi⟩ := msd_spec (show 0 < s by omega)
    set e := Nat.log 10 s; set D := msd s
    have hPhi : s < 10 * 10 ^ e := by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by omega) s
    have he1 : 1 ≤ e := by by_contra h0; rw [show e = 0 by omega] at hPhi; norm_num at hPhi; omega
    have hP10 : 10 ≤ 10 ^ e := p10 (a := 1) he1
    have h1 : (D + 1) * 10 ^ e ≤ s + D := by
      by_contra hlt; exact hsucc D hD1 hD9 (msd_eq (e := e) hD1 hD9 (by linarith) (not_le.mp hlt))
    have h2 : D = 9 := by
      by_contra hne; exact hsucc (D + 1) (by omega) (by omega)
        (msd_eq (e := e) (by omega) (by omega) (by linarith) (by nlinarith))
    rw [h2] at h1 hDhi
    have h3 : s + 2 ≤ 10 * 10 ^ e := by
      by_contra hlt
      have hs1 : s + 1 = 10 ^ (e + 1) := by rw [pow_succ']; omega
      have hp1 : 0 < 10 ^ (e + 1) := by positivity
      exact hsucc 1 le_rfl (by omega) (by rw [hs1]; exact msd_eq (e := e + 1) le_rfl (by omega) (by omega) (by omega))
    exact ⟨e + 1, k % 10, by omega, by omega, by omega, by rw [pow_succ']; omega⟩
  · rintro ⟨L, d, hL, hd1, hd8, rfl⟩ ⟨y, hy1, hy9, hy⟩
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have hQ : 10 ≤ 10 ^ L' := p10 (a := 1) (by omega)
    rw [pow_succ'] at hy
    have hmod : (10 * 10 ^ L' - 10 - 9 * d) % 10 = d := by omega
    rw [hmod] at hy
    by_cases hdy : d + y ≤ 9
    · have := msd_eq (m := 10 * 10 ^ L' - 10 - 9 * d + 10 * d + y) (e := L') (c := 9) (by omega) le_rfl (by omega) (by omega); omega
    · have := msd_eq (m := 10 * 10 ^ L' - 10 - 9 * d + 10 * d + y) (e := L' + 1) (c := 1) le_rfl (by omega) (by rw [pow_succ']; omega) (by rw [pow_succ']; omega); omega

private def f (k : ℕ) : ℕ := 10 ^ (k / 8 + 2) - 82 + 9 * (k % 8)

private lemma f_mono : StrictMono f := strictMono_nat_of_lt_succ fun k => by
  unfold f
  have h100 : 100 ≤ 10 ^ (k / 8 + 2) := p10 (a := 2) (by omega)
  by_cases h7 : k % 8 = 7
  · rw [show (k + 1) / 8 + 2 = (k / 8 + 2) + 1 by omega, show (k + 1) % 8 = 0 by omega, h7, pow_succ' 10 (k / 8 + 2)]; omega
  · rw [show (k + 1) / 8 = k / 8 by omega, show (k + 1) % 8 = k % 8 + 1 by omega]; omega

private lemma S_iff (m : ℕ) : (0 < m ∧ ¬ HasCommaSuccessor m) ↔ ∃ k, f k = m := by
  constructor
  · rintro ⟨hm, hno⟩
    obtain ⟨L, d, hL, hd1, hd8, rfl⟩ := (char m hm).mp hno
    have h100 : 100 ≤ 10 ^ L := p10 (a := 2) hL
    refine ⟨8 * (L - 2) + (8 - d), ?_⟩
    unfold f; rw [show (8 * (L - 2) + (8 - d)) / 8 + 2 = L by omega, show (8 * (L - 2) + (8 - d)) % 8 = 8 - d by omega]; omega
  · rintro ⟨k, rfl⟩
    have h100 : 100 ≤ 10 ^ (k / 8 + 2) := p10 (a := 2) (by omega)
    have hpos : 0 < f k := by unfold f; omega
    exact ⟨hpos, (char (f k) hpos).mpr ⟨k / 8 + 2, 8 - k % 8, by omega, by omega, by omega, by unfold f; omega⟩⟩

open Classical in
private lemma nth_eq_f (k : ℕ) : Nat.nth (fun m => 0 < m ∧ ¬ HasCommaSuccessor m) k = f k := by
  have hcount : Nat.count (fun m => 0 < m ∧ ¬ HasCommaSuccessor m) (f k) = k := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (f k)).filter (fun m => 0 < m ∧ ¬ HasCommaSuccessor m) = (Finset.range k).image f := by
      ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]; constructor
      · rintro ⟨hm, hpm⟩; obtain ⟨j, rfl⟩ := (S_iff m).mp hpm; exact ⟨j, f_mono.lt_iff_lt.mp hm, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨f_mono hj, (S_iff _).mpr ⟨j, rfl⟩⟩
    rw [hset, Finset.card_image_of_injective _ f_mono.injective, Finset.card_range]
  simpa [hcount] using Nat.nth_count (p := fun m => 0 < m ∧ ¬ HasCommaSuccessor m) ((S_iff (f k)).mpr ⟨k, rfl⟩)

private lemma a_closed (n : ℕ) : 1 ≤ n → 9 * a n = f (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn; rw [a]
    by_cases h8 : n ≤ 8
    · rw [dif_pos h8]; unfold f
      rw [show (n - 1) / 8 = 0 by omega, show (n - 1) % 8 = n - 1 by omega]; omega
    · rw [dif_neg h8]
      have hih := ih (n - 8) (by omega) (by omega)
      unfold f at hih ⊢
      rw [show (n - 8 - 1) / 8 + 2 = (n - 1) / 8 + 1 by omega, show (n - 8 - 1) % 8 = (n - 1) % 8 by omega] at hih
      rw [show (n - 1) / 8 + 2 = ((n - 1) / 8 + 1) + 1 by omega, pow_succ']
      have h100 : 100 ≤ 10 ^ ((n - 1) / 8 + 1) := p10 (a := 2) (by omega)
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a367342.main := fun n hn => by
  rw [a_closed n hn, A367341, nth_eq_f]
