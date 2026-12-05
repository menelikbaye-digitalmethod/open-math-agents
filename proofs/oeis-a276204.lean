import OMAStatements.S_oeis_a276204
import Mathlib

/-!
# Proof of OEIS A276204

We prove both parts of `OMA.S_oeis_a276204.main`:
1. `a n` equals `A033627 ((Nat.digits 3 n).idxOf 2 + 1)` if `2 ∈ Nat.digits 3 n`, and `0` otherwise.
2. For all `j` and `n < 3 ^ j`, `a n = (gen j).getD n 0`.

First we identify `A033627` with `c n = if n ≤ 2 then n else 3 * n - 5` (for `n ≥ 1`). Defining `B n`
to be the ternary closed form, we prove `a n = B n` by strong induction on `n`:
- admissibility (`B (n - 2*d) + B (n - d) ≠ B n`) follows from carryless base-3 equality when
  digits below the rightmost `2` lie in `{0, 1}`, combined with the 0-additivity of `c`;
- minimality follows by constructing explicit ternary witnesses `k < m < n` with `k + n = 2 * m`
  realizing every `v < B n` (`0`, `c (j + 1)`, or `c (a + 1) + c (b + 1)`).
Finally, induction on `j` identifies `(gen j).getD n 0 = B n` for all `n < 3 ^ j`.
-/

namespace OeisA276204Proof

open OMA.S_oeis_a276204

private def c (n : ℕ) : ℕ := if n ≤ 2 then n else 3 * n - 5

private lemma c_cases (m : ℕ) : (m ≤ 2 ∧ c m = m) ∨ (3 ≤ m ∧ c m = 3 * m - 5) := by
  unfold c
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

private lemma c_pos {m : ℕ} (hm : 1 ≤ m) : 0 < c m := by
  rcases c_cases m with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private lemma c_strictMono : StrictMono c := by
  intro a b hab
  rcases c_cases a with ⟨_, ha⟩ | ⟨_, ha⟩ <;>
    rcases c_cases b with ⟨_, hb⟩ | ⟨_, hb⟩ <;> omega

private lemma c_no_sum {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    c i + c j ≠ c (n + 1) := by
  rcases c_cases i with ⟨_, hci⟩ | ⟨_, hci⟩ <;>
    rcases c_cases j with ⟨_, hcj⟩ | ⟨_, hcj⟩ <;>
    rcases c_cases (n + 1) with ⟨_, hcn⟩ | ⟨_, hcn⟩ <;> omega

private lemma c_lt_decomp {i v : ℕ} (hi : 1 ≤ i) (hv1 : 1 ≤ v) (hv2 : v < c (i + 1)) :
    (∃ j < i, v = c (j + 1)) ∨ ∃ a b, a < b ∧ b < i ∧ v = c (a + 1) + c (b + 1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0; simp [c] at hv2; exact Or.inl ⟨0, Nat.zero_lt_succ 0, by simp [c]; omega⟩
    · by_cases hv_lt : v < c (i + 1)
      · rcases ih (by omega) hv_lt with ⟨j, hj, h⟩ | ⟨a, b, hab, hb, h⟩
        · exact Or.inl ⟨j, by omega, h⟩
        · exact Or.inr ⟨a, b, hab, by omega, h⟩
      · by_cases hv_eq : v = c (i + 1)
        · exact Or.inl ⟨i, Nat.lt_succ_self i, hv_eq⟩
        · by_cases hi1 : i = 1
          · subst hi1; simp [c] at hv_lt hv_eq hv2
            exact Or.inr ⟨0, 1, by omega, by omega, by simp [c]; omega⟩
          · have hci1 : c (i + 1) = 3 * (i + 1) - 5 := by unfold c; split_ifs <;> omega
            have hci2 : c (i + 1 + 1) = 3 * (i + 1 + 1) - 5 := by unfold c; split_ifs <;> omega
            have hdiff : v = c (i + 1) + 1 ∨ v = c (i + 1) + 2 := by omega
            rcases hdiff with rfl | rfl
            · exact Or.inr ⟨0, i, by omega, Nat.lt_succ_self i, by simp [c]; omega⟩
            · exact Or.inr ⟨1, i, by omega, Nat.lt_succ_self i, by simp [c]; omega⟩

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp only [List.getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp only [List.getD, List.getElem?_append_right hi]

private lemma list_getLastD_append {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => simp [List.getLastD]
  | cons a t ih =>
    cases t with
    | nil => simp [List.getLastD]
    | cons b t' => simp [List.getLastD, ih]

private lemma znext_spec (k : ℕ) (L : List ℕ) (hlen : L.length = k + 1)
    (hget : ∀ j ≤ k, L.getD j 0 = c (j + 1)) (hlast : L.getLastD 0 = c (k + 1)) :
    znext L = c (k + 2) := by
  have hmem_L : ∀ x ∈ L, ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ x = c i := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
    refine ⟨j + 1, by omega, by omega, ?_⟩
    have := hget j (by omega)
    simpa [List.getD, hj] using this
  have hmem_set : c (k + 2) ∈ {m | L.getLastD 0 < m ∧ ¬ ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ x + y = m} := by
    rw [hlast]
    refine ⟨c_strictMono (by omega), ?_⟩
    rintro ⟨x, hx, y, hy, hne, hsum⟩
    rcases hmem_L x hx with ⟨i, hi1, hi2, rfl⟩
    rcases hmem_L y hy with ⟨j, hj1, hj2, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact c_no_sum hi1 hij hj2 hsum
    · exact hne rfl
    · exact c_no_sum hj1 hij hi2 (by rw [add_comm]; exact hsum)
  have hlb : ∀ m ∈ {m | L.getLastD 0 < m ∧ ¬ ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ x + y = m},
      c (k + 2) ≤ m := by
    rintro m ⟨hgt, hno⟩
    rw [hlast] at hgt
    have get_mem : ∀ j ≤ k, c (j + 1) ∈ L := fun j hj => by
      have hjlt : j < L.length := by omega
      have := hget j hj
      simp only [List.getD, List.getElem?_eq_getElem hjlt, Option.getD_some] at this
      rw [← this]
      exact List.getElem_mem hjlt
    by_cases hk0 : k = 0
    · subst hk0; simp [c] at hgt ⊢; omega
    · have h1 := get_mem 0 (by omega)
      have hk := get_mem k le_rfl
      by_cases hk1 : k = 1
      · subst hk1; simp [c] at hgt ⊢
        by_contra hlt
        have hm : m = 3 := by omega
        apply hno
        exact ⟨1, h1, 2, hk, by decide, by omega⟩
      · have h2 := get_mem 1 (by omega)
        have hcm1 : c (k + 1) = 3 * (k + 1) - 5 := by unfold c; split_ifs <;> omega
        have hcm2 : c (k + 2) = 3 * (k + 2) - 5 := by unfold c; split_ifs <;> omega
        by_contra hlt
        have h12 : m = c (k + 1) + 1 ∨ m = c (k + 1) + 2 := by omega
        rcases h12 with rfl | rfl
        · apply hno
          exact ⟨c 1, h1, c (k + 1), hk, (c_strictMono (by omega : 1 < k + 1)).ne, by simp [c]; omega⟩
        · apply hno
          exact ⟨c 2, h2, c (k + 1), hk, (c_strictMono (by omega : 2 < k + 1)).ne, by simp [c]; omega⟩
  unfold znext
  exact le_antisymm (Nat.sInf_le hmem_set) (hlb _ (Nat.sInf_mem ⟨_, hmem_set⟩))

private lemma zterms_spec (k : ℕ) :
    (zterms k).length = k + 1 ∧
      (∀ j ≤ k, (zterms k).getD j 0 = c (j + 1)) ∧
      (zterms k).getLastD 0 = c (k + 1) ∧
      znext (zterms k) = c (k + 2) := by
  induction k with
  | zero =>
    refine ⟨rfl, ?_, rfl, ?_⟩
    · intro j hj; rcases Nat.le_zero.mp hj with rfl; rfl
    · exact znext_spec 0 [1] rfl (fun j hj => by rcases Nat.le_zero.mp hj with rfl; rfl) rfl
  | succ k ih =>
    rcases ih with ⟨hlen, hget, hlast, hnext⟩
    have hlen1 : (zterms (k + 1)).length = k + 2 := by
      simp [zterms, hlen]
    have hget1 : ∀ j ≤ k + 1, (zterms (k + 1)).getD j 0 = c (j + 1) := by
      intro j hj
      rw [zterms]
      by_cases hjk : j ≤ k
      · rw [list_getD_append_left _ _ _ (by omega)]
        exact hget j hjk
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        rw [list_getD_append_right _ _ _ (by omega), hlen, Nat.sub_self]
        simpa [List.getD] using hnext
    have hlast1 : (zterms (k + 1)).getLastD 0 = c (k + 2) := by
      rw [zterms, list_getLastD_append, hnext]
    exact ⟨hlen1, hget1, hlast1, znext_spec (k + 1) (zterms (k + 1)) hlen1 hget1 hlast1⟩

private lemma A033627_eq {i : ℕ} (hi : 1 ≤ i) : A033627 i = c i := by
  have := (zterms_spec (i - 1)).2.1 (i - 1) le_rfl
  rw [A033627, this, Nat.sub_add_cancel hi]

private def has2 : ℕ → Bool
  | 0 => false
  | n + 1 => ((n + 1) % 3 == 2) || has2 ((n + 1) / 3)

private def pos2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 3 = 2 then 0 else pos2 ((n + 1) / 3) + 1

private lemma has2_step {n : ℕ} (hn : 0 < n) :
    has2 n = ((n % 3 == 2) || has2 (n / 3)) := by
  cases n with
  | zero => omega
  | succ m => rw [has2.eq_2]

private lemma pos2_step {n : ℕ} (hn : 0 < n) :
    pos2 n = if n % 3 = 2 then 0 else pos2 (n / 3) + 1 := by
  cases n with
  | zero => omega
  | succ m => rw [pos2.eq_2]

private lemma has2_iff_mem_digits (n : ℕ) : has2 n = true ↔ 2 ∈ Nat.digits 3 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [has2]
    | succ m =>
      rw [has2_step (Nat.succ_pos m), Nat.digits_def' (by decide) (Nat.succ_pos m)]
      simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      rw [ih ((m + 1) / 3) (Nat.div_lt_self (Nat.succ_pos m) (by decide)), eq_comm]

private lemma pos2_eq_idxOf {n : ℕ} (h : has2 n = true) :
    (Nat.digits 3 n).idxOf 2 = pos2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [has2] at h
    | succ m =>
      rw [pos2_step (Nat.succ_pos m), Nat.digits_def' (by decide) (Nat.succ_pos m)]
      by_cases h2 : (m + 1) % 3 = 2
      · rw [if_pos h2, h2, List.idxOf_cons_self]
      · rw [if_neg h2, List.idxOf_cons_ne _ (by omega)]
        rw [has2_step (Nat.succ_pos m), Bool.or_eq_true, beq_iff_eq] at h
        have hsub : has2 ((m + 1) / 3) = true := h.resolve_left h2
        rw [ih ((m + 1) / 3) (Nat.div_lt_self (Nat.succ_pos m) (by decide)) hsub]

private def B (n : ℕ) : ℕ := if has2 n then c (pos2 n + 1) else 0

private lemma B_eq_stmt (n : ℕ) :
    B n = if 2 ∈ Nat.digits 3 n then A033627 ((Nat.digits 3 n).idxOf 2 + 1) else 0 := by
  by_cases h : has2 n = true
  · have hm : 2 ∈ Nat.digits 3 n := (has2_iff_mem_digits n).mp h
    rw [B, if_pos h, if_pos hm, pos2_eq_idxOf h, A033627_eq (by omega)]
  · have hfalse : has2 n = false := Bool.eq_false_iff.mpr h
    have hm : 2 ∉ Nat.digits 3 n := fun hm' => h ((has2_iff_mem_digits n).mpr hm')
    rw [B, if_neg (by simp [hfalse]), if_neg hm]

private lemma B_zero : B 0 = 0 := by simp [B, has2]

private lemma has2_mul_add {x d : ℕ} (hd : d < 3) (hxd : 0 < 3 * x + d) :
    has2 (3 * x + d) = ((d == 2) || has2 x) := by
  rw [has2_step hxd, show (3 * x + d) % 3 = d by omega, show (3 * x + d) / 3 = x by omega]

private lemma has2_three_mul {x : ℕ} (hx : has2 x = false) : has2 (3 * x) = false := by
  by_cases h0 : x = 0
  · simp [h0, has2]
  · rw [← Nat.add_zero (3 * x), has2_mul_add (by decide) (by omega),
        show ((0 : ℕ) == 2) = false by rfl, Bool.false_or, hx]

private lemma has2_three_mul_one {x : ℕ} (hx : has2 x = false) : has2 (3 * x + 1) = false := by
  rw [has2_mul_add (by decide) (by omega), show ((1 : ℕ) == 2) = false by rfl, Bool.false_or, hx]

private lemma B_mul_add_lt2 {x d : ℕ} (hd : d < 2) :
    B (3 * x + d) = if has2 x then c (pos2 x + 2) else 0 := by
  by_cases hx : 3 * x + d = 0
  · have : x = 0 := by omega
    subst this
    have : d = 0 := by omega
    subst this
    simp [B, has2]
  · have hpos : 0 < 3 * x + d := Nat.pos_of_ne_zero hx
    rw [B, has2_step hpos, show (3 * x + d) % 3 = d by omega,
        show (3 * x + d) / 3 = x by omega, show (d == 2) = false by exact beq_false_of_ne (by omega),
        Bool.false_or]
    by_cases hx2 : has2 x = true
    · rw [if_pos hx2, if_pos hx2, pos2_step hpos,
          show (3 * x + d) % 3 = d by omega, show (3 * x + d) / 3 = x by omega,
          if_neg (by omega)]
    · have hxf : has2 x = false := Bool.eq_false_iff.mpr hx2
      simp [hxf]

private lemma B_mul_add_two (x : ℕ) : B (3 * x + 2) = 1 := by
  have hpos : 0 < 3 * x + 2 := by omega
  rw [B, has2_step hpos, show (3 * x + 2) % 3 = 2 by omega, beq_self_eq_true, Bool.true_or,
      if_pos rfl, pos2_step hpos, show (3 * x + 2) % 3 = 2 by omega, if_pos rfl]
  decide

private lemma B_pos_of_has2 {n : ℕ} (h : has2 n = true) : 0 < B n := by
  rw [B, if_pos h]
  exact c_pos (by omega)

private lemma mod3_eq_of_ap_lt2 {k m n : ℕ}
    (hk : k % 3 ≠ 2) (hm : m % 3 ≠ 2) (hn : n % 3 ≠ 2) (hap : k + n = 2 * m) :
    k % 3 = m % 3 ∧ m % 3 = n % 3 := by
  have hmod : (k % 3 + n % 3) % 3 = (2 % 3 * (m % 3)) % 3 := by
    rw [← Nat.add_mod, hap, Nat.mul_mod]
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1) with hk0 | hk0 <;>
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1) with hm0 | hm0 <;>
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1) with hn0 | hn0 <;>
    · rw [hk0, hm0, hn0] at hmod
      norm_num at hmod
      try omega

private lemma eq_of_has2_false_ap {k m n : ℕ} (hk : has2 k = false) (hm : has2 m = false)
    (hn : has2 n = false) (hap : k + n = 2 * m) : k = m ∧ m = n := by
  induction m using Nat.strong_induction_on generalizing k n with
  | _ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; omega
    · have hk_mod : k % 3 ≠ 2 := by
        by_cases hk0 : k = 0
        · omega
        · rw [has2_step (Nat.pos_of_ne_zero hk0), Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
          exact hk.1
      have hm_mod : m % 3 ≠ 2 := by
        rw [has2_step (Nat.pos_of_ne_zero hm0), Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm
        exact hm.1
      have hn_mod : n % 3 ≠ 2 := by
        by_cases hn0 : n = 0
        · omega
        · rw [has2_step (Nat.pos_of_ne_zero hn0), Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hn
          exact hn.1
      have hmod3 := mod3_eq_of_ap_lt2 hk_mod hm_mod hn_mod hap
      have hkf : has2 (k / 3) = false := by
        by_cases hk0 : k = 0
        · subst hk0; simp [has2]
        · rw [has2_step (Nat.pos_of_ne_zero hk0), Bool.or_eq_false_iff] at hk; exact hk.2
      have hmf : has2 (m / 3) = false := by
        rw [has2_step (Nat.pos_of_ne_zero hm0), Bool.or_eq_false_iff] at hm; exact hm.2
      have hnf : has2 (n / 3) = false := by
        by_cases hn0 : n = 0
        · subst hn0; simp [has2]
        · rw [has2_step (Nat.pos_of_ne_zero hn0), Bool.or_eq_false_iff] at hn; exact hn.2
      have hdiv := ih (m / 3) (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by decide))
        hkf hmf hnf (by omega)
      omega

private lemma no_ap_B_aux {n k m : ℕ} (_hklt : k < m) (hmlt : m < n) (hap : k + n = 2 * m) :
    B k + B m ≠ B n := by
  by_cases hn2 : has2 n = false
  · intro heq
    have hBn0 : B n = 0 := by rw [B, if_neg (by simp [hn2])]
    rw [hBn0] at heq
    have hBk0 : B k = 0 := by omega
    have hBm0 : B m = 0 := by omega
    have hk2 : has2 k = false := by
      by_contra h; exact absurd hBk0 (B_pos_of_has2 (Bool.eq_true_of_not_eq_false h)).ne'
    have hm2 : has2 m = false := by
      by_contra h; exact absurd hBm0 (B_pos_of_has2 (Bool.eq_true_of_not_eq_false h)).ne'
    have ⟨he1, _⟩ := eq_of_has2_false_ap hk2 hm2 hn2 hap
    omega
  · have hn_true : has2 n = true := Bool.eq_true_of_not_eq_false hn2
    by_cases hk2 : has2 k = false
    · by_cases hm2 : has2 m = false
      · rw [B, if_neg (by simp [hk2]), B, if_neg (by simp [hm2])]
        exact (B_pos_of_has2 hn_true).ne
      · have hm_true : has2 m = true := Bool.eq_true_of_not_eq_false hm2
        intro heq
        have hBk0 : B k = 0 := by rw [B, if_neg (by simp [hk2])]
        rw [hBk0, zero_add, B, if_pos hm_true, B, if_pos hn_true] at heq
        have hpos_eq : pos2 m = pos2 n := by
          have := c_strictMono.injective heq; omega
        clear heq
        have hcontra : ∀ (i : ℕ) (k m n : ℕ), pos2 m = i → pos2 n = i →
            has2 k = false → has2 m = true → has2 n = true → k + n = 2 * m → False := by
          intro i
          induction i with
          | zero =>
            intro k m n hm0 hn0 hk hm1 hn1 hap'
            have hm_pos : 0 < m := by cases m with | zero => simp [has2] at hm1 | succ _ => omega
            have hn_pos : 0 < n := by cases n with | zero => simp [has2] at hn1 | succ _ => omega
            rw [pos2_step hm_pos] at hm0
            rw [pos2_step hn_pos] at hn0
            have hm3 : m % 3 = 2 := by by_contra h; rw [if_neg h] at hm0; omega
            have hn3 : n % 3 = 2 := by by_contra h; rw [if_neg h] at hn0; omega
            have hk3 : k % 3 = 2 := by omega
            have hk_pos : 0 < k := by omega
            rw [has2_step hk_pos, hk3] at hk; simp at hk
          | succ i ih =>
            intro k m n hmi hni hk hm1 hn1 hap'
            have hm_pos : 0 < m := by cases m with | zero => simp [has2] at hm1 | succ _ => omega
            have hn_pos : 0 < n := by cases n with | zero => simp [has2] at hn1 | succ _ => omega
            rw [pos2_step hm_pos] at hmi
            rw [pos2_step hn_pos] at hni
            have hm3 : m % 3 ≠ 2 := fun h => by rw [if_pos h] at hmi; omega
            have hn3 : n % 3 ≠ 2 := fun h => by rw [if_pos h] at hni; omega
            have hk3 : k % 3 ≠ 2 := by
              intro h; have : 0 < k := by omega
              rw [has2_step this, h] at hk; simp at hk
            have hmod := mod3_eq_of_ap_lt2 hk3 hm3 hn3 hap'
            have hk' : has2 (k / 3) = false := by
              by_cases hk0 : k = 0
              · subst hk0; simp [has2]
              · rw [has2_step (Nat.pos_of_ne_zero hk0), Bool.or_eq_false_iff] at hk; exact hk.2
            have hm' : has2 (m / 3) = true := by
              rw [has2_step hm_pos, show (m % 3 == 2) = false from beq_false_of_ne hm3, Bool.false_or] at hm1
              exact hm1
            have hn' : has2 (n / 3) = true := by
              rw [has2_step hn_pos, show (n % 3 == 2) = false from beq_false_of_ne hn3, Bool.false_or] at hn1
              exact hn1
            exact ih (k / 3) (m / 3) (n / 3) (by rw [if_neg hm3] at hmi; omega)
              (by rw [if_neg hn3] at hni; omega) hk' hm' hn' (by omega)
        exact hcontra (pos2 n) k m n hpos_eq rfl hk2 hm_true hn_true hap
    · have hk_true : has2 k = true := Bool.eq_true_of_not_eq_false hk2
      by_cases hm2 : has2 m = false
      · intro heq
        have hBm0 : B m = 0 := by rw [B, if_neg (by simp [hm2])]
        rw [hBm0, add_zero, B, if_pos hk_true, B, if_pos hn_true] at heq
        have hpos_eq : pos2 k = pos2 n := by
          have := c_strictMono.injective heq; omega
        clear heq
        have hcontra : ∀ (i : ℕ) (k m n : ℕ), pos2 k = i → pos2 n = i →
            has2 k = true → has2 m = false → has2 n = true → k + n = 2 * m → False := by
          intro i
          induction i with
          | zero =>
            intro k m n hk0 hn0 hk1 hm hn1 hap'
            have hk_pos : 0 < k := by cases k with | zero => simp [has2] at hk1 | succ _ => omega
            have hn_pos : 0 < n := by cases n with | zero => simp [has2] at hn1 | succ _ => omega
            rw [pos2_step hk_pos] at hk0
            rw [pos2_step hn_pos] at hn0
            have hk3 : k % 3 = 2 := by by_contra h; rw [if_neg h] at hk0; omega
            have hn3 : n % 3 = 2 := by by_contra h; rw [if_neg h] at hn0; omega
            have hm3 : m % 3 = 2 := by omega
            have hm_pos : 0 < m := by omega
            rw [has2_step hm_pos, hm3] at hm; simp at hm
          | succ i ih =>
            intro k m n hki hni hk1 hm hn1 hap'
            have hk_pos : 0 < k := by cases k with | zero => simp [has2] at hk1 | succ _ => omega
            have hn_pos : 0 < n := by cases n with | zero => simp [has2] at hn1 | succ _ => omega
            rw [pos2_step hk_pos] at hki
            rw [pos2_step hn_pos] at hni
            have hk3 : k % 3 ≠ 2 := fun h => by rw [if_pos h] at hki; omega
            have hn3 : n % 3 ≠ 2 := fun h => by rw [if_pos h] at hni; omega
            have hm3 : m % 3 ≠ 2 := by
              intro h; have : 0 < m := by omega
              rw [has2_step this, h] at hm; simp at hm
            have hmod := mod3_eq_of_ap_lt2 hk3 hm3 hn3 hap'
            have hm' : has2 (m / 3) = false := by
              by_cases hm0 : m = 0
              · subst hm0; simp [has2]
              · rw [has2_step (Nat.pos_of_ne_zero hm0), Bool.or_eq_false_iff] at hm; exact hm.2
            have hk' : has2 (k / 3) = true := by
              rw [has2_step hk_pos, show (k % 3 == 2) = false from beq_false_of_ne hk3, Bool.false_or] at hk1
              exact hk1
            have hn' : has2 (n / 3) = true := by
              rw [has2_step hn_pos, show (n % 3 == 2) = false from beq_false_of_ne hn3, Bool.false_or] at hn1
              exact hn1
            exact ih (k / 3) (m / 3) (n / 3) (by rw [if_neg hk3] at hki; omega)
              (by rw [if_neg hn3] at hni; omega) hk' hm' hn' (by omega)
        exact hcontra (pos2 n) k m n hpos_eq rfl hk_true hm2 hn_true hap
      · have hm_true : has2 m = true := Bool.eq_true_of_not_eq_false hm2
        intro heq
        rw [B, if_pos hk_true, B, if_pos hm_true, B, if_pos hn_true] at heq
        have hlt_k : pos2 k < pos2 n := by
          by_contra hge
          have : c (pos2 n + 1) ≤ c (pos2 k + 1) := c_strictMono.monotone (by omega)
          have := c_pos (by omega : 1 ≤ pos2 m + 1)
          omega
        have hlt_m : pos2 m < pos2 n := by
          by_contra hge
          have : c (pos2 n + 1) ≤ c (pos2 m + 1) := c_strictMono.monotone (by omega)
          have := c_pos (by omega : 1 ≤ pos2 k + 1)
          omega
        have hpos_eq : pos2 k = pos2 m := by
          rcases lt_trichotomy (pos2 k) (pos2 m) with hkm | hkm | hkm
          · exact absurd heq (c_no_sum (by omega) (by omega) (by omega))
          · exact hkm
          · exact absurd (by omega : c (pos2 m + 1) + c (pos2 k + 1) = c (pos2 n + 1))
              (c_no_sum (by omega) (by omega) (by omega))
        clear heq
        have hcontra : ∀ (j : ℕ) (k m n : ℕ), pos2 k = j → pos2 m = j → j < pos2 n →
            has2 k = true → has2 m = true → has2 n = true → k + n = 2 * m → False := by
          intro j
          induction j with
          | zero =>
            intro k m n hk0 hm0 hj hn_k hn_m hn_n hap'
            have hk_pos : 0 < k := by cases k with | zero => simp [has2] at hn_k | succ _ => omega
            have hm_pos : 0 < m := by cases m with | zero => simp [has2] at hn_m | succ _ => omega
            have hn_pos : 0 < n := by cases n with | zero => simp [has2] at hn_n | succ _ => omega
            rw [pos2_step hk_pos] at hk0
            rw [pos2_step hm_pos] at hm0
            rw [pos2_step hn_pos] at hj
            have hk3 : k % 3 = 2 := by by_contra h; rw [if_neg h] at hk0; omega
            have hm3 : m % 3 = 2 := by by_contra h; rw [if_neg h] at hm0; omega
            have hn3 : n % 3 ≠ 2 := fun h => by rw [if_pos h] at hj; omega
            omega
          | succ j ih =>
            intro k m n hkj hmj hj hk1 hm1 hn1 hap'
            have hk_pos : 0 < k := by cases k with | zero => simp [has2] at hk1 | succ _ => omega
            have hm_pos : 0 < m := by cases m with | zero => simp [has2] at hm1 | succ _ => omega
            have hn_pos : 0 < n := by cases n with | zero => simp [has2] at hn1 | succ _ => omega
            rw [pos2_step hk_pos] at hkj
            rw [pos2_step hm_pos] at hmj
            rw [pos2_step hn_pos] at hj
            have hk3 : k % 3 ≠ 2 := fun h => by rw [if_pos h] at hkj; omega
            have hm3 : m % 3 ≠ 2 := fun h => by rw [if_pos h] at hmj; omega
            have hn3 : n % 3 ≠ 2 := fun h => by rw [if_pos h] at hj; omega
            have hmod := mod3_eq_of_ap_lt2 hk3 hm3 hn3 hap'
            have hk' : has2 (k / 3) = true := by
              rw [has2_step hk_pos, show (k % 3 == 2) = false from beq_false_of_ne hk3, Bool.false_or] at hk1
              exact hk1
            have hm' : has2 (m / 3) = true := by
              rw [has2_step hm_pos, show (m % 3 == 2) = false from beq_false_of_ne hm3, Bool.false_or] at hm1
              exact hm1
            have hn' : has2 (n / 3) = true := by
              rw [has2_step hn_pos, show (n % 3 == 2) = false from beq_false_of_ne hn3, Bool.false_or] at hn1
              exact hn1
            exact ih (k / 3) (m / 3) (n / 3) (by rw [if_neg hk3] at hkj; omega)
              (by rw [if_neg hm3] at hmj; omega) (by rw [if_neg hn3] at hj; omega)
              hk' hm' hn' (by omega)
        exact hcontra (pos2 m) k m n hpos_eq rfl hlt_m hk_true hm_true hn_true hap

private def km0 : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | x + 1 =>
    let p := km0 ((x + 1) / 3)
    if (x + 1) % 3 = 0 then (3 * p.1, 3 * p.2)
    else if (x + 1) % 3 = 1 then (3 * p.1 + 1, 3 * p.2 + 1)
    else (3 * p.1, 3 * p.2 + 1)

private lemma km0_spec (x : ℕ) :
    let k := (km0 x).1
    let m := (km0 x).2
    k + x = 2 * m ∧ k ≤ m ∧ m ≤ x ∧ has2 k = false ∧ has2 m = false ∧
      (has2 x = true → k < m ∧ m < x) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    cases x with
    | zero => simp [km0, has2]
    | succ y =>
      have hpos : 0 < y + 1 := Nat.succ_pos y
      rcases ih ((y + 1) / 3) (Nat.div_lt_self hpos (by decide)) with
        ⟨hsum, hkm, hmx, hk2, hm2, hstr⟩
      have hkm0 : km0 (y + 1) =
          if (y + 1) % 3 = 0 then (3 * (km0 ((y + 1) / 3)).1, 3 * (km0 ((y + 1) / 3)).2)
          else if (y + 1) % 3 = 1 then (3 * (km0 ((y + 1) / 3)).1 + 1, 3 * (km0 ((y + 1) / 3)).2 + 1)
          else (3 * (km0 ((y + 1) / 3)).1, 3 * (km0 ((y + 1) / 3)).2 + 1) := by
        rw [km0.eq_2]
      dsimp only
      rw [hkm0]
      by_cases r0 : (y + 1) % 3 = 0
      · rw [if_pos r0]
        have hk3 : has2 (3 * (km0 ((y + 1) / 3)).1) = false := has2_three_mul hk2
        have hm3 : has2 (3 * (km0 ((y + 1) / 3)).2) = false := has2_three_mul hm2
        refine ⟨by omega, by omega, by omega, hk3, hm3, fun hx => ?_⟩
        rw [has2_step hpos, r0] at hx
        rcases hstr (by simpa using hx) with ⟨h1, h2⟩
        exact ⟨by omega, by omega⟩
      · by_cases r1 : (y + 1) % 3 = 1
        · rw [if_neg r0, if_pos r1]
          have hk3 : has2 (3 * (km0 ((y + 1) / 3)).1 + 1) = false := has2_three_mul_one hk2
          have hm3 : has2 (3 * (km0 ((y + 1) / 3)).2 + 1) = false := has2_three_mul_one hm2
          refine ⟨by omega, by omega, by omega, hk3, hm3, fun hx => ?_⟩
          rw [has2_step hpos, r1] at hx
          rcases hstr (by simpa using hx) with ⟨h1, h2⟩
          exact ⟨by omega, by omega⟩
        · have r2 : (y + 1) % 3 = 2 := by omega
          rw [if_neg r0, if_neg r1]
          have hk3 : has2 (3 * (km0 ((y + 1) / 3)).1) = false := has2_three_mul hk2
          have hm3 : has2 (3 * (km0 ((y + 1) / 3)).2 + 1) = false := has2_three_mul_one hm2
          refine ⟨by omega, by omega, by omega, hk3, hm3, fun _ => ⟨by omega, by omega⟩⟩

private def kmCin1 : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | x + 1 =>
    if (x + 1) % 3 = 0 then
      let p := kmCin1 ((x + 1) / 3)
      (3 * p.1, 3 * p.2 + 1)
    else if (x + 1) % 3 = 1 then
      let p := km0 ((x + 1) / 3)
      (3 * p.1, 3 * p.2)
    else
      let p := km0 ((x + 1) / 3)
      (3 * p.1 + 1, 3 * p.2 + 1)

private lemma kmCin1_spec {x : ℕ} (hx : has2 x = true) :
    let k := (kmCin1 x).1
    let m := (kmCin1 x).2
    k + x = 2 * m + 1 ∧ k ≤ m ∧ m < x ∧ has2 k = false ∧ has2 m = false := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    cases x with
    | zero => simp [has2] at hx
    | succ y =>
      have hpos : 0 < y + 1 := Nat.succ_pos y
      have hdef : kmCin1 (y + 1) =
          if (y + 1) % 3 = 0 then
            (3 * (kmCin1 ((y + 1) / 3)).1, 3 * (kmCin1 ((y + 1) / 3)).2 + 1)
          else if (y + 1) % 3 = 1 then
            (3 * (km0 ((y + 1) / 3)).1, 3 * (km0 ((y + 1) / 3)).2)
          else
            (3 * (km0 ((y + 1) / 3)).1 + 1, 3 * (km0 ((y + 1) / 3)).2 + 1) := by
        rw [kmCin1.eq_2]
      dsimp only
      rw [hdef]
      by_cases r0 : (y + 1) % 3 = 0
      · rw [if_pos r0]
        dsimp only
        rw [has2_step hpos, r0] at hx
        rcases ih ((y + 1) / 3) (Nat.div_lt_self hpos (by decide)) (by simpa using hx) with
          ⟨hsum, hkm, hmx, hk2, hm2⟩
        have hk3 : has2 (3 * (kmCin1 ((y + 1) / 3)).1) = false := has2_three_mul hk2
        have hm3 : has2 (3 * (kmCin1 ((y + 1) / 3)).2 + 1) = false := has2_three_mul_one hm2
        exact ⟨by omega, by omega, by omega, hk3, hm3⟩
      · by_cases r1 : (y + 1) % 3 = 1
        · rw [if_neg r0, if_pos r1]
          dsimp only
          rw [has2_step hpos, r1] at hx
          rcases km0_spec ((y + 1) / 3) with ⟨hsum, hkm, hmx, hk2, hm2, hstr⟩
          rcases hstr (by simpa using hx) with ⟨_, hlt⟩
          have hk3 : has2 (3 * (km0 ((y + 1) / 3)).1) = false := has2_three_mul hk2
          have hm3 : has2 (3 * (km0 ((y + 1) / 3)).2) = false := has2_three_mul hm2
          exact ⟨by omega, by omega, by omega, hk3, hm3⟩
        · have r2 : (y + 1) % 3 = 2 := by omega
          rw [if_neg r0, if_neg r1]
          dsimp only
          rcases km0_spec ((y + 1) / 3) with ⟨hsum, hkm, hmx, hk2, hm2, _⟩
          have hk3 : has2 (3 * (km0 ((y + 1) / 3)).1 + 1) = false := has2_three_mul_one hk2
          have hm3 : has2 (3 * (km0 ((y + 1) / 3)).2 + 1) = false := has2_three_mul_one hm2
          exact ⟨by omega, by omega, by omega, hk3, hm3⟩

private def kmForceM (j x : ℕ) : ℕ × ℕ :=
  match j with
  | 0 =>
    let p := kmCin1 (x / 3)
    if x % 3 = 0 then (3 * p.1 + 1, 3 * p.2 + 2) else (3 * p.1, 3 * p.2 + 2)
  | j + 1 =>
    let p := kmForceM j (x / 3)
    (3 * p.1 + x % 3, 3 * p.2 + x % 3)

private lemma kmForceM_spec (j x : ℕ) (hx : has2 x = true) (hj : j < pos2 x) :
    let k := (kmForceM j x).1
    let m := (kmForceM j x).2
    k + x = 2 * m ∧ k < m ∧ m < x ∧ has2 k = false ∧ B m = c (j + 1) := by
  induction j generalizing x with
  | zero =>
    have hpos : 0 < x := by cases x with | zero => simp [has2] at hx | succ _ => omega
    rw [pos2_step hpos] at hj
    have hx3 : x % 3 ≠ 2 := fun h => by rw [if_pos h] at hj; omega
    have hsub : has2 (x / 3) = true := by
      rw [has2_step hpos, show (x % 3 == 2) = false from beq_false_of_ne hx3, Bool.false_or] at hx
      exact hx
    rcases kmCin1_spec hsub with ⟨hsum, hkm, hmx, hk2, hm2⟩
    dsimp only [kmForceM]
    by_cases r0 : x % 3 = 0
    · rw [if_pos r0]
      have hk3 : has2 (3 * (kmCin1 (x / 3)).1 + 1) = false := has2_three_mul_one hk2
      exact ⟨by omega, by omega, by omega, hk3, B_mul_add_two _⟩
    · have r1 : x % 3 = 1 := by omega
      rw [if_neg r0]
      have hk3 : has2 (3 * (kmCin1 (x / 3)).1) = false := has2_three_mul hk2
      exact ⟨by omega, by omega, by omega, hk3, B_mul_add_two _⟩
  | succ j ih =>
    have hpos : 0 < x := by cases x with | zero => simp [has2] at hx | succ _ => omega
    rw [pos2_step hpos] at hj
    have hx3 : x % 3 ≠ 2 := fun h => by rw [if_pos h] at hj; omega
    rw [if_neg hx3] at hj
    have hsub : has2 (x / 3) = true := by
      rw [has2_step hpos, show (x % 3 == 2) = false from beq_false_of_ne hx3, Bool.false_or] at hx
      exact hx
    rcases ih (x / 3) hsub (by omega) with ⟨hsum, hkm, hmx, hk2, hBm⟩
    have hx_lt2 : x % 3 < 2 := by omega
    dsimp only [kmForceM]
    have hk3 : has2 (3 * (kmForceM j (x / 3)).1 + x % 3) = false := by
      by_cases h0 : 3 * (kmForceM j (x / 3)).1 + x % 3 = 0
      · simp [h0, has2]
      · rw [has2_mul_add (by omega) (Nat.pos_of_ne_zero h0),
            show (x % 3 == 2) = false from beq_false_of_ne hx3, Bool.false_or, hk2]
    have hm_pos : has2 (kmForceM j (x / 3)).2 = true := by
      by_contra h
      have hfalse : has2 (kmForceM j (x / 3)).2 = false := Bool.eq_false_iff.mpr h
      rw [B, if_neg (by simp [hfalse])] at hBm
      exact (c_pos (by omega : 1 ≤ j + 1)).ne hBm
    have hpos_m : pos2 (kmForceM j (x / 3)).2 = j := by
      rw [B, if_pos hm_pos] at hBm
      have := c_strictMono.injective hBm
      omega
    have hBm' : B (3 * (kmForceM j (x / 3)).2 + x % 3) = c (j + 1 + 1) := by
      rw [B_mul_add_lt2 hx_lt2, if_pos hm_pos, hpos_m]
    exact ⟨by omega, by omega, by omega, hk3, hBm'⟩

private def kmForceKCin1 (j x : ℕ) : ℕ × ℕ :=
  match j with
  | 0 =>
    if x % 3 = 0 then
      let p := kmCin1 (x / 3); (3 * p.1 + 2, 3 * p.2 + 2)
    else
      let p := km0 (x / 3); (3 * p.1 + 2, 3 * p.2 + 1)
  | j + 1 =>
    let p := kmForceKCin1 j (x / 3)
    if x % 3 = 0 then (3 * p.1, 3 * p.2 + 1) else (3 * p.1 + 1, 3 * p.2 + 2)

private lemma kmForceKCin1_spec (j x : ℕ) (hx : has2 x = true) (hj : j < pos2 x) :
    let k := (kmForceKCin1 j x).1
    let m := (kmForceKCin1 j x).2
    k + x = 2 * m + 1 ∧ k ≤ m ∧ m < x ∧ B k = c (j + 1) := by
  induction j generalizing x with
  | zero =>
    have hpos : 0 < x := by cases x with | zero => simp [has2] at hx | succ _ => omega
    rw [pos2_step hpos] at hj
    have hx3 : x % 3 ≠ 2 := fun h => by rw [if_pos h] at hj; omega
    have hsub : has2 (x / 3) = true := by
      rw [has2_step hpos, show (x % 3 == 2) = false from beq_false_of_ne hx3, Bool.false_or] at hx
      exact hx
    dsimp only [kmForceKCin1]
    by_cases r0 : x % 3 = 0
    · rw [if_pos r0]
      rcases kmCin1_spec hsub with ⟨hsum, hkm, hmx, _, _⟩
      exact ⟨by omega, by omega, by omega, B_mul_add_two _⟩
    · rw [if_neg r0]
      rcases km0_spec (x / 3) with ⟨hsum, hkm, hmx, _, _, hstr⟩
      rcases hstr hsub with ⟨hlt1, hlt2⟩
      exact ⟨by omega, by omega, by omega, B_mul_add_two _⟩
  | succ j ih =>
    have hpos : 0 < x := by cases x with | zero => simp [has2] at hx | succ _ => omega
    rw [pos2_step hpos] at hj
    have hx3 : x % 3 ≠ 2 := fun h => by rw [if_pos h] at hj; omega
    rw [if_neg hx3] at hj
    have hsub : has2 (x / 3) = true := by
      rw [has2_step hpos, show (x % 3 == 2) = false from beq_false_of_ne hx3, Bool.false_or] at hx
      exact hx
    rcases ih (x / 3) hsub (by omega) with ⟨hsum, hkm, hmx, hBk⟩
    have hk_has2 : has2 (kmForceKCin1 j (x / 3)).1 = true := by
      by_contra h
      have hf : has2 (kmForceKCin1 j (x / 3)).1 = false := Bool.eq_false_iff.mpr h
      rw [B, if_neg (by simp [hf])] at hBk
      exact (c_pos (by omega : 1 ≤ j + 1)).ne hBk
    have hk_pos : pos2 (kmForceKCin1 j (x / 3)).1 = j := by
      rw [B, if_pos hk_has2] at hBk
      have := c_strictMono.injective hBk
      omega
    dsimp only [kmForceKCin1]
    by_cases r0 : x % 3 = 0
    · rw [if_pos r0]
      have hBk' : B (3 * (kmForceKCin1 j (x / 3)).1) = c (j + 1 + 1) := by
        have h1 := B_mul_add_lt2 (x := (kmForceKCin1 j (x / 3)).1) (d := 0) (by decide)
        rw [add_zero, if_pos hk_has2, hk_pos] at h1
        exact h1
      exact ⟨by omega, by omega, by omega, hBk'⟩
    · rw [if_neg r0]
      have hBk' : B (3 * (kmForceKCin1 j (x / 3)).1 + 1) = c (j + 1 + 1) := by
        rw [B_mul_add_lt2 (by decide), if_pos hk_has2, hk_pos]
      exact ⟨by omega, by omega, by omega, hBk'⟩

private def kmPair (a b n : ℕ) : ℕ × ℕ :=
  match a with
  | 0 =>
    if n % 3 = 0 then
      let p := kmForceM (b - 1) (n / 3); (3 * p.1 + 2, 3 * p.2 + 1)
    else
      let p := kmForceKCin1 (b - 1) (n / 3); (3 * p.1, 3 * p.2 + 2)
  | a + 1 =>
    let p := kmPair a (b - 1) (n / 3)
    (3 * p.1 + n % 3, 3 * p.2 + n % 3)

private lemma kmPair_spec {a b n : ℕ} (hab : a < b) (hb : b < pos2 n) (hn : has2 n = true) :
    let k := (kmPair a b n).1
    let m := (kmPair a b n).2
    k + n = 2 * m ∧ k < m ∧ m < n ∧
      ((B k = c (a + 1) ∧ B m = c (b + 1)) ∨ (B k = c (b + 1) ∧ B m = c (a + 1))) := by
  induction a generalizing b n with
  | zero =>
    have hpos : 0 < n := by cases n with | zero => simp [has2] at hn | succ _ => omega
    rw [pos2_step hpos] at hb
    have hn3 : n % 3 ≠ 2 := fun h => by rw [if_pos h] at hb; omega
    rw [if_neg hn3] at hb
    have hsub : has2 (n / 3) = true := by
      rw [has2_step hpos, show (n % 3 == 2) = false from beq_false_of_ne hn3, Bool.false_or] at hn
      exact hn
    dsimp only [kmPair]
    by_cases r0 : n % 3 = 0
    · rw [if_pos r0]
      rcases kmForceM_spec (b - 1) (n / 3) hsub (by omega) with ⟨hsum, hkm, hmx, _, hBm⟩
      rw [Nat.sub_add_cancel (by omega)] at hBm
      have hm_has2 : has2 (kmForceM (b - 1) (n / 3)).2 = true := by
        by_contra h
        have hf : has2 (kmForceM (b - 1) (n / 3)).2 = false := Bool.eq_false_iff.mpr h
        rw [B, if_neg (by simp [hf])] at hBm
        exact (c_pos (by omega : 1 ≤ b)).ne hBm
      have hm_pos : pos2 (kmForceM (b - 1) (n / 3)).2 = b - 1 := by
        rw [B, if_pos hm_has2] at hBm
        have := c_strictMono.injective hBm
        omega
      have hBm' : B (3 * (kmForceM (b - 1) (n / 3)).2 + 1) = c (b + 1) := by
        have h1 := B_mul_add_lt2 (x := (kmForceM (b - 1) (n / 3)).2) (d := 1) (by decide)
        rw [if_pos hm_has2, hm_pos, show b - 1 + 2 = b + 1 by omega] at h1
        exact h1
      exact ⟨by omega, by omega, by omega, Or.inl ⟨by rw [B_mul_add_two]; rfl, hBm'⟩⟩
    · rw [if_neg r0]
      rcases kmForceKCin1_spec (b - 1) (n / 3) hsub (by omega) with ⟨hsum, hkm, hmx, hBk⟩
      rw [Nat.sub_add_cancel (by omega)] at hBk
      have hk_has2 : has2 (kmForceKCin1 (b - 1) (n / 3)).1 = true := by
        by_contra h
        have hf : has2 (kmForceKCin1 (b - 1) (n / 3)).1 = false := Bool.eq_false_iff.mpr h
        rw [B, if_neg (by simp [hf])] at hBk
        exact (c_pos (by omega : 1 ≤ b)).ne hBk
      have hk_pos : pos2 (kmForceKCin1 (b - 1) (n / 3)).1 = b - 1 := by
        rw [B, if_pos hk_has2] at hBk
        have := c_strictMono.injective hBk
        omega
      have hBk' : B (3 * (kmForceKCin1 (b - 1) (n / 3)).1) = c (b + 1) := by
        have h1 := B_mul_add_lt2 (x := (kmForceKCin1 (b - 1) (n / 3)).1) (d := 0) (by decide)
        rw [add_zero, if_pos hk_has2, hk_pos, show b - 1 + 2 = b + 1 by omega] at h1
        exact h1
      exact ⟨by omega, by omega, by omega, Or.inr ⟨hBk', by rw [B_mul_add_two]; rfl⟩⟩
  | succ a ih =>
    have hpos : 0 < n := by cases n with | zero => simp [has2] at hn | succ _ => omega
    rw [pos2_step hpos] at hb
    have hn3 : n % 3 ≠ 2 := fun h => by rw [if_pos h] at hb; omega
    rw [if_neg hn3] at hb
    have hsub : has2 (n / 3) = true := by
      rw [has2_step hpos, show (n % 3 == 2) = false from beq_false_of_ne hn3, Bool.false_or] at hn
      exact hn
    rcases ih (b := b - 1) (n := n / 3) (by omega) (by omega) hsub with ⟨hsum, hkm, hmx, hB⟩
    have hn_lt2 : n % 3 < 2 := by omega
    dsimp only [kmPair]
    have hshift : ∀ x j : ℕ, 1 ≤ j → B x = c j → B (3 * x + n % 3) = c (j + 1) := fun x j hj hBx => by
      have hx2 : has2 x = true := by
        by_contra h
        have hf : has2 x = false := Bool.eq_false_iff.mpr h
        rw [B, if_neg (by simp [hf])] at hBx
        exact (c_pos hj).ne hBx
      have hpx : pos2 x + 1 = j := by
        rw [B, if_pos hx2] at hBx
        exact c_strictMono.injective hBx
      rw [B_mul_add_lt2 hn_lt2, if_pos hx2, show pos2 x + 2 = j + 1 by omega]
    refine ⟨by omega, by omega, by omega, ?_⟩
    rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [Nat.sub_add_cancel (by omega)] at h2
      exact ⟨hshift _ _ (by omega) h1, hshift _ _ (by omega) h2⟩
    · right
      rw [Nat.sub_add_cancel (by omega)] at h1
      exact ⟨hshift _ _ (by omega) h1, hshift _ _ (by omega) h2⟩

private lemma terms_spec (n : ℕ) :
    (terms n).length = n + 1 ∧ ∀ m ≤ n, (terms n).getD m 0 = a m := by
  induction n with
  | zero =>
    refine ⟨rfl, fun m hm => ?_⟩
    have : m = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rcases ih with ⟨hlen, hget⟩
    cases n with
    | zero =>
      refine ⟨rfl, fun m hm => ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> rfl
    | succ k =>
      have hlen1 : (terms (k + 2)).length = k + 3 := by
        simp [terms, hlen]
      refine ⟨hlen1, fun m hm => ?_⟩
      by_cases hmk : m ≤ k + 1
      · rw [terms, list_getD_append_left _ _ _ (by omega)]
        exact hget m hmk
      · have hmeq : m = k + 2 := by omega
        subst hmeq
        rfl

private lemma a_eq_B (n : ℕ) : a n = B n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · simp [a, terms, B_zero]
    · simp [a, terms, B, has2]
    · set n := m + 2
      have ha_def : a n = next n (terms (m + 1)) := by
        unfold a
        rw [terms, list_getD_append_right _ _ _ (by rw [(terms_spec (m + 1)).1]),
            (terms_spec (m + 1)).1, Nat.sub_self]
        rfl
      set S := {w : ℕ | ∀ d : ℕ, 1 ≤ d → 2 * d ≤ n →
        (terms (m + 1)).getD (n - 2 * d) 0 + (terms (m + 1)).getD (n - d) 0 ≠ w}
      have hget : ∀ k < n, (terms (m + 1)).getD k 0 = B k := fun k hk => by
        rw [(terms_spec (m + 1)).2 k (by omega)]
        exact ih k hk
      have hmem : B n ∈ S := by
        intro d hd1 hd2
        rw [hget (n - 2 * d) (by omega), hget (n - d) (by omega)]
        exact no_ap_B_aux (by omega) (by omega) (by omega)
      have hlb : ∀ w ∈ S, B n ≤ w := by
        intro w hw
        by_contra hlt
        have hw_lt : w < B n := by omega
        have hn2 : has2 n = true := by
          by_contra h
          have hf : has2 n = false := Bool.eq_false_iff.mpr h
          rw [B, if_neg (by simp [hf])] at hw_lt
          omega
        rw [B, if_pos hn2] at hw_lt
        rcases Nat.eq_zero_or_pos w with rfl | hw1
        · have hk0 := km0_spec n
          have hstr := hk0.2.2.2.2.2 hn2
          set k := (km0 n).1
          set mid := (km0 n).2
          have hd1 : 1 ≤ mid - k := by omega
          have hd2 : 2 * (mid - k) ≤ n := by omega
          have hbad := hw (mid - k) hd1 hd2
          rw [show n - 2 * (mid - k) = k by omega, show n - (mid - k) = mid by omega,
              hget k (by omega), hget mid (by omega),
              B, if_neg (by simp [hk0.2.2.2.1]), B, if_neg (by simp [hk0.2.2.2.2.1])] at hbad
          exact hbad rfl
        · have hpos_ge : 1 ≤ pos2 n := by
            by_contra h0
            have hz : pos2 n = 0 := by omega
            rw [hz] at hw_lt
            simp [c] at hw_lt
            omega
          rcases c_lt_decomp hpos_ge hw1 hw_lt with ⟨j, hj, rfl⟩ | ⟨a', b', hab, hb, rfl⟩
          · rcases kmForceM_spec j n hn2 hj with ⟨hsum, hkm, hmx, hk2, hBm⟩
            set k := (kmForceM j n).1
            set mid := (kmForceM j n).2
            have hbad := hw (mid - k) (by omega) (by omega)
            rw [show n - 2 * (mid - k) = k by omega, show n - (mid - k) = mid by omega,
                hget k (by omega), hget mid (by omega),
                B, if_neg (by simp [hk2]), zero_add, hBm] at hbad
            exact hbad rfl
          · rcases kmPair_spec hab hb hn2 with ⟨hsum, hkm, hmx, hB⟩
            set k := (kmPair a' b' n).1
            set mid := (kmPair a' b' n).2
            have hbad := hw (mid - k) (by omega) (by omega)
            rw [show n - 2 * (mid - k) = k by omega, show n - (mid - k) = mid by omega,
                hget k (by omega), hget mid (by omega)] at hbad
            rcases hB with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hbad (by rw [h1, h2])
            · exact hbad (by rw [h1, h2, add_comm])
      rw [ha_def, next]
      exact le_antisymm (Nat.sInf_le hmem) (hlb _ (Nat.sInf_mem ⟨_, hmem⟩))

private lemma pow_succ_decomp (q j r : ℕ) :
    q * 3 ^ (j + 1) + r = 3 * (q * 3 ^ j + r / 3) + r % 3 := by
  rw [pow_succ]
  have hmod : 3 * (r / 3) + r % 3 = r := Nat.div_add_mod r 3
  calc q * (3 ^ j * 3) + r
      = q * (3 ^ j * 3) + (3 * (r / 3) + r % 3) := by rw [hmod]
    _ = 3 * (q * 3 ^ j + r / 3) + r % 3 := by ring

private lemma r_div_lt {j r : ℕ} (hr : r < 3 ^ (j + 1)) : r / 3 < 3 ^ j := by
  rw [pow_succ] at hr
  omega

private lemma has2_pow_add_lt {j q r : ℕ} (hr : r < 3 ^ j) (hq : has2 q = false) :
    has2 (q * 3 ^ j + r) = has2 r := by
  induction j generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this
    simpa [has2] using hq
  | succ j ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hqp
    · simp
    · have hpos : 0 < q * 3 ^ (j + 1) + r := by positivity
      rw [pow_succ_decomp,
          has2_mul_add (Nat.mod_lt r (by decide)) (by rw [← pow_succ_decomp]; exact hpos),
          ih (r_div_lt hr)]
      rcases Nat.eq_zero_or_pos r with rfl | hrp
      · have h0 : has2 0 = false := by simp [has2]
        simp [h0]
      · rw [has2_step hrp]

private lemma pos2_pow_add_lt {j q r : ℕ} (hr : r < 3 ^ j) (hr2 : has2 r = true) :
    pos2 (q * 3 ^ j + r) = pos2 r := by
  induction j generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this; simp [has2] at hr2
  | succ j ih =>
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hrp
      · simp [has2] at hr2
      · exact hrp
    have hpos : 0 < q * 3 ^ (j + 1) + r := by omega
    rw [pos2_step hpos, pos2_step hr_pos, pow_succ_decomp]
    have hm : (3 * (q * 3 ^ j + r / 3) + r % 3) % 3 = r % 3 := by omega
    have hd : (3 * (q * 3 ^ j + r / 3) + r % 3) / 3 = q * 3 ^ j + r / 3 := by omega
    rw [hm, hd]
    by_cases h2 : r % 3 = 2
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
      have hbeq : (r % 3 == 2) = false := beq_false_of_ne h2
      rw [has2_step hr_pos, hbeq, Bool.false_or] at hr2
      rw [ih (r_div_lt hr) hr2]

private lemma has2_pow_add_true {j q r : ℕ} (hr : r < 3 ^ j) (hr2 : has2 r = true) :
    has2 (q * 3 ^ j + r) = true := by
  induction j generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this; simp [has2] at hr2
  | succ j ih =>
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hrp
      · simp [has2] at hr2
      · exact hrp
    have hpos : 0 < q * 3 ^ (j + 1) + r := by omega
    rw [pow_succ_decomp,
        has2_mul_add (Nat.mod_lt r (by decide)) (by rw [← pow_succ_decomp]; exact hpos)]
    by_cases hrm : r % 3 = 2
    · rw [hrm]; simp
    · have hbeq : (r % 3 == 2) = false := beq_false_of_ne hrm
      rw [has2_step hr_pos, hbeq, Bool.false_or] at hr2
      rw [ih (r_div_lt hr) hr2, Bool.or_true]

private lemma B_two_pow_add_false {j r : ℕ} (hr : r < 3 ^ j) (hr2 : has2 r = false) :
    has2 (2 * 3 ^ j + r) = true ∧ pos2 (2 * 3 ^ j + r) = j := by
  induction j generalizing r with
  | zero =>
    have : r = 0 := by omega
    subst this
    simp [has2, pos2]
  | succ j ih =>
    have hpos : 0 < 2 * 3 ^ (j + 1) + r := by positivity
    have hr_mod : r % 3 ≠ 2 := by
      intro h
      have hr0 : 0 < r := by omega
      rw [has2_step hr0, h] at hr2; simp at hr2
    have hrf : has2 (r / 3) = false := by
      by_cases hr0 : r = 0
      · subst hr0; simp [has2]
      · rw [has2_step (Nat.pos_of_ne_zero hr0), Bool.or_eq_false_iff] at hr2; exact hr2.2
    rcases ih (r := r / 3) (by rw [pow_succ] at hr; omega) hrf with ⟨h1, h2⟩
    rw [show 2 * 3 ^ (j + 1) + r = 3 * (2 * 3 ^ j + r / 3) + r % 3 by rw [pow_succ]; omega]
    rw [has2_mul_add (by omega) (by omega), h1, Bool.or_true, pos2_step (by omega),
        show (3 * (2 * 3 ^ j + r / 3) + r % 3) % 3 = r % 3 by omega,
        show (3 * (2 * 3 ^ j + r / 3) + r % 3) / 3 = 2 * 3 ^ j + r / 3 by omega,
        if_neg hr_mod, h2]
    exact ⟨rfl, rfl⟩

private lemma gen_spec (j : ℕ) :
    (gen j).length = 3 ^ j ∧ ∀ n < 3 ^ j, (gen j).getD n 0 = B n := by
  induction j with
  | zero =>
    refine ⟨rfl, fun n hn => ?_⟩
    have : n = 0 := by omega
    subst this; simp [gen, B_zero]
  | succ j ih =>
    rcases ih with ⟨hlen, hget⟩
    have hlen1 : (gen (j + 1)).length = 3 ^ (j + 1) := by
      simp [gen, hlen, pow_succ]; omega
    refine ⟨hlen1, fun n hn => ?_⟩
    rw [gen]
    by_cases h1 : n < 3 ^ j
    · rw [list_getD_append_left _ _ _ (by simp [hlen]; omega),
          list_getD_append_left _ _ _ (by omega)]
      exact hget n h1
    · by_cases h2 : n < 2 * 3 ^ j
      · rw [list_getD_append_left _ _ _ (by simp [hlen]; omega),
            list_getD_append_right _ _ _ (by omega), hlen, hget (n - 3 ^ j) (by omega)]
        set r := n - 3 ^ j
        have hn_eq : n = 1 * 3 ^ j + r := by omega
        have h1f : has2 1 = false := by
          rw [has2_step (by decide)]
          have h0 : has2 0 = false := by simp [has2]
          simp [h0]
        have hr_lt : r < 3 ^ j := by omega
        have hB : B r = B (1 * 3 ^ j + r) := by
          by_cases hr2 : has2 r = true
          · have h2t : has2 (1 * 3 ^ j + r) = true := by
              rw [has2_pow_add_lt hr_lt h1f]; exact hr2
            have hp : pos2 (1 * 3 ^ j + r) = pos2 r := pos2_pow_add_lt hr_lt hr2
            rw [B, if_pos hr2, B, if_pos h2t, hp]
          · have hrf : has2 r = false := Bool.eq_false_iff.mpr hr2
            have h2f : has2 (1 * 3 ^ j + r) = false := by
              rw [has2_pow_add_lt hr_lt h1f]; exact hrf
            rw [B, if_neg (by simp [hrf]), B, if_neg (by simpa using h2f)]
        rw [hn_eq, hB]
      · have h2le : (gen j ++ gen j).length ≤ n := by simp [hlen]; omega
        rw [list_getD_append_right _ _ _ h2le]
        simp only [List.length_append, hlen]
        set r := n - (3 ^ j + 3 ^ j)
        have hr_lt : r < 3 ^ j := by rw [pow_succ] at hn; omega
        have hr_mem : r < (gen j).length := by omega
        have hmap : ((gen j).map fun v => if v = 0 then A033627 (j + 1) else v).getD r 0 =
            if (gen j).getD r 0 = 0 then A033627 (j + 1) else (gen j).getD r 0 := by
          simp [List.getD, hr_mem]
        rw [hmap, hget r hr_lt]
        have hn_eq : n = 2 * 3 ^ j + r := by omega
        rw [hn_eq]
        by_cases hr2 : has2 r = true
        · have hBpos := B_pos_of_has2 hr2
          have h2has : has2 (2 * 3 ^ j + r) = true := has2_pow_add_true hr_lt hr2
          have hp : pos2 (2 * 3 ^ j + r) = pos2 r := pos2_pow_add_lt hr_lt hr2
          have hB_eq : B (2 * 3 ^ j + r) = B r := by
            rw [B, if_pos h2has, hp, B, if_pos hr2]
          rw [if_neg hBpos.ne', hB_eq]
        · have hrf : has2 r = false := Bool.eq_false_iff.mpr hr2
          have hBr0 : B r = 0 := by rw [B, if_neg (by simp [hrf])]
          rcases B_two_pow_add_false hr_lt hrf with ⟨h2t, h2p⟩
          have hB_eq : B (2 * 3 ^ j + r) = c (j + 1) := by
            rw [B, if_pos h2t, h2p]
          rw [hBr0, if_pos rfl, hB_eq, A033627_eq (by omega)]

end OeisA276204Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a276204.main := by
  refine ⟨fun n => ?_, fun j n hn => ?_⟩
  · rw [OeisA276204Proof.a_eq_B, OeisA276204Proof.B_eq_stmt]
  · rw [OeisA276204Proof.a_eq_B, (OeisA276204Proof.gen_spec j).2 n hn]
