import OMAStatements.S_oeis_a093681
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
The modular Stanley construction follows Moy and Rolnick, arXiv:1502.06013.
The residue set and the initial covering calculation specialize the method to
Ralf Stephan's A093681.
-/

namespace A093681

open OMA.S_oeis_a093681

/-- Interpret a binary natural number in base three. -/
private def ternary (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else 3 * ternary (n / 2) + n % 2
termination_by n
decreasing_by omega

@[simp] private theorem ternary_zero : ternary 0 = 0 := by
  rw [ternary]
  simp

private theorem ternary_digits (n : ℕ) :
    ternary n = 3 * ternary (n / 2) + n % 2 := by
  by_cases h : n = 0
  · subst n
    simp
  · rw [ternary]
    simp [h]

private theorem ternary_double (n : ℕ) : ternary (2 * n) = 3 * ternary n := by
  rw [ternary_digits (2 * n)]
  have hd : 2 * n / 2 = n := by omega
  have hm : 2 * n % 2 = 0 := by omega
  rw [hd, hm, Nat.add_zero]

private theorem ternary_double_add_one (n : ℕ) :
    ternary (2 * n + 1) = 3 * ternary n + 1 := by
  rw [ternary_digits (2 * n + 1)]
  have hd : (2 * n + 1) / 2 = n := by omega
  have hm : (2 * n + 1) % 2 = 1 := by omega
  rw [hd, hm]

private theorem prime2_val_double {n : ℕ} (hn : 0 < n) :
    (2 * n).factorization 2 = n.factorization 2 + 1 := by
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by omega : n ≠ 0)]
  simp [Nat.prime_two, add_comm]

private def gap (n : ℕ) : ℕ := (3 ^ (n.factorization 2) + 1) / 2

private theorem twice_gap (n : ℕ) : 2 * gap n = 3 ^ (n.factorization 2) + 1 := by
  have hd : Odd (3 ^ (n.factorization 2) : ℕ) := (show Odd (3 : ℕ) by decide).pow
  obtain ⟨k, hk⟩ := hd
  unfold gap
  omega

private theorem ternary_step (n : ℕ) (hn : 0 < n) :
    ternary n = ternary (n - 1) + gap n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hh : n / 2 < n := by omega
    by_cases h : n % 2 = 0
    · let j := n / 2
      have hj : 0 < j := by dsimp [j]; omega
      have hEq : n = 2 * j := by dsimp [j]; omega
      have hPrev : n - 1 = 2 * (j - 1) + 1 := by omega
      have hStep := ih j hh hj
      have hGap := twice_gap (2 * j)
      have hGapJ := twice_gap j
      rw [prime2_val_double hj, pow_succ] at hGap
      rw [hPrev, ternary_double_add_one, hEq, ternary_double, hStep]
      omega
    · let j := n / 2
      have hEq : n = 2 * j + 1 := by dsimp [j]; omega
      have hPrev : n - 1 = 2 * j := by omega
      have hNot : ¬ 2 ∣ n := by omega
      rw [hPrev, ternary_double, hEq, ternary_double_add_one]
      have hg : gap n = 1 := by simp [gap, Nat.factorization_eq_zero_of_not_dvd hNot]
      rw [← hEq, hg]

private theorem ternary_mono : StrictMono ternary := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := ternary_step (n + 1) (by omega)
  rw [Nat.add_sub_cancel] at h
  have hg := twice_gap (n + 1)
  change ternary n < ternary (n + 1)
  rw [h]
  apply Nat.lt_add_of_pos_right
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz] at hg
  simp at hg

private theorem ternary_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, gap k) = ternary n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : insert (n + 1) (Finset.Icc 1 n) = Finset.Icc 1 (n + 1) :=
      Finset.insert_Icc_right_eq_Icc_succ (show 1 ≤ n + 1 by omega)
    rw [← hs, Finset.sum_insert]
    · rw [ih, ternary_step (n + 1) (by omega)]
      simp [add_comm]
    · simp

private def residues (i : Fin 16) : ℕ :=
  [0, 27, 28, 30, 31, 36, 37, 39, 40, 55, 57, 58, 63, 64, 66, 67].getD i 0

private theorem residues_lt : ∀ i : Fin 16, residues i < 81 := by decide

private theorem residues_order : StrictMono residues := by
  change ∀ a b : Fin 16, a < b → residues a < residues b
  decide

private theorem residues_ap :
    ∀ i j k : Fin 16, (2 * residues j) % 81 = (residues i + residues k) % 81 →
      i = j ∧ j = k := by decide

private def within (r : ℕ) : Prop := ∃ i : Fin 16, residues i = r

set_option maxRecDepth 8192 in
private theorem residues_cover :
    ∀ r : Fin 81, ¬ within r →
      ∃ i j : Fin 16, i < j ∧ (2 * residues j - residues i) % 81 = r := by
  unfold within
  decide

private theorem residues_cover_exact :
    ∀ r : Fin 81, 27 < r.val → ¬ within r →
      ∃ i j : Fin 16, i < j ∧ 2 * residues j - residues i = r := by
  unfold within
  decide

private def idx (n : ℕ) : Fin 16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩

private def enumerate (n : ℕ) : ℕ := 81 * ternary (n / 16) + residues (idx n) + 1

private theorem enumerate_coordinates (q : ℕ) (r : Fin 16) :
    enumerate (16 * q + r) = 81 * ternary q + residues r + 1 := by
  have hdiv : (16 * q + r.val) / 16 = q := by omega
  have hmod : idx (16 * q + r.val) = r := by
    apply Fin.ext
    simp only [idx]
    omega
  simp [enumerate, hdiv, hmod]

private theorem enumerate_mono : StrictMono enumerate := by
  intro n m h
  unfold enumerate
  by_cases hEq : n / 16 = m / 16
  · have hr : idx n < idx m := by
      change n % 16 < m % 16
      omega
    have hh := residues_order hr
    rw [hEq]
    omega
  · have hd : n / 16 < m / 16 := by omega
    have ht := ternary_mono hd
    have hr := residues_lt (idx n)
    omega

private theorem ternary_ap (a b c : ℕ) (h : 2 * ternary b = ternary a + ternary c) :
    a = b ∧ b = c := by
  by_cases hz : a + b + c = 0
  · omega
  have ha := ternary_digits a
  have hb := ternary_digits b
  have hc := ternary_digits c
  have hd : a % 2 = b % 2 ∧ b % 2 = c % 2 := by
    have ha' : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb' : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have hc' : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rw [hb, ha, hc] at h
    rcases ha' with h₁ | h₁ <;> rcases hb' with h₂ | h₂ <;>
      rcases hc' with h₃ | h₃ <;> omega
  have he : 2 * ternary (b / 2) = ternary (a / 2) + ternary (c / 2) := by omega
  have hs := ternary_ap (a / 2) (b / 2) (c / 2) he
  omega
termination_by a + b + c
decreasing_by omega

private theorem enumerate_ap (a b c : ℕ)
    (h : 2 * enumerate b = enumerate a + enumerate c) : a = b ∧ b = c := by
  unfold enumerate at h
  have hre : (2 * residues (idx b)) % 81 = (residues (idx a) + residues (idx c)) % 81 := by
    omega
  obtain ⟨hab, hbc⟩ := residues_ap _ _ _ hre
  rw [hab, hbc] at h
  have hqe : 2 * ternary (b / 16) = ternary (a / 16) + ternary (c / 16) := by omega
  obtain ⟨ha, hb⟩ := ternary_ap _ _ _ hqe
  have hA := congrArg Fin.val hab
  have hB := congrArg Fin.val hbc
  change a % 16 = b % 16 at hA
  change b % 16 = c % 16 at hB
  omega

private theorem ternary_cover (q : ℕ) :
    ∃ a b : ℕ, ternary a ≤ ternary b ∧ ternary b ≤ q ∧
      2 * ternary b = ternary a + q := by
  by_cases hq : q = 0
  · subst q
    exact ⟨0, 0, by simp⟩
  obtain ⟨a, b, hab, hb, h⟩ := ternary_cover (q / 3)
  have hr : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hr with hr | hr | hr
  · refine ⟨2 * a, 2 * b, ?_⟩
    rw [ternary_double, ternary_double]
    omega
  · refine ⟨2 * a + 1, 2 * b + 1, ?_⟩
    rw [ternary_double_add_one, ternary_double_add_one]
    omega
  · refine ⟨2 * a, 2 * b + 1, ?_⟩
    rw [ternary_double, ternary_double_add_one]
    omega
termination_by q
decreasing_by omega

private theorem enumerate_cover (m : ℕ) (hm : 28 < m)
    (hout : ∀ n, enumerate n ≠ m) :
    ∃ a b : ℕ, enumerate a < enumerate b ∧ enumerate b < m ∧
      2 * enumerate b = enumerate a + m := by
  let q := (m - 1) / 81
  let r := (m - 1) % 81
  have hmr : m = 81 * q + r + 1 := by dsimp [q, r]; omega
  have hr : r < 81 := Nat.mod_lt _ (by decide)
  by_cases hIn : within r
  · obtain ⟨i, hi⟩ := hIn
    obtain ⟨a, b, hab, hbound, hEq⟩ := ternary_cover q
    have he : ternary b ≠ q := by
      intro hq
      apply hout (16 * b + i)
      rw [enumerate_coordinates, hi, hq, ← hmr]
    refine ⟨16 * a + i, 16 * b + i, ?_⟩
    rw [enumerate_coordinates, enumerate_coordinates, hi, hmr]
    omega
  · let z : Fin 81 := ⟨r, hr⟩
    obtain ⟨i, j, hij, hmod, hcarry⟩ :
        ∃ i j : Fin 16, i < j ∧ (2 * residues j - residues i) % 81 = r ∧
          (2 * residues j - residues i) / 81 ≤ q := by
      by_cases hq : q = 0
      · obtain ⟨i, j, hij, h⟩ := residues_cover_exact z (by change 27 < r; omega) hIn
        change 2 * residues j - residues i = r at h
        exact ⟨i, j, hij, by omega, by omega⟩
      · obtain ⟨i, j, hij, h⟩ := residues_cover z hIn
        exact ⟨i, j, hij, h, by have H := residues_lt j; omega⟩
    let carry := (2 * residues j - residues i) / 81
    obtain ⟨a, b, hab, hbound, hEq⟩ := ternary_cover (q - carry)
    have hOrder := residues_order hij
    have hRaw : 2 * residues j = residues i + 81 * carry + r := by
      dsimp [carry]
      omega
    refine ⟨16 * a + i, 16 * b + j, ?_⟩
    rw [enumerate_coordinates, enumerate_coordinates, hmr]
    omega

private theorem enumerate_zero : enumerate 0 = 1 := by
  simp [enumerate, idx, residues]

private theorem enumerate_one : enumerate 1 = 28 := by
  simp [enumerate, idx, residues]

private theorem enum_mem {n x : ℕ} (h : x ∈ (List.range n).map enumerate) :
    ∃ i < n, enumerate i = x := by
  obtain ⟨i, hi, hx⟩ := List.mem_map.mp h
  exact ⟨i, List.mem_range.mp hi, hx⟩

private theorem enum_mem_of_lt {n i : ℕ} (hi : i < n) :
    enumerate i ∈ (List.range n).map enumerate :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

private theorem enum_last (n : ℕ) :
    ((List.range (n + 1)).map enumerate).getLastD 0 = enumerate n := by
  rw [List.range_succ, List.map_append]
  exact List.getLastD_concat

private theorem enum_next (n : ℕ) (hn : 1 ≤ n) :
    sInf {m : ℕ | enumerate n < m ∧
      ∀ x ∈ (List.range (n + 1)).map enumerate,
        ∀ y ∈ (List.range (n + 1)).map enumerate, x < y → 2 * y ≠ x + m}
      = enumerate (n + 1) := by
  let allowed := {m : ℕ | enumerate n < m ∧
    ∀ x ∈ (List.range (n + 1)).map enumerate,
      ∀ y ∈ (List.range (n + 1)).map enumerate, x < y → 2 * y ≠ x + m}
  change sInf allowed = enumerate (n + 1)
  have hmem : enumerate (n + 1) ∈ allowed := by
    refine ⟨enumerate_mono (by omega), ?_⟩
    intro x hx y hy hxy hap
    obtain ⟨i, hi, rfl⟩ := enum_mem hx
    obtain ⟨j, hj, rfl⟩ := enum_mem hy
    obtain ⟨hij, _⟩ := enumerate_ap i j (n + 1) hap
    omega
  refine le_antisymm (Nat.sInf_le hmem) ?_
  have hleast := Nat.sInf_mem (s := allowed) ⟨_, hmem⟩
  obtain ⟨hgt, hforbid⟩ := hleast
  by_contra! hlt
  have hseed : 28 ≤ enumerate n := by
    rw [← enumerate_one]
    exact enumerate_mono.monotone hn
  have hout : ∀ i, enumerate i ≠ sInf allowed := by
    intro i hi
    have h1 : n < i := enumerate_mono.lt_iff_lt.mp (hi ▸ hgt)
    have h2 : i < n + 1 := enumerate_mono.lt_iff_lt.mp (hi ▸ hlt)
    omega
  obtain ⟨i, j, hij, hj, hap⟩ := enumerate_cover (sInf allowed) (by omega) hout
  exact (hforbid _ (enum_mem_of_lt (enumerate_mono.lt_iff_lt.mp (hij.trans (hj.trans hlt))))
    _ (enum_mem_of_lt (enumerate_mono.lt_iff_lt.mp (hj.trans hlt))) hij) hap

private theorem prefix_enum : ∀ n : ℕ, prefixList n = (List.range n).map enumerate
  | 0 => rfl
  | 1 => by simp [prefixList, enumerate_zero]
  | 2 => by
    change [1, 28] = [enumerate 0, enumerate 1]
    rw [enumerate_zero, enumerate_one]
  | n + 3 => by
    rw [prefixList, prefix_enum (n + 2), enum_last (n + 1)]
    rw [enum_next (n + 1) (by omega), List.range_succ (n := n + 2), List.map_append]
    rfl

private theorem ternary_block (q r : ℕ) (hr : r < 16) :
    ternary (16 * q + r) = 81 * ternary q + ternary r := by
  have h₁ : (16 * q + r) / 2 = 8 * q + r / 2 := by omega
  have h₂ : (8 * q + r / 2) / 2 = 4 * q + r / 4 := by omega
  have h₃ : (4 * q + r / 4) / 2 = 2 * q + r / 8 := by omega
  have h₄ : (2 * q + r / 8) / 2 = q := by omega
  have h₅ : (16 * q + r) % 2 = r % 2 := by omega
  have h₆ : (8 * q + r / 2) % 2 = r / 2 % 2 := by omega
  have h₇ : (4 * q + r / 4) % 2 = r / 4 % 2 := by omega
  have h₈ : (2 * q + r / 8) % 2 = r / 8 % 2 := by omega
  rw [ternary_digits (16 * q + r), h₁, h₅,
    ternary_digits (8 * q + r / 2), h₂, h₆,
    ternary_digits (4 * q + r / 4), h₃, h₇,
    ternary_digits (2 * q + r / 8), h₄, h₈]
  have d₁ := ternary_digits r
  have d₂ := ternary_digits (r / 2)
  have d₃ := ternary_digits (r / 4)
  have d₄ := ternary_digits (r / 8)
  have h₂' : r / 2 / 2 = r / 4 := by omega
  have h₃' : r / 4 / 2 = r / 8 := by omega
  have h₄' : r / 8 / 2 = 0 := by omega
  rw [h₂'] at d₂
  rw [h₃'] at d₃
  rw [h₄', ternary_zero] at d₄
  omega

private theorem residue_formula :
    ∀ r : Fin 16, residues r + 1 = ternary r + f (r.val + 1) := by
  intro r
  fin_cases r <;> norm_num [residues, ternary, f]

private theorem enum_formula (n : ℕ) : enumerate n = ternary n + f (n + 1) := by
  have h : n = 16 * (n / 16) + n % 16 := by omega
  have hblock := ternary_block (n / 16) (n % 16) (Nat.mod_lt _ (by decide))
  rw [← h] at hblock
  have hperiod : f ((idx n).val + 1) = f (n + 1) := by simp [f, idx]
  have hr := residue_formula (idx n)
  rw [hperiod] at hr
  change residues (idx n) + 1 = ternary (n % 16) + f (n + 1) at hr
  exact calc
    enumerate n = 81 * ternary (n / 16) + residues (idx n) + 1 := rfl
    _ = ternary n + f (n + 1) := by omega

end A093681

open A093681 OMA.S_oeis_a093681 in
theorem OMA.solution : type_of% @OMA.S_oeis_a093681.main := by
  intro n hn
  have h : n - 1 + 1 = n := by omega
  have hl := enum_last (n - 1)
  rw [h] at hl
  rw [a, prefix_enum, hl, enum_formula, h]
  exact congrArg (· + f n) (ternary_sum (n - 1)).symm
