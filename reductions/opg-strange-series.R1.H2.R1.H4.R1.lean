import OMAReductions.R_opg_strange_series_R1_H2_R1

-- Reduction Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1 of step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1
-- Credit: @Ciphore

/-! The `31 (mod 32)` strange-series core is refined to modulo `1024`.
A kernel-checked finite certificate discharges 7 of the 32 residue classes in that congruence
class within ten accelerated steps. The twenty-five remaining classes are grouped by their modulo-`1024` residue, leaving four independent cores. -/

namespace OMA.R_opg_strange_series_R1_H2_R1_H4_R1

open Function
open OMA.S_opg_strange_series

lemma f_even (x : ℕ) (h : x % 2 = 0) (h1 : x ≠ 1) : f x = x / 2 := by
  simp [f, h, h1]

lemma f_odd (x : ℕ) (h : x % 2 = 1) (h1 : x ≠ 1) : f x = 3 * x + 1 := by
  simp [f, h, h1]

theorem step_to_accelerated (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
    (x : ℕ) (hx : x ≠ 1) : ∃ s, f^[s] x = T x := by
  by_cases he : x % 2 = 0
  · refine ⟨1, ?_⟩
    change f x = T x
    rw [f_even x he hx, hT]
    simp [he]
  · have ho : x % 2 = 1 := by omega
    have h3 : (3 * x + 1) % 2 = 0 := by omega
    have hne : 3 * x + 1 ≠ 1 := by omega
    refine ⟨2, ?_⟩
    change f (f x) = T x
    rw [f_odd x ho hx, f_even (3 * x + 1) h3 hne, hT]
    simp [ho]

theorem accelerated_or_descent (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
    (n j : ℕ) (hn : 1 < n) :
    (∃ k, f^[k] n < n) ∨ ∃ k, f^[k] n = T^[j] n := by
  induction j with
  | zero => exact Or.inr ⟨0, rfl⟩
  | succ j ih =>
    rcases ih with hd | ⟨k, hk⟩
    · exact Or.inl hd
    let x := T^[j] n
    by_cases hxn : x < n
    · exact Or.inl ⟨k, by rwa [hk]⟩
    have hx1 : x ≠ 1 := by omega
    obtain ⟨s, hs⟩ := step_to_accelerated T hT x hx1
    refine Or.inr ⟨s + k, ?_⟩
    rw [iterate_add_apply, hk]
    rw [Function.iterate_succ_apply']
    exact hs

/-- Depth-ten resistant `7 (mod 8)` residue classes modulo `1024`, group 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 32 = 31 → n % 1024 ∈ ([31, 63, 127, 159, 191, 223, 255] : List ℕ) → ∃ k : ℕ, f^[k] n < n

/-- Depth-ten resistant `7 (mod 8)` residue classes modulo `1024`, group 2. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 32 = 31 → n % 1024 ∈ ([319, 383, 415, 447, 479, 511] : List ℕ) → ∃ k : ℕ, f^[k] n < n

/-- Depth-ten resistant `7 (mod 8)` residue classes modulo `1024`, group 3. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → n % 32 = 31 → n % 1024 ∈ ([543, 639, 671, 703, 767, 799] : List ℕ) → ∃ k : ℕ, f^[k] n < n

/-- Depth-ten resistant `31 (mod 32)` residue classes modulo `1024`, group 4. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n → n % 32 = 31 → n % 1024 ∈ ([831, 895, 927, 959, 991, 1023] : List ℕ) → ∃ k : ℕ, f^[k] n < n

/-- The quotient in an entire residue class enters each accelerated iterate affinely. -/
theorem residue_affine (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (j r : ℕ) :
    ∃ a : ℕ, ∀ x : ℕ, T^[j] (2 ^ j * x + r) = a * x + T^[j] r := by
  have one_step (x b : ℕ) : T (2 * x + b) = (if b % 2 = 0 then 1 else 3) * x + T b := by
    simp only [hT]
    split_ifs <;> omega
  induction j generalizing r with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih (T r)
    let b : ℕ := if r % 2 = 0 then 1 else 3
    refine ⟨a * b, fun x => ?_⟩
    rw [iterate_succ_apply, iterate_succ_apply T j r]
    rw [show 2 ^ (j + 1) * x + r = 2 * (2 ^ j * x) + r by ring, one_step]
    change T^[j] (b * (2 ^ j * x) + T r) = _
    rw [show b * (2 ^ j * x) = 2 ^ j * (b * x) by ring, ha, Nat.mul_assoc]

lemma not_mem_four_append {x : ℕ} {a b c d : List ℕ}
    (ha : x ∉ a) (hb : x ∉ b) (hc : x ∉ c) (hd : x ∉ d) :
    x ∉ a ++ b ++ c ++ d := by
  intro h
  simp only [List.mem_append] at h
  tauto

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem certificate1024 (T : ℕ → ℕ)
    (hT : T = fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) :
    ∀ r : Fin 1024, (r.val + 2) % 32 = 31 → (r.val + 2) % 1024 ∉ ([31, 63, 127, 159, 191, 223, 255] : List ℕ) ++ ([319, 383, 415, 447, 479, 511] : List ℕ) ++ ([543, 639, 671, 703, 767, 799] : List ℕ) ++ ([831, 895, 927, 959, 991, 1023] : List ℕ) →
      ∃ j : Fin 11, T^[j.val] (r.val + 2) < r.val + 2 ∧
        T^[j.val] (1024 + (r.val + 2)) ≤ 1024 + T^[j.val] (r.val + 2) := by
  subst T
  decide +kernel

theorem forward_descent1024 {n : ℕ} (hn : 1 < n) (hmod : n % 32 = 31)
    (hres : n % 1024 ∉ ([31, 63, 127, 159, 191, 223, 255] : List ℕ) ++ ([319, 383, 415, 447, 479, 511] : List ℕ) ++ ([543, 639, 671, 703, 767, 799] : List ℕ) ++ ([831, 895, 927, 959, 991, 1023] : List ℕ)) :
    ∃ k, f^[k] n < n := by
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let r : Fin 1024 := ⟨(n - 2) % 1024, Nat.mod_lt _ (by decide)⟩
  let b := r.val + 2
  let q := (n - 2) / 1024
  have hnq : n = 1024 * q + b := by dsimp [q, b, r]; omega
  have hb : b % 1024 = n % 1024 := by omega
  have hb8 : b % 32 = 31 := by
    have hcongr : (b % 1024) % 32 = (n % 1024) % 32 := by rw [hb]
    rw [Nat.mod_mod_of_dvd b (by decide : 32 ∣ 1024),
        Nat.mod_mod_of_dvd n (by decide : 32 ∣ 1024)] at hcongr
    exact hcongr.trans hmod
  obtain ⟨j, hdrop, hslope⟩ := certificate1024 T rfl r hb8 (by simpa only [← hb] using hres)
  change T^[j.val] b < b at hdrop
  change T^[j.val] (1024 + b) ≤ 1024 + T^[j.val] b at hslope
  let d := 2 ^ (10 - j.val)
  have hj : j.val ≤ 10 := by omega
  have hd : 2 ^ j.val * d = 1024 := by
    dsimp [d]
    rw [← pow_add, show j.val + (10 - j.val) = 10 by omega]
    decide
  obtain ⟨a, ha⟩ := residue_affine T (fun _ => rfl) j.val b
  have ha' := ha d
  rw [hd] at ha'
  have had : a * d ≤ 1024 := by omega
  have hcalc : T^[j.val] n = a * d * q + T^[j.val] b := by
    calc T^[j.val] n = T^[j.val] (2 ^ j.val * (d * q) + b) := by rw [← Nat.mul_assoc, hd, ← hnq]
         _ = _ := by rw [ha, Nat.mul_assoc]
  have hTdesc : T^[j.val] n < n := by
    rw [hcalc]
    have := Nat.mul_le_mul_right q had
    omega
  obtain hd | ⟨kk, hkk⟩ := accelerated_or_descent T (fun _ => rfl) n j.val hn
  · exact hd
  · exact ⟨kk, by rwa [hkk]⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_strange_series_R1_H2_R1.H4 := by
  intro hA hB hC hD n hn hmod h95
  by_cases hA' : n % 1024 ∈ ([31, 63, 127, 159, 191, 223, 255] : List ℕ)
  · exact hA n hn hmod hA'
  by_cases hB' : n % 1024 ∈ ([319, 383, 415, 447, 479, 511] : List ℕ)
  · exact hB n hn hmod hB'
  by_cases hC' : n % 1024 ∈ ([543, 639, 671, 703, 767, 799] : List ℕ)
  · exact hC n hn hmod hC'
  by_cases hD' : n % 1024 ∈ ([831, 895, 927, 959, 991, 1023] : List ℕ)
  · exact hD n hn hmod hD'
  apply forward_descent1024 hn hmod
  exact not_mem_four_append hA' hB' hC' hD'

end OMA.R_opg_strange_series_R1_H2_R1_H4_R1
