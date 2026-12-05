import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1

/- References:
Branching reduction for the 19-branch in Erdős 1052 (2026), step_0 and step_1.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.lean
-/

/-! A finite witness for the branch through 19 and 37. -/

open Finset

namespace OMA.Erdos1052.Branch1937

private abbrev Family := ℕ → ℕ → ℕ → ℕ → Finset ℕ → Prop

private def value (k j : ℕ) (U : Finset ℕ) : ℕ :=
  2^k * 3^j * (∏ f ∈ U, f) - 1


private def Charge (X : Finset ℕ) (z H c : ℕ) (cost : ℕ → ℚ)
    (rate : ℚ) (k : ℕ) : Prop :=
  ∀ j : Fin (c+1), ∀ U∈X.powerset, let q:=value k j U
   1 ≤ k → z ≤ q → q ≤ H → q.Prime → j.val≠0 ∨ U.Nonempty →
   2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate+∑f∈U,cost f

private def Step (W : Family) (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  let K := 3^(c+1)*(∏f∈X,f)
  2*K ≤ D ∨ ∃ z H e : ℕ, ∃ cost : ℕ→ℚ, ∃ rate : ℚ,
  2 ≤ e ∧ 2 ≤ H ∧ ((D:ℚ)/K)/2 ≤ 1 ∧ 2/((H:ℚ)-1) ≤ rate ∧
  (∀ f∈X, 2/((H:ℚ)-1) ≤ cost f) ∧
  (∀ k : Fin e, let q:=2^k.val-1; q<z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ)) ∧
  (∀ j : Fin (c+2), ∀ U∈X.powerset, let q:=value 1 j U
   1 ≤ j.val → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152=1 → ¬q.Prime) ∧
  (∀ k : Fin ((H+1).log2+1), Charge X z H c cost rate k.val) ∧
  (1:ℚ)/(max 2097153 (min H (6*z-1)):ℕ)+8/(3*((2:ℚ)^e-2))+
   ((c:ℚ)*rate+∑f∈X,cost f)<1-((D:ℚ)/K)/2-1/(2:ℚ)^100 ∧
  ∀ k : Fin ((z+1).log2+1), ∀ j : Fin (c+1), ∀ U∈X.powerset, let y:=value k j U
   1 ≤ k.val → b<y → y<z → y.Prime → y∉({23,137,547}:Finset ℕ) →
   W l y (c-j.val) (D*2^k.val) (insert y (X \ U))

private inductive Branch : Family
  | s0 : Branch 47 37 2 262144 {11, 13, 37}
  | s1 : Branch 46 43 2 1048576 {13, 37, 43}
  | s2 : Branch 45 47 1 16777216 {13, 37, 43, 47}
  | s3 : Branch 44 73 1 33554432 {13, 43, 47, 73}
  | s4 : Branch 43 103 1 268435456 {43, 47, 73, 103}
  | s5 : Branch 42 127 1 34359738368 {43, 47, 73, 103, 127}
  | s6 : Branch 41 191 0 2199023255552 {43, 47, 73, 103, 127, 191}
  | s7 : Branch 40 751 0 35184372088832 {43, 73, 103, 127, 191, 751}
  | s8 : Branch 41 257 0 68719476736 {47, 73, 103, 127, 257}
  | s9 : Branch 41 281 0 68719476736 {43, 73, 103, 127, 281}
  | s10 : Branch 41 383 0 4398046511104 {43, 47, 73, 103, 127, 383}
  | s11 : Branch 43 127 1 4294967296 {13, 43, 47, 73, 127}
  | s12 : Branch 44 103 1 134217728 {37, 43, 47, 103}
  | s13 : Branch 43 127 1 17179869184 {37, 43, 47, 103, 127}
  | s14 : Branch 45 71 0 8388608 {13, 37, 43, 71}
  | s15 : Branch 44 73 0 16777216 {13, 43, 71, 73}
  | s16 : Branch 43 103 0 134217728 {43, 71, 73, 103}
  | s17 : Branch 42 127 0 17179869184 {43, 71, 73, 103, 127}
  | s18 : Branch 44 103 0 67108864 {37, 43, 71, 103}
  | s19 : Branch 45 73 2 2097152 {13, 43, 73}
  | s20 : Branch 44 103 2 16777216 {43, 73, 103}
  | s21 : Branch 43 127 2 2147483648 {43, 73, 103, 127}
  | s22 : Branch 45 103 2 8388608 {37, 43, 103}
  | s23 : Branch 46 47 1 4194304 {11, 13, 37, 47}
  | s24 : Branch 45 73 1 8388608 {11, 13, 47, 73}
  | s25 : Branch 44 103 1 67108864 {11, 47, 73, 103}
  | s26 : Branch 43 127 1 8589934592 {11, 47, 73, 103, 127}
  | s27 : Branch 46 71 0 2097152 {11, 13, 37, 71}
  | s28 : Branch 45 73 0 4194304 {11, 13, 71, 73}
  | s29 : Branch 46 73 2 524288 {11, 13, 73}
  | s30 : Branch 45 103 2 4194304 {11, 73, 103}

private theorem modulusSieve {b z H q : ℕ}
    (lower : 1 < min (b+1) z) (upper : max (z-1) H < 2097152)
    (hlo : min (b+1) z ≤ q) (hhi : q ≤ max (z-1) H)
    (hm : q % 2097152 = 1) : ¬q.Prime := by
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hhi upper)] at hm
  omega

set_option maxRecDepth 12000 in
private theorem mersenne7 (k : Fin 7) {z : ℕ} (hz : 32 ≤ z) :
    let q := 2^k.val - 1; q < z ∨ ¬q.Prime ∨ q ∈ ({23,137,547} : Finset ℕ) := by
  have h : ∀ k : Fin 7, let q := 2^k.val - 1; q < 32 ∨ ¬q.Prime := by
    decide +kernel
  exact (h k).imp (fun hq => lt_of_lt_of_le hq hz) Or.inl

set_option maxRecDepth 12000 in
private theorem mersenne13 (k : Fin 13) {z : ℕ} (hz : 128 ≤ z) :
    let q := 2^k.val - 1; q < z ∨ ¬q.Prime ∨ q ∈ ({23,137,547} : Finset ℕ) := by
  have h : ∀ k : Fin 13, let q := 2^k.val - 1; q < 128 ∨ ¬q.Prime := by
    decide +kernel
  exact (h k).imp (fun hq => lt_of_lt_of_le hq hz) Or.inl

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row0 : Step Branch 46 37 2 262144 {11, 13, 37} := by
  refine Or.inr ⟨74, 222, 7, (fun f => if f = 13 then (1 / 51 : ℚ) else (2 / 221 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 37) (z := 74) (H := 222) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({11, 13, 37} \ U)
    have hnext :
        (y = 43 ∧ 2 - j.val = 2 ∧ 262144 * 2^k.val = 1048576 ∧ next = {13, 37, 43}) ∨
        (y = 47 ∧ 2 - j.val = 1 ∧ 262144 * 2^k.val = 4194304 ∧ next = {11, 13, 37, 47}) ∨
        (y = 71 ∧ 2 - j.val = 0 ∧ 262144 * 2^k.val = 2097152 ∧ next = {11, 13, 37, 71}) ∨
        (y = 73 ∧ 2 - j.val = 2 ∧ 262144 * 2^k.val = 524288 ∧ next = {11, 13, 73}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩ | ⟨hy, hc, hD, hX⟩ | ⟨hy, hc, hD, hX⟩ | ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s1
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s23
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s27
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s29

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row1 : Step Branch 45 43 2 1048576 {13, 37, 43} := by
  refine Or.inr ⟨104, 416, 7, (fun _ => (2 / 415 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 43) (z := 104) (H := 416) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({13, 37, 43} \ U)
    have hnext :
        (y = 47 ∧ 2 - j.val = 1 ∧ 1048576 * 2^k.val = 16777216 ∧ next = {13, 37, 43, 47}) ∨
        (y = 71 ∧ 2 - j.val = 0 ∧ 1048576 * 2^k.val = 8388608 ∧ next = {13, 37, 43, 71}) ∨
        (y = 73 ∧ 2 - j.val = 2 ∧ 1048576 * 2^k.val = 2097152 ∧ next = {13, 43, 73}) ∨
        (y = 103 ∧ 2 - j.val = 2 ∧ 1048576 * 2^k.val = 8388608 ∧ next = {37, 43, 103}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩ | ⟨hy, hc, hD, hX⟩ | ⟨hy, hc, hD, hX⟩ | ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s2
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s14
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s19
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s22

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row2 : Step Branch 44 47 1 16777216 {13, 37, 43, 47} := by
  refine Or.inr ⟨104, 1040, 7, (fun f => if f = 47 then (1 / 375 : ℚ) else (2 / 1039 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 47) (z := 104) (H := 1040) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({13, 37, 43, 47} \ U)
    have hnext :
        (y = 73 ∧ 1 - j.val = 1 ∧ 16777216 * 2^k.val = 33554432 ∧ next = {13, 43, 47, 73}) ∨
        (y = 103 ∧ 1 - j.val = 1 ∧ 16777216 * 2^k.val = 134217728 ∧ next = {37, 43, 47, 103}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩ | ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s3
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s12

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row3 : Step Branch 43 73 1 33554432 {13, 43, 47, 73} := by
  refine Or.inr ⟨128, 512, 13, (fun _ => (2 / 511 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 73) (z := 128) (H := 512) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({13, 43, 47, 73} \ U)
    have hnext :
        (y = 103 ∧ 1 - j.val = 1 ∧ 33554432 * 2^k.val = 268435456 ∧ next = {43, 47, 73, 103}) ∨
        (y = 127 ∧ 1 - j.val = 1 ∧ 33554432 * 2^k.val = 4294967296 ∧ next = {13, 43, 47, 73, 127}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩ | ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s4
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s11

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row4 : Step Branch 42 103 1 268435456 {43, 47, 73, 103} := by
  refine Or.inr ⟨128, 2048, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 103 then (1 / 411 : ℚ) else (2 / 2047 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 103) (z := 128) (H := 2048) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({43, 47, 73, 103} \ U)
    have hnext :
        (y = 127 ∧ 1 - j.val = 1 ∧ 268435456 * 2^k.val = 34359738368 ∧ next = {43, 47, 73, 103, 127}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s5

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row5 : Step Branch 41 127 1 34359738368 {43, 47, 73, 103, 127} := by
  refine Or.inr ⟨384, 1536, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 103 then (1 / 411 : ℚ) else (2 / 1535 : ℚ)), (31 / 23332 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 127) (z := 384) (H := 1536) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({43, 47, 73, 103, 127} \ U)
    have hnext :
        (y = 191 ∧ 1 - j.val = 0 ∧ 34359738368 * 2^k.val = 2199023255552 ∧ next = {43, 47, 73, 103, 127, 191}) ∨
        (y = 257 ∧ 1 - j.val = 0 ∧ 34359738368 * 2^k.val = 68719476736 ∧ next = {47, 73, 103, 127, 257}) ∨
        (y = 281 ∧ 1 - j.val = 0 ∧ 34359738368 * 2^k.val = 68719476736 ∧ next = {43, 73, 103, 127, 281}) ∨
        (y = 383 ∧ 1 - j.val = 0 ∧ 34359738368 * 2^k.val = 4398046511104 ∧ next = {43, 47, 73, 103, 127, 383}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩ | ⟨hy, hc, hD, hX⟩ | ⟨hy, hc, hD, hX⟩ | ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s6
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s8
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s9
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s10

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row6 : Step Branch 40 191 0 2199023255552 {43, 47, 73, 103, 127, 191} := by
  refine Or.inr ⟨752, 4512, 13, (fun f => if f = 103 then (1 / 411 : ℚ) else (2 / 4511 : ℚ)), (2 / 4511 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 191) (z := 752) (H := 4512) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({43, 47, 73, 103, 127, 191} \ U)
    have hnext :
        (y = 751 ∧ 0 - j.val = 0 ∧ 2199023255552 * 2^k.val = 35184372088832 ∧ next = {43, 73, 103, 127, 191, 751}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s7

set_option maxRecDepth 12000 in
private theorem row7Charge0 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 0 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
private theorem row7Charge1 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 1 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
private theorem row7Charge2 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 2 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
private theorem row7Charge3 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 3 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
private theorem row7Charge4 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 4 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
private theorem row7Charge5 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 5 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
private theorem row7Charge6 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 6 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
private theorem row7Charge7 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 7 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
private theorem row7Charge8 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 8 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
private theorem row7Charge9 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 9 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
private theorem row7Charge10 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 10 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
private theorem row7Charge11 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 11 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
private theorem row7Charge12 :
    Charge {43, 73, 103, 127, 191, 751} 752 7520 0 (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)) (2 / 7519 : ℚ) 12 := by
  unfold Charge
  decide +kernel

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row7 : Step Branch 39 751 0 35184372088832 {43, 73, 103, 127, 191, 751} := by
  refine Or.inr ⟨752, 7520, 13, (fun f => if f = 43 then (1 / 2751 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 751 then (1 / 3003 : ℚ) else (2 / 7519 : ℚ)), (2 / 7519 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 751) (z := 752) (H := 7520) (by decide) (by decide) hlo hhi hm
  · intro k
    fin_cases k
    · exact row7Charge0
    · exact row7Charge1
    · exact row7Charge2
    · exact row7Charge3
    · exact row7Charge4
    · exact row7Charge5
    · exact row7Charge6
    · exact row7Charge7
    · exact row7Charge8
    · exact row7Charge9
    · exact row7Charge10
    · exact row7Charge11
    · exact row7Charge12
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row8 : Step Branch 40 257 0 68719476736 {47, 73, 103, 127, 257} := by
  refine Or.inr ⟨258, 4128, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 257 then (1 / 2055 : ℚ) else (2 / 4127 : ℚ)), (2 / 4127 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 257) (z := 258) (H := 4128) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row9 : Step Branch 40 281 0 68719476736 {43, 73, 103, 127, 281} := by
  refine Or.inr ⟨282, 2820, 13, (fun f => if f = 103 then (1 / 411 : ℚ) else if f = 281 then (1 / 561 : ℚ) else (2 / 2819 : ℚ)), (2 / 2819 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 281) (z := 282) (H := 2820) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row10 : Step Branch 40 383 0 4398046511104 {43, 47, 73, 103, 127, 383} := by
  refine Or.inr ⟨384, 3840, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else if f = 103 then (1 / 411 : ℚ) else if f = 383 then (1 / 765 : ℚ) else (2 / 3839 : ℚ)), (2 / 3839 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 383) (z := 384) (H := 3840) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row11 : Step Branch 42 127 1 4294967296 {13, 43, 47, 73, 127} := by
  refine Or.inr ⟨128, 1280, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else (2 / 1279 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 127) (z := 128) (H := 1280) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row12 : Step Branch 43 103 1 134217728 {37, 43, 47, 103} := by
  refine Or.inr ⟨128, 384, 13, (fun _ => (2 / 383 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 103) (z := 128) (H := 384) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({37, 43, 47, 103} \ U)
    have hnext :
        (y = 127 ∧ 1 - j.val = 1 ∧ 134217728 * 2^k.val = 17179869184 ∧ next = {37, 43, 47, 103, 127}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s13

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row13 : Step Branch 42 127 1 17179869184 {37, 43, 47, 103, 127} := by
  refine Or.inr ⟨128, 768, 13, (fun f => if f = 47 then (1 / 375 : ℚ) else (2 / 767 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 127) (z := 128) (H := 768) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row14 : Step Branch 44 71 0 8388608 {13, 37, 43, 71} := by
  refine Or.inr ⟨104, 312, 7, (fun f => if f = 71 then (1 / 141 : ℚ) else (2 / 311 : ℚ)), (2 / 311 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 71) (z := 104) (H := 312) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({13, 37, 43, 71} \ U)
    have hnext :
        (y = 73 ∧ 0 - j.val = 0 ∧ 8388608 * 2^k.val = 16777216 ∧ next = {13, 43, 71, 73}) ∨
        (y = 103 ∧ 0 - j.val = 0 ∧ 8388608 * 2^k.val = 67108864 ∧ next = {37, 43, 71, 103}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩ | ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s15
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s18

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row15 : Step Branch 43 73 0 16777216 {13, 43, 71, 73} := by
  refine Or.inr ⟨104, 1040, 7, (fun f => if f = 71 then (1 / 141 : ℚ) else (2 / 1039 : ℚ)), (2 / 1039 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 73) (z := 104) (H := 1040) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({13, 43, 71, 73} \ U)
    have hnext :
        (y = 103 ∧ 0 - j.val = 0 ∧ 16777216 * 2^k.val = 134217728 ∧ next = {43, 71, 73, 103}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s16

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row16 : Step Branch 42 103 0 134217728 {43, 71, 73, 103} := by
  refine Or.inr ⟨128, 384, 13, (fun f => if f = 71 then (1 / 141 : ℚ) else (2 / 383 : ℚ)), (2 / 383 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 103) (z := 128) (H := 384) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({43, 71, 73, 103} \ U)
    have hnext :
        (y = 127 ∧ 0 - j.val = 0 ∧ 134217728 * 2^k.val = 17179869184 ∧ next = {43, 71, 73, 103, 127}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s17

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row17 : Step Branch 41 127 0 17179869184 {43, 71, 73, 103, 127} := by
  refine Or.inr ⟨128, 768, 13, (fun f => if f = 71 then (1 / 141 : ℚ) else (2 / 767 : ℚ)), (2 / 767 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 127) (z := 128) (H := 768) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row18 : Step Branch 43 103 0 67108864 {37, 43, 71, 103} := by
  refine Or.inr ⟨104, 624, 7, (fun f => if f = 71 then (1 / 141 : ℚ) else (2 / 623 : ℚ)), (2 / 623 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 103) (z := 104) (H := 624) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row19 : Step Branch 44 73 2 2097152 {13, 43, 73} := by
  refine Or.inr ⟨104, 1040, 7, (fun _ => (2 / 1039 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 73) (z := 104) (H := 1040) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({13, 43, 73} \ U)
    have hnext :
        (y = 103 ∧ 2 - j.val = 2 ∧ 2097152 * 2^k.val = 16777216 ∧ next = {43, 73, 103}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s20

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row20 : Step Branch 43 103 2 16777216 {43, 73, 103} := by
  refine Or.inr ⟨128, 384, 13, (fun _ => (2 / 383 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 103) (z := 128) (H := 384) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({43, 73, 103} \ U)
    have hnext :
        (y = 127 ∧ 2 - j.val = 2 ∧ 16777216 * 2^k.val = 2147483648 ∧ next = {43, 73, 103, 127}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s21

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row21 : Step Branch 42 127 2 2147483648 {43, 73, 103, 127} := by
  refine Or.inr ⟨128, 1280, 13, (fun f => if f = 103 then (1 / 411 : ℚ) else (2 / 1279 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 127) (z := 128) (H := 1280) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row22 : Step Branch 44 103 2 8388608 {37, 43, 103} := by
  refine Or.inr ⟨104, 624, 7, (fun _ => (2 / 623 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 103) (z := 104) (H := 624) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row23 : Step Branch 45 47 1 4194304 {11, 13, 37, 47} := by
  refine Or.inr ⟨74, 740, 7, (fun f => if f = 13 then (1 / 51 : ℚ) else (2 / 739 : ℚ)), (609 / 48035 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 47) (z := 74) (H := 740) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({11, 13, 37, 47} \ U)
    have hnext :
        (y = 73 ∧ 1 - j.val = 1 ∧ 4194304 * 2^k.val = 8388608 ∧ next = {11, 13, 47, 73}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s24

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row24 : Step Branch 44 73 1 8388608 {11, 13, 47, 73} := by
  refine Or.inr ⟨104, 624, 7, (fun _ => (2 / 623 : ℚ)), (493 / 40495 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 73) (z := 104) (H := 624) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({11, 13, 47, 73} \ U)
    have hnext :
        (y = 103 ∧ 1 - j.val = 1 ∧ 8388608 * 2^k.val = 67108864 ∧ next = {11, 47, 73, 103}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s25

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row25 : Step Branch 43 103 1 67108864 {11, 47, 73, 103} := by
  refine Or.inr ⟨128, 384, 13, (fun _ => (2 / 383 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 103) (z := 128) (H := 384) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({11, 47, 73, 103} \ U)
    have hnext :
        (y = 127 ∧ 1 - j.val = 1 ∧ 67108864 * 2^k.val = 8589934592 ∧ next = {11, 47, 73, 103, 127}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s26

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row26 : Step Branch 42 127 1 8589934592 {11, 47, 73, 103, 127} := by
  refine Or.inr ⟨128, 512, 13, (fun _ => (2 / 511 : ℚ)), (381 / 33215 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne13 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 127) (z := 128) (H := 512) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row27 : Step Branch 45 71 0 2097152 {11, 13, 37, 71} := by
  refine Or.inr ⟨74, 222, 7, (fun f => if f = 13 then (1 / 51 : ℚ) else (2 / 221 : ℚ)), (2 / 221 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 71) (z := 74) (H := 222) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({11, 13, 37, 71} \ U)
    have hnext :
        (y = 73 ∧ 0 - j.val = 0 ∧ 2097152 * 2^k.val = 4194304 ∧ next = {11, 13, 71, 73}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s28

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row28 : Step Branch 44 73 0 4194304 {11, 13, 71, 73} := by
  refine Or.inr ⟨74, 740, 7, (fun f => if f = 13 then (1 / 51 : ℚ) else if f = 71 then (1 / 141 : ℚ) else (2 / 739 : ℚ)), (2 / 739 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 73) (z := 74) (H := 740) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row29 : Step Branch 45 73 2 524288 {11, 13, 73} := by
  refine Or.inr ⟨104, 312, 7, (fun _ => (2 / 311 : ℚ)), (1 / 95 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 73) (z := 104) (H := 312) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    let y := value k.val j.val U
    let next := insert y ({11, 13, 73} \ U)
    have hnext :
        (y = 103 ∧ 2 - j.val = 2 ∧ 524288 * 2^k.val = 4194304 ∧ next = {11, 73, 103}) := by
      dsimp only [next, y, value]
      revert k j U hU hk hlo hhi hy hn
      decide +kernel
    rcases hnext with ⟨hy, hc, hD, hX⟩
    · change Branch _ y _ _ next
      rw [hy, hc, hD, hX]
      exact Branch.s30

set_option maxRecDepth 12000 in
set_option synthInstance.maxSize 8192 in
private theorem row30 : Step Branch 44 103 2 4194304 {11, 73, 103} := by
  refine Or.inr ⟨104, 416, 7, (fun _ => (2 / 415 : ℚ)), (57 / 5395 : ℚ),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, (fun k => mersenne7 k (by decide)), ?_, ?_, by decide +kernel, ?_⟩
  · intro j U hU
    dsimp only
    intro hj hlo hhi hm
    exact modulusSieve (b := 103) (z := 104) (H := 416) (by decide) (by decide) hlo hhi hm
  · unfold Charge
    decide +kernel
  · intro k j U hU
    dsimp only
    intro hk hlo hhi hy hn
    omega

private theorem advance (l b c D : ℕ) (X : Finset ℕ)
    (h : Branch (l+1) b c D X) : Step Branch l b c D X := by
  cases h with
  | s0 => exact row0
  | s1 => exact row1
  | s2 => exact row2
  | s3 => exact row3
  | s4 => exact row4
  | s5 => exact row5
  | s6 => exact row6
  | s7 => exact row7
  | s8 => exact row8
  | s9 => exact row9
  | s10 => exact row10
  | s11 => exact row11
  | s12 => exact row12
  | s13 => exact row13
  | s14 => exact row14
  | s15 => exact row15
  | s16 => exact row16
  | s17 => exact row17
  | s18 => exact row18
  | s19 => exact row19
  | s20 => exact row20
  | s21 => exact row21
  | s22 => exact row22
  | s23 => exact row23
  | s24 => exact row24
  | s25 => exact row25
  | s26 => exact row26
  | s27 => exact row27
  | s28 => exact row28
  | s29 => exact row29
  | s30 => exact row30

end OMA.Erdos1052.Branch1937

open OMA.Erdos1052.Branch1937

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
  refine ⟨Branch, Branch.s0, ?_, advance⟩
  intro b c D X h
  cases h
