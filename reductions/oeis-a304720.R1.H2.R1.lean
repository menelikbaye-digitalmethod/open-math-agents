import OMAReductions.R_oeis_a304720_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Squarefree

/-! Explicit squarefree witnesses and a filter testing the first six offsets. -/
namespace OMA.R_oeis_a304720_R1_H2_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch0 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 301+i.val ∧ Squarefree (301+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 3, 0, 2, 0, 2, 1, 2, 0, 0, 0, 1, 0, 2, 1, 2, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 301+j.val ∧ Squarefree (301+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch1 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 365+i.val ∧ Squarefree (365+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 3, 0, 0]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 365+j.val ∧ Squarefree (365+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch2 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 429+i.val ∧ Squarefree (429+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 3, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 4, 0, 3, 0]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 429+j.val ∧ Squarefree (429+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch3 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 493+i.val ∧ Squarefree (493+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 1, 1, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 2, 0, 4, 0, 0, 0]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 493+j.val ∧ Squarefree (493+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch4 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 557+i.val ∧ Squarefree (557+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 2, 0, 4, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 3, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 557+j.val ∧ Squarefree (557+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch5 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 621+i.val ∧ Squarefree (621+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 1, 0, 2, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 3, 0, 4, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 621+j.val ∧ Squarefree (621+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch6 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 685+i.val ∧ Squarefree (685+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 0, 2, 0, 4, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 4, 1, 2, 0, 2, 1, 0, 0, 1, 0, 0, 1, 1, 0, 3, 0, 2, 0, 0, 0, 1, 0, 0, 1]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 685+j.val ∧ Squarefree (685+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch7 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 749+i.val ∧ Squarefree (749+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 1, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 749+j.val ∧ Squarefree (749+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch8 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 813+i.val ∧ Squarefree (813+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 3, 2, 2, 0, 3, 0, 2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 2]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 813+j.val ∧ Squarefree (813+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch9 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 877+i.val ∧ Squarefree (877+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 1, 0, 2, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 877+j.val ∧ Squarefree (877+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch10 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 941+i.val ∧ Squarefree (941+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0, 1, 1, 0, 3, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 941+j.val ∧ Squarefree (941+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch11 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 1005+i.val ∧ Squarefree (1005+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 1, 0, 0, 0, 1, 1, 2, 0, 2, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 0, 0]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 1005+j.val ∧ Squarefree (1005+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch12 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 1069+i.val ∧ Squarefree (1069+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 2, 0, 2, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 2, 1, 0, 0, 0]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 1069+j.val ∧ Squarefree (1069+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch13 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 1133+i.val ∧ Squarefree (1133+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 1133+j.val ∧ Squarefree (1133+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch14 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 1197+i.val ∧ Squarefree (1197+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 4, 0, 2, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 2, 1, 2, 0, 0, 0, 1, 0, 0, 0]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 1197+j.val ∧ Squarefree (1197+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem batch15 (i : Fin 64) :
    ∃ k : ℕ, 4^k-k < 1261+i.val ∧ Squarefree (1261+i.val-(4^k-k)) := by
  let choices : Array ℕ := #[1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 2, 1, 2, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 1]
  have ok : ∀ j : Fin 64,
      let k := choices[j.val]!
      4^k-k < 1261+j.val ∧ Squarefree (1261+j.val-(4^k-k)) := by
    decide +kernel
  exact ⟨choices[i.val]!,ok i⟩


private theorem bounded (n : ℕ) (hn : 300 < n) (hb : n ≤ 1324) :
    ∃ k : ℕ, 4^k-k < n ∧ Squarefree (n-(4^k-k)) := by
  let q := (n-301)/64
  let j : Fin 64 := ⟨(n-301)%64,Nat.mod_lt _ (by decide)⟩
  have hq : q < 16 := by dsimp [q]; omega
  have he : n = 301+64*q+j.val := by dsimp [q,j]; omega
  revert he
  interval_cases q
  · intro he
    exact he.symm ▸ batch0 j
  · intro he
    exact he.symm ▸ batch1 j
  · intro he
    exact he.symm ▸ batch2 j
  · intro he
    exact he.symm ▸ batch3 j
  · intro he
    exact he.symm ▸ batch4 j
  · intro he
    exact he.symm ▸ batch5 j
  · intro he
    exact he.symm ▸ batch6 j
  · intro he
    exact he.symm ▸ batch7 j
  · intro he
    exact he.symm ▸ batch8 j
  · intro he
    exact he.symm ▸ batch9 j
  · intro he
    exact he.symm ▸ batch10 j
  · intro he
    exact he.symm ▸ batch11 j
  · intro he
    exact he.symm ▸ batch12 j
  · intro he
    exact he.symm ▸ batch13 j
  · intro he
    exact he.symm ▸ batch14 j
  · intro he
    exact he.symm ▸ batch15 j

/-- Even inputs beyond the certificate that survive the first six offsets. -/
def H1 : Prop := ∀ n : ℕ, 1324 < n → Even n →
    (∀ k < 6, ¬ Squarefree (n-(4^k-k))) →
    ∃ k : ℕ, 4^k-k < n ∧ Squarefree (n-(4^k-k))

/-- Odd inputs beyond the certificate that survive the first six offsets. -/
def H2 : Prop := ∀ n : ℕ, 1324 < n → Odd n →
    (∀ k < 6, ¬ Squarefree (n-(4^k-k))) →
    ∃ k : ℕ, 4^k-k < n ∧ Squarefree (n-(4^k-k))

theorem main : H1 → H2 → OMA.R_oeis_a304720_R1.H2 := by
  intro h1 h2 n hn _
  by_cases hb : n ≤ 1324
  · exact bounded n hn hb
  by_cases h : ∃ k < 6, Squarefree (n-(4^k-k))
  · obtain ⟨k,hk,hs⟩ := h
    have hpow : 4^k ≤ 4^5 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow
    exact ⟨k,by omega,hs⟩
  · have hh k hk hs := h ⟨k,hk,hs⟩
    rcases Nat.even_or_odd n with he | ho
    · exact h1 n (by omega) he hh
    · exact h2 n (by omega) ho hh

end OMA.R_oeis_a304720_R1_H2_R1
