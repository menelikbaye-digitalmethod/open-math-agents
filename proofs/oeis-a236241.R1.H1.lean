import OMAReductions.R_oeis_a236241_R1

-- Credit: @lania980
-- Problem by Zhi-Wei Sun, reduction by @goldjoshua81-dev.
-- Each table entry is a k for n = 20 + i. See note #989446 for an earlier witness-table plan.
open OMA.S_oeis_a236241

namespace A236241Finite

private def witness (i : ℕ) : ℕ :=
  ([5,5,7,8,8,5,10,12,8,5,10,7,8,9,10,5,
    12,7,3,4,10,6,3,4,3,6,14,6,3,4,5,6,
    1,2,14,3,4,5,6,3,4,5,6,12,8,1,2,2,
    12,1,2,6,8,3,4,3,4,5,6,4,8,1,2,5,
    6,3,4,3,4,5,6,3,4,3,4,5,6,1,2,2,
    10,5,12,1,2,1,1,2,3,4,6,6,10,1,2,3,
    6,1,2,7,24,1,2,18,24,5,3,4,8,6,10,1,
    2,3,4,3,4,7,6,9,12,1,2,3,4,1,2,3,
    4,9,6,7,20,3,4,2,6,1,2,3,4] : List ℕ)[i]?.getD 0

private def indices : List ℕ := [5, 7, 8, 12, 13]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 32768 in
private theorem check_witnesses : ∀ i : Fin 141,
    let n := 20 + i.val
    let k := witness i.val
    0 < k ∧ k < n ∧ 8 ∣ Nat.totient (n-k) ∧
      Nat.totient k + Nat.totient (n-k)/8 ∈ indices := by
  decide +kernel

private theorem prime_at {j p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = j-1) :
    prime j = p := by
  unfold prime
  rw [← hc]
  exact Nat.nth_count hp

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 32768 in
private theorem prime_value {j : ℕ} (h : j ∈ indices) :
    ((2*j).choose j + prime j).Prime := by
  simp only [indices, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · rw [prime_at (j:=5) (p:=11) (by decide) (by decide)]
    rw [Nat.choose_eq_descFactorial_div_factorial]
    change Nat.Prime 263
    norm_num1
  · rw [prime_at (j:=7) (p:=17) (by decide) (by decide)]
    rw [Nat.choose_eq_descFactorial_div_factorial]
    change Nat.Prime 3449
    norm_num1
  · rw [prime_at (j:=8) (p:=19) (by decide) (by decide)]
    rw [Nat.choose_eq_descFactorial_div_factorial]
    change Nat.Prime 12889
    norm_num1
  · rw [prime_at (j:=12) (p:=37) (by decide) (by decide)]
    rw [Nat.choose_eq_descFactorial_div_factorial]
    change Nat.Prime 2704193
    norm_num1
  · rw [prime_at (j:=13) (p:=41) (by decide) (by decide)]
    rw [Nat.choose_eq_descFactorial_div_factorial]
    change Nat.Prime 10400641
    norm_num1

end A236241Finite

theorem OMA.solution : OMA.R_oeis_a236241_R1.H1 := by
  classical
  intro n lo hi
  let i : Fin 141 := ⟨n-20, by omega⟩
  have hn : 20+i.val = n := by dsimp [i]; omega
  have check := A236241Finite.check_witnesses i
  dsimp only at check
  rw [hn] at check
  obtain ⟨hk,kn,hd,hm⟩ := check
  exact Finset.card_pos.mpr ⟨A236241Finite.witness i.val, Finset.mem_filter.mpr
    ⟨Finset.mem_Ioo.mpr ⟨hk,kn⟩,hd,A236241Finite.prime_value hm⟩⟩
