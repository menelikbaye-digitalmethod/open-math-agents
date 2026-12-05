import OMAReductions.R_oeis_a054408_R1

-- Problem oeis-a054408.R1.H1. Credit: @lania980.
-- The workboard already suggested the large-prime extension argument (@shingokmg).
namespace GreedyPrimeProof
open OMA.S_oeis_a054408

private theorem has_extension (a : ℕ → ℕ) (n : ℕ) : ∃ m, eligible a n m := by
  let S := partialSum a n
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (2*S+2)
  refine ⟨p-S, by omega, ?_, ?_⟩
  · intro member
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp member
    have le : a i ≤ S := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) hi
    omega
  · change (S+(p-S)).Prime
    rwa [show S+(p-S)=p by omega]

private noncomputable def nextTerm (a : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (has_extension a n)

private theorem next_spec (a : ℕ → ℕ) (n : ℕ) :
    eligible a n (nextTerm a n) ∧ ∀ m, eligible a n m → nextTerm a n ≤ m := by
  classical
  exact ⟨Nat.find_spec (has_extension a n), fun _ h => Nat.find_min' (has_extension a n) h⟩

private noncomputable def stage : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | n+1 => Function.update (stage n) (n+1) (nextTerm (stage n) n)

private noncomputable def value (n : ℕ) : ℕ := stage n n

private theorem agrees {i n : ℕ} (hi : i ≤ n) : stage n i = value i := by
  induction n with
  | zero =>
    have eq : i=0 := by omega
    subst i
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hi with eq | lt
    · subst i
      rfl
    · rw [stage,Function.update_of_ne (by omega : i ≠ n+1)]
      exact ih (by omega)

private theorem same_eligible {a b : ℕ → ℕ} {n : ℕ} (h : ∀ i ≤ n, a i = b i) (m : ℕ) :
    eligible a n m ↔ eligible b n m := by
  have sameSet : used a n = used b n := Finset.image_congr (fun i hi => h i (Finset.mem_Icc.mp hi).2)
  have sameSum : partialSum a n = partialSum b n := Finset.sum_congr rfl (fun i hi => h i (Finset.mem_Icc.mp hi).2)
  simp only [eligible,sameSet,sameSum]

/-- The compatible finite histories assemble into an infinite greedy sequence. -/
theorem exists_greedy : ∃ a : ℕ → ℕ, IsGreedy a := by
  refine ⟨value, ?_⟩
  intro n
  have eq : value (n+1) = nextTerm (stage n) n := by simp [value,stage]
  have e := next_spec (stage n) n
  have transfer (m : ℕ) := same_eligible (a:=stage n) (b:=value) (n:=n) (fun _ hi => agrees hi) m
  rw [eq]
  exact ⟨(transfer _).mp e.1, fun m hm => e.2 m ((transfer m).mpr hm)⟩

end GreedyPrimeProof

theorem OMA.solution : OMA.R_oeis_a054408_R1.H1 := GreedyPrimeProof.exists_greedy
