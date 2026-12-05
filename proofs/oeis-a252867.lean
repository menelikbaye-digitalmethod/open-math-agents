import OMAStatements.S_oeis_a252867

/-!
Franklin T. Adams-Watters introduced OEIS A252867 in 2014. The permutation
conjecture is recorded in the comment edited by N. J. A. Sloane in 2015.
Source: https://oeis.org/A252867.

If all sufficiently late terms avoid a fixed nonzero binary mask, taking the
bitwise union of that mask with a late term supplies an unused candidate two
steps later. Greedy minimality would then keep the entire tail below one
fixed power of two, contradicting injectivity. Thus every positive mask
meets arbitrarily late terms. The singleton masks then force every power
of two to occur. Large singleton masks give arbitrarily late terms disjoint
from any fixed mask, so every mask eventually becomes eligible and occurs.
-/

namespace BinaryEKG

open OMA.S_oeis_a252867

theorem injective {f : ℕ → ℕ} (hf : IsA252867 f) : Function.Injective f := by
  have distinct {i j : ℕ} (hij : i < j) : f i ≠ f j := by
    by_cases hj : j ≤ 2
    · rw [hf.1 i (by omega), hf.1 j hj]
      omega
    · exact ((hf.2 j (by omega)).1).1 i hij
  intro i j h
  rcases lt_trichotomy i j with hl | he | hg
  · exact False.elim (distinct hl h)
  · exact he
  · exact False.elim (distinct hg h.symm)

theorem value_ne_zero {f : ℕ → ℕ} (hf : IsA252867 f) {n : ℕ} (hn : n ≠ 0) : f n ≠ 0 := by
  intro h
  exact hn (injective hf (h.trans (hf.1 0 (by decide)).symm))

theorem adjacent {f : ℕ → ℕ} (hf : IsA252867 f) (n : ℕ) : f n &&& f (n+1) = 0 := by
  by_cases h : n < 2
  · rw [hf.1 n (by omega), hf.1 (n+1) (by omega)]
    interval_cases n <;> decide
  · have hsep := ((hf.2 (n+1) (by omega)).1).2.2
    simpa only [Nat.add_sub_cancel, Nat.and_comm] using hsep

theorem escape {f : ℕ → ℕ} (hf : IsA252867 f) (B : ℕ) :
    ∃ N, ∀ n, N ≤ n → B < f n :=
  Filter.tendsto_atTop_atTop.mp (injective hf).nat_tendsto_atTop (B+1)

theorem greedy {f : ℕ → ℕ} (hf : IsA252867 f) {n m : ℕ} (hn : 3 ≤ n)
    (fresh : ∀ j < n, f j ≠ m) (overlap : m &&& f (n-2) ≠ 0)
    (sep : m &&& f (n-1) = 0) : f n ≤ m :=
  (hf.2 n hn).2 ⟨fresh, overlap, sep⟩

end BinaryEKG

namespace BinaryEKG

open OMA.S_oeis_a252867

theorem late_overlap {f : ℕ → ℕ} (hf : IsA252867 f) (m : ℕ) (hm : m ≠ 0) (N : ℕ) :
    ∃ n, N ≤ n ∧ m &&& f n ≠ 0 := by
  by_contra! h
  let B := (Finset.range N).sup f
  obtain ⟨L,hL⟩ := escape hf B
  let T := max (max N L) 1
  have hN : N ≤ T := by dsimp [T]; omega
  have hL' : L ≤ T := by dsimp [T]; omega
  have hT : 1 ≤ T := by dsimp [T]; omega
  let e := m + f T + f (T+1)
  have hpow : e < 2^e := Nat.lt_two_pow_self
  have hmP : m < 2^e := (show m ≤ e by dsimp [e]; omega).trans_lt hpow
  have step (n : ℕ) (hn : T ≤ n) (hbound : f n < 2^e) : f (n+2) < 2^e := by
    let v := f n ||| m
    have hv : m &&& v = m := by
      rw [show v = f n ||| m by rfl, Nat.and_or_distrib_left, h n (by omega)]
      simp
    have fresh : ∀ j < n+2, f j ≠ v := by
      intro j _ he
      by_cases hj : N ≤ j
      · have hz := h j hj
        rw [he,hv] at hz
        exact hm hz
      · have hjB : f j ≤ B := Finset.le_sup (Finset.mem_range.mpr (by omega : j<N))
        have hnB := hL n (by omega)
        have hvB : f n ≤ v := Nat.left_le_or
        omega
    have overlap : v &&& f n ≠ 0 := by
      change (f n ||| m) &&& f n ≠ 0
      rw [Nat.and_or_distrib_right, Nat.and_self, h n (by omega), Nat.or_zero]
      exact value_ne_zero hf (by omega)
    have sep : v &&& f (n+1) = 0 := by
      change (f n ||| m) &&& f (n+1) = 0
      rw [Nat.and_or_distrib_right, adjacent hf n, h (n+1) (by omega), Nat.zero_or]
    have least : f (n+2) ≤ v := greedy hf (by omega) fresh
      (by simpa using overlap) (by simpa using sep)
    exact least.trans_lt (Nat.or_lt_two_pow hbound hmP)
  have bounded (i : ℕ) : f (T+i) < 2^e ∧ f (T+i+1) < 2^e := by
    induction i with
    | zero =>
      simp only [Nat.add_zero]
      exact ⟨(show f T ≤ e by dsimp [e]; omega).trans_lt hpow,
        (show f (T+1) ≤ e by dsimp [e]; omega).trans_lt hpow⟩
    | succ i ih =>
      exact ⟨ih.2, step (T+i) (by omega) ih.1⟩
  obtain ⟨K,hK⟩ := escape hf (2^e)
  have below := (bounded K).1
  have above := hK (T+K) (by omega)
  omega

end BinaryEKG

namespace BinaryEKG

open OMA.S_oeis_a252867

private theorem occurs_of_transitions {f : ℕ → ℕ} (hf : IsA252867 f) (m : ℕ)
    (transitions : ∀ N : ℕ, ∃ n, N ≤ n ∧ m &&& f n ≠ 0 ∧ m &&& f (n+1) = 0) :
    ∃ n, f n = m := by
  by_contra! missing
  obtain ⟨N,hN⟩ := escape hf m
  obtain ⟨n,hn,hit,miss⟩ := transitions (N+1)
  have upper := greedy hf (n := n+2) (m := m) (by omega)
    (fun j _ => missing j) (by simpa using hit) (by simpa using miss)
  have lower := hN (n+2) (by omega)
  omega

private theorem powers_occur {f : ℕ → ℕ} (hf : IsA252867 f) (k : ℕ) :
    ∃ n, f n = 2^k := by
  apply occurs_of_transitions hf
  intro N
  obtain ⟨n,hn,hit⟩ := late_overlap hf (2^k) (by positivity) N
  refine ⟨n,hn,hit,?_⟩
  have hbit : (f n).testBit k = true := by
    cases h : (f n).testBit k
    · simp [Nat.two_pow_and,h] at hit
    · rfl
  have h := congrArg (fun a : ℕ => a.testBit k) (adjacent hf n)
  have absent : (f (n+1)).testBit k = false := by simpa [hbit] using h
  simp [Nat.two_pow_and,absent]

private theorem late_separation {f : ℕ → ℕ} (hf : IsA252867 f) (m N : ℕ) :
    ∃ n, N ≤ n ∧ m &&& f n = 0 := by
  let bound := ∑ i ∈ Finset.range N, f i
  let k := m+bound
  have bigger : k < 2^k := Nat.lt_two_pow_self
  obtain ⟨n,hn⟩ := powers_occur hf k
  refine ⟨n,?_,?_⟩
  · by_contra! small
    have v : f n ≤ bound := Finset.single_le_sum (f := f) (fun i _ => Nat.zero_le (f i))
      (Finset.mem_range.mpr small)
    have bk : bound ≤ k := by dsimp [k]; omega
    omega
  · have stop : m < 2^k := lt_of_le_of_lt (Nat.le_add_right m bound) bigger
    rw [hn,Nat.and_two_pow,Nat.testBit_lt_two_pow stop]
    simp

theorem bijective {f : ℕ → ℕ} (hf : IsA252867 f) : Function.Bijective f := by
  refine ⟨injective hf,?_⟩
  intro m
  by_cases zero : m=0
  · subst m
    exact ⟨0,hf.1 0 (by decide)⟩
  apply occurs_of_transitions hf
  intro N
  obtain ⟨n,hn,hit⟩ := late_overlap hf m zero N
  obtain ⟨s,hs,miss⟩ := late_separation hf m n
  let P := fun t : ℕ => m &&& f (n+t) = 0
  have start : ¬P 0 := by simpa [P] using hit
  have stop : ∃ t, P t := ⟨s-n,by simpa [P,show n+(s-n)=s by omega] using miss⟩
  obtain ⟨t,ht,ht'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists start stop
  exact ⟨n+t,by omega,ht,by simpa [P,Nat.add_assoc] using ht'⟩

end BinaryEKG

theorem OMA.solution : type_of% @OMA.S_oeis_a252867.main := by
  exact fun _ hf => BinaryEKG.bijective hf
