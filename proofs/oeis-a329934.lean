import OMAStatements.S_oeis_a329934

open OMA.S_oeis_a329934

private theorem term_at (i : ℕ) :
    term (i+2) = (reverseTerms i).headD 1 := by simp [term]

private theorem term_next (i : ℕ) : term (i+3) = nextValue (reverseTerms i) := by
  simpa [Nat.add_assoc, reverseTerms] using term_at (i+1)

private theorem entries_bounded {B m : ℕ} (hB : 2 ≤ B)
    (h : ∀ k : ℕ, k ≤ m+2 → term k ≤ B) :
    ∀ v ∈ reverseTerms m, v ≤ B := by
  induction m with
  | zero => simp [reverseTerms]; omega
  | succ m ih =>
    intro v hv
    rw [reverseTerms, List.mem_cons] at hv
    rcases hv with rfl | hv
    · rw [← term_next]
      exact h _ (by omega)
    · exact ih (fun k hk => h k (by omega)) v hv

private theorem occurrences_bounded {B m : ℕ} (hB : 2 ≤ B)
    (h : ∀ k : ℕ, k ≤ m+3 → term k ≤ B) (v : ℕ) :
    (reverseTerms m).count v ≤ B := by
  induction m with
  | zero =>
    have hm : (reverseTerms 0).count v ≤ (reverseTerms 0).length := List.count_le_length
    exact hm.trans hB
  | succ m ih =>
    by_cases hv : v = nextValue (reverseTerms m)
    · subst v
      have ht := h (m+4) (by omega)
      rw [show m+4 = (m+1)+3 by omega, term_next] at ht
      change _ ≤ B
      have he : (reverseTerms (m+1)).headD 0 = nextValue (reverseTerms m) := by
        simp [reverseTerms]
      unfold nextValue at ht
      rw [he] at ht
      omega
    · rw [reverseTerms, List.count_cons_of_ne (Ne.symm hv)]
      exact ih (fun k hk => h k (by omega))

private theorem count_total {B : ℕ} (xs : List ℕ)
    (hx : ∀ v ∈ xs, v ≤ B) :
    (∑ v ∈ Finset.range (B+1), xs.count v) = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hm : a ∈ Finset.range (B+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hx a (by simp)))
    rw [List.length_cons, ← ih (fun v hv => hx v (by simp [hv]))]
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib]
    simp [hm, add_comm]

private theorem length_terms (m : ℕ) : (reverseTerms m).length = m+2 := by
  induction m with
  | zero => decide
  | succ m ih => simp [reverseTerms, ih, Nat.add_assoc]

private theorem counting_bound {B m : ℕ} (hB : 2 ≤ B)
    (h : ∀ k : ℕ, k ≤ m+3 → term k ≤ B) : m+2 ≤ (B+1)*B := by
  rw [← length_terms, ← count_total _ (entries_bounded hB (fun k hk => h k (by omega)))]
  calc
    (∑ v ∈ Finset.range (B+1), (reverseTerms m).count v) ≤
        ∑ _ ∈ Finset.range (B+1), B :=
      Finset.sum_le_sum (fun v _ => occurrences_bounded hB h v)
    _ = (B+1)*B := by simp

private theorem cube_bound (d : ℕ) (hd : 10 ≤ d) : d^3 ≤ 2^d := by
  obtain ⟨j, rfl⟩ : ∃ j, d = 10+j := ⟨d-10, by omega⟩
  induction j with
  | zero => decide
  | succ j ih =>
    have h : 4 ≤ 10+j := by omega
    have hsq : (10+j)^2 ≠ 0 := by positivity
    have hmul := Nat.mul_le_mul_right ((10+j)^2) h
    have hx := Nat.mul_le_mul_left (10+j) (by omega : 4 ≤ 10+j)
    have hn : ((10+j)+1)^3 ≤ 2*(10+j)^3 := by
      nlinarith [show 0 < 10+j by omega]
    calc
      (10+(j+1))^3 = ((10+j)+1)^3 := by rw [Nat.add_assoc]
      _ ≤ 2*(10+j)^3 := hn
      _ ≤ 2*2^(10+j) := Nat.mul_le_mul_left 2 (ih (by omega))
      _ = 2^(10+(j+1)) := by rw [← Nat.add_assoc, pow_succ, Nat.mul_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329934.main) := by
  rintro ⟨C, N, _, h⟩
  let A := (Finset.range N).sup term + 2
  let K := C+A+1
  let d := K^2+11
  let B := C*d+A
  let m := 2^d-3
  have hd : 10 ≤ d := by dsimp [d]; omega
  have hd1 : 1 ≤ d := by omega
  have hA : 2 ≤ A := by dsimp [A]; omega
  have hB : 2 ≤ B := by dsimp [B]; omega
  have huge := cube_bound d hd
  have hpow : 3 ≤ 2^d := by
    exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hbound (n : ℕ) (hn : n ≤ m+3) : term n ≤ B := by
    by_cases hnN : N ≤ n
    · have hlog : Nat.log 2 n ≤ d := by
        rw [← Nat.log_pow (by decide : 1 < 2) d]
        exact Nat.log_mono_right (by dsimp [m] at hn; omega)
      exact ((h n hnN).trans (Nat.mul_le_mul_left C hlog)).trans (Nat.le_add_right _ _)
    · have hm : n ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hval : term n ≤ (Finset.range N).sup term := Finset.le_sup hm
      dsimp [A, B]
      omega
  have hsmall := counting_bound hB hbound
  have hKd : B+1 ≤ K*d := by
    have hmul := Nat.mul_le_mul_left (A+1) hd1
    dsimp [B, K]
    nlinarith
  have hprod : (B+1)*B ≤ (K*d)*(K*d) :=
    Nat.mul_le_mul hKd (by omega)
  have hstrict : (K*d)*(K*d)+1 < d^3 := by
    have hd2 : 1 ≤ d^2 := by simpa using Nat.pow_le_pow_left hd1 2
    have hh := Nat.mul_le_mul_right (d^2) (show K^2+2 ≤ d by dsimp [d]; omega)
    nlinarith
  dsimp [m] at hsmall
  have := hsmall.trans hprod
  omega
