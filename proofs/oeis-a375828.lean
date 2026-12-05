import OMAStatements.S_oeis_a375828

namespace OMA.P_oeis_a375828

open OMA.S_oeis_a375828

private theorem land_power {x k : ℕ} (h : x < 2 ^ k) : x &&& 2 ^ k = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : k = i
  · subst i
    simp [Nat.testBit_eq_false_of_lt h]
  · simp [Nat.testBit_two_pow_of_ne hi]

private theorem land_mask {x k : ℕ} (h : x < 2 ^ k) : x &&& (2 ^ k - 1) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · simp [hi]
  · have hx : x < 2 ^ i := h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_eq_false_of_lt hx]

private def admissible (l : List ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ l ∧
    l.getLastD 0 &&& m = (if (l.getLastD 0).Prime then l.getLastD 0 else 0)}

private theorem admissible_nonempty (l : List ℕ) : (admissible l).Nonempty := by
  let x := l.getLastD 0
  let k := l.sum + x
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have hx : x < 2 ^ k := (by omega : x ≤ k).trans_lt hk
  have fresh {m : ℕ} (hm : 2 ^ k ≤ m) : m ∉ l :=
    fun hl => (not_lt_of_ge hm) ((List.le_sum_of_mem hl).trans_lt (by omega))
  by_cases hp : x.Prime
  · have hle : 2 ^ k ≤ x ||| 2 ^ k :=
      Nat.le_of_testBit fun i hi => by simp [hi]
    refine ⟨x ||| 2 ^ k, (pow_pos (by decide : 0 < (2 : ℕ)) k).trans_le hle,
      fresh hle, ?_⟩
    change x &&& (x ||| 2 ^ k) = _
    rw [if_pos hp]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_land, Nat.testBit_lor]
    cases x.testBit i <;> simp
  · refine ⟨2 ^ k, pow_pos (by decide) _, fresh le_rfl, ?_⟩
    change x &&& 2 ^ k = _
    rw [if_neg hp]
    exact land_power hx

private theorem next_mem {l : List ℕ} (hl : l ≠ []) : next l ∈ admissible l := by
  rw [next, if_neg hl]
  exact csInf_mem (admissible_nonempty l)

private theorem next_le {l : List ℕ} (hl : l ≠ []) {m : ℕ}
    (hm : m ∈ admissible l) : next l ≤ m := by
  rw [next, if_neg hl]
  exact csInf_le' hm

private theorem mem_pre {m n : ℕ} : m ∈ pre n ↔ ∃ i < n, a i = m := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    rw [pre, List.mem_append, ih]
    simp only [List.mem_singleton]
    change (_ ∨ m = a n) ↔ _
    constructor
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, by omega, he⟩
      · exact ⟨n, by omega, he.symm⟩
    · rintro ⟨i, hi, he⟩
      by_cases h : i < n
      · exact Or.inl ⟨i, h, he⟩
      · have : i = n := by omega
        exact Or.inr (this ▸ he.symm)

private theorem a_zero : a 0 = 1 := by simp [a, pre, next]

private theorem pre_succ_ne (n : ℕ) : pre (n + 1) ≠ [] := by simp [pre]

private theorem last_pre (n : ℕ) : (pre (n + 1)).getLastD 0 = a n := by
  simp only [pre, List.getLastD_concat, a]

private theorem step_mem (n : ℕ) :
    0 < a (n + 1) ∧ a (n + 1) ∉ pre (n + 1) ∧
      a n &&& a (n + 1) = (if (a n).Prime then a n else 0) := by
  have h := next_mem (pre_succ_ne n)
  change 0 < a (n + 1) ∧ a (n + 1) ∉ pre (n + 1) ∧
    (pre (n + 1)).getLastD 0 &&& a (n + 1) = _ at h
  rwa [last_pre] at h

private theorem step_le {n m : ℕ} (hp : 0 < m) (hf : m ∉ pre (n + 1))
    (hb : a n &&& m = (if (a n).Prime then a n else 0)) : a (n + 1) ≤ m := by
  apply next_le (pre_succ_ne n)
  exact ⟨hp, hf, by simpa only [last_pre] using hb⟩

private theorem positive (n : ℕ) : 0 < a n := by
  cases n with
  | zero => simp [a_zero]
  | succ n => exact (step_mem n).1

private theorem injective : Function.Injective a := by
  have distinct {i j : ℕ} (h : i < j) : a i ≠ a j := by
    cases j with
    | zero => omega
    | succ j =>
      intro he
      exact (step_mem j).2.1 (mem_pre.mpr ⟨i, h, he⟩)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (distinct hij h).elim
  · exact hij
  · exact (distinct hij h.symm).elim

private theorem exists_ge_of_injective {f : ℕ → ℕ} (hf : Function.Injective f) (q : ℕ) :
    ∃ n, q ≤ f n := by
  by_contra! h
  exact (Set.infinite_range_of_injective hf)
    ((Set.finite_Iio q).subset (by rintro _ ⟨n, rfl⟩; exact h n))

/-- At the first crossing of a power of two, a prime predecessor forces the all-ones
mask below that power to have occurred. If the mask is composite, its successor is
the power itself. A nonprime predecessor at the crossing can choose the power directly. -/
private theorem power_occurs {k : ℕ} (hq : 1 < (2 : ℕ) ^ k)
    (hc : ¬ (2 ^ k - 1 : ℕ).Prime) : ∃ n, a n = 2 ^ k := by
  classical
  let q : ℕ := 2 ^ k
  have hex : ∃ n, q ≤ a n := exists_ge_of_injective injective q
  have hge : q ≤ a (Nat.find hex) := Nat.find_spec hex
  have hlt {i : ℕ} (hi : i < Nat.find hex) : a i < q :=
    Nat.lt_of_not_ge (Nat.find_min hex hi)
  have hf {i : ℕ} (hi : i ≤ Nat.find hex) : q ∉ pre i := by
    intro hm
    obtain ⟨j, hj, he⟩ := mem_pre.mp hm
    exact (hlt (hj.trans_le hi)).ne he
  cases he : Nat.find hex with
  | zero => rw [he, a_zero] at hge; omega
  | succ n =>
    have hn : a n < q := hlt (by omega)
    rw [he] at hge
    by_cases hp : (a n).Prime
    · have hm : q - 1 ∈ pre (n + 1) := by
        by_contra h
        have hle := step_le (by omega : 0 < q - 1) h
          (by rw [if_pos hp]; exact land_mask hn)
        omega
      obtain ⟨j, hj, ha⟩ := mem_pre.mp hm
      have hj' : j + 1 ≤ Nat.find hex := by omega
      have hmall : a (j + 1) ≤ q :=
        step_le (by omega : 0 < q) (hf hj') (by
          rw [ha, if_neg hc]
          exact land_power (by omega : q - 1 < 2 ^ k))
      have hjge : q ≤ a (j + 1) := by
        by_contra! h
        have hb := (step_mem j).2.2
        rw [ha, if_neg hc, Nat.land_comm, land_mask h] at hb
        have := positive (j + 1)
        omega
      exact ⟨j + 1, le_antisymm hmall hjge⟩
    · exact ⟨n + 1, le_antisymm
        (step_le (by omega : 0 < q) (hf (by omega))
          (by rw [if_neg hp]; exact land_power hn)) hge⟩

private theorem occurs (m : ℕ) (hm : 0 < m) : ∃ n, a n = m := by
  by_contra! missing
  let k (i : ℕ) := 2 * (m + i + 2)
  have hk (i : ℕ) : 4 ≤ k i := by dsimp [k]; omega
  have hq (i : ℕ) : 1 < (2 : ℕ) ^ k i :=
    Nat.one_lt_pow (by have := hk i; omega) (by decide)
  have hc (i : ℕ) : ¬ (2 ^ k i - 1 : ℕ).Prime := by
    intro hp
    have hprime := (Nat.prime_of_pow_sub_one_prime (by have := hk i; omega) hp).2
    rcases hprime.eq_one_or_self_of_dvd 2 ⟨m + i + 2, rfl⟩ with h | h
    · omega
    · have := hk i
      omega
  -- If m were missing, the successors of these distinct powers would all be at most m.
  choose f hf using fun i => power_occurs (hq i) (hc i)
  have hinj : Function.Injective (fun i => a (f i + 1)) := by
    intro i j h
    have hidx : f i = f j := by have := injective h; omega
    have he : (2 : ℕ) ^ k i = 2 ^ k j := by rw [← hf i, ← hf j, hidx]
    have hki := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) he
    dsimp [k] at hki
    omega
  obtain ⟨i, hi⟩ := exists_ge_of_injective hinj (m + 1)
  have hlt : m < (2 : ℕ) ^ k i :=
    (by dsimp [k]; omega : m ≤ k i).trans_lt Nat.lt_two_pow_self
  have hnot : ¬ (2 ^ k i : ℕ).Prime := by
    intro hp
    have hd : 2 ∣ (2 ^ k i : ℕ) := by
      have hki := hk i
      obtain ⟨j, hj⟩ : ∃ j, k i = j + 1 := ⟨k i - 1, by omega⟩
      rw [hj, pow_succ, mul_comm]
      exact dvd_mul_right 2 _
    have hfour : 4 ≤ (2 : ℕ) ^ k i :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by have := hk i; omega : 2 ≤ k i)
    rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have hle := step_le hm (fun h => by
      obtain ⟨j, _, hj⟩ := mem_pre.mp h
      exact missing j hj) (n := f i) (by
    rw [hf i, if_neg hnot, Nat.land_comm]
    exact land_power hlt)
  omega

end OMA.P_oeis_a375828

theorem OMA.solution : type_of% @OMA.S_oeis_a375828.main :=
  ⟨OMA.P_oeis_a375828.positive, OMA.P_oeis_a375828.injective, OMA.P_oeis_a375828.occurs⟩
