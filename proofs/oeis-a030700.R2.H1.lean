import OMAReductions.R_oeis_a030700_R2

private def M100 : Nat := 10 ^ 100

private def hasZeroBelow (r : Nat) : Nat → Bool
  | 0 => false
  | lim + 1 => Nat.beq (r % 10) 0 || hasZeroBelow (r / 10) lim

private lemma hasZeroBelow_spec (lim k m : Nat) (hlk : lim ≤ k) (hm : 10 ^ lim ≤ m)
    (h : hasZeroBelow (m % 10 ^ k) lim = true) : 0 ∈ Nat.digits 10 m := by
  induction lim generalizing k m with
  | zero => simp [hasZeroBelow] at h
  | succ lim ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hm_pos : 0 < m := lt_of_lt_of_le (pow_pos (by decide) _) hm
      have hm10 : 10 ^ lim ≤ m / 10 := by
        rw [pow_succ] at hm
        exact (Nat.le_div_iff_mul_le (by decide)).mpr hm
      have hmod10 : (m % 10 ^ (k + 1)) % 10 = m % 10 := by
        rw [pow_succ, Nat.mod_mul_left_mod]
      have hdiv10 : (m % 10 ^ (k + 1)) / 10 = (m / 10) % 10 ^ k := by
        rw [pow_succ, Nat.mod_mul_left_div_self]
      simp only [hasZeroBelow, Bool.or_eq_true, Nat.beq_eq, hmod10, hdiv10] at h
      rw [Nat.digits_def' (by decide : 1 < 10) hm_pos]
      rcases h with h0 | hrec
      · rw [h0]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih k (m / 10) (by omega) hm10 hrec)

private lemma pow10_le_pow3 (n : Nat) : 10 ^ (10 * (n / 21)) ≤ 3 ^ n := by
  have hbase : 10 ^ 10 ≤ 3 ^ 21 := by decide +kernel
  have h1 : (10 ^ 10) ^ (n / 21) ≤ (3 ^ 21) ^ (n / 21) := Nat.pow_le_pow_left hbase _
  rw [← pow_mul, ← pow_mul] at h1
  have h2 : 21 * (n / 21) ≤ n := Nat.mul_div_le n 21
  exact h1.trans (Nat.pow_le_pow_right (by decide) h2)

private def walkBlock : Nat → Nat → Nat → Option Nat
  | 0, n, r =>
    let ok := !Nat.ble n 30000 || hasZeroBelow r (min 100 (10 * (n / 21)))
    if ok then some ((r * 3) % M100) else none
  | d + 1, n, r =>
    match walkBlock d n r with
    | none => none
    | some r1 => walkBlock d (n + (1 <<< d)) r1

private lemma walkBlock_spec (d n r r' : Nat) (hr : r = 3 ^ n % M100)
    (h : walkBlock d n r = some r') :
    r' = 3 ^ (n + 2 ^ d) % M100 ∧
    ∀ m, n ≤ m → m < n + 2 ^ d → m ≤ 30000 → 0 ∈ Nat.digits 10 (3 ^ m) := by
  induction d generalizing n r r' with
  | zero =>
    simp only [walkBlock] at h
    by_cases hok : (!Nat.ble n 30000 || hasZeroBelow r (min 100 (10 * (n / 21)))) = true
    · rw [if_pos hok] at h
      injection h with hval
      refine ⟨?_, fun m hm1 hm2 hm30 => ?_⟩
      · rw [← hval, hr, pow_zero, pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · have hmn : m = n := by omega
        subst hmn
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hok
        rcases hok with hnot | hz
        · have : Nat.ble m 30000 = true := Nat.ble_eq.mpr hm30
          rw [this] at hnot; exact absurd hnot (by decide)
        · rw [hr] at hz
          have hpow : 10 ^ min 100 (10 * (m / 21)) ≤ 3 ^ m :=
            (Nat.pow_le_pow_right (by decide) (min_le_right _ _)).trans (pow10_le_pow3 m)
          exact hasZeroBelow_spec (min 100 (10 * (m / 21))) 100 (3 ^ m) (min_le_left _ _) hpow hz
    · rw [if_neg hok] at h; cases h
  | succ d ih =>
    simp only [walkBlock, Nat.shiftLeft_eq, one_mul] at h
    cases h1 : walkBlock d n r with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rw [h1] at h
      obtain ⟨hr1, hall1⟩ := ih n r r1 hr h1
      obtain ⟨hr2, hall2⟩ := ih (n + 2 ^ d) r1 r' hr1 h
      refine ⟨?_, fun m hm1 hm2 hm30 => ?_⟩
      · rw [hr2]; congr 2; rw [Nat.pow_succ]; omega
      · by_cases hmid : m < n + 2 ^ d
        · exact hall1 m hm1 hmid hm30
        · exact hall2 m (by omega) (by rw [Nat.pow_succ] at hm2; omega) hm30

private lemma base68 : ¬ 0 ∈ Nat.digits 10 (3 ^ 68) := by decide +kernel
private lemma r69_eq : 3 ^ 69 % M100 = (3 ^ 69) % M100 := rfl
private lemma walk_ok : (walkBlock 15 69 (3 ^ 69 % M100)).isSome = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a030700_R2.H1 := by
  refine ⟨base68, fun n hn68 hn30 => ?_⟩
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp walk_ok
  obtain ⟨_, hall⟩ := walkBlock_spec 15 69 (3 ^ 69 % M100) r' rfl hr'
  exact hall n (by omega) (by omega) hn30
