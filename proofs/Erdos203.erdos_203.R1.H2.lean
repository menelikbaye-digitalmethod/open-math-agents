import OMAReductions.R_Erdos203_erdos_203_R1

-- Credit: @sntntHb

open Finset in
theorem OMA.solution : OMA.R_Erdos203_erdos_203_R1.H2 := by
  intro n p a b hp hp6 hinj
  classical
  let r : Fin n → ℕ := fun i =>
    have : Fact (p i).Prime := ⟨hp i⟩
    (-((2 ^ a i * 3 ^ b i : ℕ) : ZMod (p i))⁻¹).val
  let s : Option (Fin n) → ℕ := fun o => o.elim 6 p
  have hs : ∀ o ∈ (univ : Finset (Option (Fin n))), s o ≠ 0 := by
    rintro (_ | i) _; · simp [s]
    · exact (hp i).ne_zero
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun o => o.elim 1 r) s univ hs fun
    | none, _, none, _, h => absurd rfl h
    | none, _, some j, _, _ => ((hp j).coprime_iff_not_dvd.2 (hp6 j)).symm
    | some i, _, none, _, _ => (hp i).coprime_iff_not_dvd.2 (hp6 i)
    | some i, _, some j, _, h =>
      (Nat.coprime_primes (hp i) (hp j)).2 fun e => h (congrArg some (hinj e))
  let L := ∏ o, s o; let B := ∑ i, p i + 1
  have hmod (o) : k + L * B ≡ (o.elim 1 r : ℕ) [MOD s o] :=
    (Nat.ModEq.add_left k (Nat.modEq_zero_iff_dvd.2
      ((dvd_prod_of_mem s (mem_univ o)).mul_right B))).trans (hk o (mem_univ o))
  refine ⟨k + L * B, ?_, fun i => ?_, fun i => ?_⟩
  · have h1 : (k + L * B) % 6 = 1 := hmod none
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h1]; rfl
  · have := single_le_sum (fun j _ => Nat.zero_le (p j)) (mem_univ i)
    have : B ≤ L * B := Nat.le_mul_of_pos_left B (Nat.pos_of_ne_zero (prod_ne_zero_iff.2 hs))
    omega
  · have : Fact (p i).Prime := ⟨hp i⟩
    have hc : ((2 ^ a i * 3 ^ b i : ℕ) : ZMod (p i)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd
      rcases (hp i).dvd_mul.1 hd with h | h
      · exact hp6 i (((hp i).dvd_of_dvd_pow h).mul_right 3)
      · exact hp6 i (((hp i).dvd_of_dvd_pow h).mul_left 2)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul,
      (ZMod.natCast_eq_natCast_iff (k + L * B) (r i) (p i)).2 (hmod (some i)),
      ZMod.natCast_zmod_val, Nat.cast_one, mul_neg, mul_inv_cancel₀ hc, neg_add_cancel]
