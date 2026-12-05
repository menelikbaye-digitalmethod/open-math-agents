import OMAStatements.S_oeis_a065941

namespace A065941Proof

open OMA.S_oeis_a065941

private lemma step_le_half {N x : ℕ} (hN : 0 < N) : step N x ≤ N / 2 := by
  have hr : 2 * x % N < N := Nat.mod_lt _ hN
  dsimp [step]
  omega

private lemma iter_step_le_half {N : ℕ} (hN : 3 ≤ N) (k : ℕ) :
    (step N)^[k] 1 ≤ N / 2 := by
  induction k with
  | zero =>
    change 1 ≤ N / 2
    omega
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    exact step_le_half (by omega)

private lemma step_zmod (N x : ℕ) (hN : 0 < N) :
    ((step N x : ℕ) : ZMod N) = 2 * (x : ZMod N) ∨
      ((step N x : ℕ) : ZMod N) = -(2 * (x : ZMod N)) := by
  have : NeZero N := ⟨by omega⟩
  have hmod : ((2 * x % N : ℕ) : ZMod N) = 2 * (x : ZMod N) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat]
  have hr : 2 * x % N < N := Nat.mod_lt _ hN
  dsimp [step]
  by_cases hcmp : 2 * x % N ≤ N - 2 * x % N
  · left
    rw [min_eq_left hcmp, hmod]
  · right
    rw [min_eq_right (le_of_not_ge hcmp), Nat.cast_sub (le_of_lt hr), ZMod.natCast_self,
      zero_sub, hmod]

private lemma iter_step_zmod {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (((step N)^[k] 1 : ℕ) : ZMod N) = (2 : ZMod N) ^ k ∨
      (((step N)^[k] 1 : ℕ) : ZMod N) = -((2 : ZMod N) ^ k) := by
  induction k with
  | zero =>
    left
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    rcases step_zmod N ((step N)^[k] 1) hN with hs | hs <;> rcases ih with hk | hk
    · left; rw [hs, hk]
    · right; rw [hs, hk, mul_neg]
    · right; rw [hs, hk]
    · left; rw [hs, hk, mul_neg, neg_neg]

private lemma zmod_eq_pm_one_iff {N m : ℕ} :
    ((N : ℤ) ∣ (2 : ℤ) ^ m - 1 ∨ (N : ℤ) ∣ (2 : ℤ) ^ m + 1) ↔
      ((2 : ZMod N) ^ m = 1 ∨ (2 : ZMod N) ^ m = -1) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero, add_eq_zero_iff_eq_neg]

private lemma iter_eq_one_of_pow {N m : ℕ} (hN : 3 ≤ N)
    (hm : (N : ℤ) ∣ (2 : ℤ) ^ m - 1 ∨ (N : ℤ) ∣ (2 : ℤ) ^ m + 1) :
    (step N)^[m] 1 = 1 := by
  have : NeZero N := ⟨by omega⟩
  have hN0 : 0 < N := by omega
  have hle : (step N)^[m] 1 ≤ N / 2 := iter_step_le_half hN m
  have hlt : (step N)^[m] 1 < N := by omega
  have hz : (((step N)^[m] 1 : ℕ) : ZMod N) = 1 ∨
      (((step N)^[m] 1 : ℕ) : ZMod N) = -1 := by
    rcases zmod_eq_pm_one_iff.mp hm with hp | hp <;>
      rcases @iter_step_zmod N hN0 m with hx | hx
    · left; rw [hx, hp]
    · right; rw [hx, hp]
    · right; rw [hx, hp]
    · left; rw [hx, hp, neg_neg]
  rcases hz with hz | hz
  · have : Fact (1 < N) := ⟨by omega⟩
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt hlt] at hv
    exact hv
  · exfalso
    have hsub : ((-1 : ZMod N) : ZMod N) = ((N - 1 : ℕ) : ZMod N) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hsub] at hz
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    have hN1lt : N - 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hN1lt] at hv
    omega

private lemma iter_eq_imp_pow {N k j : ℕ} (hodd : Odd N) (hN : 3 ≤ N) (hjk : j < k)
    (heq : (step N)^[k] 1 = (step N)^[j] 1) :
    (N : ℤ) ∣ (2 : ℤ) ^ (k - j) - 1 ∨ (N : ℤ) ∣ (2 : ℤ) ^ (k - j) + 1 := by
  have hcop : Nat.Coprime 2 N := Nat.coprime_two_left.mpr hodd
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).mpr hcop
  have hup : IsUnit ((2 : ZMod N) ^ j) := hu.pow j
  have hpow : (2 : ZMod N) ^ k = (2 : ZMod N) ^ j * (2 : ZMod N) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjk)]
  have hzk : (((step N)^[k] 1 : ℕ) : ZMod N) = (((step N)^[j] 1 : ℕ) : ZMod N) := by
    rw [heq]
  have hN0 : 0 < N := by omega
  apply zmod_eq_pm_one_iff.mpr
  rcases @iter_step_zmod N hN0 k with hk | hk <;>
    rcases @iter_step_zmod N hN0 j with hj | hj
  · left
    apply hup.mul_left_cancel
    rw [mul_one, ← hpow, ← hk, ← hj, hzk]
  · right
    apply hup.mul_left_cancel
    rw [mul_neg_one, ← hpow, ← hk, ← hj, hzk]
  · right
    apply hup.mul_left_cancel
    rw [mul_neg_one, ← hpow, ← neg_eq_iff_eq_neg.mpr hk, ← hj, hzk]
  · left
    apply hup.mul_left_cancel
    rw [mul_one, ← hpow]
    have hneg : -((2 : ZMod N) ^ k) = -((2 : ZMod N) ^ j) := by rw [← hk, ← hj, hzk]
    exact neg_inj.mp hneg

private lemma firstRow_nonempty {N : ℕ} (hN : 3 ≤ N) :
    ({k : ℕ | 0 < k ∧ ∃ j < k, (step N)^[k] 1 = (step N)^[j] 1}).Nonempty := by
  have hcard : (Finset.Iic (N / 2)).card < (Finset.univ : Finset (Fin (N + 2))).card := by
    simp only [Nat.card_Iic, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, _, b, _, hab, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun i _ =>
      Finset.mem_Iic.mpr (iter_step_le_half hN i.1))
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hlt
  · exact ⟨b.1, Nat.zero_lt_of_lt hlt, a.1, hlt, hfeq.symm⟩
  · exact ⟨a.1, Nat.zero_lt_of_lt hlt, b.1, hlt, hfeq⟩

theorem prove_main : ∀ N : ℕ, Odd N → 3 ≤ N → firstRowLength N = A003558 N := by
  intro N hodd hN
  let S₁ : Set ℕ := {k : ℕ | 0 < k ∧ ∃ j < k, (step N)^[k] 1 = (step N)^[j] 1}
  let S₂ : Set ℕ := {m : ℕ | 0 < m ∧ ((N : ℤ) ∣ (2 : ℤ) ^ m - 1 ∨ (N : ℤ) ∣ (2 : ℤ) ^ m + 1)}
  have hS₁_ne : S₁.Nonempty := firstRow_nonempty hN
  have hS₂_sub : S₂ ⊆ S₁ := by
    intro m hm
    refine ⟨hm.1, 0, hm.1, ?_⟩
    exact iter_eq_one_of_pow hN hm.2
  have hS₁_mem : sInf S₁ ∈ S₁ := Nat.sInf_mem hS₁_ne
  obtain ⟨_, j, hjk, heq⟩ := hS₁_mem
  have hm_mem : sInf S₁ - j ∈ S₂ := ⟨Nat.sub_pos_of_lt hjk, iter_eq_imp_pow hodd hN hjk heq⟩
  have hS₂_ne : S₂.Nonempty := ⟨sInf S₁ - j, hm_mem⟩
  have hle₁ : sInf S₁ ≤ sInf S₂ := Nat.sInf_le (hS₂_sub (Nat.sInf_mem hS₂_ne))
  have hle₂ : sInf S₂ ≤ sInf S₁ := le_trans (Nat.sInf_le hm_mem) (Nat.sub_le _ _)
  exact le_antisymm hle₁ hle₂

end A065941Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a065941.main := A065941Proof.prove_main
