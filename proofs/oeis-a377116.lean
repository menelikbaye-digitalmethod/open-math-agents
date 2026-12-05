import OMAStatements.S_oeis_a377116
import Mathlib

namespace OMA.A377116proof

open OMA.S_oeis_a377116

abbrev V (p : ℕ) := ZMod p × ZMod p × ZMod p × ZMod p

def stepZ {p : ℕ} (v : V p) : V p :=
  (3 * v.1 + 2 * v.2.1 + 3 * v.2.2.1, v.1 + 3 * v.2.1 + 3 * v.2.2.2,
    v.1 + 3 * v.2.2.1 + 2 * v.2.2.2, v.2.1 + v.2.2.1 + 3 * v.2.2.2)

/-- Multiplication by `12 - 10 sqrt 2 - 8 sqrt 3 + 6 sqrt 6`, the product of the three conjugates. -/
def mulW {p : ℕ} (v : V p) : V p :=
  (12 * v.1 - 20 * v.2.1 - 24 * v.2.2.1 + 36 * v.2.2.2,
   -10 * v.1 + 12 * v.2.1 + 18 * v.2.2.1 - 24 * v.2.2.2,
   -8 * v.1 + 12 * v.2.1 + 12 * v.2.2.1 - 20 * v.2.2.2,
   6 * v.1 - 8 * v.2.1 - 10 * v.2.2.1 + 12 * v.2.2.2)

def cast (p : ℕ) (v : ℕ × ℕ × ℕ × ℕ) : V p := ((v.1 : ZMod p), (v.2.1 : ZMod p), (v.2.2.1 : ZMod p), (v.2.2.2 : ZMod p))

lemma cast_step (p : ℕ) (v : ℕ × ℕ × ℕ × ℕ) : cast p (step v) = stepZ (cast p v) := by
  simp [cast, step, stepZ]

lemma cast_coords (p n : ℕ) : cast p (coords n) = stepZ^[n] (1, 0, 0, 0) := by
  unfold coords
  rw [Function.Semiconj.iterate_right (f := cast p) (fun v => cast_step p v) n]
  simp [cast]

lemma dvd_iff (p n : ℕ) : p ∣ a n ↔ (stepZ^[n] ((1, 0, 0, 0) : V p)).2.2.2 = 0 := by
  rw [← cast_coords, ← ZMod.natCast_eq_zero_iff]; rfl

lemma step_mulW {p : ℕ} (v : V p) : stepZ (mulW v) = (-8 : ZMod p) • v := by
  simp only [stepZ, mulW, Prod.smul_mk, smul_eq_mul]
  ext <;> simp <;> ring

lemma mulW_step {p : ℕ} (v : V p) : mulW (stepZ v) = (-8 : ZMod p) • v := by
  simp only [stepZ, mulW, Prod.smul_mk, smul_eq_mul]
  ext <;> simp <;> ring

lemma stepZ_smul {p : ℕ} (c : ZMod p) (v : V p) : stepZ (c • v) = c • stepZ v := by
  simp only [stepZ, Prod.smul_mk, smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
  ext <;> simp <;> ring

lemma mulW_smul {p : ℕ} (c : ZMod p) (v : V p) : mulW (c • v) = c • mulW v := by
  simp only [mulW, Prod.smul_mk, smul_eq_mul, Prod.smul_fst, Prod.smul_snd]
  ext <;> simp <;> ring

lemma periodic_odd (p : ℕ) [Fact p.Prime] (h2 : p ≠ 2) :
    ∃ T : ℕ, 0 < T ∧ stepZ^[T] ((1, 0, 0, 0) : V p) = (1, 0, 0, 0) := by
  have h8 : (-8 : ZMod p) ≠ 0 := by
    intro h
    have : ((8 : ℕ) : ZMod p) = 0 := by
      have := congrArg (fun x => -x) h; simp at this; exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at this
    have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h8] at this
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp ((Fact.out : p.Prime).dvd_of_dvd_pow this)
    exact h2 this
  let σ : Equiv.Perm (V p) :=
    { toFun := stepZ
      invFun := fun v => (-8 : ZMod p)⁻¹ • mulW v
      left_inv := fun v => by
        simp only; rw [mulW_step, smul_smul, inv_mul_cancel₀ h8, one_smul]
      right_inv := fun v => by
        simp only; rw [stepZ_smul, step_mulW, smul_smul, inv_mul_cancel₀ h8, one_smul] }
  refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
  have h1 : σ ^ orderOf σ = 1 := pow_orderOf_eq_one σ
  have : (σ ^ orderOf σ) ((1, 0, 0, 0) : V p) = (1, 0, 0, 0) := by rw [h1]; rfl
  rwa [Equiv.Perm.coe_pow] at this

lemma z2 : stepZ^[2] ((1, 0, 0, 0) : V 2) = 0 := by decide

lemma z0 : stepZ (0 : V 2) = 0 := by decide

theorem a377116 : type_of% @OMA.S_oeis_a377116.main := by
  intro p hp
  have := Fact.mk hp
  by_cases h2 : p = 2
  · subst h2
    have z : ∀ n, 2 ≤ n → stepZ^[n] ((1, 0, 0, 0) : V 2) = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [Function.iterate_add_apply]
      rw [z2]
      clear hn
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, z0]
    refine ⟨?_, 2, 1, by norm_num, fun n hn => ?_⟩
    · apply Set.infinite_of_not_bddAbove
      rintro ⟨B, hB⟩
      have := hB (show B + 2 ∈ {n : ℕ | 2 ∣ a n} by
        rw [Set.mem_setOf_eq, dvd_iff, z _ (by omega)]; rfl)
      omega
    · rw [dvd_iff, dvd_iff, z _ (by omega), z _ (by omega)]
  · obtain ⟨T, hT, hper⟩ := periodic_odd p h2
    have hk : ∀ k, stepZ^[k * T] ((1, 0, 0, 0) : V p) = (1, 0, 0, 0) := by
      intro k
      induction k with
      | zero => rw [zero_mul]; rfl
      | succ k ih => rw [add_mul, one_mul, Function.iterate_add_apply, hper, ih]
    refine ⟨?_, 0, T, hT, fun n _ => ?_⟩
    · refine Set.infinite_of_injective_forall_mem (f := fun k => k * T) ?_ ?_
      · intro x y hxy; exact Nat.eq_of_mul_eq_mul_right hT hxy
      · intro k; rw [Set.mem_setOf_eq, dvd_iff, hk]
    · rw [dvd_iff, dvd_iff, Function.iterate_add_apply, hper]

end OMA.A377116proof

theorem OMA.solution : type_of% @OMA.S_oeis_a377116.main := OMA.A377116proof.a377116
