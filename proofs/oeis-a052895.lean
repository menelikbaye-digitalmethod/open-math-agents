import OMAStatements.S_oeis_a052895
import Mathlib
open OMA.S_oeis_a052895 Nat Finset

lemma P : ∀ n k d, k ≤ n → φ k ∣ d → ∀ a, a ^ (n + d) ≡ a ^ n [MOD k]
  | 0, _, _, _, _, _ => by simp_all
  | n + 1, k, _, _, ⟨t, rfl⟩, a => by
    by_cases h : a.Coprime k
    simpa [pow_add, pow_mul] using ((ModEq.pow_totient h).pow t).mul_left _
    obtain ⟨p, q, ⟨b, e⟩, c, rfl⟩ := Prime.not_coprime_iff_dvd.1 h
    have := ((P n c _ (by nlinarith [q.two_le])
      ((totient_dvd_of_dvd ⟨p, mul_comm ..⟩).mul_right t) a).mul_left b).mul_left' p
    grind

lemma Q k : ∀ n j, stirling2 n j * j ! =
    ∑ i ∈ range (j + 1), (-1 : ZMod k) ^ (i + j) * choose j i * i ^ n
  | n, 0 => by cases n <;> simp!
  | 0, j + 1 => by simpa! using sub_pow (1 : ZMod k) 1 (j + 1)
  | n + 1, j + 1 => by
    have g := Q k n (j + 1)
    simp! at *
    rw [add_mul, mul_assoc, g, mul_left_comm, Q]
    simp [sum_range_succ _ (j + 1), mul_add, mul_sum]
    rw [add_right_comm, ← sum_add_distrib]
    congr! 2 with i
    have := congr(($(choose_mul_succ_eq j i) : ZMod k))
    simp_all [le_of_lt]
    grind
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a052895.main := fun k u => ⟨k, fun n v => by
  have := P n k _ v dvd_rfl
  simp_all [← ZMod.natCast_eq_natCast_iff, a, Q]
  apply eventually_constant_sum
  intro j _
  cases @dvd_factorial k j u (by lia)
  simp_all [← Q]
  lia⟩
