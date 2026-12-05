import OMAStatements.S_oeis_a072989
import Mathlib

namespace OMA.S_oeis_a072989

lemma pow_modEq_one_iff (k x : ℕ) :
    x ^ (5 * 2 ^ (k + 2)) ≡ 1 [MOD 5 * 2 ^ (k + 2)] ↔ Nat.Coprime (5 * 2 ^ (k + 2)) x := by
  constructor
  · intro h
    have hg := h.gcd_eq
    rw [Nat.gcd_one_left] at hg
    have hc : Nat.Coprime (x ^ (5 * 2 ^ (k + 2))) (5 * 2 ^ (k + 2)) := hg
    have hpos : 5 * 2 ^ (k + 2) ≠ 0 := by positivity
    exact ((Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hpos) x _).1 hc).symm
  · intro h
    have h5 : Nat.Coprime x 5 := (Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) h).symm
    have h2 : Nat.Coprime x (2 ^ (k + 2)) :=
      (Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) h).symm
    have e5 : x ^ 4 ≡ 1 [MOD 5] := by
      have := Nat.ModEq.pow_totient h5
      rwa [Nat.totient_prime (by norm_num : Nat.Prime 5)] at this
    have e2 : x ^ (2 ^ (k + 1)) ≡ 1 [MOD 2 ^ (k + 2)] := by
      have := Nat.ModEq.pow_totient h2
      rwa [Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < k + 2),
        show k + 2 - 1 = k + 1 by omega, show 2 - 1 = 1 by norm_num, mul_one] at this
    have a5 : x ^ (5 * 2 ^ (k + 2)) ≡ 1 [MOD 5] := by
      have := e5.pow (5 * 2 ^ k)
      rw [← pow_mul, one_pow] at this
      rwa [show 5 * 2 ^ (k + 2) = 4 * (5 * 2 ^ k) by ring]
    have a2 : x ^ (5 * 2 ^ (k + 2)) ≡ 1 [MOD 2 ^ (k + 2)] := by
      have := e2.pow 10
      rw [← pow_mul, one_pow] at this
      rwa [show 5 * 2 ^ (k + 2) = 2 ^ (k + 1) * 10 by ring]
    have hcop : Nat.Coprime 5 (2 ^ (k + 2)) := Nat.Coprime.pow_right _ (by norm_num)
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨a5, a2⟩

lemma sols_eq (k : ℕ) : sols (5 * 2 ^ (k + 2)) = 2 ^ (k + 3) := by
  unfold sols
  have h1 : (Finset.Icc 1 (5 * 2 ^ (k + 2))).filter (fun x => x ^ (5 * 2 ^ (k + 2)) ≡ 1 [MOD 5 * 2 ^ (k + 2)])
      = (Finset.Ico 1 (1 + 5 * 2 ^ (k + 2))).filter (fun x => Nat.Coprime (5 * 2 ^ (k + 2)) x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, pow_modEq_one_iff]
    omega
  rw [h1, Nat.filter_coprime_Ico_eq_totient]
  rw [Nat.totient_mul (Nat.Coprime.pow_right _ (by norm_num)),
    Nat.totient_prime (by norm_num : Nat.Prime 5),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < k + 2)]
  rw [show k + 2 - 1 = k + 1 by omega]
  ring

lemma gcd_eq (k : ℕ) : Nat.gcd (5 * 2 ^ (k + 2)) (Nat.totient (5 * 2 ^ (k + 2))) = 2 ^ (k + 2) := by
  rw [Nat.totient_mul (Nat.Coprime.pow_right _ (by norm_num)),
    Nat.totient_prime (by norm_num : Nat.Prime 5),
    Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < k + 2)]
  rw [show k + 2 - 1 = k + 1 by omega]
  have e : (5 - 1) * (2 ^ (k + 1) * (2 - 1)) = 2 * 2 ^ (k + 2) := by ring
  rw [e]
  have hc : Nat.Coprime 5 2 := by norm_num
  calc Nat.gcd (5 * 2 ^ (k + 2)) (2 * 2 ^ (k + 2)) = Nat.gcd 5 2 * 2 ^ (k + 2) := Nat.gcd_mul_right _ _ _
    _ = 2 ^ (k + 2) := by rw [hc.gcd_eq_one, one_mul]

lemma inSeq_family (k : ℕ) : InSeq (5 * 2 ^ (k + 2)) := by
  refine ⟨by positivity, ?_⟩
  rw [sols_eq, gcd_eq]
  intro h
  have : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
  have hpos : 0 < 2 ^ (k + 2) := by positivity
  omega

lemma inSeq_infinite : (setOf InSeq).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 5 * 2 ^ (k + 2)) ?_ inSeq_family
  intro i j hij
  have h : 2 ^ (i + 2) = 2 ^ (j + 2) := by simpa using hij
  have := Nat.pow_right_injective (le_refl 2) h
  omega

lemma le_a (n : ℕ) : n - 1 ≤ a n :=
  (Nat.nth_strictMono inSeq_infinite).le_apply

end OMA.S_oeis_a072989

open OMA.S_oeis_a072989 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072989.main) := by
  intro h
  have hev := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have h2 := hN (max N 2) (le_max_left _ _)
  have hn : 2 ≤ max N 2 := le_max_right _ _
  generalize max N 2 = n at h2 hn
  have h1 := le_a n
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_lt_iff₀ hpos] at h2
  have h3 : (2 : ℝ) * a n < n := by linarith
  have h4 : 2 * a n < n := by exact_mod_cast h3
  omega
