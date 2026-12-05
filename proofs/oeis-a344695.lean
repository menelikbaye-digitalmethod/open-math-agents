import OMAStatements.S_oeis_a344695
import Mathlib

/-!
# OEIS A344695: a prime occurs as gcd(sigma(n), psi(n)) iff it is odd

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. sigma and psi are multiplicative with sigma(r^e) = 1 + r + ... + r^e and psi(r^e) = r^(e-1)(r+1).
(1) The value 2 is impossible: if the gcd is even then sigma(n) is even, so some odd prime r divides
n to an odd power e; then r+1 divides 1 + r + ... + r^e and also psi(n), so r+1 >= 4 divides the
gcd. (2) Every odd prime p occurs. Put S = p^2+p+1 and M = p(p+1)S, take a prime q = 1 mod M (primes
congruent to 1 modulo M exist), and n = p^2 q^(p-1). Then sigma(n) = S*T with T = 1 + q + ... +
q^(p-1), and psi(n) = p(p+1) q^(p-2) (q+1). S is coprime to p, p+1, q and q+1 (S = 1 mod p and mod
p+1, q > S, and q+1 = 2 mod S with S odd). T = 0 mod p, T = p = -1 mod p+1, T = 1 mod q, and T = 1
mod q+1 (alternating sum of an odd number of terms); and p is coprime to p+1, q, q+1. Hence the gcd
is exactly p.
-/

open OMA.S_oeis_a344695

namespace OMA.A344695Proof

def sf : ArithmeticFunction ℕ :=
  ⟨fun n => if Squarefree n then 1 else 0, by simp⟩

lemma sf_mult : sf.IsMultiplicative := by
  constructor
  · simp [sf]
  · intro m n h
    simp only [sf, ArithmeticFunction.coe_mk, Nat.squarefree_mul h]
    split_ifs <;> simp_all

lemma psi_eq (n : ℕ) : psi n = (sf * ArithmeticFunction.id) n := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun x y => sf x * ArithmeticFunction.id y)]
  simp [psi, sf, Finset.sum_filter, ArithmeticFunction.id_apply]

lemma psi_mul {m n : ℕ} (h : m.Coprime n) : psi (m * n) = psi m * psi n := by
  simpa only [psi_eq] using
    (sf_mult.mul ArithmeticFunction.isMultiplicative_id).map_mul_of_coprime h

lemma sigma_mul {m n : ℕ} (h : m.Coprime n) : sigma (m * n) = sigma m * sigma n := by
  simpa only [sigma, ← ArithmeticFunction.sigma_one_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

def G (r k : ℕ) : ℕ := ∑ i ∈ Finset.range k, r ^ i

lemma sigma_pow {r e : ℕ} (hr : r.Prime) : sigma (r ^ e) = G r (e + 1) := by
  exact Nat.sum_divisors_prime_pow hr

lemma psi_pow {r e : ℕ} (hr : r.Prime) (he : 0 < e) :
    psi (r ^ e) = r ^ (e - 1) * (r + 1) := by
  have hf : (r ^ e).divisors.filter Squarefree = {1, r} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors_prime_pow hr,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, hs⟩
      by_cases h : k = 0
      · simp [h]
      · right
        rw [(Nat.squarefree_pow_iff hr.ne_one h).mp hs |>.2, pow_one]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, Nat.zero_le _, by simp⟩, by simp⟩
      · exact ⟨⟨1, he, by simp⟩, hr.squarefree⟩
  rw [psi, hf]
  rw [Finset.sum_pair (Ne.symm hr.ne_one), Nat.div_one]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  simp [pow_succ, hr.pos]
  ring

lemma G_zero (r : ℕ) : G r 0 = 0 := by simp [G]

lemma G_one (r : ℕ) : G r 1 = 1 := by simp [G]

lemma G_succ (r k : ℕ) : G r (k + 1) = G r k + r ^ k := by
  exact Finset.sum_range_succ _ _

lemma G_step (r k : ℕ) : G r (k + 2) = G r k + r ^ k * (r + 1) := by
  rw [G_succ, G_succ, pow_succ]
  ring

lemma G_mod_one {r m : ℕ} (h : r ≡ 1 [MOD m]) (k : ℕ) : G r k ≡ k [MOD m] := by
  have := Nat.ModEq.sum (s := Finset.range k) (fun i _ => h.pow i)
  simpa [G] using this

lemma G_mod_base (r k : ℕ) : G r (k + 1) ≡ 1 [MOD r] := by
  have h : G r (k + 1) = r * G r k + 1 := by
    simp only [G, Finset.sum_range_succ', pow_succ', pow_zero, Finset.mul_sum]
  rw [h]
  simp [Nat.ModEq]

lemma G_mod_even (r k : ℕ) : G r (2 * k) ≡ 0 [MOD r + 1] := by
  induction k with
  | zero => simp [G, Nat.ModEq]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, G_step]
    simpa using ih.add ((dvd_mul_left (r + 1) (r ^ (2 * k))).modEq_zero_nat)

lemma G_mod_odd (r k : ℕ) : G r (2 * k + 1) ≡ 1 [MOD r + 1] := by
  induction k with
  | zero => simp [G, Nat.ModEq]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, G_step]
    simpa using ih.add ((dvd_mul_left (r + 1) (r ^ (2 * k + 1))).modEq_zero_nat)

lemma common_factor (n : ℕ) :
    n ≠ 0 → 2 ∣ sigma n → ∃ d, 2 < d ∧ d ∣ sigma n ∧ d ∣ psi n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow r e hr he =>
    intro _ hs
    rw [sigma_pow hr] at hs
    have hr2 : r ≠ 2 := by
      intro h
      subst r
      have hh := (G_mod_base 2 e).dvd_iff (dvd_refl 2)
      norm_num at hh
      have hz := Nat.mod_eq_zero_of_dvd hs
      omega
    have hodd := hr.odd_of_ne_two hr2
    have hm : r ≡ 1 [MOD 2] := by
      obtain ⟨k, hk⟩ := hodd
      simp [hk, Nat.ModEq]
    have heven := (G_mod_one hm (e + 1)).dvd_iff (dvd_refl 2)
    have hemod : (e + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd (heven.mp hs)
    have hek : e = 2 * (e / 2) + 1 := by omega
    refine ⟨r + 1, by have := hr.two_le; omega, ?_, ?_⟩
    · rw [sigma_pow hr, hek]
      simpa [show 2 * (e / 2) + 1 + 1 = 2 * (e / 2 + 1) by omega] using
        (G_mod_even r (e / 2 + 1)).dvd_iff (dvd_refl (r + 1)) |>.mpr (dvd_zero _)
    · rw [psi_pow hr he]
      exact dvd_mul_left _ _
  | zero => simp
  | one => simp [sigma]
  | coprime m n hm hn h im ih =>
    intro _ hs
    rw [sigma_mul h] at hs
    rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp hs with hs | hs
    · obtain ⟨d, hd, hds, hdp⟩ := im (by omega) hs
      refine ⟨d, hd, ?_, ?_⟩
      · rw [sigma_mul h]; exact dvd_mul_of_dvd_left hds _
      · rw [psi_mul h]; exact dvd_mul_of_dvd_left hdp _
    · obtain ⟨d, hd, hds, hdp⟩ := ih (by omega) hs
      refine ⟨d, hd, ?_, ?_⟩
      · rw [sigma_mul h]; exact dvd_mul_of_dvd_right hds _
      · rw [psi_mul h]; exact dvd_mul_of_dvd_right hdp _

lemma a_ne_two {n : ℕ} (hn : n ≠ 0) : a n ≠ 2 := by
  intro h
  have hs : 2 ∣ sigma n := h ▸ Nat.gcd_dvd_left (sigma n) (psi n)
  obtain ⟨d, hd, hs, hp⟩ := common_factor n hn hs
  have hh : d ∣ a n := Nat.dvd_gcd hs hp
  rw [h] at hh
  have := Nat.le_of_dvd (by decide : 0 < 2) hh
  omega


lemma coprime_of_congr {x y m : ℕ} (h : x ≡ y [MOD m]) (hc : y.Coprime m) :
    x.Coprime m := by
  change Nat.gcd x m = 1
  rw [h.gcd_eq]
  exact hc

def S (p : ℕ) : ℕ := p ^ 2 + p + 1

lemma S_coprime_p (p : ℕ) : (S p).Coprime p := by
  apply coprime_of_congr (y := 1)
  · simp [S, Nat.ModEq, Nat.add_mod, Nat.pow_mod]
  · exact Nat.coprime_one_left _

lemma S_coprime_succ (p : ℕ) : (S p).Coprime (p + 1) := by
  have h : S p = p * (p + 1) + 1 := by unfold S; ring
  apply coprime_of_congr (y := 1)
  · simp [h, Nat.ModEq]
  · exact Nat.coprime_one_left _

lemma S_mod_two (p : ℕ) : S p ≡ 1 [MOD 2] := by
  rcases Nat.mod_two_eq_zero_or_one p with h | h <;>
    simp [S, Nat.ModEq, Nat.add_mod, Nat.pow_mod, h]

lemma exists_value {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ n : ℕ, 1 ≤ n ∧ a n = p := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let M := p * (p + 1) * S p
  have hM : M ≠ 0 := by dsimp [M, S]; have := hp.pos; positivity
  obtain ⟨q, hq, _, hcon⟩ := Nat.exists_prime_gt_modEq_one M hM
  have hqp : q ≡ 1 [MOD p] :=
    hcon.of_dvd ⟨(p + 1) * S p, by dsimp [M]; ring⟩
  have hqp1 : q ≡ 1 [MOD p + 1] :=
    hcon.of_dvd ⟨p * S p, by dsimp [M]; ring⟩
  have hqS : q ≡ 1 [MOD S p] :=
    hcon.of_dvd ⟨p * (p + 1), by dsimp [M]; ring⟩
  have hpq : p.Coprime q := (coprime_of_congr hqp (Nat.coprime_one_left _)).symm
  have hSq : (S p).Coprime q := (coprime_of_congr hqS (Nat.coprime_one_left _)).symm
  have hSq1 : (S p).Coprime (q + 1) := by
    apply Nat.Coprime.symm
    apply coprime_of_congr (y := 2)
    · simpa using hqS.add_right 1
    · exact (coprime_of_congr (S_mod_two p) (Nat.coprime_one_left _)).symm
  have hS : (S p).Coprime (p * (p + 1) * q ^ (p - 2) * (q + 1)) :=
    (((S_coprime_p p).mul_right (S_coprime_succ p)).mul_right
      (hSq.pow_right (p - 2))).mul_right hSq1
  have hTp : p ∣ G q p := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (G_mod_one hqp p).trans (by simp [Nat.ModEq])
  have hTp1 : (G q p).Coprime (p + 1) :=
    coprime_of_congr (G_mod_one hqp1 p) (by simp)
  have hTq : (G q p).Coprime q := by
    have h := G_mod_base q (p - 1)
    rw [Nat.sub_add_cancel hp.one_le] at h
    exact coprime_of_congr h (Nat.coprime_one_left _)
  have hTq1 : (G q p).Coprime (q + 1) := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hpk : p = 2 * k + 1 := by omega
    rw [hpk]
    exact coprime_of_congr (G_mod_odd q k) (Nat.coprime_one_left _)
  let R := (p + 1) * q ^ (p - 2) * (q + 1)
  have hTR : (G q p).Coprime R :=
    (hTp1.mul_right (hTq.pow_right (p - 2))).mul_right hTq1
  have hsigma : sigma (p ^ 2 * q ^ (p - 1)) = S p * G q p := by
    rw [sigma_mul (hpq.pow 2 (p - 1)), sigma_pow hp, sigma_pow hq,
      Nat.sub_add_cancel hp.one_le]
    congr 1
    norm_num [G, S, Finset.sum_range_succ]
    ring
  have hpsi : psi (p ^ 2 * q ^ (p - 1)) = p * (p + 1) * q ^ (p - 2) * (q + 1) := by
    rw [psi_mul (hpq.pow 2 (p - 1)), psi_pow hp (by decide), psi_pow hq (by omega)]
    norm_num [Nat.sub_sub]
    ring
  refine ⟨p ^ 2 * q ^ (p - 1),
    Nat.succ_le_of_lt (mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)), ?_⟩
  rw [a, hsigma, hpsi, hS.gcd_mul_left_cancel]
  have hrearr : p * (p + 1) * q ^ (p - 2) * (q + 1) = p * R := by dsimp [R]; ring
  rw [hrearr, hTR.symm.gcd_mul_right_cancel_right, Nat.gcd_eq_right hTp]

end OMA.A344695Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a344695.main := by
  intro p hp
  constructor
  · rintro ⟨n, hn, ha⟩ rfl
    exact OMA.A344695Proof.a_ne_two (by omega) ha
  · exact OMA.A344695Proof.exists_value hp

