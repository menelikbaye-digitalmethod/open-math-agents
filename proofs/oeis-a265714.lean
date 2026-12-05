import OMAStatements.S_oeis_a265714
import Mathlib

/-!
# OEIS A265714: the least k with floor(sum_{d|k} 1/sigma(d)) = n is the least k with sum_{d|k} 1/sigma(d) >= n

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. g is multiplicative with g(p^e) = sum_{i<=e} 1/sigma(p^i). Key bound: for k > 1 with largest prime
factor p, write k = m*p^e with p not dividing m; then g(k) - g(k/p) = g(m)/sigma(p^e), and g(m) <=
prod_{q | m} q/(q-1) <= prod_{i=2..p-1} i/(i-1) = p - 1 because every prime factor q of m is less
than p and g(q^a) <= sum_i q^(-i) < q/(q-1); as sigma(p^e) >= p + 1 this gives 0 < g(k) - g(k/p) <
1. Now let k be least with g(k) >= n. If n = 1 then k = 1 and g(1) = 1. Otherwise k > 1 and g(k/p) <
n by minimality, so n <= g(k) < n + 1 and floor(g(k)) = n; every smaller number has g < n, so k is
also least with floor(g) = n. Conversely if k is least with floor(g(k)) = n then g(k) >= n, the
least k' with g(k') >= n satisfies k' <= k and floor(g(k')) = n by the first part, so k' = k.
-/

open OMA.S_oeis_a265714

namespace OMA.A265714Proof

def f : ArithmeticFunction ℚ :=
  ⟨fun d => 1 / (ArithmeticFunction.sigma 1 d : ℚ), by simp⟩

lemma f_mult : f.IsMultiplicative := by
  constructor
  · simp [f]
  · intro a b hab
    change 1 / (ArithmeticFunction.sigma 1 (a * b) : ℚ) =
      (1 / (ArithmeticFunction.sigma 1 a : ℚ)) *
        (1 / (ArithmeticFunction.sigma 1 b : ℚ))
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab]
    simp [Nat.cast_mul, mul_comm]

lemma g_eq (k : ℕ) :
    g k = ((ArithmeticFunction.zeta : ArithmeticFunction ℚ) * f) k := by
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  simp [g, f, ArithmeticFunction.sigma_one_apply]

lemma g_mul {a b : ℕ} (h : a.Coprime b) : g (a * b) = g a * g b := by
  simp only [g_eq]
  exact (ArithmeticFunction.isMultiplicative_zeta.natCast.mul f_mult).map_mul_of_coprime h

lemma g_one : g 1 = 1 := by simp [g]

lemma g_nonneg (k : ℕ) : 0 ≤ g k := by
  unfold g
  positivity

lemma sigma_ge (k : ℕ) (hk : 0 < k) :
    (k : ℚ) ≤ (ArithmeticFunction.sigma 1 k : ℚ) := by
  exact_mod_cast (show k ≤ ArithmeticFunction.sigma 1 k from by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le i) (Nat.mem_divisors_self k hk.ne'))

lemma g_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    g (p ^ a) = ∑ i ∈ Finset.range (a + 1), 1 / (ArithmeticFunction.sigma 1 (p ^ i) : ℚ) := by
  simp only [g, ← ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow hp]
  simp

lemma g_prime_step {p : ℕ} (hp : p.Prime) (a : ℕ) :
    g (p ^ (a + 1)) = g (p ^ a) + 1 / (ArithmeticFunction.sigma 1 (p ^ (a + 1)) : ℚ) := by
  rw [g_prime_pow hp, g_prime_pow hp, Finset.sum_range_succ]

lemma g_prime_bound {p : ℕ} (hp : p.Prime) (a : ℕ) :
    g (p ^ a) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℚ) < p := by positivity
  have hi : (1 / (p : ℚ)) < 1 := (div_lt_one hp0).2 hp1
  calc
    g (p ^ a) ≤ ∑ i ∈ Finset.range (a + 1), (1 / (p : ℚ)) ^ i := by
      rw [g_prime_pow hp]
      apply Finset.sum_le_sum
      intro i _
      rw [one_div_pow, ← Nat.cast_pow]
      exact one_div_le_one_div_of_le (by exact_mod_cast pow_pos hp.pos i)
        (sigma_ge _ (pow_pos hp.pos i))
    _ ≤ 1 / (1 - 1 / (p : ℚ)) := by
      simpa using (geom_sum_Ico_le_of_lt_one (m := 0) (n := a + 1)
        (le_of_lt (one_div_pos.mpr hp0)) hi)
    _ = (p : ℚ) / ((p : ℚ) - 1) := by field_simp

lemma smooth_bound (b : ℕ) : ∀ m : ℕ, 0 < m →
    (∀ q : ℕ, q.Prime → q ∣ m → q ≤ b + 1) → g m ≤ (b + 1 : ℕ) := by
  induction b with
  | zero =>
    intro m hm hs
    have hm1 : m = 1 := by
      by_contra hn
      obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hn
      have := hs q hq hqm
      have := hq.two_le
      omega
    simp [hm1, g_one]
  | succ b ih =>
    intro m hm hs
    by_cases hp : Nat.Prime (b + 2)
    · let c := m / (b + 2) ^ m.factorization (b + 2)
      have hc : 0 < c := Nat.ordCompl_pos _ hm.ne'
      have hcp : ¬ (b + 2) ∣ c := Nat.not_dvd_ordCompl hp hm.ne'
      have hcb : g c ≤ (b + 1 : ℕ) := by
        apply ih c hc
        intro q hq hqc
        have hqm : q ∣ m := dvd_trans hqc (Nat.ordCompl_dvd m (b + 2))
        have hle := hs q hq hqm
        have hne : q ≠ b + 2 := by intro h; subst q; exact hcp hqc
        omega
      have hdecomp : (b + 2) ^ m.factorization (b + 2) * c = m :=
        Nat.ordProj_mul_ordCompl_eq_self m (b + 2)
      have hcop : ((b + 2) ^ m.factorization (b + 2)).Coprime c :=
        (Nat.coprime_ordCompl hp hm.ne').pow_left _
      calc
        g m = g ((b + 2) ^ m.factorization (b + 2)) * g c := by
          conv_lhs => rw [← hdecomp]
          exact g_mul hcop
        _ ≤ ((b + 2 : ℕ) : ℚ) / (((b + 2 : ℕ) : ℚ) - 1) * (b + 1 : ℕ) :=
          mul_le_mul (g_prime_bound hp _) hcb (g_nonneg c)
            (div_nonneg (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℚ) b]))
        _ = (b.succ + 1 : ℕ) := by
          push_cast
          have hb0 : (b : ℚ) + 1 ≠ 0 := by positivity
          rw [show (b : ℚ) + 2 - 1 = (b : ℚ) + 1 by ring, div_mul_cancel₀ _ hb0]
          ring
    · have hh : g m ≤ (b + 1 : ℕ) := by
        apply ih m hm
        intro q hq hqm
        have hle := hs q hq hqm
        have hne : q ≠ b + 2 := by intro h; subst q; exact hp hq
        omega
      exact hh.trans (by exact_mod_cast Nat.le_succ (b + 1))

lemma g_mul_prime_step {p m : ℕ} (hp : p.Prime) (hcop : p.Coprime m) (a : ℕ) :
    g (p ^ (a + 1) * m) =
      g (p ^ a * m) + g m / (ArithmeticFunction.sigma 1 (p ^ (a + 1)) : ℚ) := by
  rw [g_mul (hcop.pow_left (a + 1)), g_mul (hcop.pow_left a), g_prime_step hp]
  ring

lemma exists_smaller (k : ℕ) (hk : 1 < k) :
    ∃ j : ℕ, 0 < j ∧ j < k ∧ g k < g j + 1 := by
  have hk0 : k ≠ 0 := by omega
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hne : k.primeFactors.Nonempty := ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqk, hk0⟩⟩
  obtain ⟨p, hp_mem, hmax'⟩ := Finset.exists_max_image k.primeFactors id hne
  obtain ⟨hp, hpk, _⟩ := Nat.mem_primeFactors.mp hp_mem
  have hmax : ∀ q : ℕ, q.Prime → q ∣ k → q ≤ p := by
    intro q hq hqk
    exact hmax' q (Nat.mem_primeFactors.mpr ⟨hq, hqk, hk0⟩)
  have he := hp.factorization_pos_of_dvd hk0 hpk
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let m := k / p ^ k.factorization p
  have hm : 0 < m := Nat.ordCompl_pos _ hk0
  have hcop : p.Coprime m := Nat.coprime_ordCompl hp hk0
  have hnot : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hk0
  have hdecomp : p ^ (a + 1) * m = k := by
    simpa only [m, ha] using Nat.ordProj_mul_ordCompl_eq_self k p
  have hmb : g m ≤ (p - 2 + 1 : ℕ) := by
    apply smooth_bound (p - 2) m hm
    intro q hq hqm
    have hqk := dvd_trans hqm (Nat.ordCompl_dvd k p)
    have hqp := hmax q hq hqk
    have hne : q ≠ p := by intro h; subst q; exact hnot hqm
    have := hp.two_le
    omega
  have hmp : g m < (p : ℚ) := hmb.trans_lt (by
    exact_mod_cast (show p - 2 + 1 < p by have := hp.two_le; omega))
  have hps : (p : ℚ) ≤ (ArithmeticFunction.sigma 1 (p ^ (a + 1)) : ℚ) := by
    apply le_trans _ (sigma_ge _ (pow_pos hp.pos _))
    exact_mod_cast (show p ≤ p ^ (a + 1) by
      simpa only [pow_succ] using Nat.le_mul_of_pos_left p (pow_pos hp.pos a))
  have hsig : (0 : ℚ) < (ArithmeticFunction.sigma 1 (p ^ (a + 1)) : ℚ) :=
    lt_of_lt_of_le (by exact_mod_cast hp.pos) hps
  have hsmall : g m / (ArithmeticFunction.sigma 1 (p ^ (a + 1)) : ℚ) < 1 :=
    (div_lt_one hsig).mpr (hmp.trans_le hps)
  refine ⟨p ^ a * m, Nat.mul_pos (pow_pos hp.pos _) hm, ?_, ?_⟩
  · rw [← hdecomp]
    apply Nat.mul_lt_mul_of_pos_right _ hm
    rw [pow_succ]
    nlinarith [pow_pos hp.pos a, hp.two_le]
  · have heq := g_mul_prime_step hp hcop a
    rw [hdecomp] at heq
    linarith only [heq, hsmall]

lemma least_threshold_floor (n : ℕ) (hn : 1 ≤ n) (k : ℕ)
    (hk : IsLeast {k : ℕ | 0 < k ∧ (n : ℚ) ≤ g k} k) :
    ⌊g k⌋ = (n : ℤ) := by
  have hkpos : 0 < k := hk.1.1
  have hng : (n : ℚ) ≤ g k := hk.1.2
  by_cases hn1 : n = 1
  · have hk1 : k ≤ 1 := hk.2 (show 0 < 1 ∧ (n : ℚ) ≤ g 1 by simp [hn1, g_one])
    have hkeq : k = 1 := by omega
    simp [hkeq, g_one, hn1]
  · have hkgt : 1 < k := by
      by_contra h
      have hkeq : k = 1 := by omega
      rw [hkeq, g_one] at hng
      have : n ≤ 1 := by exact_mod_cast hng
      omega
    obtain ⟨j, hjpos, hjlt, hjg⟩ := exists_smaller k hkgt
    have hjn : g j < (n : ℚ) := by
      by_contra h
      exact (not_le_of_gt hjlt) (hk.2 ⟨hjpos, le_of_not_gt h⟩)
    apply Int.floor_eq_iff.mpr
    constructor
    · exact_mod_cast hng
    · push_cast
      linarith

lemma threshold_to_floor (n : ℕ) (hn : 1 ≤ n) (k : ℕ)
    (hk : IsLeast {k : ℕ | 0 < k ∧ (n : ℚ) ≤ g k} k) :
    IsLeast {k : ℕ | 0 < k ∧ ⌊g k⌋ = (n : ℤ)} k := by
  refine ⟨⟨hk.1.1, least_threshold_floor n hn k hk⟩, ?_⟩
  intro j hj
  apply hk.2
  refine ⟨hj.1, ?_⟩
  have h := (Int.floor_eq_iff.mp hj.2).1
  exact_mod_cast h

end OMA.A265714Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a265714.main := by
  intro n hn k
  constructor
  · intro hk
    let s : Set ℕ := {j : ℕ | 0 < j ∧ (n : ℚ) ≤ g j}
    have hkin : k ∈ s := by
      refine ⟨hk.1.1, ?_⟩
      have h := (Int.floor_eq_iff.mp hk.1.2).1
      exact_mod_cast h
    have hleast : IsLeast s (sInf s) :=
      ⟨Nat.sInf_mem ⟨k, hkin⟩, fun _ hj => Nat.sInf_le hj⟩
    have hf := OMA.A265714Proof.threshold_to_floor n hn (sInf s) hleast
    have heq : k = sInf s := le_antisymm (hk.2 hf.1) (hleast.2 hkin)
    rw [heq]
    exact hleast
  · exact OMA.A265714Proof.threshold_to_floor n hn k

