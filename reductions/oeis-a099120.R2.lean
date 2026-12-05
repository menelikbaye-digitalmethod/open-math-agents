import OMAStatements.S_oeis_a099120

-- Reduction oeis-a099120.R2 of A099120: Least m such that n = S(k) = S(k+m) for some k, where S is the Kempner function A002034.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a099120_R2

open OMA.S_oeis_a099120

-- One of the new prime-power divisors is a power of 2.
def H1 : Prop :=
  ∀ m p q x y : ℕ, 1 < m → p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m →
    (p = 2 ∨ q = 2) → 0 < x → 0 < y →
    let A := p ^ ((m - 1).factorial.factorization p + 1)
    let B := q ^ ((m - 1).factorial.factorization q + 1)
    A * x + 1 = B * y → ¬ x * y ∣ m.factorial / (A * B)

-- Both new prime-power divisors are odd.
def H2 : Prop :=
  ∀ m p q x y : ℕ, 1 < m → p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m →
    p ≠ 2 → q ≠ 2 → 0 < x → 0 < y →
    let A := p ^ ((m - 1).factorial.factorization p + 1)
    let B := q ^ ((m - 1).factorial.factorization q + 1)
    A * x + 1 = B * y → ¬ x * y ∣ m.factorial / (A * B)

lemma factorial_threshold {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hnow : k ∣ m.factorial) (hprev : ¬ k ∣ (m - 1).factorial) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ^ ((m - 1).factorial.factorization p + 1) ∣ k := by
  classical
  have he : ¬ ∀ p : ℕ, p.Prime → k.factorization p ≤ (m - 1).factorial.factorization p :=
    fun h => hprev ((Nat.factorization_prime_le_iff_dvd hk.ne' (Nat.factorial_ne_zero _)).mp h)
  push_neg at he
  obtain ⟨p, hp, hv⟩ := he
  have hsum : m.factorial = m * (m - 1).factorial := by
    have hm' : (m - 1) + 1 = m := by omega
    calc
      m.factorial = ((m - 1) + 1).factorial := congrArg Nat.factorial hm'.symm
      _ = m * (m - 1).factorial := by rw [Nat.factorial_succ, hm']
  have hle := (Nat.factorization_le_iff_dvd hk.ne' (Nat.factorial_ne_zero m)).mpr hnow p
  have hpm : p ∣ m := by
    by_contra hnd
    rw [hsum, Nat.factorization_mul hm.ne' (Nat.factorial_ne_zero _), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at hle
    omega
  exact ⟨p, hp, hpm, (hp.pow_dvd_iff_le_factorization hk.ne').mpr hv⟩

lemma kempner_factorial {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ kempner k ∧ k ∣ (kempner k).factorial := by
  change sInf {m : ℕ | 1 ≤ m ∧ k ∣ m.factorial} ∈ {m : ℕ | 1 ≤ m ∧ k ∣ m.factorial}
  exact Nat.sInf_mem ⟨k, hk, Nat.dvd_factorial (by omega) le_rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099120.main := by
  intro evenThreshold oddThreshold k hk heq
  let m := kempner k
  have hm : 1 ≤ m := (kempner_factorial hk).1
  have hd : k ∣ m.factorial := (kempner_factorial hk).2
  have hd' : k + 1 ∣ m.factorial := by
    rw [show m = kempner (k + 1) from heq]
    exact (kempner_factorial (by omega)).2
  have hm₂ : 1 < m := by
    by_contra! h
    have hm' : m = 1 := by omega
    rw [hm', Nat.factorial_one] at hd'
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hd'
    omega
  have no_previous {a : ℕ} (ha : kempner a = m) : ¬ a ∣ (m - 1).factorial := by
    intro h
    have hmem : m - 1 ∈ {r : ℕ | 1 ≤ r ∧ a ∣ r.factorial} := ⟨by omega, h⟩
    have hle : kempner a ≤ m - 1 := Nat.sInf_le hmem
    rw [ha] at hle
    omega
  obtain ⟨p, hp, hpm, hpK⟩ := factorial_threshold (by omega) hm hd (no_previous rfl)
  obtain ⟨q, hq, hqm, hqK⟩ := factorial_threshold (by omega) hm hd' (no_previous heq.symm)
  have hcop : k.Coprime (k + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
  have hpq : p ≠ q := by
    intro he
    subst q
    have hpk := (dvd_pow_self p (by omega)).trans hpK
    have hpk' := (dvd_pow_self p (by omega)).trans hqK
    exact hp.not_dvd_one ((Nat.dvd_add_right hpk).mp hpk')
  let A := p ^ ((m - 1).factorial.factorization p + 1)
  let B := q ^ ((m - 1).factorial.factorization q + 1)
  obtain ⟨x, hx⟩ : A ∣ k := hpK
  obtain ⟨y, hy⟩ : B ∣ k + 1 := hqK
  have hxpos : 0 < x := by
    by_contra! h
    have : x = 0 := by omega
    simp [this] at hx
    omega
  have hypos : 0 < y := by
    by_contra! h
    have : y = 0 := by omega
    simp [this] at hy
  have hline : A * x + 1 = B * y := by rw [← hx, ← hy]
  have hprod : (A * B) * (x * y) ∣ m.factorial := by
    calc
      (A * B) * (x * y) = k * (k + 1) := by rw [hy, hx]; ring
      _ ∣ m.factorial := hcop.mul_dvd_of_dvd_of_dvd hd hd'
  have hcofactor : x * y ∣ m.factorial / (A * B) :=
    (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right (A * B) (x * y)).trans hprod)).mpr hprod
  by_cases htwo : p = 2 ∨ q = 2
  · exact evenThreshold m p q x y hm₂ hp hq hpq hpm hqm htwo hxpos hypos hline hcofactor
  · exact oddThreshold m p q x y hm₂ hp hq hpq hpm hqm
      (fun h => htwo (Or.inl h)) (fun h => htwo (Or.inr h)) hxpos hypos hline hcofactor

end OMA.R_oeis_a099120_R2
