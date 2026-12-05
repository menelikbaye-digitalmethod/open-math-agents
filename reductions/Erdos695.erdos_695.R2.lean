import FormalConjectures.ErdosProblems.«695»

/-! Growth of arbitrary prime chains from stretches of the largest-prime-factor descent. -/

namespace OMA.R_Erdos695_erdos_695_R2

open Filter

-- A uniform exponential bound for the length of a deterministic largest-factor stretch.
def H1 : Prop := ∀ B : ℕ, ∃ C : ℕ, 1 ≤ C ∧ ∀ (g : ℕ → ℕ) (j : ℕ), (g j).Prime →
    (∀ t < j, IsGreatest {r : ℕ | r.Prime ∧ r ∣ g (t + 1) - 1} (g t)) →
    B ^ j ≤ C * g j

-- Combine short-growth stretches across the places where the sequence at least squares.
def H2 : Prop := ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∀ q : ℕ → ℕ, Monotone q →
    B * C ≤ q 0 → ∀ n : ℕ, (∀ i j : ℕ, i + j ≤ n →
      (∀ t < j, q (i + t + 1) < (q (i + t)) ^ 2) → B ^ j ≤ C * q (i + j)) →
    B ^ n ≤ (q n) ^ 3

lemma prime_factor_bound {q n : ℕ} (hq : q.Prime) (hn : 0 < n)
    (hqn : q ∣ n) (hsize : n < q^2) :
    ∀ r : ℕ, r.Prime → r ∣ n → r ≤ q := by
  intro r hr hrn
  by_contra! h
  have hcop := (Nat.coprime_primes hq hr).mpr h.ne
  have hprod := Nat.le_of_dvd hn (hcop.mul_dvd_of_dvd_of_dvd hqn hrn)
  exact (not_le_of_gt hsize) (le_trans (by simpa [sq] using Nat.mul_le_mul_left q h.le) hprod)

lemma short_step_prime_factor_bound {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime)
    (hm : p' % p = 1) (hsize : p' < p^2) :
    p ∣ p'-1 ∧ ∀ r : ℕ, r.Prime → r ∣ p'-1 → r ≤ p := by
  have hd : p ∣ p'-1 := by
    apply (Nat.modEq_iff_dvd' hp'.one_lt.le).mp
    change 1 % p = p' % p
    rw [Nat.mod_eq_of_lt hp.one_lt, hm]
  exact ⟨hd, prime_factor_bound hp (by have := hp'.one_lt; omega) hd (by omega)⟩

lemma root_growth_of_powers (q : ℕ → ℕ)
    (h : ∀ A : ℕ, ∀ᶠ k : ℕ in atTop, A ^ k ≤ q k) :
    Tendsto (fun k : ℕ => (q k : ℝ) ^ (1 / k : ℝ)) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  obtain ⟨A, hA⟩ := exists_nat_ge B
  filter_upwards [h A, eventually_gt_atTop (0 : ℕ)] with k hk hkpos
  calc
    B ≤ (A : ℝ) := hA
    _ = ((A : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
      rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hkpos.ne']
    _ ≤ (q k : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hk) (by positivity)

theorem main : H1 → H2 → type_of% @Erdos695.erdos_695 := by
  intro spine compress q hmono hprime hmod
  apply root_growth_of_powers
  intro A
  let a := max A 1
  let B := a ^ 6
  have ha : 1 ≤ a := le_max_right _ _
  have hB : 1 ≤ B := Nat.one_le_pow _ _ ha
  obtain ⟨C, hC, hruns⟩ := spine B
  let start := B * C
  filter_upwards [eventually_ge_atTop (2 * start)] with k hk
  let f := fun i => q (start + i)
  have hf : Monotone f := fun _ _ h => hmono.monotone (Nat.add_le_add_left h _)
  have hstart : B * C ≤ f 0 := by simpa [f, start] using hmono.id_le start
  have hbound := compress B C hB hC f hf hstart (k - start) (by
    intro i j _ hsmall
    apply hruns (fun t => f (i + t)) j (hprime _)
    intro t ht
    have hmod' : f (i + (t + 1)) % f (i + t) = 1 := by simpa [f, Nat.add_assoc] using hmod (start + (i+t))
    have hs : f (i + (t + 1)) < f (i + t) ^ 2 := by simpa [Nat.add_assoc] using hsmall t ht
    obtain ⟨hd, hmax⟩ := short_step_prime_factor_bound (hprime _) (hprime _) hmod' hs
    exact ⟨⟨hprime _, hd⟩, fun _ h => hmax _ h.1 h.2⟩)
  have hadd : start + (k - start) = k := by omega
  change B ^ (k - start) ≤ (q (start + (k - start))) ^ 3 at hbound
  rw [hadd] at hbound
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    (A ^ k) ^ 3 ≤ (a ^ k) ^ 3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (le_max_left _ _) _) _
    _ = a ^ (k * 3) := (pow_mul a k 3).symm
    _ ≤ a ^ (6 * (k - start)) := Nat.pow_le_pow_right ha (by omega)
    _ = B ^ (k - start) := pow_mul a 6 _
    _ ≤ (q k) ^ 3 := hbound

end OMA.R_Erdos695_erdos_695_R2
