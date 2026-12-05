import OMAStatements.S_oeis_a337136

/-!
# Prime powers as witnesses for the greedy sequence A337136

At an occurrence of a prime power, every smaller positive multiple of that
prime must have appeared already. Thus it suffices to establish occurrence
of the odd primes and extension of occurring prime powers to higher powers.
-/

namespace OMA.R_oeis_a337136_R1
open OMA.S_oeis_a337136

def H1 : Prop := ∀ a, IsA337136 a → ∀ p : ℕ, p.Prime → 2 < p → ∃ n, 1 ≤ n ∧ a n = p

def H2 : Prop := ∀ a, IsA337136 a → ∀ p k : ℕ, p.Prime → 1 ≤ k →
  (∃ n, 1 ≤ n ∧ a n = p^k) → ∃ l, k < l ∧ ∃ n, 1 ≤ n ∧ a n = p^l

lemma earlier_multiple {a : ℕ → ℕ} (ha : IsA337136 a) {p k n m : ℕ}
    (hp : p.Prime) (hn : 3 ≤ n) (he : a n = p^k)
    (hm : 1 ≤ m) (hd : p ∣ m) (hlt : m < p^k) :
    ∃ i ∈ Finset.Ico 1 n, a i = m := by
  have step := ha.2.2 n hn
  have hg := step.1.2.2
  rw [he] at hg
  have hs : p ∣ a (n - 2) + a (n - 1) := by
    by_contra h
    exact hg ((hp.coprime_iff_not_dvd.mpr h).pow_left k)
  by_contra miss
  have unused : ∀ i ∈ Finset.Ico 1 n, a i ≠ m := fun i hi hi' => miss ⟨i,hi,hi'⟩
  have common : Nat.gcd m (a (n-2) + a (n-1)) ≠ 1 := by
    intro eq
    have h := Nat.dvd_gcd hd hs
    rw [eq] at h
    exact hp.ne_one (Nat.eq_one_of_dvd_one h)
  have minimal := step.2 (show m ∈ _ from ⟨hm, unused, common⟩)
  omega

lemma high_power {a : ℕ → ℕ} (ha : IsA337136 a) (h₁ : H1) (h₂ : H2)
    {p : ℕ} (hp : p.Prime) (b : ℕ) : ∃ k, b ≤ k ∧ 1 ≤ k ∧ ∃ n, 1 ≤ n ∧ a n = p^k := by
  induction b with
  | zero =>
    refine ⟨1, by decide, by decide, ?_⟩
    rw [pow_one]
    by_cases e : p = 2
    · exact ⟨2, by decide, e ▸ ha.2.1⟩
    · exact h₁ a ha p hp (lt_of_le_of_ne hp.two_le (Ne.symm e))
  | succ b ih =>
    obtain ⟨k,hb,hk,h⟩ := ih
    obtain ⟨l,hl,h'⟩ := h₂ a ha p k hp hk h
    exact ⟨l, by omega, by omega, h'⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337136.main := by
  intro h₁ h₂ a ha m hm
  by_cases e : m = 1
  · exact ⟨1, by decide, e ▸ ha.1⟩
  by_cases e₂ : m = 2
  · exact ⟨2, by decide, e₂ ▸ ha.2.1⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd e
  obtain ⟨k,hk,_,n,hn,he⟩ := high_power ha h₁ h₂ hp m
  have hlt : m < p^k := calc
    m < 2^m := Nat.lt_two_pow_self
    _ ≤ p^m := Nat.pow_le_pow_left hp.two_le _
    _ ≤ p^k := pow_le_pow_right' hp.one_le hk
  have hn' : 3 ≤ n := by
    by_contra! h
    interval_cases n <;> simp_all [ha.1, ha.2.1] <;> omega
  obtain ⟨i,hi,h⟩ := earlier_multiple ha hp hn' he hm hd hlt
  exact ⟨i, (Finset.mem_Ico.mp hi).1, h⟩

end OMA.R_oeis_a337136_R1
