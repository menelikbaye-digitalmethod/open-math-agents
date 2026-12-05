import FormalConjectures.ErdosProblems.«1093»

-- Reduction Erdos1093.erdos_1093.parts.i.R2
-- Credit: @sntntHb (thanks to @perturbedmuffin for task-board small-k analysis)

namespace OMA.R_Erdos1093_erdos_1093_parts_i_R2

open Finset

def H1 : Prop :=
  ∀ k : ℕ, {n : ℕ | 2 * k ≤ n ∧ Erdos1093.deficiency n k = 1 ∧
    ∀ p, p.Prime → (p ∣ Nat.choose n k) → k < p}.Finite

def H2 : Prop :=
  {k : ℕ | 3 ≤ k ∧ ∃ n i₀ : ℕ, 2 * k ≤ n ∧ 0 < i₀ ∧ i₀ + 1 < k ∧
    (∀ p : ℕ, p.Prime → p ∣ (n - i₀) → p ≤ k) ∧
    (∀ i : ℕ, i < k → i ≠ i₀ → ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n - i)) ∧
    (∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → k < p)}.Infinite

lemma no_smooth_zero {k n : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ k)
    (hch : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → k < p) : False := by
  have hcop : n.Coprime (Nat.choose n k) := by
    refine Nat.coprime_of_dvd' fun p hp hpn hpc => ?_
    have h1 := hsm p hp hpn
    have h2 := hch p hp hpc
    omega
  have hid : n * Nat.choose (n - 1) (k - 1) = Nat.choose n k * k := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have hn1 : n - 1 + 1 = n := by omega
    have hk1' : k - 1 + 1 = k := by omega
    rw [hn1, hk1'] at h
    exact h
  have hdvd : n ∣ Nat.choose n k * k := ⟨Nat.choose (n - 1) (k - 1), hid.symm⟩
  have hnk : n ≤ k := Nat.le_of_dvd hk1 (hcop.dvd_of_dvd_mul_left hdvd)
  omega

lemma no_smooth_last {k n : ℕ} (hk1 : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hsm : ∀ p : ℕ, p.Prime → p ∣ (n - (k - 1)) → p ≤ k)
    (hch : ∀ p : ℕ, p.Prime → p ∣ Nat.choose n k → k < p) : False := by
  let m := n - (k - 1)
  have hcop : m.Coprime (Nat.choose n k) := by
    refine Nat.coprime_of_dvd' fun p hp hpm hpc => ?_
    have h1 := hsm p hp hpm
    have h2 := hch p hp hpc
    omega
  have hid : Nat.choose n k * k = Nat.choose n (k - 1) * m := by
    have h := Nat.choose_succ_right_eq n (k - 1)
    have hk1' : k - 1 + 1 = k := by omega
    rw [hk1'] at h
    exact h
  have hdvd : m ∣ Nat.choose n k * k := ⟨Nat.choose n (k - 1), by rw [hid, mul_comm]⟩
  have hmk : m ≤ k := Nat.le_of_dvd hk1 (hcop.dvd_of_dvd_mul_left hdvd)
  omega

theorem main : H1 → H2 → type_of% @Erdos1093.erdos_1093.parts.i := by
  intro _ h2 hfin
  refine h2 ((hfin.image Prod.fst).subset ?_)
  rintro k ⟨hk3, n, i₀, h2k, hi0_pos, hi0_lt, h1, h2', h3⟩
  have hd : Erdos1093.deficiency n k = 1 := by
    rw [Erdos1093.deficiency, card_eq_one]
    exact ⟨i₀, ext fun i => by
      simp only [mem_filter, mem_range, mem_singleton, Nat.mem_smoothNumbers']
      exact ⟨fun ⟨hi, hs⟩ => by_contra fun hn => by
          obtain ⟨p, hp, _, hpd⟩ := h2' i hi hn; have := hs p hp hpd; omega,
        fun e => e ▸ ⟨by omega, fun p hp hpd => by have := h1 p hp hpd; omega⟩⟩⟩
  exact ⟨(k, n), ⟨h2k, hd, h3⟩, rfl⟩

end OMA.R_Erdos1093_erdos_1093_parts_i_R2
