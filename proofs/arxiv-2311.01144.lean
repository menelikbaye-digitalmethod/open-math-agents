import OMAStatements.S_arxiv_2311_01144
import Mathlib
namespace OMA.X
lemma par (n : ℕ) (hn : 1 ≤ n) : 2 * ∑ k ∈ Finset.range (n+1), n.choose k * (k % 2) = 2 ^ n := by
  have h := Int.alternating_sum_range_choose (n := n)
  have hn' : n ≠ 0 := by omega
  simp only [hn', if_false] at h
  have h2 : (∑ k ∈ Finset.range (n+1), (n.choose k : ℤ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have : (2 * ∑ k ∈ Finset.range (n+1), n.choose k * (k % 2) : ℤ) = 2 ^ n := by
    rw [← h2]
    have h3 : ∀ k, (2 * ((n.choose k * (k % 2) : ℕ) : ℤ)) = (n.choose k : ℤ) - (-1)^k * n.choose k := by
      intro k
      rcases Nat.even_or_odd k with he | ho
      · have : k % 2 = 0 := Nat.even_iff.mp he
        simp [this, he.neg_one_pow]
      · have : k % 2 = 1 := Nat.odd_iff.mp ho
        simp [this, ho.neg_one_pow]; ring
    push_cast at h3 ⊢
    rw [Finset.mul_sum]
    simp_rw [h3]
    rw [Finset.sum_sub_distrib, h]; simp
  exact_mod_cast this

lemma refl (n : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (n+1), n.choose k * f (n - k) = ∑ k ∈ Finset.range (n+1), n.choose k * f k := by
  rw [← Finset.sum_range_reflect (fun k => n.choose k * f k) (n+1)]
  apply Finset.sum_congr rfl
  intro k hk
  have : k < n + 1 := Finset.mem_range.mp hk
  have e : n + 1 - 1 - k = n - k := by omega
  simp only [e]
  rw [Nat.choose_symm (by omega)]

lemma lin (n : ℕ) : 2 * ∑ k ∈ Finset.range (n+1), n.choose k * k = n * 2 ^ n := by
  have h1 : ∑ k ∈ Finset.range (n+1), n.choose k * k + ∑ k ∈ Finset.range (n+1), n.choose k * (n - k) = n * 2 ^ n := by
    rw [← Finset.sum_add_distrib, ← Nat.sum_range_choose n, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have : k < n + 1 := Finset.mem_range.mp hk
    rw [← mul_add]; rw [mul_comm n]; congr 1; omega
  have := refl n (fun k => k)
  try simp only at this
  omega

lemma key (n : ℕ) (hn : 1 ≤ n) : 4 * ∑ k ∈ Finset.range (n+1), n.choose k * (k / 2) + 2 ^ n = 2 ^ n * n := by
  have h1 := lin n
  have h2 := par n hn
  have : 2 * ∑ k ∈ Finset.range (n+1), n.choose k * (k / 2) + ∑ k ∈ Finset.range (n+1), n.choose k * (k % 2) = ∑ k ∈ Finset.range (n+1), n.choose k * k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have : 2 * (k / 2) + k % 2 = k := by omega
    calc 2 * (n.choose k * (k / 2)) + n.choose k * (k % 2) = n.choose k * (2 * (k/2) + k % 2) := by ring
      _ = _ := by rw [this]
  nlinarith
end OMA.X

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_01144.main := by
  intro n hn
  have hk := OMA.X.key n (by omega)
  have hr := OMA.X.refl n (fun k => k / 2)
  try simp only at hr
  rw [Finset.sum_filter]
  have e := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin n))) (fun m => if m ≤ n - 2 then (n - m) / 2 else 0)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at e ⊢
  rw [e]
  have e2 : ∑ m ∈ Finset.range (n+1), n.choose m * (if m ≤ n - 2 then (n - m) / 2 else 0) = ∑ m ∈ Finset.range (n+1), n.choose m * ((n - m) / 2) := by
    apply Finset.sum_congr rfl
    intro m hm
    have : m < n + 1 := Finset.mem_range.mp hm
    split_ifs with h
    · rfl
    · have : (n - m) / 2 = 0 := by omega
      simp [this]
  rw [e2, hr]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  rw [pow_add] at hk
  try rw [show j + 2 - 1 = j + 1 by omega]
  generalize (∑ k ∈ Finset.range (j + 2 + 1), (j + 2).choose k * (k / 2)) = S at *
  have : 4 * S = 2 ^ j * 4 * (j + 1) := by nlinarith
  nlinarith
