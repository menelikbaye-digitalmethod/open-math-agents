import FormalConjectures.ErdosProblems.«1160»

/-!
Refines R3 by removing the small orders from its open step R3.H1.
H3 (orders with `n * n ≤ m`) follows from Higman's lower bound (R3.H2.R2.H3, proved on main) and the
table count `g n ≤ n ^ (n * n)`; a kernel-checked proof of H3 is filed separately.
What stays open is H1: orders `n` with `2 ^ k ∤ n` and `k + r < n * n`, the large-odd-part range.
-/

open Filter Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R4

/-- R3.H1 restricted to the orders with `k + r < n * n`. -/
def H1 : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ᶠ k : ℕ in atTop, ∀ n ∈ Ico 1 (2 ^ (k + r)),
    ¬ 2 ^ k ∣ n → k + r < n * n → 2 ^ (k + r) * g n ≤ g (2 ^ (k + r))

/-- Saving at a fixed dyadic fraction (the statement of R3.H2). -/
def H2 : Prop :=
  ∀ r q : ℕ, 0 < r → 0 < q → q < 2 ^ r → ∀ᶠ k : ℕ in atTop,
    2 ^ (k + r) * g (2 ^ k * q) ≤ g (2 ^ (k + r))

/-- Small orders: every `n` with `n * n ≤ m` saves the factor `2 ^ m`. -/
def H3 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, n * n ≤ m → 2 ^ m * g n ≤ g (2 ^ m)

lemma sum_le_of_pointwise (a : ℕ → ℕ) (t : ℕ) (ht : 0 < t)
    (h : ∀ n ∈ Ico 1 t, t * a n ≤ a t) : ∑ n ∈ Ico 1 t, a n ≤ a t := by
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    t * ∑ n ∈ Ico 1 t, a n = ∑ n ∈ Ico 1 t, t * a n := Finset.mul_sum ..
    _ ≤ ∑ _n ∈ Ico 1 t, a t := Finset.sum_le_sum h
    _ = (t - 1) * a t := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
    _ ≤ t * a t := Nat.mul_le_mul_right _ (Nat.sub_le t 1)

theorem main : H1 → H2 → H3 → type_of% @Erdos1160.erdos_1160.variants.sum := by
  rintro ⟨r, hr, hfar⟩ hfixed small
  have hnear : ∀ᶠ k : ℕ in atTop, ∀ q ∈ Ico 1 (2 ^ r),
      2 ^ (k + r) * g (2 ^ k * q) ≤ g (2 ^ (k + r)) :=
    (eventually_all_finset _).2 fun q hq =>
      hfixed r q hr (mem_Ico.mp hq).1 (mem_Ico.mp hq).2
  have hsmall : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, n * n ≤ k + r →
      2 ^ (k + r) * g n ≤ g (2 ^ (k + r)) :=
    (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩)).eventually small
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hfar.and hnear).and hsmall)
  refine eventually_atTop.mpr ⟨K + r, fun m hm => ?_⟩
  let k := m - r
  have hk : K ≤ k := by dsimp [k]; omega
  have he : k + r = m := by dsimp [k]; omega
  obtain ⟨⟨hbulk, hfinite⟩, hsm⟩ := hK k hk
  rw [← he]
  apply sum_le_of_pointwise g _ (Nat.two_pow_pos _)
  intro n hn
  by_cases hd : 2 ^ k ∣ n
  · obtain ⟨q, rfl⟩ := hd
    obtain ⟨hpos, hlt⟩ := mem_Ico.mp hn
    have hq : 0 < q := by
      by_contra! hz
      simp [Nat.eq_zero_of_le_zero hz] at hpos
    rw [pow_add] at hlt
    exact hfinite q (mem_Ico.mpr ⟨hq, Nat.lt_of_mul_lt_mul_left hlt⟩)
  · by_cases hs : n * n ≤ k + r
    · exact hsm n hs
    · exact hbulk n hn hd (by omega)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R4
