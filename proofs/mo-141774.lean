import OMAStatements.S_mo_141774
import Mathlib

/-!
Proof of mo-141774 (Putnam 2009 A5). Suppose `∏ ord(x) = 2^2009`. Every order is a power of two,
so `|G| = 2^n`. Let `c j = #{x | x^(2^j) = 1}`; counting the exponent of two gives
`2009 = ∑_{j<n} (2^n - c j)`. Since `c 1` divides `c j` (`j ≥ 1`) and `2^n` and `c 0 = 1`,
`c 1 ∣ 2010`; `c 1` is a power of two and at least `2`, so `c 1 = 2`. Squaring is at most
two-to-one, so `c (j+1) ≤ 2 c j`, which with `c 0 = 1` and `c n = 2^n` forces `c j = 2^j`
for `j ≤ n`. Then `2009 + 2^n - 1 = n 2^n`, i.e. `(n-1) 2^n = 2008`, which has no solution.
-/

open Finset

namespace OMA.P_mo_141774

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The number of solutions of `x ^ (2 ^ j) = 1`. -/
def c (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (j : ℕ) : ℕ :=
  #(univ.filter fun x : G => x ^ (2 ^ j) = 1)

theorem c_eq_card (j : ℕ) : c G j = Nat.card (powMonoidHom (α := G) (2 ^ j)).ker := by
  rw [c, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rfl

theorem c_dvd {i j : ℕ} (h : i ≤ j) : c G i ∣ c G j := by
  rw [c_eq_card, c_eq_card]
  apply Subgroup.card_dvd_of_le
  intro x hx
  simp only [MonoidHom.mem_ker, powMonoidHom_apply] at hx ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_mul, hx, one_pow]

theorem c_dvd_card (j : ℕ) : c G j ∣ Fintype.card G := by
  rw [c_eq_card, ← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card _

theorem c_zero : c G 0 = 1 := by
  rw [c]
  simp only [pow_zero, pow_one]
  rw [Finset.card_eq_one]
  exact ⟨1, by ext x; simp⟩

theorem c_succ_le (j : ℕ) : c G (j + 1) ≤ c G 1 * c G j := by
  unfold c
  refine card_le_mul_card_image_of_maps_to (f := fun x : G => x ^ 2) ?_ _ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [← pow_mul, ← pow_succ']
    exact hx
  · intro b _
    by_cases hne : (univ.filter fun x : G => x ^ (2 ^ (j + 1)) = 1).filter
        (fun x => x ^ 2 = b) = ∅
    · rw [hne]; simp
    obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.2 hne
    simp only [mem_filter] at hx0
    refine card_le_card_of_injOn (fun x => x * x0⁻¹) ?_ ?_
    · intro x hx
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, pow_one]
      rw [mul_pow, inv_pow, hx.2, hx0.2, mul_inv_cancel]
    · intro x _ y _ hxy
      simpa using hxy

theorem c_le (h1 : c G 1 = 2) (j : ℕ) : c G j ≤ 2 ^ j := by
  induction j with
  | zero => rw [c_zero]; simp
  | succ j ih =>
    calc c G (j + 1) ≤ c G 1 * c G j := c_succ_le j
      _ ≤ 2 * 2 ^ j := by rw [h1]; omega
      _ = 2 ^ (j + 1) := by ring

theorem c_le_mul (h1 : c G 1 = 2) (j i : ℕ) : c G (j + i) ≤ 2 ^ i * c G j := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc c G (j + (i + 1)) = c G ((j + i) + 1) := by rw [add_assoc]
      _ ≤ c G 1 * c G (j + i) := c_succ_le _
      _ ≤ 2 * (2 ^ i * c G j) := by rw [h1]; omega
      _ = 2 ^ (i + 1) * c G j := by ring

theorem geom (n : ℕ) : ∑ j ∈ range n, 2 ^ j + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

end OMA.P_mo_141774

open OMA.P_mo_141774 in
theorem OMA.solution : type_of% @OMA.S_mo_141774.main := by
  intro G _ _ hP
  classical
  -- every order is a power of two
  have hord : ∀ x : G, ∃ a, orderOf x = 2 ^ a := by
    intro x
    have hd : orderOf x ∣ 2 ^ 2009 := hP ▸ Finset.dvd_prod_of_mem _ (mem_univ x)
    obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    exact ⟨a, ha⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpg : IsPGroup 2 G := by
    intro g
    obtain ⟨a, ha⟩ := hord g
    exact ⟨a, by rw [← ha, pow_orderOf_eq_one]⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hpg
  rw [Nat.card_eq_fintype_card] at hn
  -- exponent count
  have ht : ∀ x : G, orderOf x = 2 ^ #((range n).filter fun j => x ^ (2 ^ j) ≠ 1) := by
    intro x
    obtain ⟨a, ha⟩ := hord x
    have han : a ≤ n := by
      have : orderOf x ∣ Fintype.card G := orderOf_dvd_card
      rw [ha, hn] at this
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 this
    have hset : (range n).filter (fun j => x ^ (2 ^ j) ≠ 1) = range a := by
      ext j
      simp only [mem_filter, mem_range]
      rw [Ne, ← orderOf_dvd_iff_pow_eq_one, ha, Nat.pow_dvd_pow_iff_le_right (by norm_num)]
      omega
    rw [hset, card_range, ha]
  have hsum : ∑ x : G, #((range n).filter fun j => x ^ (2 ^ j) ≠ 1) = 2009 := by
    have := hP
    rw [Finset.prod_congr rfl (fun x _ => ht x), prod_pow_eq_pow_sum] at this
    exact Nat.pow_right_injective le_rfl this
  have hswap : ∑ x : G, #((range n).filter fun j => x ^ (2 ^ j) ≠ 1)
      = ∑ j ∈ range n, #(univ.filter fun x : G => x ^ (2 ^ j) ≠ 1) := by
    simp only [card_eq_sum_ones, sum_filter]
    exact Finset.sum_comm
  have hcompl : ∀ j, #(univ.filter fun x : G => x ^ (2 ^ j) ≠ 1) + c G j = 2 ^ n := by
    intro j
    rw [c, ← hn, add_comm]
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset G))
      (fun x : G => x ^ (2 ^ j) = 1)
    simpa using this
  -- main identity: 2009 + ∑ c j = n 2^n
  have hmain : 2009 + ∑ j ∈ range n, c G j = n * 2 ^ n := by
    rw [← hsum, hswap, ← sum_add_distrib, sum_congr rfl (fun j _ => hcompl j)]
    simp
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hmain
    · exact h
  -- c 1 = 2
  have hc1 : c G 1 = 2 := by
    have hdvd : c G 1 ∣ 2010 := by
      have h1 : c G 1 ∣ n * 2 ^ n := Dvd.dvd.mul_left (hn ▸ c_dvd_card 1) n
      have h2 : c G 1 ∣ ∑ j ∈ range (n - 1), c G (j + 1) :=
        Finset.dvd_sum (fun j _ => c_dvd (by omega))
      have hsplit : ∑ j ∈ range n, c G j = ∑ j ∈ range (n - 1), c G (j + 1) + 1 := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [sum_range_succ', c_zero]
        simp
      rw [hsplit] at hmain
      have : 2010 + ∑ j ∈ range (n - 1), c G (j + 1) = n * 2 ^ n := by omega
      rw [← this] at h1
      exact (Nat.dvd_add_left h2).1 h1
    have hpow : c G 1 ∣ 2 ^ n := hn ▸ c_dvd_card 1
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hpow
    have hb1 : b ≤ 1 := by
      by_contra hb2
      have : 4 ∣ c G 1 := by
        rw [hb]
        exact (Nat.pow_dvd_pow 2 (by omega : 2 ≤ b))
      have := dvd_trans this hdvd
      norm_num at this
    have hge : 2 ≤ c G 1 := by
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) 2
        (by rw [hn]; exact dvd_pow_self 2 (by omega))
      have hx1 : x ≠ 1 := by
        intro h; rw [h, orderOf_one] at hx; norm_num at hx
      have hsub : ({1, x} : Finset G) ⊆ univ.filter fun y : G => y ^ (2 ^ 1) = 1 := by
        intro y hy
        simp only [mem_insert, mem_singleton] at hy
        simp only [mem_filter, mem_univ, true_and, pow_one]
        rcases hy with rfl | rfl
        · simp
        · rw [← hx]; exact pow_orderOf_eq_one _
      have := card_le_card hsub
      rw [card_pair (Ne.symm hx1)] at this
      exact this
    interval_cases b <;> simp_all
  -- c j = 2 ^ j for j ≤ n
  have hcn : c G n = 2 ^ n := by
    rw [c, ← hn]
    rw [Finset.filter_true_of_mem (fun x _ => pow_card_eq_one)]
    simp
  have hcj : ∀ j ∈ range n, c G j = 2 ^ j := by
    intro j hj
    have hj' := mem_range.1 hj
    apply le_antisymm (c_le hc1 j)
    have h := c_le_mul hc1 j (n - j)
    rw [show j + (n - j) = n by omega, hcn] at h
    have : 2 ^ n = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
    rw [this] at h
    exact Nat.le_of_mul_le_mul_left h (by positivity)
  rw [sum_congr rfl hcj] at hmain
  have hg := geom n
  -- 2008 + 2^n = n * 2^n
  have key : 2008 + 2 ^ n = n * 2 ^ n := by
    have e : ∑ j ∈ range n, 2 ^ j = 2 ^ n - 1 := by omega
    rw [e] at hmain
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  by_cases h9 : 9 ≤ n
  · have : 8 * 2 ^ n ≤ (n - 1) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    have h512 : 2 ^ 9 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h9
    have : (n - 1) * 2 ^ n + 2 ^ n = n * 2 ^ n := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  · interval_cases n <;> omega
