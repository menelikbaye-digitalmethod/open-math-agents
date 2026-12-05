import OMAStatements.S_arxiv_2603_17434

-- Reduction arxiv-2603.17434.R2 of the bound on the cardinality of A(n).
-- Credit: @xyzzyy

namespace OMA.R_arxiv_2603_17434_R2

open OMA.S_arxiv_2603_17434

private theorem cast_square_eq_one {x n : ℕ} (hx : 0 < x) :
    (x : ZMod n) ^ 2 = 1 ↔ n ∣ x ^ 2 - 1 := by
  have hxp : 0 < x ^ 2 := pow_pos hx 2
  have hsub : ((x ^ 2 - 1 : ℕ) : ZMod n) = (x : ZMod n) ^ 2 - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ x ^ 2), Nat.cast_pow, Nat.cast_one]
  rw [← ZMod.natCast_eq_zero_iff, hsub, sub_eq_zero]

private theorem coprime_of_square_dvd {n b : ℕ} (hb : 0 < b) (h : n ∣ b ^ 2 - 1) :
    n.Coprime b := by
  have hbd := (Nat.gcd_dvd_left n b).trans h
  have hpow : n.gcd b ∣ b ^ 2 := (Nat.gcd_dvd_right n b).trans (dvd_pow_self b (by decide))
  have hbp : 0 < b ^ 2 := pow_pos hb 2
  have hsum : b ^ 2 - 1 + 1 = b ^ 2 := by omega
  rw [Nat.coprime_iff_gcd_eq_one]
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right hbd).mpr (by rwa [hsum]))

private theorem no_ordered_pair {n a b : ℕ} (hn : a + b = n) (ha : 1 < a) (hab : a ≤ b)
    (ha' : n ∣ a ^ 2 - 1) (hb' : n ∣ b ^ 2 - 1) (hb'' : b ∣ n ^ 2 - 1) : False := by
  have hbc : (n : ZMod b) = (a : ZMod b) := by
    rw [← hn, Nat.cast_add]
    simp
  have haZ : (a : ZMod b) ^ 2 = 1 := by
    rw [← hbc]
    exact (cast_square_eq_one (by omega : 0 < n)).mpr hb''
  have hbd := (cast_square_eq_one (by omega : 0 < a)).mp haZ
  have hcop := coprime_of_square_dvd (by omega : 0 < b) hb'
  have hprod := hcop.mul_dvd_of_dvd_of_dvd ha' hbd
  have hapow : 1 < a ^ 2 := Nat.one_lt_pow (by decide) ha
  have hr := Nat.le_of_dvd (by omega : 0 < a ^ 2 - 1) hprod
  have hlt : a ^ 2 - 1 < n * b :=
    calc
      a ^ 2 - 1 ≤ b ^ 2 := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left hab 2)
      _ < n * b := by
        rw [pow_two]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

private theorem complement_is_root {n a b : ℕ} (hn : a + b = n) (ha : 0 < a) (hb : 0 < b)
    (h : n ∣ a ^ 2 - 1) : n ∣ b ^ 2 - 1 := by
  have hs : (a : ZMod n) + (b : ZMod n) = 0 := by
    rw [← Nat.cast_add, hn]
    simp
  have hbZ : (b : ZMod n) = -(a : ZMod n) := by
    linear_combination hs
  apply (cast_square_eq_one hb).mp
  rw [hbZ, neg_sq]
  exact (cast_square_eq_one ha).mpr h

private theorem at_most_four_roots {n : ℕ}
    (hcount : ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card ≤ 4) :
    (setA n).card ≤ 3 := by
  let roots : Finset ℕ := (Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1
  have hsub : setA n ⊆ roots := by
    intro a ha
    obtain ⟨hi, hp, _⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hi, hp⟩
  by_contra! hlarge
  have hrootcard : roots.card ≤ 4 := hcount
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hend : ({1, n - 1} : Finset ℕ).card ≤ 2 := by
    simpa using Finset.card_insert_le (1 : ℕ) ({n - 1} : Finset ℕ)
  obtain ⟨a, ha, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({1, n - 1} : Finset ℕ).card < (setA n).card by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  obtain ⟨hia, hna, han⟩ := Finset.mem_filter.mp ha
  have hinterval := Finset.mem_Ico.mp hia
  let b := n - a
  have hbn : 1 < b := by dsimp [b]; omega
  have habn : a + b = n := by dsimp [b]; omega
  have hnb : n ∣ b ^ 2 - 1 :=
    complement_is_root habn (by omega) (by omega) hna
  have hb : b ∈ setA n := by
    rw [heq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hnb⟩
  have hbn' := (Finset.mem_filter.mp hb).2.2
  rcases le_total a b with hab | hba
  · exact no_ordered_pair habn (by omega) hab hna hnb hbn'
  · exact no_ordered_pair (by omega) hbn hba hnb hna han

/-- Odd moduli with more than four square roots of one. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    4 < ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card →
    (setA n).card ≤ 3

/-- Even moduli with more than four square roots of one. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Even n →
    4 < ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card →
    (setA n).card ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_17434.main := by
  intro h1 h2 n hn
  by_cases h : ((Finset.Ico 1 n).filter fun a => n ∣ a ^ 2 - 1).card ≤ 4
  · exact at_most_four_roots h
  · rcases Nat.even_or_odd n with he | ho
    · exact h2 n hn he (Nat.lt_of_not_ge h)
    · exact h1 n hn ho (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2603_17434_R2
