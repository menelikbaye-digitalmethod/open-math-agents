import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2

/-!
Hardy reciprocity for the upper block in the reduction of Berndt et al.
(arXiv:2501.03234v3, equation (2.2)). The proof orders vertical and horizontal
line crossings by rank.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1

open Finset
open OMA.R_Arxiv_2501_03234_conjecture_1_1_R2 (neg_one_pow_eq)

private theorem crossing_rank_lt {h k i j : ℕ} (hh : 0 < h) (hk : 0 < k)
    (horder : h * j < k * i) :
    j + h * j / k < i + k * i / h := by
  have h₁ : h * j / k < i := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [mul_comm] using horder)
  have h₂ : j ≤ k * i / h := (Nat.le_div_iff_mul_le hh).mpr (by simpa [mul_comm] using horder.le)
  omega

/-- The two sequences of vertical and horizontal ranks partition the crossing times. -/
theorem hardy_reciprocity {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hcop : h.Coprime k) (hodd : Odd (h + k)) :
    (∑ j ∈ Ico 1 k, (-1 : ℤ) ^ (j + h * j / k + 1)) +
      (∑ i ∈ Ico 1 h, (-1 : ℤ) ^ (i + k * i / h + 1)) = 1 := by
  let crossings := (Ico 1 k).disjSum (Ico 1 h)
  let rank : ℕ ⊕ ℕ → ℕ
    | .inl j => j + h * j / k
    | .inr i => i + k * i / h
  have hmono (a b : ℕ) : StrictMono (fun j : ℕ => j + a * j / b) := by
    intro j i hj
    have h : a * j / b ≤ a * i / b := Nat.div_le_div_right (Nat.mul_le_mul_left a hj.le)
    dsimp
    omega
  have hcross (j i : ℕ) (hj : j ∈ Ico 1 k) :
      j + h * j / k ≠ i + k * i / h := by
    rw [mem_Ico] at hj
    have hne : h * j ≠ k * i := by
      intro he
      have hd : k ∣ h * j := ⟨i, he⟩
      have hle := Nat.le_of_dvd (by omega : 0 < j) (hcop.symm.dvd_of_dvd_mul_left hd)
      omega
    rcases lt_or_gt_of_ne hne with e | e
    · exact (crossing_rank_lt hh hk e).ne
    · exact (crossing_rank_lt hk hh e).ne'
  have hinj : Set.InjOn rank crossings := by
    rintro (j | i) hj (j' | i') hj' he
    · exact congrArg Sum.inl ((hmono h k).injective he)
    · exact (hcross j i' (inl_mem_disjSum.mp hj) he).elim
    · exact (hcross j' i (inl_mem_disjSum.mp hj') he.symm).elim
    · exact congrArg Sum.inr ((hmono k h).injective he)
  have himage : crossings.image rank = Ico 1 (h + k - 1) := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨e, he, rfl⟩ := mem_image.mp hc
      rcases e with j | i
      · have hj := mem_Ico.mp (inl_mem_disjSum.mp he)
        have hq : h * j / k < h := (Nat.div_lt_iff_lt_mul hk).mpr
          (Nat.mul_lt_mul_of_pos_left hj.2 hh)
        exact mem_Ico.mpr ⟨by dsimp [rank]; exact hj.1.trans (Nat.le_add_right _ _), by dsimp [rank]; omega⟩
      · have hi := mem_Ico.mp (inr_mem_disjSum.mp he)
        have hq : k * i / h < k := (Nat.div_lt_iff_lt_mul hh).mpr
          (Nat.mul_lt_mul_of_pos_left hi.2 hk)
        exact mem_Ico.mpr ⟨by dsimp [rank]; exact hi.1.trans (Nat.le_add_right _ _), by dsimp [rank]; omega⟩
    · rw [card_image_of_injOn hinj]
      simp only [crossings, card_disjSum, Nat.card_Ico]
      omega
  have hsum : (∑ x ∈ Ico 1 (h + k - 1), (-1 : ℤ) ^ (x + 1)) = 1 := by
    have hp : Odd (h + k - 2) := by
      obtain ⟨d, hd⟩ := hodd
      exact ⟨d - 1, by omega⟩
    have hval := neg_one_pow_eq (h + k - 2)
    rw [show h + k - 2 + 1 = h + k - 1 by omega,
      (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1 : ℤ) ≠ 1)).mpr hp] at hval
    simp only [pow_succ, mul_neg_one, sum_neg_distrib]
    linarith
  have hsumRank : (∑ e ∈ crossings, (-1 : ℤ) ^ (rank e + 1)) = 1 := by
    rw [← sum_image (f := fun x : ℕ => (-1 : ℤ) ^ (x + 1)) hinj, himage, hsum]
  rw [sum_disjSum] at hsumRank
  exact hsumRank

/-- The incomplete upper block can be expressed with a single prime denominator. -/
theorem upper_block_eq {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p) :
    (∑ a ∈ (Ico 3 p).filter (fun a => Odd a ∧ p < 2 * a),
      ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a * j / (p % a))) =
    ∑ r ∈ (Ico 1 p).filter (fun r => Even r ∧ 2 * r < p),
      ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (j + r * j / p + 1)) - 1) := by
  let A := (Ico 3 p).filter (fun a => Odd a ∧ p < 2 * a)
  let B := (Ico 1 p).filter (fun r => Even r ∧ 2 * r < p)
  let f (a : ℕ) := p - a
  let F (a : ℕ) := ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a * j / (p % a))
  have hpmod := Nat.odd_iff.mp (hp.odd_of_ne_two hp₂.ne')
  have himage : A.image f = B := by
    ext r
    simp only [A, B, mem_image, mem_filter, mem_Ico, f, Nat.odd_iff]
    constructor
    · rintro ⟨a, ⟨ha, hod, hlt⟩, rfl⟩
      refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
      exact ⟨(p-a)/2, by omega⟩
    · rintro ⟨hr, ⟨d, hd⟩, hlt⟩
      exact ⟨p-r, ⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
  have hinj : Set.InjOn f A := by
    intro a ha b hb he
    have ha' := (mem_Ico.mp (mem_filter.mp ha).1).2
    have hb' := (mem_Ico.mp (mem_filter.mp hb).1).2
    dsimp [f] at he
    omega
  change ∑ a ∈ A, F a = _
  calc
    _ = ∑ r ∈ B, F (p - r) := by
      rw [← himage, sum_image (f := fun r : ℕ => F (p - r)) hinj]
      apply sum_congr rfl
      intro a ha
      have ha' := (mem_Ico.mp (mem_filter.mp ha).1).2
      rw [show p - f a = a by dsimp [f]; omega]
    _ = _ := by
      apply sum_congr rfl
      intro r hr
      obtain ⟨hrI, hre, hlt⟩ := mem_filter.mp hr
      obtain ⟨hr₁, hrp⟩ := mem_Ico.mp hrI
      have hc : p.Coprime r := hp.coprime_iff_not_dvd.mpr
        (fun hd => hrp.not_ge (Nat.le_of_dvd (by omega) hd))
      have ho : Odd (p + r) := (hp.odd_of_ne_two hp₂.ne').add_even hre
      have hrec := hardy_reciprocity hp.pos (by omega : 0 < r) hc ho
      have hm : p % (p - r) = r := by
        calc
          p % (p-r) = (p-r+r) % (p-r) := congrArg (fun x => x % (p-r)) (by omega)
          _ = r % (p-r) := Nat.add_mod_left _ _
          _ = r := Nat.mod_eq_of_lt (by omega)
      unfold F
      rw [hm]
      have hsum : (∑ j ∈ Ico 1 r, (-1 : ℤ) ^ ((p - r) * j / r)) =
          -(∑ j ∈ Ico 1 r, (-1 : ℤ) ^ (j + p * j / r + 1)) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl
        intro j _
        have he : p * j = (p-r)*j + j*r := by
          rw [mul_comm j r, ← add_mul, Nat.sub_add_cancel hrp.le]
        have hq : p*j/r = (p-r)*j/r+j := by
          rw [he, Nat.add_mul_div_right _ _ (by omega : 0 < r)]
        have hexp : j+p*j/r+1 = (p-r)*j/r + 1 + 2*j := by omega
        rw [hexp, pow_add, pow_mul, pow_succ]
        simp
      rw [hsum]
      linarith [hrec]

/-- Direct finite inequality below the computational cutoff. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 2 < p → p < 128 →
  0 ≤ 5 * (∑ a ∈ (Ico 3 p).filter (fun a => Odd a ∧ p < 2 * a),
    ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a * j / (p % a))) +
    2 * ∑ a ∈ (Ico 1 p).filter Odd, ((p / a : ℕ) : ℤ)

/-- For an even multiplier at an odd modulus, floor and remainder have the same parity. -/
private theorem parity_of_div_eq_parity_of_mod {p r j : ℕ} (hp : Odd p) (hr : Even r) :
    (r * j / p) % 2 = (r * j % p) % 2 := by
  have hpmod := Nat.odd_iff.mp hp
  have hrmod := Nat.even_iff.mp hr
  have e := congrArg (fun a : ℕ => a % 2) (Nat.div_add_mod (r * j) p)
  change (p * (r * j / p) + r * j % p) % 2 = (r * j) % 2 at e
  have hz : (r * j) % 2 = 0 := by
    rw [Nat.mul_mod, hrmod, zero_mul, Nat.zero_mod]
  rw [Nat.add_mod, Nat.mul_mod p _ 2, hpmod, one_mul, hz] at e
  omega

/-- Above the cutoff only an incomplete average at the prime denominator remains. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 128 ≤ p →
  0 ≤ 5 * (∑ r ∈ (Ico 1 p).filter (fun r => Even r ∧ 2 * r < p),
    ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (j + r * j % p + 1)) - 1)) +
    2 * ∑ a ∈ (Ico 1 p).filter Odd, ((p / a : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R2.H1 := by
  intro h1 h2 p hp hp₂
  rcases lt_or_ge p 128 with hlt | hge
  · exact h1 p hp hp₂ hlt
  · rw [upper_block_eq hp hp₂]
    have hpOdd := hp.odd_of_ne_two hp₂.ne'
    have heq :
        (∑ r ∈ (Ico 1 p).filter (fun r => Even r ∧ 2 * r < p),
          ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (j + r * j / p + 1)) - 1)) =
        ∑ r ∈ (Ico 1 p).filter (fun r => Even r ∧ 2 * r < p),
          ((∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (j + r * j % p + 1)) - 1) := by
      apply sum_congr rfl
      intro r hr
      congr 1
      apply sum_congr rfl
      intro j _
      have hpar := parity_of_div_eq_parity_of_mod (j := j) hpOdd (mem_filter.mp hr).2.1
      calc
        (-1 : ℤ) ^ (j + r * j / p + 1) =
            (-1) ^ ((j + r * j / p + 1) % 2) := neg_one_pow_eq_pow_mod_two _
        _ = (-1) ^ ((j + r * j % p + 1) % 2) := by
          congr 1
          omega
        _ = (-1) ^ (j + r * j % p + 1) := (neg_one_pow_eq_pow_mod_two _).symm
    rw [heq]
    exact h2 p hp hge

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1
