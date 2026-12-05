import OMAReductions.R_oeis_a372648_R2

/-! Every prime can be avoided on the progression forcing the last sum composite. -/

namespace A372648Local

open OMA.R_oeis_a372648_R2

noncomputable def primeProduct (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

noncomputable def offset (j : ℕ) : ℕ := if j = 0 then 0 else primeProduct j

noncomputable def start (n q t : ℕ) : ℕ := q * t + (q - primeProduct n)

/-- No prime obstructs all choices of the parameter. -/
def Admissible (n q : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → ∃ t : ℕ, ∀ j < n, ¬ r ∣ start n q t + offset j


private theorem positive_product (n : ℕ) : 0 < primeProduct n :=
  Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos

private theorem increasing_product : StrictMono primeProduct := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [show primeProduct (j+1) = primeProduct j * Nat.nth Nat.Prime j by
    simp [primeProduct, Finset.prod_range_succ]]
  exact lt_mul_of_one_lt_right (positive_product _) (Nat.prime_nth_prime _).one_lt

private theorem offset_lt {j n : ℕ} (hj : j < n) : offset j < primeProduct n := by
  by_cases hz : j = 0
  · simpa [offset, hz] using positive_product n
  · simpa [offset, hz] using increasing_product hj

private theorem offset_zero_mod {r j : ℕ} (hr : r.Prime) (hj : Nat.count Nat.Prime r < j) :
    (offset j : ZMod r) = 0 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  rw [offset, if_neg (show j ≠ 0 by omega), primeProduct]
  simpa only [Nat.nth_count hr] using
    (Finset.dvd_prod_of_mem (Nat.nth Nat.Prime) (Finset.mem_range.mpr hj))

private theorem local_at (n q : ℕ) (hq : q.Prime) (hqn : primeProduct n < q) :
    Admissible n q := by
  intro r hr
  by_cases heq : r = q
  · subst r
    refine ⟨0, ?_⟩
    intro j hj
    have hoff := offset_lt hj
    have hpos : 0 < start n q 0 + offset j := by simp only [start, Nat.mul_zero, Nat.zero_add]; omega
    have hsmall : start n q 0 + offset j < q := by simp only [start, Nat.mul_zero, Nat.zero_add]; omega
    exact fun hd => (Nat.le_of_dvd hpos hd).not_gt hsmall
  · let : Fact r.Prime := ⟨hr⟩
    let bad : Finset (ZMod r) :=
      (Finset.range (Nat.count Nat.Prime r + 1)).image (fun j => -(offset j : ZMod r))
    have hsmall : Nat.count Nat.Prime r + 2 ≤ r := by
      simpa only [Nat.nth_count hr] using Nat.add_two_le_nth_prime (Nat.count Nat.Prime r)
    have hcard : bad.card < Fintype.card (ZMod r) := by
      rw [ZMod.card]
      have hle : bad.card ≤ (Finset.range (Nat.count Nat.Prime r + 1)).card := Finset.card_image_le
      rw [Finset.card_range] at hle
      omega
    obtain ⟨u,hu⟩ : ∃ u : ZMod r, u ∉ bad := by
      by_contra! h
      have he : bad = Finset.univ := Finset.eq_univ_of_forall h
      rw [he, Finset.card_univ] at hcard
      exact lt_irrefl _ hcard
    have hqz : (q : ZMod r) ≠ 0 := by
      intro h
      exact heq ((Nat.prime_dvd_prime_iff_eq hr hq).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
    let t : ZMod r := (u - ((q - primeProduct n : ℕ) : ZMod r)) / (q : ZMod r)
    have ht : (start n q t.val : ZMod r) = u := by
      simp only [start, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      dsimp [t]
      field_simp
      ring
    refine ⟨t.val, ?_⟩
    intro j _ hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, ht] at hz
    have hneg : u = -(offset j : ZMod r) := eq_neg_of_add_eq_zero_left hz
    apply hu
    change u ∈ (Finset.range (Nat.count Nat.Prime r + 1)).image _
    by_cases hle : j ≤ Nat.count Nat.Prime r
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), hneg.symm⟩
    · have hzero := offset_zero_mod hr (show Nat.count Nat.Prime r < j by omega)
      rw [hzero, neg_zero] at hneg
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [offset,hneg]⟩

theorem local_solubility : H1 := by
  intro n _
  change ∃ q : ℕ, q.Prime ∧ primeProduct n < q ∧ Admissible n q
  obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes (primeProduct n + 1)
  exact ⟨q, hq, by omega, local_at n q hq (by omega)⟩

end A372648Local

theorem OMA.solution : OMA.R_oeis_a372648_R2.H1 := A372648Local.local_solubility
