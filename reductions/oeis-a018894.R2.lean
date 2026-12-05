import OMAStatements.S_oeis_a018894

namespace OMA.R_oeis_a018894_R2

open ArithmeticFunction
open OMA.S_oeis_a018894

private lemma ratio_prime_coprime (p k : ℕ) (hp : p.Prime) (h : ¬p ∣ k) :
    ratio (p*k)=ratio p*ratio k := by
  have hc := hp.coprime_iff_not_dvd.mpr h
  unfold ratio
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,Nat.totient_mul hc]
  push_cast
  ring

private lemma earlier_record {j : ℕ} (hj : 1≤j) : ∃ r, IsRecord r ∧ r≤j ∧ ratio j≤ratio r := by
  classical
  let P : ℕ → Prop := fun i => 1 ≤ i ∧ ratio j ≤ ratio i
  have ex : ∃ i, P i := ⟨j,hj,le_rfl⟩
  have hs := Nat.find_spec ex
  refine ⟨Nat.find ex,⟨hs.1,?_⟩,Nat.find_min' ex ⟨hj,le_rfl⟩,hs.2⟩
  intro i hi hlt
  have h := Nat.find_min ex hlt
  exact lt_of_lt_of_le (lt_of_not_ge (fun hh => h ⟨hi,hh⟩)) hs.2

/-- Adjoining any prime increases the ratio by at most its value at that prime. -/
def H1 : Prop := ∀ p n : ℕ, p.Prime → 0 < n → ratio (p*n) ≤ ratio p * ratio n

/-- Only earlier records that contain p can obstruct the deletion of p. -/
def H2 : Prop := ∀ t : ℕ, IsRecord t → 1 < t → ∃ p : ℕ, p.Prime ∧ p ∣ t ∧
  ∀ r : ℕ, IsRecord r → r < t/p → p ∣ r → ratio r < ratio (t/p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a018894.main := by
  intro submult h
  intro t ht htwo
  obtain ⟨p,hp,hpt,H⟩ := h t ht htwo
  have hmul : p*(t/p)=t := Nat.mul_div_cancel' hpt
  have hpos : 0<t/p := Nat.div_pos (Nat.le_of_dvd (by omega) hpt) hp.pos
  refine ⟨p,hp,hpt,hpos,?_⟩
  intro j hj hjt
  obtain ⟨r,hr,hrj,hjr⟩ := earlier_record hj
  have hrt := lt_of_le_of_lt hrj hjt
  by_cases hdvd : p ∣ r
  · exact lt_of_le_of_lt hjr (H r hr hrt hdvd)
  · have hlt : p*r<t := hmul ▸ (Nat.mul_lt_mul_of_pos_left hrt hp.pos)
    have pos : 1 ≤ p*r := Nat.mul_pos hp.pos hr.1
    have L := ht.2 _ pos hlt
    rw [ratio_prime_coprime p r hp hdvd, ←hmul] at L
    have U := submult p (t/p) hp hpos
    have z : 0 ≤ ratio p := by unfold ratio; positivity
    apply lt_of_le_of_lt hjr
    by_contra! no
    exact (not_lt_of_ge (le_trans U (mul_le_mul_of_nonneg_left no z))) L

end OMA.R_oeis_a018894_R2
