import OMAStatements.S_oeis_a227283

namespace OMA.R_oeis_a227283_R1

open OMA.S_oeis_a227283

/-- A prime progression cannot start below its own length: the term at index
equal to its first prime would be a proper multiple of that prime. -/
private lemma start_ge {k p d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (terms : ∀ i < k, (p + i*d).Prime) : k ≤ p := by
  by_contra! lt
  have hp : p.Prime := by simpa using terms 0 hk
  have div : p ∣ p + p*d := dvd_add dvd_rfl (dvd_mul_right _ _)
  have eq := ((terms p lt).eq_one_or_self_of_dvd _ div).resolve_left hp.ne_one
  have := Nat.mul_pos hp.pos hd
  omega

/-- A prime at most the length either divides the step or is itself the first
term, in which case it equals the length. -/
private lemma obstruction {k p d q : ℕ} (hd : 0 < d) (hq : q.Prime)
    (small : q ≤ k) (terms : ∀ i < k, (p + i*d).Prime) :
    q ∣ d ∨ (q = k ∧ p = k) := by
  by_cases divides : q ∣ d
  · exact Or.inl divides
  right
  let : Fact q.Prime := ⟨hq⟩
  let z : ZMod q := -(p : ZMod q) / d
  have unit : (d : ZMod q) ≠ 0 := fun h => divides ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have div : q ∣ p + z.val*d := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    simp [z, div_mul_cancel₀ _ unit]
  have eq := ((terms z.val (z.val_lt.trans_le small)).eq_one_or_self_of_dvd _ div).resolve_left hq.ne_one
  have := start_ge (hq.pos.trans_le small) hd terms
  omega

private lemma product_dvd {m d : ℕ} (hd : 0 < d)
    (factors : ∀ q ≤ m, q.Prime → q ∣ d) : primorial m ∣ d := by
  rw [primorial_eq_prod_primesLE]
  refine dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ ?_) (Nat.prod_primeFactors_dvd d)
  intro q hq
  obtain ⟨le, prime⟩ := Nat.mem_primesLE.mp hq
  exact Nat.mem_primeFactors.mpr ⟨prime, factors q le prime, hd.ne'⟩

/-- Attainability of the proposed difference. -/
def H1 : Prop := ∀ k : ℕ, 7 < k → IsAPDiff k (primorial k)

/-- Only progressions starting at their prime length can beat the proposed
bound, and their difference must already contain every smaller prime. -/
def H2 : Prop := ∀ k d : ℕ, 7 < k → k.Prime → 0 < d → d < primorial k →
  primorial (k-1) ∣ d → ∃ i < k, ¬ (k+i*d).Prime

section
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227283.main := by
  intro attain exceptional k hk
  refine ⟨attain k hk, ?_⟩
  intro d hd
  obtain ⟨pos, p, terms⟩ := hd
  by_contra! better
  by_cases allDiv : ∀ q ≤ k, q.Prime → q ∣ d
  · exact (Nat.not_le_of_lt better) (Nat.le_of_dvd pos (product_dvd pos allDiv))
  push Not at allDiv
  obtain ⟨q, le, prime, miss⟩ := allDiv
  obtain ⟨hq, hp⟩ := (obstruction pos prime le terms).resolve_left miss
  subst q
  subst p
  have prev : primorial (k-1) ∣ d := by
    apply product_dvd pos
    intro r hr pr
    exact (obstruction pos pr (by omega : r ≤ k) terms).resolve_right (by omega)
  obtain ⟨i, hi, composite⟩ := exceptional k d hk prime pos better prev
  exact composite (terms i hi)
end

end OMA.R_oeis_a227283_R1
