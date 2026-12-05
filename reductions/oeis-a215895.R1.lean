import OMAStatements.S_oeis_a215895

namespace OMA.R_oeis_a215895_R1
open OMA.S_oeis_a215895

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


private theorem stepsize {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (h : ∀ i ∈ Finset.Icc 1 6, (p-i*d).Prime) : 30 ∣ d ∧ 6*d ≤ p := by
  have last := (h 6 (by decide)).pos
  have bound : 6*d ≤ p := by omega
  have forward : ∀ i < 7, ((p-6*d)+i*d).Prime := by
    intro i hi
    have le : i*d ≤ 6*d := Nat.mul_le_mul_right d (by omega)
    by_cases endpt : i = 6
    · subst i
      rwa [Nat.sub_add_cancel bound]
    have hit := h (6-i) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [Nat.sub_mul] at hit
    convert hit using 1 <;> omega
  refine ⟨?_, bound⟩
  have eq : primorial 6 = 30 := by decide
  rw [← eq]
  apply product_dvd hd
  intro q le prime
  exact (obstruction hd prime (by omega : q ≤ 7) forward).resolve_right (by omega)

private theorem membership (p : ℕ) : p ∈ missing ↔
    p.Prime ∧ ∀ t ∈ Finset.Icc 1 (p/90), ¬ ((p - 3*(30*t)).Prime ∧ (p - 2*(30*t)).Prime ∧ (p - 1*(30*t)).Prime ∧ (p + 1*(30*t)).Prime ∧ (p + 2*(30*t)).Prime ∧ (p + 3*(30*t)).Prime) := by
  constructor
  · rintro ⟨hp,hn⟩
    refine ⟨hp,?_⟩
    intro t ht h
    have pos := (Finset.mem_Icc.mp ht).1
    exact hn ⟨30*t,by omega,by simpa using h⟩
  · rintro ⟨hp,hn⟩
    refine ⟨hp,?_⟩
    rintro ⟨d,hd,a,b,c,e,f,g⟩
    have lo := a.pos
    have back : ∀ i ∈ Finset.Icc 1 6, (p+3*d-i*d).Prime := by
      intro i hi
      obtain ⟨il,iu⟩ := Finset.mem_Icc.mp hi
      interval_cases i <;> first
        | convert f using 1 <;> omega
        | convert e using 1 <;> omega
        | convert hp using 1 <;> omega
        | convert c using 1 <;> omega
        | convert b using 1 <;> omega
        | convert a using 1 <;> omega
    obtain ⟨⟨t,rfl⟩,_⟩ := stepsize g hd back
    exact hn t (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
      ⟨a,b,by simpa using c,by simpa using e,f,g⟩

/-- Exact bounded sieve for the exceptions, including its endpoint. -/
def H1 : Prop :=
  let exceptional := (Finset.range (94532497+1)).filter fun p => p.Prime ∧ ∀ t ∈ Finset.Icc 1 (p/90), ¬ ((p - 3*(30*t)).Prime ∧ (p - 2*(30*t)).Prime ∧ (p - 1*(30*t)).Prime ∧ (p + 1*(30*t)).Prime ∧ (p + 2*(30*t)).Prime ∧ (p + 3*(30*t)).Prime)
  exceptional.card = 130633 ∧ 94532497 ∈ exceptional

/-- Coverage above the endpoint using only admissible common differences. -/
def H2 : Prop := ∀ p : ℕ, 94532497 < p → p.Prime →
  ∃ t ∈ Finset.Icc 1 (p/90), (p - 3*(30*t)).Prime ∧ (p - 2*(30*t)).Prime ∧ (p - 1*(30*t)).Prime ∧ (p + 1*(30*t)).Prime ∧ (p + 2*(30*t)).Prime ∧ (p + 3*(30*t)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215895.main := by
  intro finiteCheck tail
  let exceptional := (Finset.range (94532497+1)).filter fun p => p.Prime ∧ ∀ t ∈ Finset.Icc 1 (p/90), ¬ ((p - 3*(30*t)).Prime ∧ (p - 2*(30*t)).Prime ∧ (p - 1*(30*t)).Prime ∧ (p + 1*(30*t)).Prime ∧ (p + 2*(30*t)).Prime ∧ (p + 3*(30*t)).Prime)
  change exceptional.card = 130633 ∧ 94532497 ∈ exceptional at finiteCheck
  have eq : missing = (exceptional : Set ℕ) := by
    ext p
    rw [membership]
    change _ ↔ p ∈ (Finset.range _).filter _
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      refine ⟨?_, h⟩
      by_contra! above
      obtain ⟨t, ht, good⟩ := tail p (by omega) h.1
      exact h.2 t ht good
    · exact And.right
  rw [eq]
  refine ⟨?_, finiteCheck.2, ?_⟩
  · simpa using finiteCheck.1
  · intro p hp
    have small := Finset.mem_range.mp (Finset.mem_filter.mp (show p ∈ exceptional from hp)).1
    omega

end OMA.R_oeis_a215895_R1
