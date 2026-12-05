import OMAStatements.S_oeis_a095259

namespace OMA.R_oeis_a095259_R1

open Finset OMA.S_oeis_a095259

-- uses note #504455

def H1 : Prop := ∀ prime exponent bound : ℕ, prime.Prime → 0 < exponent →
  ∃ index ≥ bound,
    let term := a095258 (index+1)
    prime^exponent / (prime^exponent).gcd term ∣ (2 + (prefixA095258 index).sum) / term + 1

def H2 : Prop := ∀ left right : ℕ, 1 < left → 1 < right → left.Coprime right →
  (∃ index, left ∣ a095258 (index+1)) → (∃ index, right ∣ a095258 (index+1)) →
  ∃ horizon : ℕ, left*right ≤ ((Finset.range horizon).filter fun index =>
    left ∣ 2 + (prefixA095258 index).sum ∧ right ∣ 2 + (prefixA095258 index).sum).card

theorem prefix_snoc (index : ℕ) :
    prefixA095258 (index+1) = prefixA095258 index ++ [a095258 (index+1)] := by
  cases index with
  | zero => rfl
  | succ index => simp [a095258, prefixA095258]

private theorem greedy (index : ℕ) :
    0 < a095258 (index+1) ∧ a095258 (index+1) ∉ prefixA095258 index ∧
    a095258 (index+1) ∣ 2 + (prefixA095258 index).sum ∧
    ∀ value : ℕ, 0 < value → value ∉ prefixA095258 index → value ∣ 2 + (prefixA095258 index).sum →
      a095258 (index+1) ≤ value := by
  cases index with
  | zero => simp [a095258, prefixA095258]; exact fun _ positive _ => positive
  | succ index =>
    let previous := prefixA095258 (index+1)
    let choices : Set ℕ := {value | 1 ≤ value ∧ value ∉ previous ∧ value ∣ 2 + previous.sum}
    have existsChoice : choices.Nonempty := by
      refine ⟨2+previous.sum, by omega, ?_, dvd_rfl⟩
      intro member
      have := List.le_sum_of_mem member
      omega
    have selected : a095258 (index+1+1) = sInf choices := by simp [a095258, prefixA095258, choices, previous]
    rw [selected]
    obtain ⟨positive, fresh, divides⟩ := Nat.sInf_mem existsChoice
    exact ⟨positive, fresh, divides, fun value pos unused divisor => Nat.sInf_le ⟨pos, unused, divisor⟩⟩

theorem in_prefix {value : ℕ} (horizon : ℕ) :
    value ∈ prefixA095258 horizon ↔ ∃ index < horizon, a095258 (index+1) = value := by
  induction horizon with
  | zero => simp [prefixA095258]
  | succ horizon ih =>
    rw [prefix_snoc, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨index, before, equal⟩ | equal)
      · exact ⟨index, by omega, equal⟩
      · exact ⟨horizon, by omega, equal.symm⟩
    · rintro ⟨index, before, equal⟩
      by_cases last : index = horizon
      · exact Or.inr (last ▸ equal.symm)
      · exact Or.inl ⟨index, by omega, equal⟩

private theorem distinct_terms : Function.Injective fun index : ℕ => a095258 (index+1) := by
  intro first second equal
  rcases lt_trichotomy first second with lower | same | higher
  · exact False.elim ((greedy second).2.1 ((in_prefix second).2 ⟨first, lower, equal⟩))
  · exact same
  · exact False.elim ((greedy first).2.1 ((in_prefix first).2 ⟨second, higher, equal.symm⟩))

theorem inverse_on_terms (index : ℕ) : a (a095258 (index+1)) = index+1 := by
  let preimage : Set ℕ := {pos | 1 ≤ pos ∧ a095258 pos = a095258 (index+1)}
  have nonempty : preimage.Nonempty := ⟨index+1, by omega, rfl⟩
  obtain ⟨positive, equal⟩ := Nat.sInf_mem nonempty
  change sInf preimage = index+1
  obtain ⟨pred, hpred⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : sInf preimage ≠ 0)
  rw [hpred] at equal ⊢
  exact congrArg Nat.succ (distinct_terms equal)

theorem proper_divisor_precedes {index divisor : ℕ} (hd : divisor ∣ a095258 (index+1))
    (proper : divisor < a095258 (index+1)) : ∃ earlier < index, a095258 (earlier+1) = divisor := by
  obtain ⟨positive, _, divides, minimum⟩ := greedy index
  apply (in_prefix index).1
  by_contra absent
  have divisorPos : 0 < divisor := Nat.pos_of_dvd_of_pos hd positive
  exact (not_le_of_gt proper) (minimum divisor divisorPos absent (hd.trans divides))

theorem divisor_occurs {index divisor : ℕ} (hd : divisor ∣ a095258 (index+1)) :
    ∃ earlier ≤ index, a095258 (earlier+1) = divisor := by
  have bound := Nat.le_of_dvd (greedy index).1 hd
  rcases lt_or_eq_of_le bound with proper | equal
  · obtain ⟨earlier, before, found⟩ := proper_divisor_precedes hd proper
    exact ⟨earlier, before.le, found⟩
  · exact ⟨index, le_rfl, equal.symm⟩

theorem missing_hits {value horizon : ℕ} (positive : 0 < value) (absent : value ∉ prefixA095258 horizon) :
    ((Finset.range horizon).filter fun index => value ∣ 2 + (prefixA095258 index).sum).card < value := by
  let hits := (Finset.range horizon).filter fun index => value ∣ 2 + (prefixA095258 index).sum
  have maps : Set.MapsTo (fun index => a095258 (index+1)) (hits : Set ℕ) (Finset.Ico 1 value : Finset ℕ) := by
    intro index belongs
    obtain ⟨indexMem, divides⟩ := Finset.mem_filter.mp belongs
    have before := Finset.mem_range.mp indexMem
    have absentEarlier : value ∉ prefixA095258 index := by
      intro member
      obtain ⟨previous, older, found⟩ := (in_prefix index).1 member
      exact absent ((in_prefix horizon).2 ⟨previous, lt_trans older before, found⟩)
    have bound := (greedy index).2.2.2 value positive absentEarlier divides
    have notEqual : a095258 (index+1) ≠ value := fun found => absent ((in_prefix horizon).2 ⟨index, before, found⟩)
    exact Finset.mem_Ico.mpr ⟨(greedy index).1, lt_of_le_of_ne bound notEqual⟩
  have count := Finset.card_le_card_of_injOn (fun index => a095258 (index+1)) maps distinct_terms.injOn
  change hits.card < value
  rw [Nat.card_Ico] at count
  omega

theorem shifted_sum_step (index : ℕ) :
    2 + (prefixA095258 (index+1)).sum =
      a095258 (index+1) * ((2+(prefixA095258 index).sum) / a095258 (index+1) + 1) := by
  rw [prefix_snoc, List.sum_append, Nat.mul_add, Nat.mul_div_cancel' (greedy index).2.2.1]
  simp [add_assoc]

theorem quotient_test {modulus : ℕ} (positive : 0 < modulus) (index : ℕ) :
    modulus ∣ 2+(prefixA095258 (index+1)).sum ↔
    modulus / modulus.gcd (a095258 (index+1)) ∣ (2+(prefixA095258 index).sum) / a095258 (index+1) + 1 := by
  rw [shifted_sum_step, ← Nat.dvd_gcd_mul_iff_dvd_mul]
  let common := modulus.gcd (a095258 (index+1))
  let factor := (2+(prefixA095258 index).sum) / a095258 (index+1) + 1
  change modulus ∣ common * factor ↔ modulus / common ∣ factor
  have split : common * (modulus/common) = modulus := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  calc
    modulus ∣ common * factor ↔ common * (modulus/common) ∣ common * factor := by rw [split]
    _ ↔ _ := Nat.mul_dvd_mul_iff_left (Nat.gcd_pos_of_pos_left _ positive)

private theorem arbitrarily_many (query : ℕ → Prop) [DecidablePred query]
    (cofinal : ∀ bound : ℕ, ∃ index ≥ bound, query index) (amount : ℕ) :
    ∃ horizon : ℕ, amount ≤ ((Finset.range horizon).filter query).card := by
  induction amount with
  | zero => exact ⟨0, by simp⟩
  | succ amount ih =>
    obtain ⟨bound, enough⟩ := ih
    obtain ⟨index, beyond, hit⟩ := cofinal bound
    let previous := (Finset.range bound).filter query
    have fresh : index ∉ previous := fun mem => (not_lt_of_ge beyond) (mem_range.mp (mem_filter.mp mem).1)
    have within : insert index previous ⊆ (Finset.range (index+1)).filter query := by
      intro item member
      rcases mem_insert.mp member with rfl | old
      · exact mem_filter.mpr ⟨mem_range.mpr (by omega), hit⟩
      · obtain ⟨bounded, yes⟩ := mem_filter.mp old
        have := mem_range.mp bounded
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), yes⟩
    have larger := Finset.card_le_card within
    rw [Finset.card_insert_of_notMem fresh] at larger
    change amount ≤ previous.card at enough
    exact ⟨index+1, by omega⟩

theorem occurs_of_hits {value horizon : ℕ} (positive : 0 < value)
    (many : value ≤ ((Finset.range horizon).filter fun index => value ∣ 2+(prefixA095258 index).sum).card) :
    ∃ index < horizon, a095258 (index+1) = value := by
  apply (in_prefix horizon).1
  by_contra absent
  exact (not_le_of_gt (missing_hits positive absent)) many

theorem cofinal_multiples_of_coverage
    (cover : ∀ value : ℕ, 0 < value → ∃ index, a095258 (index+1) = value)
    {modulus : ℕ} (positive : 0 < modulus) (bound : ℕ) :
    ∃ index ≥ bound, modulus ∣ a095258 (index+1) := by
  let large := modulus*(2+(prefixA095258 bound).sum)
  have above : (prefixA095258 bound).sum < large := by
    have grows := Nat.mul_le_mul_right (2+(prefixA095258 bound).sum) (show 1 ≤ modulus from positive)
    dsimp [large]
    omega
  obtain ⟨index, equal⟩ := cover large (by omega)
  have beyond : bound ≤ index := by
    by_contra! earlier
    have member := (in_prefix bound).2 ⟨index, earlier, equal⟩
    have := List.le_sum_of_mem member
    omega
  exact ⟨index, beyond, by rw [equal]; exact dvd_mul_right ..⟩

theorem steps_of_coverage (cover : ∀ value : ℕ, 0 < value → ∃ index, a095258 (index+1) = value) : H1 ∧ H2 := by
  constructor
  · intro prime exponent bound hp _
    have positive := pow_pos hp.pos exponent
    obtain ⟨index, beyond, multiple⟩ := cofinal_multiples_of_coverage cover positive bound
    refine ⟨index, beyond, (quotient_test positive index).1 ?_⟩
    rw [shifted_sum_step]
    exact multiple.trans (dvd_mul_right ..)
  · intro left right hl hr _ _ _
    apply arbitrarily_many
    intro bound
    have positive : 0 < left*right := Nat.mul_pos (by omega) (by omega)
    obtain ⟨index, beyond, multiple⟩ := cofinal_multiples_of_coverage cover positive bound
    have divides := multiple.trans (greedy index).2.2.1
    exact ⟨index, beyond, (dvd_mul_right left right).trans divides, (dvd_mul_left right left).trans divides⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095259.main := by
  intro powers coupled
  have cover : ∀ value : ℕ, 0 < value → ∃ index, a095258 (index+1) = value := by
    apply Nat.recOnPosPrimePosCoprime
    · intro prime exponent hp he positive
      have cofinal : ∀ bound : ℕ, ∃ index ≥ bound, prime^exponent ∣ 2+(prefixA095258 index).sum := by
        intro bound
        obtain ⟨index, beyond, test⟩ := powers prime exponent bound hp he
        exact ⟨index+1, by omega, (quotient_test positive index).2 test⟩
      obtain ⟨horizon, enough⟩ := arbitrarily_many _ cofinal (prime^exponent)
      obtain ⟨index, _, found⟩ := occurs_of_hits positive enough
      exact ⟨index, found⟩
    · intro impossible; omega
    · exact fun _ => ⟨0, rfl⟩
    · intro left right hl hr coprime leftSeen rightSeen positive
      obtain ⟨first, foundLeft⟩ := leftSeen (by omega)
      obtain ⟨second, foundRight⟩ := rightSeen (by omega)
      obtain ⟨horizon, enough⟩ := coupled left right hl hr coprime
        ⟨first, by rw [foundLeft]⟩ ⟨second, by rw [foundRight]⟩
      have combined : ((Finset.range horizon).filter fun index => left ∣ 2+(prefixA095258 index).sum ∧
          right ∣ 2+(prefixA095258 index).sum) ⊆
          (Finset.range horizon).filter fun index => left*right ∣ 2+(prefixA095258 index).sum := by
        intro index member
        obtain ⟨bounded, firstDivides, secondDivides⟩ := mem_filter.mp member
        exact mem_filter.mpr ⟨bounded, coprime.mul_dvd_of_dvd_of_dvd firstDivides secondDivides⟩
      obtain ⟨index, _, found⟩ := occurs_of_hits positive (enough.trans (Finset.card_le_card combined))
      exact ⟨index, found⟩
  intro value positive
  obtain ⟨pred, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : value ≠ 0)
  refine ⟨inverse_on_terms pred, ?_⟩
  obtain ⟨index, equal⟩ := cover (pred+1) positive
  change a095258 (a (pred+1)) = pred+1
  rw [← equal, inverse_on_terms]

end OMA.R_oeis_a095259_R1
