import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2
-- Credit: @proxical

/-!
For an odd receiver prime q, remove the entire q-part of each source exponent e.
Fermat's theorem preserves divisibility of 1+p ^ e by q. On each surviving pair,
lifting the exponent gives one incidence, the excess valuation of the reduced
shift above one, and the valuation of the exponent itself. The three bounds
below concern these quantities separately. Only the second sees high powers
already dividing a shift whose exponent is coprime to q.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1

theorem component_valuation {p e q : ℕ} (hq : q.Prime) (hodd : q ≠ 2) :
    (1 + p ^ e).factorization q =
      if q ∣ 1 + p ^ (ordCompl[q] e) then
        1 + ((1 + p ^ (ordCompl[q] e)).factorization q - 1) + e.factorization q
      else 0 := by
  let : Fact q.Prime := ⟨hq⟩
  let x := p ^ (ordCompl[q] e)
  let k := e.factorization q
  have hpow : x ^ (q ^ k) = p ^ e := by
    rw [← pow_mul]
    exact congrArg (p ^ ·) ((Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self e q))
  have hres : (p : ZMod q)^e = (x : ZMod q) := by
    have h := congrArg (fun t : ℕ => (t : ZMod q)) hpow
    push_cast at h
    simpa using h.symm
  have hdvd : q ∣ 1 + p ^ e ↔ q ∣ 1 + x := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hres]
  change _ = if q ∣ 1 + x then 1 + ((1 + x).factorization q - 1) + k else 0
  split
  next h =>
    have hd : q ∣ x + 1 := by simpa [Nat.add_comm] using h
    have hx : ¬ q ∣ x := fun hx => hq.not_dvd_one ((Nat.dvd_add_right hx).mp hd)
    have pos := hq.factorization_pos_of_dvd (by omega : 1 + x ≠ 0) h
    have lift := padicValNat.pow_add_pow (hq.odd_of_ne_two hodd) hd hx
      ((hq.odd_of_ne_two hodd).pow (n := k))
    simp only [one_pow, hpow] at lift
    rw [← Nat.factorization_def _ hq, ← Nat.factorization_def _ hq,
      ← Nat.factorization_def _ hq, Nat.factorization_pow_self hq] at lift
    rw [Nat.add_comm x 1, Nat.add_comm (p ^ e) 1] at lift
    omega
  next h => exact Nat.factorization_eq_zero_of_not_dvd (fun hd => h (hdvd.mp hd))

/-- Number of pairs in which the reduced shift supplies the receiver. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    9 ∣ n → (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ^ 2 ∣ n) →
    (n.primeFactors.filter (fun u => 3 ∣ 1 + u ^ n.factorization u)).card ≤ B →
    let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)
    let sources := fun q => n.primeFactors.filter
      (fun p => q ∣ 1 + p ^ (ordCompl[q] (n.factorization p)))
    (∑ q ∈ Q, (sources q).card) ≤ K

/-- Valuation above the first copy of q in each reduced shift. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    9 ∣ n → (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ^ 2 ∣ n) →
    (n.primeFactors.filter (fun u => 3 ∣ 1 + u ^ n.factorization u)).card ≤ B →
    let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)
    let sources := fun q => n.primeFactors.filter
      (fun p => q ∣ 1 + p ^ (ordCompl[q] (n.factorization p)))
    (∑ q ∈ Q, ∑ p ∈ sources q, ((1 + p ^ (ordCompl[q] (n.factorization p))).factorization q - 1)) ≤ K

/-- Multiplicity supplied by q dividing the exponent of an incident source. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    9 ∣ n → (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ^ 2 ∣ n) →
    (n.primeFactors.filter (fun u => 3 ∣ 1 + u ^ n.factorization u)).card ≤ B →
    let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)
    let sources := fun q => n.primeFactors.filter
      (fun p => q ∣ 1 + p ^ (ordCompl[q] (n.factorization p)))
    (∑ q ∈ Q, ∑ p ∈ sources q, (n.factorization p).factorization q) ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2.H2 := by
  intro incidences excess lifting B
  obtain ⟨I, hi⟩ := incidences B
  obtain ⟨E, he⟩ := excess B
  obtain ⟨T, ht⟩ := lifting B
  refine ⟨I + E + T, ?_⟩
  intro n hn S hS hc _ h3 hb
  have h9 : 9 ∣ n := (hS 3 |>.mp h3).2.2
  obtain ⟨r, hr, hr3⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) 3
  obtain ⟨rp, r2, rd⟩ := (hS r).mp hr
  have other : ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ^ 2 ∣ n := ⟨r, rp, r2, hr3, rd⟩
  let Q := n.primeFactors.filter (fun q => q ≠ 2 ∧ q % 3 = 2 ∧ 2 ≤ n.factorization q)
  let sources := fun q => n.primeFactors.filter
      (fun p => q ∣ 1 + p ^ (ordCompl[q] (n.factorization p)))
  have balance (q : ℕ) (hq : q ∈ Q) :
      n.factorization q = (sources q).card +
        (∑ p ∈ sources q, ((1 + p ^ (ordCompl[q] (n.factorization p))).factorization q - 1)) +
        ∑ p ∈ sources q, (n.factorization p).factorization q := by
    obtain ⟨hmem, hq2, _⟩ := Finset.mem_filter.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hmem
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2.donor_balance hn hq2]
    calc
      _ = ∑ p ∈ sources q, (1 + ((1 + p ^ (ordCompl[q] (n.factorization p))).factorization q - 1) +
          (n.factorization p).factorization q) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun p _ => component_valuation hprime hq2
      _ = _ := by simp [Finset.sum_add_distrib]
  change (∑ q ∈ Q, n.factorization q) ≤ _
  rw [Finset.sum_congr rfl balance, Finset.sum_add_distrib, Finset.sum_add_distrib]
  exact Nat.add_le_add (Nat.add_le_add (hi n hn h9 other hb) (he n hn h9 other hb))
    (ht n hn h9 other hb)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1
