import OMAStatements.S_oeis_a291690

-- Reduction of Sun's conjecture on simultaneous primitive roots.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a291690_R1

open Classical in
/-- A lower bound on the two separate counts of primitive roots in the interval. -/
def H1 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q → 400 < p*q →
    let I := Finset.Icc 1 (Nat.sqrt (4 * p * q + 1))
    let P := fun g : ℕ => orderOf (g : ZMod p) = p - 1
    let Q := fun g : ℕ => orderOf (g : ZMod q) = q - 1
    let α : ℚ := (Nat.totient (p - 1) : ℚ) / p
    let β : ℚ := (Nat.totient (q - 1) : ℚ) / q
    let t : ℚ := (11/20 : ℚ) * ((I.card : ℚ) * α * β)
    t ≤ (I.filter P).card * β + (I.filter Q).card * α - (I.card : ℚ) * α * β

open Classical in
/-- A lower bound for the signed sum of the centered primitive-root indicators. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → p < q → 400 < p*q →
    let I := Finset.Icc 1 (Nat.sqrt (4 * p * q + 1))
    let P := fun g : ℕ => orderOf (g : ZMod p) = p - 1
    let Q := fun g : ℕ => orderOf (g : ZMod q) = q - 1
    let α : ℚ := (Nat.totient (p - 1) : ℚ) / p
    let β : ℚ := (Nat.totient (q - 1) : ℚ) / q
    let t : ℚ := (11/20 : ℚ) * ((I.card : ℚ) * α * β)
    (-t) < ∑ g ∈ I, ((if P g then 1 else 0) - α) * ((if Q g then 1 else 0) - β)

lemma common_of_covariance {ι : Type*} (s : Finset ι) (P Q : ι → Prop)
    [DecidablePred P] [DecidablePred Q] (α β threshold : ℚ)
    (mass : threshold ≤ (s.filter P).card * β + (s.filter Q).card * α -
      (s.card : ℚ) * α * β)
    (covariance : -threshold < ∑ g ∈ s,
      ((if P g then 1 else 0) - α) * ((if Q g then 1 else 0) - β)) :
    ∃ g ∈ s, P g ∧ Q g := by
  by_contra! h
  have expand (g) (hg : g ∈ s) :
      ((if P g then 1 else 0) - α) * ((if Q g then 1 else 0) - β) =
      α * β - (if P g then 1 else 0) * β - (if Q g then 1 else 0) * α := by
    by_cases hp : P g
    · have hq := h g hg hp
      simp [hp, hq]
      ring
    · by_cases hq : Q g
      · simp [hp, hq]
        ring
      · simp [hp, hq]
  rw [Finset.sum_congr rfl expand] at covariance
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_boole,
    Finset.sum_const, nsmul_eq_mul] at covariance
  linarith


lemma primitive_of_checked_factors {p g : ℕ} (hp : p.Prime) (hg : g.Coprime p)
    (h : ∀ r : Fin p, 1 < r.val → r.val ∣ p-1 → (g^((p-1)/r.val)) % p ≠ 1) :
    orderOf (g : ZMod p) = p-1 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (Nat.sub_pos_of_lt hp.one_lt)
  · let : Fact p.Prime := ⟨hp⟩
    apply ZMod.pow_card_sub_one_eq_one
    exact fun hz => (hp.coprime_iff_not_dvd.mp hg.symm) ((ZMod.natCast_eq_zero_iff g p).mp hz)
  · intro r hr hd
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hd
    have hrlt : r < p := lt_of_le_of_lt hle (Nat.sub_lt hp.pos (by decide))
    intro he
    have hn : ((g ^ ((p-1)/r) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using he
    exact h ⟨r,hrlt⟩ hr.one_lt hd (by simpa [Nat.mod_eq_of_lt hp.one_lt] using
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp hn)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
lemma small_certificates :
    ∀ p : Fin 20, p.val.Prime → ∀ q : Fin (400/p.val+1), p.val<q.val →
      q.val.Prime → ∃ g : Fin 50, 0<g.val ∧ g.val^2≤4*p.val*q.val+1 ∧
        g.val.Coprime p.val ∧ g.val.Coprime q.val ∧
        (∀ r : Fin p.val, 1 < r.val → r.val ∣ p.val-1 → g.val^((p.val-1)/r.val) % p.val ≠ 1) ∧
        (∀ r : Fin q.val, 1 < r.val → r.val ∣ q.val-1 → g.val^((q.val-1)/r.val) % q.val ≠ 1) := by
  decide +kernel

lemma small_prime_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p<q) (hb : p*q ≤ 400) :
    ∃ g : ℕ, 0 < g ∧ g ^ 2 ≤ 4*p*q+1 ∧ orderOf (g : ZMod p) = p-1 ∧
      orderOf (g : ZMod q) = q-1 := by
  have hp20 : p<20 := by
    by_contra! h
    have hq21 : 21 ≤ q := by omega
    have := Nat.mul_le_mul h hq21
    omega
  have hqbound : q < 400/p+1 := by
    have : q ≤ 400/p := (Nat.le_div_iff_mul_le hp.pos).mpr (mul_comm p q ▸ hb)
    omega
  obtain ⟨g,hpos,hs,hcp,hcq,hep,heq⟩ := small_certificates ⟨p,hp20⟩ hp ⟨q,hqbound⟩ hpq hq
  exact ⟨g.val,hpos,hs,primitive_of_checked_factors hp hcp hep,primitive_of_checked_factors hq hcq heq⟩

lemma ordered_pair (h₁ : H1) (h₂ : H2)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ∃ g : ℕ, 0 < g ∧ g^2 ≤ 4*p*q+1 ∧ orderOf (g : ZMod p) = p-1 ∧
      orderOf (g : ZMod q) = q-1 := by
  classical
  by_cases hs : p*q ≤ 400
  · exact small_prime_pair hp hq hpq hs
  let I := Finset.Icc 1 (Nat.sqrt (4 * p * q + 1))
  let P := fun g : ℕ => orderOf (g : ZMod p) = p - 1
  let Q := fun g : ℕ => orderOf (g : ZMod q) = q - 1
  let α : ℚ := (Nat.totient (p - 1) : ℚ) / p
  let β : ℚ := (Nat.totient (q - 1) : ℚ) / q
  let t : ℚ := (11/20 : ℚ) * ((I.card : ℚ) * α * β)
  obtain ⟨g,hg,hp',hq'⟩ := common_of_covariance I P Q α β t
    (h₁ p q hp hq hpq (lt_of_not_ge hs)) (h₂ p q hp hq hpq (lt_of_not_ge hs))
  obtain ⟨hpos,hbound⟩ := Finset.mem_Icc.mp hg
  exact ⟨g,hpos,by simpa [pow_two] using Nat.le_sqrt.mp hbound,hp',hq'⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291690.main := by
  intro h₁ h₂ p q hp hq hpq
  rcases lt_or_gt_of_ne hpq with h | h
  · exact ordered_pair h₁ h₂ hp hq h
  · obtain ⟨g,hg,hs,hq',hp'⟩ := ordered_pair h₁ h₂ hq hp h
    exact ⟨g,hg,by simpa [mul_comm, mul_left_comm, mul_assoc] using hs,hp',hq'⟩

end OMA.R_oeis_a291690_R1
