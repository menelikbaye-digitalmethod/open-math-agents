import OMAStatements.S_oeis_a358149

-- Credit: @perturbedmuffin
namespace OMA.R_oeis_a358149_R1

/-- A lower bound for six simultaneous primes in a box of variable gaps.
The expected order is X/m²¹. This estimate imposes no consecutivity. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, M < m ∧
    let X := 2^(m^4)
    let p (z : ℕ × ℕ × ℕ × ℕ) := 30*z.1 + 11
    let q (z : ℕ × ℕ × ℕ × ℕ) := p z + 30*z.2.1 + 2
    let r (z : ℕ × ℕ × ℕ × ℕ) := q z + 30*z.2.2.1 + 4
    let s (z : ℕ × ℕ × ℕ × ℕ) := r z + 30*z.2.2.2 + 2
    let B := (Finset.Ico X (2*X)).product
      ((Finset.range m).product ((Finset.range m).product (Finset.range m)))
    let T := B.filter fun z => (p z).Prime ∧ (q z).Prime ∧ (r z).Prime ∧ (s z).Prime ∧
      (18*z.1 + 6*z.2.1 + 7).Prime ∧ (18*z.1 + 18*z.2.1 + 18*z.2.2.1 + 12*z.2.2.2 + 11).Prime
    X ≤ m^22 * T.card

/-- Upper bound on incidences with a seventh intervening prime in the same box.
The expected order is X/m²⁴, one power of m below this estimate. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    let X := 2^(m^4)
    let p (z : ℕ × ℕ × ℕ × ℕ) := 30*z.1 + 11
    let q (z : ℕ × ℕ × ℕ × ℕ) := p z + 30*z.2.1 + 2
    let r (z : ℕ × ℕ × ℕ × ℕ) := q z + 30*z.2.2.1 + 4
    let s (z : ℕ × ℕ × ℕ × ℕ) := r z + 30*z.2.2.2 + 2
    let B := (Finset.Ico X (2*X)).product
      ((Finset.range m).product ((Finset.range m).product (Finset.range m)))
    let T := B.filter fun z => (p z).Prime ∧ (q z).Prime ∧ (r z).Prime ∧ (s z).Prime ∧
      (18*z.1 + 6*z.2.1 + 7).Prime ∧ (18*z.1 + 18*z.2.1 + 18*z.2.2.1 + 12*z.2.2.2 + 11).Prime
    let extra (z : ℕ × ℕ × ℕ × ℕ) := ((Finset.Ioo (p z) (s z)).filter
      fun a => a.Prime ∧ a ≠ q z ∧ a ≠ r z).card
    m^23 * (∑ z ∈ T, extra z) ≤ X

theorem consecutive_prime_rank {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hgap : ∀ a, p < a → a < q → ¬a.Prime) :
    Nat.nth Nat.Prime (Nat.primeCounting' p + 1) = q ∧
      Nat.primeCounting' q = Nat.primeCounting' p + 1 := by
  have hcount : Nat.count Nat.Prime q = Nat.count Nat.Prime (p+1) := by
    apply le_antisymm _ (Nat.count_monotone _ hpq)
    apply le_of_not_gt
    intro hlt
    obtain ⟨a, ha, hpa⟩ := Nat.exists_of_count_lt_count hlt
    exact hgap a ha.1 ha.2 hpa
  have hindex : Nat.primeCounting' q = Nat.primeCounting' p + 1 :=
    hcount.trans (Nat.count_succ_eq_succ_count_iff.mpr hp)
  exact ⟨hindex ▸ Nat.nth_count hq, hindex⟩

theorem consecutive_four {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hs : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (gpq : ∀ a, p < a → a < q → ¬a.Prime) (gqr : ∀ a, q < a → a < r → ¬a.Prime)
    (grs : ∀ a, r < a → a < s → ¬a.Prime) :
    let k := Nat.primeCounting' p
    Nat.nth Nat.Prime k = p ∧ Nat.nth Nat.Prime (k+1) = q ∧
      Nat.nth Nat.Prime (k+2) = r ∧ Nat.nth Nat.Prime (k+3) = s := by
  obtain ⟨h₁, eq₁⟩ := consecutive_prime_rank hp hq hpq gpq
  obtain ⟨h₂, eq₂⟩ := consecutive_prime_rank hq hr hqr gqr
  obtain ⟨h₃, _⟩ := consecutive_prime_rank hr hs hrs grs
  rw [eq₁] at h₂ eq₂
  rw [eq₂] at h₃
  exact ⟨Nat.nth_count hp, h₁, h₂, h₃⟩

theorem exists_unspoiled {α : Type*} (T : Finset α) (bad : α → ℕ) (m X : ℕ)
    (hm : 1 < m) (hX : 0 < X) (lower : X ≤ m^22 * T.card)
    (upper : m^23 * (∑ z ∈ T, bad z) ≤ X) :
    ∃ z ∈ T, bad z = 0 := by
  by_contra! h
  have hc : T.card ≤ ∑ z ∈ T, bad z := by
    simpa using Finset.sum_le_sum (fun z hz => Nat.one_le_iff_ne_zero.mpr (h z hz))
  have hpos : 0 < m^22 * T.card := hX.trans_le lower
  have hlt : m^22 * T.card < m * (m^22 * T.card) := by
    simpa using Nat.mul_lt_mul_of_pos_right hm hpos
  have hle : m^23 * T.card ≤ m^22 * T.card :=
    ((Nat.mul_le_mul_left _ hc).trans upper).trans lower
  rw [show m^23 * T.card = m * (m^22 * T.card) by ring] at hle
  exact hlt.not_ge hle

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358149.main := by
  intro lower ⟨M, upper⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨m, hm, h₁⟩ := lower (Nat.nth Nat.Prime N + M + 2)
  have h₂ := upper m (by omega)
  let X := 2^(m^4)
  let p (z : ℕ × ℕ × ℕ × ℕ) := 30*z.1 + 11
  let q (z : ℕ × ℕ × ℕ × ℕ) := p z + 30*z.2.1 + 2
  let r (z : ℕ × ℕ × ℕ × ℕ) := q z + 30*z.2.2.1 + 4
  let s (z : ℕ × ℕ × ℕ × ℕ) := r z + 30*z.2.2.2 + 2
  let B := (Finset.Ico X (2*X)).product
    ((Finset.range m).product ((Finset.range m).product (Finset.range m)))
  let T := B.filter fun z => (p z).Prime ∧ (q z).Prime ∧ (r z).Prime ∧ (s z).Prime ∧
    (18*z.1 + 6*z.2.1 + 7).Prime ∧ (18*z.1 + 18*z.2.1 + 18*z.2.2.1 + 12*z.2.2.2 + 11).Prime
  let extra (z : ℕ × ℕ × ℕ × ℕ) := ((Finset.Ioo (p z) (s z)).filter
    fun a => a.Prime ∧ a ≠ q z ∧ a ≠ r z).card
  change X ≤ m^22 * T.card at h₁
  change m^23 * (∑ z ∈ T, extra z) ≤ X at h₂
  obtain ⟨z, hz, he⟩ := exists_unspoiled T extra m X (by omega) (by dsimp [X]; positivity) h₁ h₂
  obtain ⟨hb, hp, hq, hr, hs, hleft, hright⟩ := Finset.mem_filter.mp hz
  have ht : X ≤ z.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hb).1).1
  have hpq : p z < q z := by dsimp [q]; omega
  have hqr : q z < r z := by dsimp [r]; omega
  have hrs : r z < s z := by dsimp [s]; omega
  have gap (a : ℕ) (ha : p z < a) (hb : a < s z) (hq' : a ≠ q z) (hr' : a ≠ r z) : ¬a.Prime := by
    intro hprime
    apply Finset.notMem_empty a
    rw [← Finset.card_eq_zero.mp he]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨ha,hb⟩, hprime, hq', hr'⟩
  obtain ⟨ip, iq, ir, is'⟩ := consecutive_four hp hq hr hs hpq hqr hrs
    (fun a h h' => gap a h (by omega) (by omega) (by omega))
    (fun a h h' => gap a (by omega) (by omega) (by omega) (by omega))
    (fun a h h' => gap a (by omega) h' (by omega) (by omega))
  refine ⟨Nat.primeCounting' (p z), ?_, ?_⟩
  · change 5 ∣ 2 * Nat.nth Nat.Prime _ + Nat.nth Nat.Prime _ ∧ _
    rw [ip, iq, ir, is']
    have l : 2*p z + q z = 5*(18*z.1 + 6*z.2.1 + 7) := by dsimp [p,q]; ring
    have u : r z + 2*s z = 5*(18*z.1 + 18*z.2.1 + 18*z.2.2.1 + 12*z.2.2.2 + 11) := by
      dsimp [p,q,r,s]; ring
    simpa [l,u] using And.intro hleft hright
  · by_contra! h
    have hle := Nat.nth_monotone Nat.infinite_setOfPred_prime h
    rw [ip] at hle
    have hpow : m ≤ m^4 := Nat.le_self_pow (by decide) m
    have hx : m^4 < X := Nat.lt_two_pow_self
    change 30*z.1+11 ≤ Nat.nth Nat.Prime N at hle
    omega

end OMA.R_oeis_a358149_R1
