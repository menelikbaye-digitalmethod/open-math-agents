import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R3.H2.R1.H2
-- Credit: @Anuraag-Tripathi

/-! The portion below the cutoff contributes at most 2100 rises, by strict descent.
On the high portion, separate the steps whose cofactor is a power of two from
those that carry an odd prime factor. The parent lemma follows @Pixelstorm44's
descent proof in #48226. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1

open scoped BigOperators

private theorem parent_spec {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ((p + 1).primeFactors.sup id).Prime ∧ (p + 1).primeFactors.sup id ∣ p+1 ∧ (p + 1).primeFactors.sup id < p := by
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have d : 2 ∣ p+1 := by omega
  have mem : 2 ∈ (p+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d,by omega⟩
  obtain ⟨r,hr,eq⟩ := Finset.exists_mem_eq_sup (p+1).primeFactors ⟨2,mem⟩ id
  have hm : (p + 1).primeFactors.sup id ∈ (p+1).primeFactors := by simpa [eq] using hr
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hm
  refine ⟨rp,rd,?_⟩
  have ne : (p + 1).primeFactors.sup id ≠ p+1 := by
    rintro e
    rw [e] at rp
    have := hp.two_le
    have := (Nat.dvd_prime rp).mp d
    omega
  have le := Nat.le_of_dvd (Nat.succ_pos _) rd
  have diff : (p + 1).primeFactors.sup id ≠ p := by
    intro e
    rw [e] at rd
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp rd))
  omega


private theorem exists_counter (weight : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, f 2 = 0 ∧
      ∀ x, x.Prime → x ≠ 2 → f x = f ((x + 1).primeFactors.sup id) + weight x := by
  classical
  let body (x : ℕ) (prev : ∀ y < x, ℕ) : ℕ :=
    if hx : x.Prime ∧ x ≠ 2 then
      prev ((x + 1).primeFactors.sup id) (parent_spec hx.1 hx.2).2.2 + weight x
    else 0
  let f (x : ℕ) : ℕ := Nat.strongRec (motive := fun _ => ℕ) body x
  refine ⟨f, ?_, ?_⟩
  · change Nat.strongRec body 2 = 0
    rw [Nat.strongRec_eq]
    simp [body]
  · intro x hx h2
    change Nat.strongRec (motive := fun _ => ℕ) body x =
      f ((x + 1).primeFactors.sup id) + weight x
    rw [Nat.strongRec_eq]
    simp [body, hx, h2, f]

/-- Strict rises with no odd prime in the cofactor. -/
def H1 : Prop := let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
  let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
  let supplied := fun (t : Fin 1100221) (p : ℕ) => ∃ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
    (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
    4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
    16∣a ∧ a%64≠32 ∧ 31∣n ∧
    (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
    607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
    (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  let L := fun (p : ℕ) => (p+1).primeFactors.sup id
  let d := fun (p : ℕ) => (p+1)/L p
  ∀ t : Fin 1100221, ∃ K : ℕ, ∀ p : ℕ, supplied t p ∧ (p%4=3 ∨ 2100≤L p) →
    ∀ f : ℕ → ℕ, f 2=0 → (∀ x, x.Prime → x≠2 →
      f x = f (L x) + (if 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) = 1
        then 1 else 0)) → f p ≤ K

/-- Strict rises with an odd prime in the cofactor. -/
def H2 : Prop := let w := fun (U : Finset ℕ) => ∏ z ∈ U, ((z:ℚ)+1)/((z:ℚ)-2-(U.card:ℚ))
  let good := fun (U : Finset ℕ) => ∀ z ∈ U, 128 ≤ z ∧ U.card+3 ≤ z
  let supplied := fun (t : Fin 1100221) (p : ℕ) => ∃ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n/2^a) ∧
    (∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2 ∣ n) ∧ good S ∧ w S ≤ 2101/2097 ∧
    4∣a ∧ 3∣n ∧ 5∣n ∧ 7∣n ∧ 19∣n ∧
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      w N ≤ 2101/2097 → (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3=2) ∧
      ∀ z ∈ N, z%3=2 → Even (n.factorization z)) ∧
    16∣a ∧ a%64≠32 ∧ 31∣n ∧
    (∀ q : ℕ, q.Prime → q∣n → q<152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31) ∧
    607∣n ∧ 223∣n ∧ ¬433∣n ∧ ¬991∣n ∧ ¬1213∣n ∧ ¬1783∣n ∧ ¬3967∣n ∧
    (t:ℕ)∈S ∧ S.card≤44 ∧ p∈n.primeFactors ∧ p≠2 ∧ p∉S ∧ (∃ q∈S, p∣1+q^n.factorization q)
  let L := fun (p : ℕ) => (p+1).primeFactors.sup id
  let d := fun (p : ℕ) => (p+1)/L p
  ∀ t : Fin 1100221, ∃ K : ℕ, ∀ p : ℕ, supplied t p ∧ (p%4=3 ∨ 2100≤L p) →
    ∀ f : ℕ → ℕ, f 2=0 → (∀ x, x.Prime → x≠2 →
      f x = f (L x) + (if 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) ≠ 1
        then 1 else 0)) → f p ≤ K

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1.H2 := by
  intro dyadic branched t
  obtain ⟨K₁, h₁⟩ := dyadic t
  obtain ⟨K₂, h₂⟩ := branched t
  let L (x : ℕ) := (x + 1).primeFactors.sup id
  let d (x : ℕ) := (x + 1) / L x
  let binary (x : ℕ) := if 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) = 1 then 1 else 0
  let oddFactor (x : ℕ) := if 2100 ≤ L x ∧ d (L x) < d x ∧ ordCompl[2] (d x) ≠ 1 then 1 else 0
  obtain ⟨g, hg₂, hg⟩ := exists_counter binary
  obtain ⟨h, hh₂, hh⟩ := exists_counter oddFactor
  refine ⟨K₁ + K₂ + 2100, ?_⟩
  intro p hp f hf₂ hf
  have g_le := h₁ p hp g hg₂ hg
  have h_le := h₂ p hp h hh₂ hh
  have bound (x : ℕ) (hx : x.Prime) : f x ≤ g x + h x + min x 2100 := by
    clear dyadic branched h₁ h₂ g_le h_le hp
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases h2 : x = 2
      · subst x
        simp [hf₂]
      have par : (L x).Prime ∧ L x < x :=
        ⟨(parent_spec hx h2).1, (parent_spec hx h2).2.2⟩
      have prev := ih (L x) par.2 par.1
      have step : f x = f (L x) + (if d (L x) < d x then 1 else 0) := hf x hx h2
      have stepG : g x = g (L x) + binary x := hg x hx h2
      have stepH : h x = h (L x) + oddFactor x := hh x hx h2
      rw [step, stepG, stepH]
      by_cases high : 2100 ≤ L x
      · have hxHigh : 2100 ≤ x := high.trans par.2.le
        rw [min_eq_right high] at prev
        rw [min_eq_right hxHigh]
        by_cases rise : d (L x) < d x <;>
          by_cases pure : ordCompl[2] (d x) = 1 <;>
          simp [binary, oddFactor, high, rise, pure] <;> omega
      · have room : L x + 1 ≤ min x 2100 := le_min par.2 (by omega)
        rw [min_eq_left (by omega : L x ≤ 2100)] at prev
        simp [binary, oddFactor, high]
        split <;> omega
  have pp : p.Prime := by
    obtain ⟨n, S, hn, hns, spec, hgood, hw, h4, hn3, hn5, hn7, hn19, hsup,
      h16, h64, hn31, small, hn607, hn223, hn433, hn991, hn1213, hn1783, hn3967,
      ht, hcard, hpFactors, hp2, hpS, source⟩ := hp.1
    exact Nat.prime_of_mem_primeFactors hpFactors
  have hp_le := bound p pp
  have ceiling : min p 2100 ≤ 2100 := min_le_right _ _
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1
