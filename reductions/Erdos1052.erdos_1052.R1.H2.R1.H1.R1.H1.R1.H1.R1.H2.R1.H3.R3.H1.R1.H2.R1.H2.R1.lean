import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1

/-!
# The 2^256 gap only depends on the power of two in the successor product

Write `∏ (p+1) = 2^v * s` with `s` odd. The divisibility hypothesis then gives
a cofactor `m` with `3^7 * ∏_{p ≠ 547} p = s * m`, and

  `2188 * ∏ (p+1) = 1094 * s * 2^(v+1)`,   `4374 * ∏ p = 1094 * s * m`.

So the hypothesis of the gap is `2^(v+1) < m` and its conclusion is
`(2^256+1) * 2^(v+1) < 2^256 * m`. Since `m` is an integer, the conclusion is
automatic for `v ≤ 254`, and for `v = 255` it can only fail when
`m = 2^256+1`. Two cases remain.

* `H1` (`v = 255`, `m = 2^256+1`): a finite successor path. The prime
  `1238926361552897` divides `2^256+1`, so it lies in `P`. Its successor is
  `2 * 3 * 206487726925483`, the next one is `4 * 11621 * 4442124751`, then
  `11622 = 2 * 3 * 13 * 149` and `150 = 2 * 3 * 5^2`, while `5^2` cannot divide
  a product of distinct primes.
* `H2` (`v ≥ 256`): the same gap in cofactor form, with the seed kept.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1

/-- The successor product has exactly 255 factors of two and the cofactor is
the eighth Fermat number. -/
def H1 : Prop := ∀ (P : Finset ℕ) (s : ℕ),
  (∀p∈P,p.Prime ∧ 3<p) →
  ({5,7,23,137,547} : Finset ℕ)⊆P →
  (∏p∈P,(p+1))=2^255*s →
  3^7*(∏p∈P.erase 547,p)=s*(2^256+1) →
  False

/-- The gap in cofactor form when the successor product has at least 256
factors of two. -/
def H2 : Prop := ∀ (P : Finset ℕ) (v s m : ℕ),
  (∀p∈P,p.Prime ∧ 3<p) →
  ({5,7,23,137,547} : Finset ℕ)⊆P →
  (∃q∈P, q<2^258 ∧ q%3=2 ∧ q%2097152=1 ∧
    ∃t k : ℕ, 20≤t ∧ t≤244 ∧ 2048<k ∧ q=k*2^(t+2)+1 ∧ q∣2^(2^t)+1) →
  256≤v →
  (∏p∈P,(p+1))=2^v*s →
  3^7*(∏p∈P.erase 547,p)=s*m →
  2^(v+1) < m →
  (2^256+1)*2^(v+1)<2^256*m

/-- An integer strictly above `X` clears the relative gap `1/B` once `X < B`. -/
theorem integer_gap {B X m : ℕ} (hX : X<B) (hm : X < m) : (B+1)*X<B*m := by
  have h : B*(X+1)≤B*m := Nat.mul_le_mul_left B hm
  nlinarith only [h,hX]

/-- At `X = B` the only integer inside the gap is `B+1`. -/
theorem exact_case {B m : ℕ} (hB : 0<B) (hm : B < m) (close : B*m≤(B+1)*B) : m=B+1 := by
  rw [Nat.mul_comm (B+1) B] at close
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left close hB) hm

/-- Both sides of the gap carry the common factor `1094 * s`. -/
theorem scale {B S N s X m : ℕ} (hs : 0<s) (e₁ : 2188*S=1094*(s*X))
    (e₂ : 4374*N=1094*(s*m)) (key : (B+1)*X<B*m) : (B+1)*2188*S<B*4374*N := by
  have h := Nat.mul_lt_mul_of_pos_left key (Nat.mul_pos (by decide : 0<1094) hs)
  calc
    (B+1)*2188*S = (B+1)*(2188*S) := by ring
    _ = 1094*s*((B+1)*X) := by rw [e₁]; ring
    _ < 1094*s*(B*m) := h
    _ = B*(4374*N) := by rw [e₂]; ring
    _ = B*4374*N := by ring

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1.H2 := by
  intro fermat large P pr anchors ledger seed strict
  obtain ⟨a,hdiv⟩ := ledger
  have hSpos : 0<∏p∈P,(p+1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  obtain ⟨v,s,hodd,hS⟩ := Nat.exists_eq_pow_mul_and_not_dvd hSpos.ne' 2 (by decide)
  have hN : 547*∏p∈P.erase 547,p = ∏p∈P,p :=
    Finset.mul_prod_erase P (fun p : ℕ => p) (anchors (by decide))
  have hs : 0<s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (h ▸ dvd_zero 2) hodd
    · exact h
  have cop : Nat.Coprime s (2^a) :=
    Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd).symm
  have hsd : s∣3^7*(∏p∈P.erase 547,p)*2^a := by
    have h := (Dvd.intro_left _ hS.symm).trans hdiv
    rwa [show 2^a*3^7*(∏p∈P.erase 547,p) = 3^7*(∏p∈P.erase 547,p)*2^a by ring] at h
  obtain ⟨m,hm⟩ := cop.dvd_of_dvd_mul_right hsd
  have e₁ : 2188*∏p∈P,(p+1) = 1094*(s*2^(v+1)) := by rw [hS,pow_succ]; ring
  have e₂ : 4374*∏p∈P,p = 1094*(s*m) := by rw [← hN,← hm]; ring
  have hXm : 2^(v+1) < m := by
    by_contra! h
    have le := Nat.mul_le_mul_left s h
    linarith only [strict,e₁,e₂,le]
  refine scale hs e₁ e₂ ?_
  rcases Nat.lt_trichotomy v 255 with lt | eq | gt
  · exact integer_gap (Nat.pow_lt_pow_right (by decide) (by omega)) hXm
  · have hv : (2:ℕ)^(v+1) = 2^256 := by rw [eq]
    rw [hv] at hXm ⊢
    by_contra! close
    have hmeq := exact_case (by positivity) hXm close
    subst hmeq
    subst eq
    exact fermat P s pr anchors hS hm
  · exact large P v s (m := m) pr anchors seed (by omega) hS hm hXm

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1_H2_R1
