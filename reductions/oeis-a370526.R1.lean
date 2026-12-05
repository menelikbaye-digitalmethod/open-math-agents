import OMAStatements.S_oeis_a370526

/-!
A periodically repeating sequence of division exponents forces the integer
orbit to repeat with the very same period.  The proof compares an orbit
with its translate using a two-by-two determinant.
-/

namespace OMA.R_oeis_a370526_R1
open OMA.S_oeis_a370526

private theorem exact_step (n k i : ℕ) :
    3 ^ padicValNat 3 (b n k i + b n k (i+1)) * b n k (i+2) =
      b n k i + b n k (i+1) := by
  change _ * ((_ : ℕ) / _) = _
  rw [Nat.mul_comm, Nat.div_mul_cancel pow_padicValNat_dvd]

private theorem term_pos {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ∀ i, 0 < b n k i
  | 0 => hn
  | 1 => hk
  | i+2 => by
    have h := exact_step n k i
    have hi := term_pos hn hk i
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at h
    omega

private theorem term_unit {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (i : ℕ) : ¬ 3 ∣ b n k (i+2) := by
  have h := term_pos hn hk i
  have hsum : b n k i + b n k (i+1) ≠ 0 := by omega
  have hfree := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hsum
  change ¬ 3 ∣ (b n k i + b n k (i+1)) / 3 ^ Nat.factorization _ 3 at hfree
  rwa [Nat.factorization_def _ (by decide : Nat.Prime 3)] at hfree

private theorem stable_gcd {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {i : ℕ} (hi : 2 ≤ i) (q : ℕ) :
    (b n k (i+q)).gcd (b n k (i+q+1)) = (b n k i).gcd (b n k (i+1)) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    let j := i+q
    have hu : ¬ 3 ∣ b n k (j+1) := by
      obtain ⟨l, hl⟩ : ∃ l, j+1=l+2 := ⟨j-1, by dsimp [j]; omega⟩
      rw [hl]
      exact term_unit hn hk l
    have hc := (Nat.Prime.coprime_pow_of_not_dvd
      (m := padicValNat 3 (b n k j + b n k (j+1))) (by decide : Nat.Prime 3) hu).symm
    change (b n k (j+1)).gcd (b n k (j+2)) = _
    rw [← hc.gcd_mul_left_cancel_right, exact_step, Nat.gcd_add_self_right, Nat.gcd_comm]
    exact ih

private theorem forced_division {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {i : ℕ} (hi : 2 ≤ i) :
    1 < 3 ^ padicValNat 3 (b n k i + b n k (i+1)) ∨
    1 < 3 ^ padicValNat 3 (b n k (i+1) + b n k (i+2)) := by
  by_contra! h
  have a := exact_step n k i
  have b' := exact_step n k (i+1)
  have p : 3 ^ padicValNat 3 (b n k i + b n k (i+1)) = 1 :=
    Nat.le_antisymm h.1 (Nat.one_le_pow _ _ (by decide))
  have p' : 3 ^ padicValNat 3 (b n k (i+1) + b n k (i+2)) = 1 :=
    Nat.le_antisymm h.2 (Nat.one_le_pow _ _ (by decide))
  rw [p, one_mul] at a
  rw [p', one_mul] at b'
  obtain ⟨j, rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
  have u := term_unit hn hk j
  have v := term_unit hn hk (j+1)
  have w := term_unit hn hk (j+2)
  have x := term_unit hn hk (j+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at a b' u v w x
  have hm : b n k (j+2) % 3 = 1 ∨ b n k (j+2) % 3 = 2 := by omega
  have hm' : b n k (j+3) % 3 = 1 ∨ b n k (j+3) % 3 = 2 := by omega
  rcases hm with h | h <;> rcases hm' with h' | h' <;> omega

/-- A sequence of integral magnitudes cannot contract indefinitely. -/
private theorem contraction (v d : ℕ → ℕ) (N : ℕ)
    (hrec : ∀ i ≥ N, v i = d i * v (i+1))
    (hpos : ∀ i, 0 < d i)
    (hforce : ∀ i ≥ N, 1 < d i ∨ 1 < d (i+1)) (i : ℕ) (hi : N ≤ i) :
    v i = 0 := by
  by_contra hz
  have h₁ := hrec i hi
  have h₂ := hrec (i+1) (by omega)
  have heq : v i = (d i * d (i+1)) * v (i+2) := by
    calc
      v i = d i * v (i+1) := h₁
      _ = _ := by rw [h₂, Nat.mul_assoc]
  have hgt : 1 < d i * d (i+1) := by
    rcases hforce i hi with h | h
    · exact lt_of_lt_of_le h (Nat.le_mul_of_pos_right _ (hpos _))
    · exact lt_of_lt_of_le h (Nat.le_mul_of_pos_left _ (hpos _))
  have hz' : 0 < v (i+2) := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at heq
    exact hz heq
  have hlt : v (i+2) < v i := by
    rw [heq]
    simpa using (Nat.mul_lt_mul_of_pos_right hgt hz')
  exact hz'.ne' (contraction v d N hrec hpos hforce (i+2) (by omega))
termination_by v i

private theorem recover_first {a b' c d : ℕ} (ha : 0 < a)
    (hcross : a*d = c*b') (hg : c.gcd d = a.gcd b') : a = c := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left b' ha)
  calc
    a * a.gcd b' = a * c.gcd d := by rw [hg]
    _ = (a*c).gcd (a*d) := (Nat.gcd_mul_left ..).symm
    _ = (c*a).gcd (c*b') := by rw [hcross, Nat.mul_comm a c]
    _ = c * a.gcd b' := Nat.gcd_mul_left ..

/-- Rigidity of the division itinerary, with no increase of preperiod or period
once the starting pair consists of units modulo three. -/
theorem of_periodic_exponents {n k N q : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hN : 2 ≤ N)
    (hp : ∀ i ≥ N, padicValNat 3 (b n k (i+q) + b n k (i+q+1)) =
                       padicValNat 3 (b n k i + b n k (i+1))) :
    ∀ i ≥ N, b n k (i+q) = b n k i := by
  let u := b n k
  let d := fun i => 3 ^ padicValNat 3 (u i + u (i+1))
  let det := fun i => (u i : ℤ) * u (i+q+1) - (u (i+1) : ℤ) * u (i+q)
  have hrec (i : ℕ) (hi : N ≤ i) : (det i).natAbs = d i * (det (i+1)).natAbs := by
    have h₀ : (d i : ℤ) * u (i+2) = u i + (u (i+1) : ℤ) := by
      exact_mod_cast exact_step n k i
    have hs := exact_step n k (i+q)
    rw [hp i hi] at hs
    have h₁ : (d i : ℤ) * u (i+q+2) = u (i+q) + (u (i+q+1) : ℤ) := by
      exact_mod_cast hs
    have hid : (d i : ℤ) * det (i+1) = -det i := by
      dsimp only [det]
      rw [show i+1+q = i+q+1 by omega, show i+q+1+1 = i+q+2 by omega]
      linear_combination (u (i+1) : ℤ) * h₁ - (u (i+q+1) : ℤ) * h₀
    simpa [Int.natAbs_mul] using (congrArg Int.natAbs hid).symm
  intro i hi
  have hz := contraction (fun j => (det j).natAbs) d N hrec
    (fun j => by dsimp [d]; positivity)
    (fun j hj => forced_division hn hk (by omega : 2 ≤ j)) i hi
  have hdet : det i = 0 := Int.natAbs_eq_zero.mp hz
  have hc : (u i : ℤ) * u (i+q+1) = (u (i+q) : ℤ) * u (i+1) := by
    dsimp only [det] at hdet
    linarith only [hdet, mul_comm (u (i+1) : ℤ) (u (i+q) : ℤ)]
  exact (recover_first (term_pos hn hk i) (by exact_mod_cast hc)
    (stable_gcd hn hk (by omega : 2 ≤ i) q)).symm

private theorem multiple_period (A : ℕ → Prop) {N q : ℕ}
    (h : ∀ i ≥ N, A (i+q) ↔ A i) (k i : ℕ) (hi : N ≤ i) :
    A (i + q*k) ↔ A i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact (h _ (by omega)).trans ih

/-- Synchronize finitely many divisibility traces by a common multiple. -/
private theorem synchronize (A : ℕ → ℕ → Prop)
    (h : ∀ t, ∃ N q : ℕ, 0 < q ∧ ∀ i ≥ N, A t (i+q) ↔ A t i) :
    ∀ B : ℕ, ∃ N q : ℕ, 0 < q ∧
      ∀ t < B, ∀ i ≥ N, A t (i+q) ↔ A t i := by
  intro B
  induction B with
  | zero => exact ⟨0,1,by decide,by omega⟩
  | succ B ih =>
    obtain ⟨N,q,hq,h₁⟩ := ih
    obtain ⟨M,p,hp,h₂⟩ := h B
    refine ⟨max N M,q*p,Nat.mul_pos hq hp,?_⟩
    intro t ht i hi
    by_cases old : t < B
    · exact multiple_period _ (h₁ t old) p i (by omega)
    · have ht' : t = B := by omega
      rw [ht', Nat.mul_comm q p]
      exact multiple_period _ h₂ q i (by omega)

private theorem threshold {a : ℕ} (ha : a ≠ 0) (t : ℕ) :
    3^t ∣ a ↔ t ≤ padicValNat 3 a := by
  rw [Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) ha,
      Nat.factorization_def _ (by decide : Nat.Prime 3)]

/-- Every orbit omits at least one power of three as a divisor of its adjacent sums. -/
def H1 : Prop := ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∃ t : ℕ,
  ∀ i, ¬ 3^t ∣ b n k i + b n k (i+1)

/-- For each fixed power of three, the indices at which it divides an adjacent sum
form an eventually periodic set. -/
def H2 : Prop := ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → ∀ t : ℕ,
  ∃ N q : ℕ, 0 < q ∧ ∀ i ≥ N,
    (3^t ∣ b n k (i+q) + b n k (i+q+1) ↔ 3^t ∣ b n k i + b n k (i+1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370526.main := by
  intro hb ht n k hn hk
  let a := fun i => b n k i + b n k (i+1)
  have nonzero (i) : a i ≠ 0 := by dsimp [a]; have := term_pos hn hk i; omega
  obtain ⟨B,hB⟩ := hb n k hn hk
  have bounded (i) : padicValNat 3 (a i) < B :=
    Nat.lt_of_not_ge (fun h => hB i ((threshold (nonzero i) B).mpr h))
  obtain ⟨N,q,hq,hq'⟩ := synchronize (fun t i => 3^t ∣ a i) (ht n k hn hk) B
  refine ⟨max N 2,q,hq,of_periodic_exponents hn hk (by omega) ?_⟩
  intro i hi
  change padicValNat 3 (a (i+q)) = padicValNat 3 (a i)
  have same (t) (h : t < B) : t ≤ padicValNat 3 (a (i+q)) ↔ t ≤ padicValNat 3 (a i) := by
    rw [← threshold (nonzero (i+q)), ← threshold (nonzero i)]
    exact hq' t h i (by omega)
  exact Nat.le_antisymm ((same _ (bounded _)).mp le_rfl) ((same _ (bounded _)).mpr le_rfl)

end OMA.R_oeis_a370526_R1
