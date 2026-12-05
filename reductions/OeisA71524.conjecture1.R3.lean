import FormalConjectures.OEIS.«71524»

/-! Split the odd-even prime incidence matrices by quadratic residues modulo five. -/

-- Reduction OeisA71524.conjecture1.R3 of Determinant of matrix with entries indicating primality of $i^2 + j^2$ — conjecture1
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA71524_conjecture1_R3

open Matrix

-- Parity decomposition by @Medrov, from R1.
private theorem blocks (m : ℕ) :
    |OeisA71524.a (2*m)| = Matrix.det (fun (i j : Fin m) => if ((2*i.val+1)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ^ 2 ∧
    |OeisA71524.a (2*m+1)| = Matrix.det (fun (i j : Fin m) => if ((2*i.val+3)^2 + (2*j.val+2)^2).Prime then (1:ℤ) else 0) ^ 2 := by
  let entry (i j : ℕ) : ℤ := if (i^2 + j^2).Prime then 1 else 0
  have entry_comm (i j : ℕ) : entry i j = entry j i := by simp [entry, add_comm]
  have entry_zero_of_even {i j : ℕ} (h : Even (i^2+j^2)) (hlt : 2 < i^2+j^2) :
      entry i j = 0 := by
    apply if_neg
    intro hp
    have := hp.even_iff.mp h
    omega
  have even_even (i j : ℕ) : entry (2*i+2) (2*j+2) = 0 := by
    refine entry_zero_of_even ?_ ?_
    · exact ⟨2*i^2+4*i+2*j^2+4*j+4, by ring⟩
    · have h : 2 ≤ (2*i+2) := by omega
      have hsq := Nat.pow_le_pow_left h 2
      omega
  have odd_odd (i j : ℕ) : entry (2*i+3) (2*j+1) = 0 := by
    refine entry_zero_of_even ?_ ?_
    · exact ⟨2*i^2+6*i+2*j^2+2*j+5, by ring⟩
    · have h : 3 ≤ (2*i+3) := by omega
      have hsq := Nat.pow_le_pow_left h 2
      omega
  let interleave (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2*m) := {
    toFun
      | .inl i => ⟨2*i.val, by omega⟩
      | .inr i => ⟨2*i.val+1, by omega⟩
    invFun i := if i.val % 2 = 0 then .inl ⟨i.val/2, by omega⟩ else .inr ⟨i.val/2, by omega⟩
    left_inv s := by cases s with
      | inl i => simp
      | inr i => simp; apply Fin.ext; dsimp; omega
    right_inv i := by
      by_cases h : i.val % 2 = 0
      · simp only [if_pos h]; apply Fin.ext; dsimp; omega
      · simp only [if_neg h]; apply Fin.ext; dsimp; omega }
  let cross (m shift : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
    entry (2*i.val + (2*shift+1)) (2*j.val+2)
  let raw (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => entry (i.val+1) (j.val+1)
  let surround (m : ℕ) : Fin m ⊕ (Fin 1 ⊕ Fin m) ≃ Option (Fin m ⊕ Fin m) := {
    toFun
      | .inl i => some (.inl i)
      | .inr (.inl _) => none
      | .inr (.inr j) => some (.inr j)
    invFun
      | none => .inr (.inl 0)
      | some (.inl i) => .inl i
      | some (.inr j) => .inr (.inr j)
    left_inv := by
      rintro (i | (j | k))
      · rfl
      · rw [Subsingleton.elim j 0]
      · rfl
    right_inv := by rintro (_ | (i | j)) <;> rfl }
  let around {m : ℕ} (e : Fin m ⊕ Fin m ≃ Fin (2*m)) :=
    ((surround m).trans e.optionCongr).trans (finSuccEquiv (2*m)).symm
  constructor
  ·
    let e := interleave m
    let f := (Equiv.sumComm (Fin m) (Fin m)).trans e
    let b := cross m 0
    let d : Matrix (Fin m) (Fin m) ℤ := fun i j => entry (2*i.val+1) (2*j.val+1)
    have hm : (raw (2*m)).submatrix e f = fromBlocks b d 0 b.transpose := by
      ext i j
      cases i with
      | inl i => cases j with
        | inl j => rfl
        | inr j => rfl
      | inr i => cases j with
        | inl j => exact even_even i.val j.val
        | inr j => exact entry_comm _ _
    change |(raw _).det| = b.det ^ 2
    rw [← abs_det_submatrix_equiv_equiv e f, hm, det_fromBlocks_zero₂₁, det_transpose,
      ← sq, abs_of_nonneg (sq_nonneg _)]
  ·
    let e := around ((Equiv.sumComm (Fin m) (Fin m)).trans (interleave m))
    let f := around (interleave m)
    let b := cross m 1
    let v : Matrix (Fin m) (Fin 1) ℤ := fun i _ => entry (2*i.val+2) 1
    let c : Matrix (Fin 1 ⊕ Fin m) (Fin m) ℤ := fun i j =>
      match i with
      | .inl _ => entry 1 (2*j.val+2)
      | .inr _ => 0
    have hm : (raw (2*m+1)).submatrix e f =
        fromBlocks b 0 c (fromBlocks 1 0 v b.transpose) := by
      ext i j
      rcases i with i | (i | i) <;> rcases j with j | (j | j)
      · rfl
      · exact odd_odd i.val 0
      · exact odd_odd i.val (j.val+1)
      · rfl
      · have : i = j := Subsingleton.elim _ _
        subst j
        change entry 1 1 = (1 : Matrix (Fin 1) (Fin 1) ℤ) i i
        simp [entry, Nat.prime_two]
      · exact (entry_comm _ _).trans (odd_odd j.val 0)
      · exact even_even i.val j.val
      · rfl
      · exact entry_comm _ _
    change |(raw _).det| = b.det ^ 2
    rw [← abs_det_submatrix_equiv_equiv e f, hm, det_fromBlocks_zero₁₂,
      det_fromBlocks_zero₁₂, det_one, one_mul, det_transpose, ← sq,
      abs_of_nonneg (sq_nonneg _)]

private theorem square_mod_five (n : ℕ) : n^2 % 5 = 0 ∨ n^2 % 5 = 1 ∨ n^2 % 5 = 4 := by
  rw [Nat.pow_mod]
  have cases : n%5 = 0 ∨ n%5 = 1 ∨ n%5 = 2 ∨ n%5 = 3 ∨ n%5 = 4 := by omega
  rcases cases with h | h | h | h | h <;> simp [h]

private theorem no_cross_prime {r c : ℕ} (hc : 4 ≤ c)
    (h : r^2%5 + c^2%5 = 5) : ¬ Nat.Prime (r^2+c^2) := by
  intro hp
  have divisible : 5 ∣ r^2+c^2 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, h]
  have eq := (Nat.dvd_prime_two_le hp (by norm_num)).mp divisible
  have large := Nat.pow_le_pow_left hc 2
  norm_num at large
  omega

/-- Each nonzero square class of columns is internally independent.
The column for the even integer 2 is reserved for the coupling step. -/
def H1 : Prop := ∀ m b : ℕ, b ≤ 1 → 28 < 2*m+b →
  let A : Matrix (Fin m) (Fin m) ℤ := fun i j =>
    if ((2*(i.val+b)+1)^2 + (2*j.val+2)^2).Prime then 1 else 0
  let c (j : Fin m) := (2*j.val+2)^2 % 5
  ∀ g : ℕ, (g = 1 ∨ g = 4) → ∀ u : Fin m → ℤ,
    (∀ j, j.val = 0 ∨ c j ≠ g → u j = 0) → A *ᵥ u = 0 → u = 0

/-- Images of the two nonzero square classes that vanish on their own row classes
have trivial intersection on the rows indexed by multiples of five. -/
def H2 : Prop := ∀ m b : ℕ, b ≤ 1 → 28 < 2*m+b →
  let A : Matrix (Fin m) (Fin m) ℤ := fun i j =>
    if ((2*(i.val+b)+1)^2 + (2*j.val+2)^2).Prime then 1 else 0
  let r (i : Fin m) := (2*(i.val+b)+1)^2 % 5
  let c (j : Fin m) := (2*j.val+2)^2 % 5
  ∀ u v : Fin m → ℤ,
    (∀ j, j.val = 0 ∨ c j ≠ 1 → u j = 0) →
    (∀ j, j.val = 0 ∨ c j ≠ 4 → v j = 0) →
    (∀ i, r i = 1 → (A *ᵥ u) i = 0) →
    (∀ i, r i = 4 → (A *ᵥ v) i = 0) →
    (∀ i, r i = 0 → (A *ᵥ u) i + (A *ᵥ v) i = 0) →
    ∀ i, r i = 0 → (A *ᵥ u) i = 0

/-- The columns for multiples of five and for 2 are independent modulo
the span of the remaining columns, with integral coefficients. -/
def H3 : Prop := ∀ m b : ℕ, b ≤ 1 → 28 < 2*m+b →
  let A : Matrix (Fin m) (Fin m) ℤ := fun i j =>
    if ((2*(i.val+b)+1)^2 + (2*j.val+2)^2).Prime then 1 else 0
  let c (j : Fin m) := (2*j.val+2)^2 % 5
  ∀ u v : Fin m → ℤ,
    (∀ j, j.val ≠ 0 → c j ≠ 0 → u j = 0) →
    (∀ j, j.val = 0 ∨ c j = 0 → v j = 0) →
    A *ᵥ (u + v) = 0 → u = 0

/-- Combine the three residue-class conditions for either parity block. -/
theorem cross_det_ne_zero (localInd : H1) (disjoint : H2) (coupling : H3)
    (m b : ℕ) (hb : b ≤ 1) (hm : 28 < 2*m+b) :
    (Matrix.det (fun i j : Fin m =>
      if ((2*(i.val+b)+1)^2 + (2*j.val+2)^2).Prime then (1 : ℤ) else 0)) ≠ 0 := by
  let A : Matrix (Fin m) (Fin m) ℤ := fun i j =>
    if ((2*(i.val+b)+1)^2 + (2*j.val+2)^2).Prime then 1 else 0
  let r (i : Fin m) := (2*(i.val+b)+1)^2 % 5
  let c (j : Fin m) := (2*j.val+2)^2 % 5
  have offBlock (x : Fin m → ℤ) (g : ℕ)
      (support : ∀ j, j.val = 0 ∨ c j ≠ g → x j = 0)
      (i : Fin m) (opposite : r i + g = 5) :
      (A *ᵥ x) i = 0 := by
    rw [mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    by_cases excluded : j.val = 0 ∨ c j ≠ g
    · rw [support j excluded, mul_zero]
    · obtain ⟨j0, jg⟩ := not_or.mp excluded
      have hg : c j = g := not_ne_iff.mp jg
      have noPrime : ¬ ((2*(i.val+b)+1)^2 + (2*j.val+2)^2).Prime :=
        no_cross_prime (by omega) (by change r i + c j = 5; rwa [hg])
      simp [A, noPrime]
  change A.det ≠ 0
  intro singular
  obtain ⟨x, nonzero, kernel⟩ := exists_mulVec_eq_zero_iff.mpr singular
  let u (j : Fin m) := if j.val ≠ 0 ∧ c j = 1 then x j else 0
  let v (j : Fin m) := if j.val ≠ 0 ∧ c j = 4 then x j else 0
  let w (j : Fin m) := if j.val = 0 ∨ c j = 0 then x j else 0
  have partition : w + (u + v) = x := by
    funext j
    by_cases j0 : j.val = 0
    · simp [u, v, w, j0]
    · rcases square_mod_five (2*j.val+2) with hj | hj | hj <;>
        change c j = _ at hj <;> simp [u, v, w, j0, hj]
  have supportedU (j : Fin m) (hj : j.val = 0 ∨ c j ≠ 1) : u j = 0 := by
    rcases hj with hj | hj <;> simp [u, hj]
  have supportedV (j : Fin m) (hj : j.val = 0 ∨ c j ≠ 4) : v j = 0 := by
    rcases hj with hj | hj <;> simp [v, hj]
  have supportedW (j : Fin m) (hj : j.val ≠ 0) (hc : c j ≠ 0) : w j = 0 := by
    simp [w, hj, hc]
  have supportedUV (j : Fin m) (hj : j.val = 0 ∨ c j = 0) : (u+v) j = 0 := by
    rcases hj with hj | hj <;> simp [u, v, hj]
  have grouped : A *ᵥ (w + (u + v)) = 0 := by rwa [partition]
  have wZero : w = 0 := coupling m b hb hm w (u + v) supportedW supportedUV grouped
  have uvZero : A *ᵥ u + A *ᵥ v = 0 := by
    simpa only [wZero, zero_add, mulVec_add] using grouped
  have rowSum (i : Fin m) : (A *ᵥ u) i + (A *ᵥ v) i = 0 := congrFun uvZero i
  have uOff (i : Fin m) (hi : r i = 4) : (A *ᵥ u) i = 0 :=
    offBlock u 1 supportedU i (by rw [hi])
  have vOff (i : Fin m) (hi : r i = 1) : (A *ᵥ v) i = 0 :=
    offBlock v 4 supportedV i (by rw [hi])
  have uOwn (i : Fin m) (hi : r i = 1) : (A *ᵥ u) i = 0 := by
    simpa only [vOff i hi, add_zero] using rowSum i
  have vOwn (i : Fin m) (hi : r i = 4) : (A *ᵥ v) i = 0 := by
    simpa only [uOff i hi, zero_add] using rowSum i
  have uBridge : ∀ i, r i = 0 → (A *ᵥ u) i = 0 :=
    disjoint m b hb hm u v supportedU supportedV uOwn vOwn (fun i _ => rowSum i)
  have uImage : A *ᵥ u = 0 := by
    funext i
    rcases square_mod_five (2*(i.val+b)+1) with hi | hi | hi
    · exact uBridge i hi
    · exact uOwn i hi
    · exact uOff i hi
  have vImage : A *ᵥ v = 0 := by simpa only [uImage, zero_add] using uvZero
  have uZero := localInd m b hb hm 1 (Or.inl rfl) u supportedU uImage
  have vZero := localInd m b hb hm 4 (Or.inr rfl) v supportedV vImage
  apply nonzero
  rw [← partition, wZero, uZero, vZero, add_zero, add_zero]

theorem main : H1 → H2 → H3 → type_of% @OeisA71524.conjecture1 := by
  intro h1 h2 h3 n hn singular
  let m := n / 2
  obtain ⟨evenBlock, oddBlock⟩ := blocks m
  rcases Nat.mod_two_eq_zero_or_one n with parity | parity
  · have hn' : n = 2*m := by dsimp [m]; omega
    have regular := cross_det_ne_zero h1 h2 h3 m 0 (by omega) (by omega)
    rw [← hn', singular, abs_zero] at evenBlock
    exact pow_ne_zero 2 (by simpa using regular) evenBlock.symm
  · have hn' : n = 2*m+1 := by dsimp [m]; omega
    have regular := cross_det_ne_zero h1 h2 h3 m 1 (by omega) (by omega)
    rw [← hn', singular, abs_zero] at oddBlock
    have eq (i : Fin m) : 2*(i.val+1)+1 = 2*i.val+3 := by omega
    exact pow_ne_zero 2 (by simpa only [eq] using regular) oddBlock.symm

end OMA.R_OeisA71524_conjecture1_R3
