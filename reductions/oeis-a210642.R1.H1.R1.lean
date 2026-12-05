import OMAReductions.R_oeis_a210642_R1

/-!
# A lower-half factorial table for OEIS A210642

Source: https://oeis.org/A210642
Credit: @William7743

For a prime p = 2h+1, Wilson reflection pairs indices k and 2h-k.
A candidate n = 2h-t with t < h is the first occurrence of its factorial
residue precisely when two tests pass. The reciprocal target is absent from
the lower half, and t is the last occurrence of its signed factorial in
the reflected table. Both tables use factorials only up to h and serve
every candidate n for this prime.
-/

namespace OMA.R_oeis_a210642_R1_H1_R1

/-- Complementary factorials modulo a prime, including both boundary indices. -/
theorem factorial_reflection {p j : ℕ} (hp : p.Prime) (hj : j < p) :
    ((p - 1 - j).factorial : ZMod p) * (j.factorial : ZMod p) =
      (-1 : ZMod p) ^ (j + 1) := by
  induction j with
  | zero => simpa only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      Nat.zero_add, pow_one] using @ZMod.wilsons_lemma p ⟨hp⟩
  | succ j ih =>
    have hprev := ih (by omega)
    have hsub : p - 1 - j = (p - 1 - (j + 1)) + 1 := by omega
    have hsum : (p - 1 - j) + (j + 1) = p := by omega
    have hneg : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, hsum, ZMod.natCast_self]
    have hfac : ((p - 1 - j).factorial : ZMod p) =
        -((j + 1 : ℕ) : ZMod p) * ((p - 1 - (j + 1)).factorial : ZMod p) := by
      conv_lhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub, hneg]
    rw [hfac] at hprev
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    calc
      _ = -(-((j + 1 : ℕ) : ZMod p) * ((p - 1 - (j + 1)).factorial : ZMod p)
          * (j.factorial : ZMod p)) := by ring
      _ = _ := by rw [hprev, mul_neg_one]

private theorem signed_reflection (p : ℕ) (prime : p.Prime) (j : ℕ) (hj : j < p) :
    ((p-1-j).factorial : ZMod p) * ((-1 : ZMod p)^j * (j.factorial : ZMod p)) = -1 := by
  calc
    _ = (-1 : ZMod p)^j * (((p-1-j).factorial : ZMod p) * (j.factorial : ZMod p)) := by ring
    _ = (-1 : ZMod p)^(j+(j+1)) := by rw [factorial_reflection prime hj, ← pow_add]
    _ = -1 := (show Odd (j+(j+1)) from ⟨j,by omega⟩).neg_one_pow

private theorem equal_partners {K : Type*} [Field K] {a b u v : K}
    (ha : a*u = -1) (hb : b*v = -1) : a = b ↔ u = v := by
  have an : a ≠ 0 := by rintro rfl; simp at ha
  have vn : v ≠ 0 := by rintro rfl; simp at hb
  constructor
  · rintro rfl
    exact mul_left_cancel₀ an (ha.trans hb.symm)
  · rintro rfl
    exact mul_right_cancel₀ vn (ha.trans hb.symm)

/-- Every index in the upper half can be tested by the same two lower-half tables. -/
theorem half_table_iff {p h t : ℕ} (prime : p.Prime) (ph : p = 2*h+1) (ht : t < h) :
    let n := 2*h-t
    let F (j : ℕ) := (j.factorial : ZMod p)
    let B (j : ℕ) := (-1 : ZMod p)^j * F j
    (∀ k : ℕ, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD p])) ↔
      (∀ i : ℕ, 0 < i → i ≤ h → F i * B t ≠ -1) ∧
      (∀ j : ℕ, j < h → B j = B t → j ≤ t) := by
  intro n F B
  let : Fact p.Prime := ⟨prime⟩
  have hn : n + t = 2*h := by dsimp [n]; omega
  have target : F n * B t = -1 := by
    simpa only [show p-1-t = n by omega] using signed_reflection p prime t (by omega)
  have btn : B t ≠ 0 := by intro z; simp [z] at target
  have low (i : ℕ) : F i = F n ↔ F i * B t = -1 := by
    rw [← target]
    exact (mul_left_inj' btn).symm
  constructor
  · intro good
    constructor
    · intro i ip ih bad
      exact good i ip (by omega) ((ZMod.natCast_eq_natCast_iff ..).mp ((low i).mpr bad))
    · intro j jh eqn
      by_contra! tj
      have r := signed_reflection p prime j (by omega)
      change F (p-1-j) * B j = -1 at r
      have koll := (equal_partners r target).mpr eqn
      exact good (p-1-j) (by omega) (by omega) ((ZMod.natCast_eq_natCast_iff ..).mp koll)
  · rintro ⟨lower,last⟩ k kp kn koll
    have eqn : F k = F n := (ZMod.natCast_eq_natCast_iff ..).mpr koll
    by_cases kh : k ≤ h
    · exact lower k kp kh ((low k).mp eqn)
    · let j := p-1-k
      have jh : j < h := by dsimp [j]; omega
      have r := signed_reflection p prime j (by omega)
      change F (p-1-j) * B j = -1 at r
      rw [show p-1-j = k by dsimp [j]; omega] at r
      have jt := last j jh ((equal_partners r target).mp eqn)
      dsimp [j] at jt
      omega

/-- A qualifying modulus for an even argument is strictly above the argument. -/
private theorem above_even_argument {p n : ℕ} (hn : 7 ≤ n) (he : Even n) (prime : p.Prime)
    (good : ∀ k : ℕ, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD p])) : n < p := by
  by_contra! small
  by_cases eqn : p = n
  · subst p
    obtain ⟨u,hu⟩ := prime.odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := he
    omega
  · have hd : p ∣ (n-1).factorial := Nat.dvd_factorial prime.pos (by omega)
    have hd' : p ∣ n.factorial := Nat.dvd_factorial prime.pos small
    exact good (n-1) (by omega) (by omega)
      ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hd').symm)

/-- The prime-centered record test is necessary and sufficient, including the
restriction to primes in the original interval. -/
theorem prime_record_iff {n : ℕ} (hn : 7 ≤ n) (he : Even n) :
    (∃ m : ℕ, 1 < m ∧ m < 2*n ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m])) ↔
    ∃ h : ℕ, (2*h+1).Prime ∧ ∃ r : ZMod (2*h+1),
      (∀ i : ℕ, 0 < i → i ≤ h → (i.factorial : ZMod (2*h+1)) * r ≠ -1) ∧
      let positions := (Finset.range h).filter fun j =>
        (-1 : ZMod (2*h+1))^j * (j.factorial : ZMod (2*h+1)) = r
      ∃ ne : positions.Nonempty, n + positions.max' ne = 2*h := by
  classical
  constructor
  · rintro ⟨p,p1, bound, good⟩
    have prime := OMA.R_oeis_a210642_R1.prime_of_qualifies hn p1 bound good
    have np := above_even_argument hn he prime good
    obtain ⟨h,ph⟩ := prime.odd_of_ne_two (by omega)
    subst p
    let t := 2*h-n
    have ht : t < h := by dsimp [t]; omega
    have nt : 2*h-t = n := by dsimp [t]; omega
    have test := (half_table_iff prime rfl ht).mp (nt.symm ▸ good)
    let r := (-1 : ZMod (2*h+1))^t * (t.factorial : ZMod (2*h+1))
    refine ⟨h,prime,r,test.1,?_⟩
    intro positions
    have incl : t ∈ positions := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, rfl⟩
    refine ⟨⟨t,incl⟩, ?_⟩
    have top := positions.max'_mem ⟨t,incl⟩
    obtain ⟨mh,mr⟩ := Finset.mem_filter.mp top
    have le := test.2 _ (Finset.mem_range.mp mh) mr
    have ge := positions.le_max' t incl
    omega
  · rintro ⟨h,prime,r,absent,record⟩
    let positions := (Finset.range h).filter fun j =>
      (-1 : ZMod (2*h+1))^j * (j.factorial : ZMod (2*h+1)) = r
    obtain ⟨ne,eqn⟩ : ∃ ne : positions.Nonempty, n + positions.max' ne = 2*h := record
    let t := positions.max' ne
    have incl : t ∈ positions := positions.max'_mem ne
    obtain ⟨mem,hr⟩ := Finset.mem_filter.mp incl
    have ht := Finset.mem_range.mp mem
    have nt : 2*h-t = n := by change n+t = 2*h at eqn; omega
    refine ⟨2*h+1,prime.one_lt,by change n+t = 2*h at eqn; omega,?_⟩
    rw [← nt]
    apply (half_table_iff prime rfl ht).mpr
    refine ⟨?_,?_⟩
    · intro i pos le
      simpa only [hr] using absent i pos le
    · intro j jh same
      exact positions.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jh,same.trans hr⟩)

/-- Supply witnesses for the initial finite window. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n ≤ 1024 → Even n → ∃ m : ℕ, 1 < m ∧ m < 2*n ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m])

/-- Cover every subsequent even n by a record in some prime's lower-half table. -/
def H2 : Prop := ∀ n : ℕ, 1024 < n → Even n →
    ∃ h : ℕ, (2*h+1).Prime ∧ ∃ r : ZMod (2*h+1),
      (∀ i : ℕ, 0 < i → i ≤ h → (i.factorial : ZMod (2*h+1)) * r ≠ -1) ∧
      let positions := (Finset.range h).filter fun j =>
        (-1 : ZMod (2*h+1))^j * (j.factorial : ZMod (2*h+1)) = r
      ∃ ne : positions.Nonempty, n + positions.max' ne = 2*h

theorem main : H1 → H2 → OMA.R_oeis_a210642_R1.H1 := by
  intro initial cover n hn he
  by_cases small : n ≤ 1024
  · exact initial n hn small he
  · exact (prime_record_iff hn he).mpr (cover n (by omega) he)

end OMA.R_oeis_a210642_R1_H1_R1
