import OMAStatements.S_oeis_a224067

/- Jon Perry (2013-04-02) gives the twelve-cycle in OEIS A224067.
Robert G. Wilson v (2013-04-04) lists finite evidence for the zero entries.
The argument uses Perry's cycle; only the Lean formalization is this
submission's own. -/

open Function OMA.S_oeis_a224067

namespace CollatzCycle

def orbit : Finset (ℤ × ℤ) :=
  {(1,41), (-61,1), (-1,-91), (137,-1), (1,103), (-77,1),
   (-1,-115), (173,-1), (1,65), (-97,1), (-1,-145), (109,-1)}

theorem strip (x u : ℤ) (k : ℕ) (hx : x = 2 ^ k * u) (hu : ¬ 2 ∣ u.natAbs) :
    oddPart x = u := by
  have hn : u.natAbs ≠ 0 := fun h => hu (h ▸ dvd_zero _)
  subst x
  unfold oddPart
  rw [Int.natAbs_mul, Int.natAbs_pow, show (2:ℤ).natAbs = 2 from rfl,
    Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) hn,
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hu, add_zero]
  exact Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0))

theorem edge (x y u v : ℤ) (k l : ℕ)
    (h : 1-3*y = 2^k*u ∧ ¬ 2 ∣ u.natAbs)
    (j : 1+3*x = 2^l*v ∧ ¬ 2 ∣ v.natAbs) :
    step (x,y) = (u,v) :=
  Prod.ext (strip _ _ _ h.1 h.2) (strip _ _ _ j.1 j.2)

theorem first_edge : step (1,41) = (-61,1) :=
  edge _ _ _ _ 1 2 (by decide) (by decide)

theorem closed (z : ℤ × ℤ) (hz : z ∈ orbit) : step z ∈ orbit := by
  simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [first_edge]; decide
  · rw [edge (-61) (1) (-1) (-91) 1 1 (by decide) (by decide)]; decide
  · rw [edge (-1) (-91) (137) (-1) 1 1 (by decide) (by decide)]; decide
  · rw [edge (137) (-1) (1) (103) 2 2 (by decide) (by decide)]; decide
  · rw [edge (1) (103) (-77) (1) 2 2 (by decide) (by decide)]; decide
  · rw [edge (-77) (1) (-1) (-115) 1 1 (by decide) (by decide)]; decide
  · rw [edge (-1) (-115) (173) (-1) 1 1 (by decide) (by decide)]; decide
  · rw [edge (173) (-1) (1) (65) 2 3 (by decide) (by decide)]; decide
  · rw [edge (1) (65) (-97) (1) 1 2 (by decide) (by decide)]; decide
  · rw [edge (-97) (1) (-1) (-145) 1 1 (by decide) (by decide)]; decide
  · rw [edge (-1) (-145) (109) (-1) 2 1 (by decide) (by decide)]; decide
  · rw [edge (109) (-1) (1) (41) 2 3 (by decide) (by decide)]; decide

theorem misses (k : ℕ) : (step^[k]) (-61,1) ≠ (1,1) := by
  have h : (step^[k]) (-61,1) ∈ orbit := by
    induction k with
    | zero => decide
    | succ k ih => rw [iterate_succ_apply']; exact closed _ ih
  intro he
  rw [he] at h
  exact (by decide : (1,1) ∉ orbit) h

theorem odd_four (u : ℤ) : oddPart (4*u) = oddPart u := by
  by_cases hu : u = 0
  · simp [hu]
  have hn : u.natAbs ≠ 0 := by simpa using hu
  have hf : (4:ℕ).factorization 2 = 2 := Nat.factorization_pow_self (n := 2) Nat.prime_two
  unfold oddPart
  rw [Int.natAbs_mul, show (4:ℤ).natAbs = 4 from rfl,
    Nat.factorization_mul (by decide : (4:ℕ) ≠ 0) hn, Finsupp.add_apply, hf, pow_add]
  exact Int.mul_ediv_mul_of_pos _ _ (by decide : (0:ℤ) < 4)

def ix : ℕ → ℕ
  | 0 => 21
  | n+1 => 4 * ix n - 2

theorem large (n : ℕ) : 21 ≤ ix n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [ix]; omega

theorem first_step (n : ℕ) : step (1,2*(ix n:ℤ)-1) = (-61,1) := by
  induction n with
  | zero => exact first_edge
  | succ n ih =>
    have h : ((ix (n+1):ℕ):ℤ) = 4*(ix n:ℤ)-2 := by
      simp only [ix, Nat.cast_sub (by have := large n; omega : 2 ≤ 4 * ix n), Nat.cast_mul, Nat.cast_ofNat]
    rw [h]
    change (oddPart (1-3*(2*(4*(ix n:ℤ)-2)-1)), oddPart 4) = _
    rw [show 1-3*(2*(4*(ix n:ℤ)-2)-1) = 4*(1-3*(2*(ix n:ℤ)-1)) by ring, odd_four]
    exact ih

theorem vanishes (n : ℕ) : a (ix n) = 0 := by
  have hn := large n
  have h : ¬ ∃ k : ℕ, (step^[k]) (1, 2*(ix n:ℤ)-1) = (1,1) := by
    rintro ⟨k,hk⟩
    cases k with
    | zero =>
      have hs := congrArg Prod.snd hk
      change 2*(ix n:ℤ)-1 = 1 at hs
      omega
    | succ k => rw [iterate_succ_apply, first_step] at hk; exact misses _ hk
  simp [a,h]

end CollatzCycle
open CollatzCycle

theorem OMA.solution : type_of% @OMA.S_oeis_a224067.main := by
  let f (n : ℕ) : {n : ℕ // 0 < n ∧ a (n:ℤ) = 0} := ⟨ix n, by have := large n; omega, vanishes n⟩
  have hm : StrictMono ix := strictMono_nat_of_lt_succ fun n => by
    have := large n
    change ix n < 4 * ix n - 2
    omega
  haveI : Infinite {n : ℕ // 0 < n ∧ a (n:ℤ) = 0} :=
    Infinite.of_injective f (fun i j hij => hm.injective (congrArg Subtype.val hij))
  rw [Cardinal.mk_eq_aleph0, Cardinal.mk_nat]
