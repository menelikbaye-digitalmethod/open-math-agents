import OMAReductions.R_oeis_a343387_R1
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Bitwise

/-!
For Zhi-Wei Sun's conjecture, encode the finite sumsets as natural-number
bit masks. Shift and union operations build the set of values in three
stages. Lean checks that every bit from zero through one million is set.
The finite certificate uses positive fourth-power indices at most 25.
-/

namespace OMA.R_oeis_a343387_R1_H2_R1

private def mergeMasks (make : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: rest => make i ||| mergeMasks make rest

private theorem mask_origin {make : ℕ → ℕ} {indices : List ℕ} {n : ℕ}
    (hit : (mergeMasks make indices).testBit n = true) :
    ∃ i ∈ indices, (make i).testBit n = true := by
  induction indices with
  | nil => simp [mergeMasks] at hit
  | cons i rest ih =>
    rw [mergeMasks, Nat.testBit_lor, Bool.or_eq_true] at hit
    rcases hit with first | later
    · exact ⟨i, by simp, first⟩
    · obtain ⟨j, mem, flag⟩ := ih later
      exact ⟨j, List.mem_cons_of_mem i mem, flag⟩

private theorem unshift {base offset n : ℕ} (hit : (base <<< offset).testBit n = true) :
    ∃ m : ℕ, n = m+offset ∧ base.testBit m = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  exact ⟨n-offset, by omega, hit.2⟩

private def squareMask (xCount : ℕ) : ℕ :=
  mergeMasks (fun x => 1 <<< (x^2)) (List.range xCount)

private def partialMask (xCount yCount : ℕ) : ℕ :=
  let base := squareMask xCount
  mergeMasks (fun i => base <<< ((i+1)^2/2)) (List.range yCount)

private def fullMask (xCount yCount zCount : ℕ) : ℕ :=
  let base := partialMask xCount yCount
  mergeMasks (fun i => base <<< ((i+1)^4/8)) (List.range zCount)

private theorem mask_sound {xCount yCount zCount n : ℕ}
    (hit : (fullMask xCount yCount zCount).testBit n = true) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x^2 + y^2/2 + z^4/8 = n := by
  obtain ⟨i, _, fast⟩ := mask_origin hit
  obtain ⟨m, eq, hm⟩ := unshift fast
  obtain ⟨j, _, half⟩ := mask_origin hm
  obtain ⟨k, sq, hk⟩ := unshift half
  obtain ⟨x, _, bit⟩ := mask_origin hk
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at bit
  exact ⟨x,j+1,i+1,by omega,by omega,by rw [eq,sq,bit]⟩

private def verify (xCount yCount zCount maximum : ℕ) : Bool :=
  let all := (1 <<< (maximum+1))-1
  decide (fullMask xCount yCount zCount &&& all = all)

private theorem range_sound {xCount yCount zCount maximum : ℕ}
    (checked : verify xCount yCount zCount maximum = true) (n : ℕ) (bounded : n ≤ maximum) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x^2 + y^2/2 + z^4/8 = n := by
  let target := (1 <<< (maximum+1))-1
  have equal : fullMask xCount yCount zCount &&& target = target := of_decide_eq_true checked
  have hit := congrArg (fun m => Nat.testBit m n) equal
  have flag : target.testBit n = true := by
    dsimp [target]
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Nat.lt_succ_of_le bounded)
  rw [Nat.testBit_land, flag, Bool.and_true] at hit
  exact mask_sound hit

set_option maxRecDepth 23000 in
set_option maxHeartbeats 50000000 in
private theorem checked_million : verify 1001 1414 25 1000000 = true := by decide +kernel

private theorem floor_square (y : ℕ) : y^2/2 = 2*(y^2/4) := by
  have remainder : y^2%4 < 2 := by
    rw [Nat.pow_mod]
    exact (show ∀ i : Fin 4, i.val^2%4 < 2 by decide +kernel)
      ⟨y%4,Nat.mod_lt _ (by decide)⟩
  omega

private theorem floor_fourth (z : ℕ) : z^4/8 = 2*(z^4/16) := by
  have remainder : z^4%16 < 8 := by
    rw [Nat.pow_mod]
    exact (show ∀ i : Fin 16, i.val^4%16 < 8 by decide +kernel)
      ⟨z%16,Nat.mod_lt _ (by decide)⟩
  omega

/-- For even integers in the tail, halve the representation and use an even square. -/
def H1 : Prop := ∀ m : ℕ, 500000 < m →
  ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m

/-- For odd integers in the tail, subtract one and halve the representation. -/
def H2 : Prop := ∀ m : ℕ, 500000 ≤ m →
  ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m

theorem main : H1 → H2 → OMA.R_oeis_a343387_R1.H2 := by
  intro evenTail oddTail n _
  by_cases small : n ≤ 1000000
  · exact range_sound checked_million n small
  · by_cases ev : n%2 = 0
    · obtain ⟨x,y,z,hy,hz,sum⟩ := evenTail (n/2) (by omega)
      refine ⟨2*x,y,z,hy,hz,?_⟩
      rw [floor_square, floor_fourth, show (2*x)^2 = 2*(2*x^2) by ring]
      omega
    · obtain ⟨x,y,z,hy,hz,sum⟩ := oddTail (n/2) (by omega)
      refine ⟨2*x+1,y,z,hy,hz,?_⟩
      rw [floor_square, floor_fourth, show (2*x+1)^2 = 2*(2*x*(x+1))+1 by ring]
      omega

end OMA.R_oeis_a343387_R1_H2_R1

/-!
The bounded fourth-power variable is sufficient for the certified finite
range. The final lemma gives a limitation of any uniform bound on this
variable. For each choice of the fourth-power term and the square parity,
an inert prime is forced to appear to odd valuation in the corresponding
binary quadratic form. The congruences are compatible by the Chinese
remainder theorem.
-/
open scoped BigOperators Function

namespace FloorFourthPowerObstruction

private def inertPrimes : Set ℕ := {p | p.Prime ∧ (p%8=5 ∨ p%8=7)}

private theorem product_residue (n : ℕ) (positive : 0 < n)
    (factors : ∀ p, p.Prime → p ∣ n → p%8=1 ∨ p%8=3) : n%8=1 ∨ n%8=3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · simp [one]
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd one
    have pResidue := factors p hp dvd
    obtain ⟨k,rfl⟩ := dvd
    have kPos : 0 < k := by
      by_contra! zero
      have z : k=0 := by omega
      simp [z] at positive
    have smaller : k < p*k := by
      have strict := Nat.mul_lt_mul_of_pos_right hp.one_lt kPos
      simpa only [one_mul] using strict
    have kResidue := ih k smaller kPos (fun q hq hd =>
      factors q hq (hd.trans (dvd_mul_left k p)))
    rw [Nat.mul_mod]
    rcases pResidue with hP | hP <;> rcases kResidue with hK | hK <;> simp [hP,hK]

private theorem large_inert_prime (bound : ℕ) : ∃ p > bound, p ∈ inertPrimes := by
  let f := Nat.factorial (bound+1)
  let N := 8*f-1
  have fPos : 0 < f := Nat.factorial_pos _
  have NPos : 0 < N := by dsimp [N]; omega
  have NResidue : N%8=7 := by dsimp [N]; omega
  have next : N+1=8*f := by dsimp [N]; omega
  have anyLarge (p : ℕ) (hp : p.Prime) (divides : p ∣ N) : bound < p := by
    by_contra! small
    have factorialDiv : p ∣ f := Nat.dvd_factorial hp.pos (by omega)
    have successor : p ∣ N+1 := by
      rw [next]
      exact factorialDiv.mul_left 8
    have unit : p∣1 := (Nat.dvd_add_right divides).mp successor
    exact hp.ne_one (Nat.dvd_one.mp unit)
  by_contra! absent
  have notInert (p : ℕ) (hp : p.Prime) (divides : p ∣ N) : p%8=1 ∨ p%8=3 := by
    have neq : p ≠ 2 := by
      intro equal
      rw [equal,Nat.dvd_iff_mod_eq_zero] at divides
      omega
    have odd : p%2=1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr neq
    have no := absent p (anyLarge p hp divides)
    change ¬ (p.Prime ∧ (p%8=5 ∨ p%8=7)) at no
    have noResidue : ¬ (p%8=5 ∨ p%8=7) := fun h => no ⟨hp,h⟩
    omega
  have contradiction := product_residue N NPos notInert
  omega

private theorem inert_primes_infinite : inertPrimes.Infinite := by
  intro finite
  obtain ⟨bound,upper⟩ := finite.bddAbove
  obtain ⟨p,greater,inert⟩ := large_inert_prime bound
  exact (not_lt_of_ge (upper inert)) greater

private theorem form_square_divisor {p x y : ℕ} (hp : p ∈ inertPrimes)
    (divides : p ∣ 2*x^2+y^2) : p^2 ∣ 2*x^2+y^2 := by
  have pp : p.Prime := hp.1
  have hp8 : p%8=5 ∨ p%8=7 := hp.2
  have p2 : p ≠ 2 := by omega
  letI : Fact p.Prime := ⟨pp⟩
  have zeros := (ZMod.natCast_eq_zero_iff (2*x^2+y^2) p).mpr divides
  push_cast at zeros
  let X := (x : ZMod p)
  let Y := (y : ZMod p)
  change 2*X^2+Y^2=0 at zeros
  have Xzero : X=0 := by
    by_contra nonzero
    have square : (Y/X)^2 = (-2 : ZMod p) := by
      rw [div_pow,div_eq_iff (pow_ne_zero _ nonzero)]
      linear_combination zeros
    have existsSquare : IsSquare (-2 : ZMod p) := ⟨Y/X,by simpa only [pow_two] using square.symm⟩
    have residue := (ZMod.exists_sq_eq_neg_two_iff p2).mp existsSquare
    omega
  have Ysquare : Y^2=0 := by simpa only [Xzero,zero_pow (by decide : (2:ℕ)≠0),
    mul_zero,zero_add] using zeros
  have Yzero : Y=0 := by simpa only [pow_two,mul_eq_zero,or_self] using Ysquare
  have dx : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp Xzero
  have dy : p ∣ y := (ZMod.natCast_eq_zero_iff y p).mp Yzero
  obtain ⟨a,rfl⟩ := dx
  obtain ⟨b,rfl⟩ := dy
  exact ⟨2*a^2+b^2,by ring⟩

private def chosenResidue (p c u : ℕ) : ℕ :=
  ((p^2+1)/2)*(2*c+p-u)

private theorem residue_correct {p u : ℕ} (c : ℕ) (hp : p ∈ inertPrimes)
    (uSmall : u < 2) : 2*chosenResidue p c u+u ≡ 2*c+p [MOD p^2] := by
  have p8 : p%8=5 ∨ p%8=7 := hp.2
  have pOdd : p%2=1 := by omega
  have psOdd : p^2%2=1 := by rw [Nat.pow_mod,pOdd]
  have half : 2*((p^2+1)/2)=p^2+1 := by omega
  let v := 2*c+p-u
  have sum : v+u=2*c+p := by dsimp [v]; omega
  change 2*(((p^2+1)/2)*v)+u ≡ 2*c+p [MOD p^2]
  rw [← Nat.mul_assoc,half]
  have shape : (p^2+1)*v+u = p^2*v+(2*c+p) := by
    calc
      (p^2+1)*v+u = p^2*v+(v+u) := by ring
      _ = _ := by rw [sum]
  rw [shape]
  have multiple : p^2*v ≡ 0 [MOD p^2] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  simpa only [zero_add] using multiple.add (Nat.ModEq.refl (2*c+p))

/-- Any fixed bound on the fourth-power variable leaves arbitrarily large omissions. -/
theorem bounded_fourth_power_fails (cap minimum : ℕ) :
    ∃ n > minimum, ∀ x y z : ℕ, z ≤ cap →
      x^2+y^2/2+z^4/8 ≠ n := by
  classical
  let Index := Fin (cap+1) × Fin 2
  let pick := inert_primes_infinite.natEmbedding inertPrimes
  let num (i : Index) := 2*i.1.val+i.2.val
  let p (i : Index) := (pick (num i)).val
  have good (i : Index) : p i ∈ inertPrimes := (pick (num i)).property
  have prime (i : Index) : (p i).Prime := (good i).1
  have injective : Function.Injective p := by
    intro i j equal
    have code : num i = num j := pick.injective (Subtype.ext equal)
    have smallerI := i.2.isLt
    have smallerJ := j.2.isLt
    dsimp [num] at code
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let modulus (i : Index) := (p i)^2
  let offset (i : Index) := i.1.val^4/8
  let value (i : Index) := chosenResidue (p i) (offset i) i.2.val
  have positive (i : Index) : 0 < modulus i := Nat.pow_pos (prime i).pos
  have pairwise : Set.Pairwise (Finset.univ : Finset Index) (Nat.Coprime on modulus) := by
    intro i _ j _ different
    have differentPrimes : p i ≠ p j := fun equal => different (injective equal)
    have coprime : (p i).Coprime (p j) := (Nat.coprime_primes (prime i) (prime j)).mpr differentPrimes
    exact (coprime.pow_left 2).pow_right 2
  let seed := Nat.chineseRemainderOfFinset value modulus Finset.univ
    (fun i _ => (positive i).ne') pairwise
  let step := ∏ i : Index, modulus i
  have stepPos : 0 < step := Finset.prod_pos (fun i _ => positive i)
  let n := seed.val+(minimum+1)*step
  have nBig : minimum < n := by
    have lower : minimum+1 ≤ (minimum+1)*step := by
      simpa only [Nat.mul_one] using
        Nat.mul_le_mul_left (minimum+1) (show 1 ≤ step by omega)
    dsimp only [n]
    omega
  have selected (i : Index) : n ≡ value i [MOD modulus i] := by
    have divides : modulus i ∣ step := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have multiple : (minimum+1)*step ≡ 0 [MOD modulus i] :=
      Nat.modEq_zero_iff_dvd.mpr (divides.mul_left _)
    have initial : n ≡ seed.val [MOD modulus i] := by
      simpa only [n,add_zero] using (Nat.ModEq.refl seed.val).add multiple
    exact initial.trans (seed.property i (Finset.mem_univ i))
  refine ⟨n,nBig,fun x y z capped representation => ?_⟩
  let i : Index := (⟨z,by omega⟩,⟨y^2%2,Nat.mod_lt _ (by decide)⟩)
  have arithmetic : 2*n+i.2.val = 2*x^2+y^2+2*offset i := by
    change 2*n+y^2%2 = 2*x^2+y^2+2*(z^4/8)
    rw [← representation]
    omega
  have together : 2*n+i.2.val ≡ 2*offset i+p i [MOD modulus i] := by
    have substitute := ((selected i).mul_left 2).add (Nat.ModEq.refl i.2.val)
    exact substitute.trans (residue_correct (offset i) (good i) i.2.isLt)
  rw [arithmetic,add_comm (2*offset i) (p i)] at together
  have residue : 2*x^2+y^2 ≡ p i [MOD (p i)^2] :=
    Nat.ModEq.add_right_cancel' (2*offset i) together
  have primeDivisor : p i ∣ (p i)^2 := ⟨p i,by ring⟩
  have onePrime : p i ∣ 2*x^2+y^2 := Nat.modEq_zero_iff_dvd.mp
    ((residue.of_dvd primeDivisor).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have twoPrimes := form_square_divisor (good i) onePrime
  have impossible : (p i)^2 ∣ p i := Nat.modEq_zero_iff_dvd.mp
    (residue.symm.trans (Nat.modEq_zero_iff_dvd.mpr twoPrimes))
  have tooSmall := Nat.le_of_dvd (prime i).pos impossible
  have tooLarge : p i < (p i)^2 := by
    simpa only [pow_two, Nat.mul_one] using
      Nat.mul_lt_mul_of_pos_left (prime i).one_lt (prime i).pos
  exact (not_lt_of_ge tooSmall) tooLarge

end FloorFourthPowerObstruction
