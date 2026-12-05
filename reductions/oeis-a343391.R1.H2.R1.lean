import OMAReductions.R_oeis_a343391_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
The finite calculation represents each positive integer through one million
with a positive fourth-power index at most 17. Beyond that range, parity
of the square index translates the remaining claim into positive
sum-of-two-squares tests after removing the fourth-power term.
-/

namespace OMA.R_oeis_a343391_R1_H2_R1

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
  mergeMasks (fun i => 1 <<< ((i+1)^2)) (List.range xCount)

private def partialMask (xCount yCount : ℕ) : ℕ :=
  let base := squareMask xCount
  mergeMasks (fun i => base <<< ((i+1)^2/4)) (List.range yCount)

private def fullMask (xCount yCount zCount : ℕ) : ℕ :=
  let base := partialMask xCount yCount
  mergeMasks (fun i => base <<< ((i+1)^4/6)) (List.range zCount)

private theorem mask_sound {xCount yCount zCount n : ℕ}
    (hit : (fullMask xCount yCount zCount).testBit n = true) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^2 + y^2/4 + z^4/6 = n := by
  obtain ⟨i, _, fast⟩ := mask_origin hit
  obtain ⟨m, eq, hm⟩ := unshift fast
  obtain ⟨j, _, half⟩ := mask_origin hm
  obtain ⟨k, sq, hk⟩ := unshift half
  obtain ⟨x, _, bit⟩ := mask_origin hk
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at bit
  exact ⟨x+1,j+1,i+1,by omega,by omega,by omega,by rw [eq,sq,bit]⟩

private def verify (xCount yCount zCount maximum : ℕ) : Bool :=
  let all := (((1 <<< maximum)-1) <<< 1)
  decide (fullMask xCount yCount zCount &&& all = all)

private theorem range_sound {xCount yCount zCount maximum : ℕ}
    (checked : verify xCount yCount zCount maximum = true) (n : ℕ) (positive : 0 < n) (bounded : n ≤ maximum) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x^2 + y^2/4 + z^4/6 = n := by
  let target := (((1 <<< maximum)-1) <<< 1)
  have equal : fullMask xCount yCount zCount &&& target = target := of_decide_eq_true checked
  have hit := congrArg (fun m => Nat.testBit m n) equal
  have flag : target.testBit n = true := by
    dsimp [target]
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨positive, ?_⟩
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  rw [Nat.testBit_land, flag, Bool.and_true] at hit
  exact mask_sound hit

set_option maxRecDepth 23000 in
set_option maxHeartbeats 50000000 in
private theorem checked_million : verify 1000 2000 17 1000000 = true := by decide +kernel

private theorem count_positive {n x y z : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (eq : x^2 + y^2/4 + z^4/6 = n) :
    0 < OMA.S_oeis_a343391.a n := by
  have xSq : x^2 ≤ n := by omega
  have xb : x ≤ n.sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using xSq)
  have ysq : y^2 ≤ 4*n+3 := by omega
  have yb : y ≤ (4*n+3).sqrt := Nat.le_sqrt.mpr (by nlinarith)
  have zz : (z*z)*(z*z) ≤ 6*n+5 := by
    have hz4 : z^4 ≤ 6*n+5 := by omega
    simpa [pow_succ, Nat.mul_assoc] using hz4
  have zy : z*z ≤ (6*n+5).sqrt := Nat.le_sqrt.mpr zz
  have zb : z ≤ (6*n+5).sqrt.sqrt := Nat.le_sqrt.mpr zy
  apply Finset.card_pos.mpr
  exact ⟨(x,y,z), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx, xb⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hy, yb⟩,
        Finset.mem_Icc.mpr ⟨hz, zb⟩⟩⟩, eq⟩⟩

/-- A number is a positive norm if it is a sum of two positive squares. -/
private def SumOfPositiveSquares (m : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a^2 + b^2 = m

private theorem square_mod_four (a : ℕ) : a^2 % 4 = a % 2 := by
  calc
    a^2 % 4 = (a % 4)^2 % 4 := by rw [Nat.pow_mod]
    _ = (a % 4) % 2 :=
      (show ∀ i : Fin 4, i.val^2 % 4 = i.val % 2 by decide +kernel)
        ⟨a % 4, Nat.mod_lt _ (by decide)⟩
    _ = a % 2 := Nat.mod_mod_of_dvd a (by decide)

private theorem odd_norm_as_floors {m a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ea : a % 2 = 0) (ob : b % 2 = 1) (eq : a^2 + b^2 = 4*m+1) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2 + y^2/4 = m := by
  have evenEq : a = 2*(a/2) := by omega
  have ax : a^2 = 4*(a/2)^2 :=
    calc a^2 = (2*(a/2))^2 := congrArg (fun q : ℕ => q^2) evenEq
         _ = 4*(a/2)^2 := by ring
  have br : b^2 % 4 = 1 := (square_mod_four b).trans ob
  exact ⟨a/2,b,by omega,hb,by omega⟩

private theorem norm_as_floors {m : ℕ}
    (hn : SumOfPositiveSquares m ∨ SumOfPositiveSquares (4*m+1)) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2 + y^2/4 = m := by
  rcases hn with ⟨a,b,ha,hb,eq⟩ | ⟨a,b,ha,hb,eq⟩
  · have sq : (2*b)^2 = 4*b^2 := by ring
    exact ⟨a,2*b,ha,by omega,by rw [sq]; omega⟩
  · have residues := congrArg (fun q : ℕ => q % 4) eq
    change (a^2 + b^2) % 4 = (4*m+1) % 4 at residues
    rw [Nat.add_mod (a^2) (b^2), square_mod_four, square_mod_four] at residues
    have parity : (a % 2 = 0 ∧ b % 2 = 1) ∨ (b % 2 = 0 ∧ a % 2 = 1) := by omega
    rcases parity with ⟨hae,hbo⟩ | ⟨hbe,hao⟩
    · exact odd_norm_as_floors ha hb hae hbo eq
    · exact odd_norm_as_floors hb ha hbe hao ((Nat.add_comm _ _).trans eq)

private theorem floors_as_norm {m x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (eq : x^2 + y^2/4 = m) :
    SumOfPositiveSquares m ∨ SumOfPositiveSquares (4*m+1) := by
  by_cases he : y % 2 = 0
  · have evenEq : y = 2*(y/2) := by omega
    have ysq : y^2 = 4*(y/2)^2 :=
      calc y^2 = (2*(y/2))^2 := congrArg (fun q : ℕ => q^2) evenEq
           _ = 4*(y/2)^2 := by ring
    exact Or.inl ⟨x,y/2,hx,by omega,by omega⟩
  · have sq : (2*x)^2 = 4*x^2 := by ring
    have yr : y^2 % 4 = 1 := by rw [square_mod_four]; omega
    exact Or.inr ⟨2*x,y,by omega,hy,by omega⟩

private theorem residual_equivalence (m : ℕ) :
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x^2 + y^2/4 = m) ↔
      SumOfPositiveSquares m ∨ SumOfPositiveSquares (4*m+1) := by
  constructor
  · rintro ⟨x,y,hx,hy,eq⟩
    exact floors_as_norm hx hy eq
  · exact norm_as_floors

private def PositiveNormAfterFourth (n : ℕ) : Prop :=
  ∃ z : ℕ, 0 < z ∧ z^4/6 ≤ n ∧
    (SumOfPositiveSquares (n-z^4/6) ∨ SumOfPositiveSquares (4*(n-z^4/6)+1))

/-- For even integers beyond the checked interval, find a fourth-power term
    whose removal leaves a positive norm, possibly after the affine change. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → n % 2 = 0 → PositiveNormAfterFourth n

/-- The corresponding positive norm test for odd integers. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → n % 2 = 1 → PositiveNormAfterFourth n

/-- Every positive integer in the checked interval is represented. -/
theorem within_range {n : ℕ} (positive : 0 < n) (bounded : n ≤ 1000000) :
    0 < OMA.S_oeis_a343391.a n := by
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := range_sound checked_million n positive bounded
  exact count_positive hx hy hz eq

theorem main : H1 → H2 → OMA.R_oeis_a343391_R1.H2 := by
  intro evenTail oddTail n _ positive
  by_cases bounded : n ≤ 1000000
  · exact within_range positive bounded
  · have hn : PositiveNormAfterFourth n := by
      by_cases ev : n % 2 = 0
      · exact evenTail n (by omega) ev
      · exact oddTail n (by omega) (by omega)
    obtain ⟨z,hz,le,norm⟩ := hn
    obtain ⟨x,y,hx,hy,eq⟩ := (residual_equivalence _).mpr norm
    exact count_positive hx hy hz (by omega)

open scoped BigOperators Function

private def inertPrimes : Set ℕ := {p | p.Prime ∧ p%4=3}

private theorem product_residue (n : ℕ) (positive : 0 < n)
    (factors : ∀ p, p.Prime → p ∣ n → p%4=1) : n%4=1 := by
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
    simp [pResidue,kResidue]

private theorem large_inert_prime (bound : ℕ) : ∃ p > bound, p ∈ inertPrimes := by
  let f := Nat.factorial (bound+1)
  let N := 4*f-1
  have fPos : 0 < f := Nat.factorial_pos _
  have NPos : 0 < N := by dsimp [N]; omega
  have NResidue : N%4=3 := by dsimp [N]; omega
  have next : N+1=4*f := by dsimp [N]; omega
  have anyLarge (p : ℕ) (hp : p.Prime) (divides : p ∣ N) : bound < p := by
    by_contra! small
    have factorialDiv : p ∣ f := Nat.dvd_factorial hp.pos (by omega)
    have successor : p ∣ N+1 := by
      rw [next]
      exact factorialDiv.mul_left 4
    have unit : p∣1 := (Nat.dvd_add_right divides).mp successor
    exact hp.ne_one (Nat.dvd_one.mp unit)
  by_contra! absent
  have notInert (p : ℕ) (hp : p.Prime) (divides : p ∣ N) : p%4=1 := by
    have neq : p ≠ 2 := by
      intro equal
      rw [equal,Nat.dvd_iff_mod_eq_zero] at divides
      omega
    have odd : p%2=1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp).mpr neq
    have no := absent p (anyLarge p hp divides)
    change ¬ (p.Prime ∧ p%4=3) at no
    have noResidue : ¬ (p%4=3) := fun h => no ⟨hp,h⟩
    omega
  have contradiction := product_residue N NPos notInert
  omega

private theorem inert_primes_infinite : inertPrimes.Infinite := by
  intro finite
  obtain ⟨bound,upper⟩ := finite.bddAbove
  obtain ⟨p,greater,inert⟩ := large_inert_prime bound
  exact (not_lt_of_ge (upper inert)) greater

private theorem sum_of_squares_divisor {p x y : ℕ} (hp : p ∈ inertPrimes)
    (divides : p ∣ x^2+y^2) : p^2 ∣ x^2+y^2 := by
  have pp : p.Prime := hp.1
  have residue : p%4=3 := hp.2
  let _ : Fact p.Prime := ⟨pp⟩
  have zeros := (ZMod.natCast_eq_zero_iff (x^2+y^2) p).mpr divides
  push_cast at zeros
  let X := (x : ZMod p)
  let Y := (y : ZMod p)
  change X^2+Y^2=0 at zeros
  have equal : X^2 = -Y^2 := eq_neg_of_add_eq_zero_left zeros
  have Xzero : X=0 := by
    by_contra nonzero
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq nonzero equal residue
  have Yzero : Y=0 := by
    by_contra nonzero
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' nonzero equal residue
  have dx : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp Xzero
  have dy : p ∣ y := (ZMod.natCast_eq_zero_iff y p).mp Yzero
  obtain ⟨a,rfl⟩ := dx
  obtain ⟨b,rfl⟩ := dy
  exact ⟨a^2+b^2,by ring⟩

private def chosenResidue (p c u : ℕ) : ℕ :=
  ((3*p^2+1)/4)*(4*c+p-u)

private theorem residue_correct {p u : ℕ} (c : ℕ) (hp : p ∈ inertPrimes)
    (uSmall : u < 2) : 4*chosenResidue p c u+u ≡ 4*c+p [MOD p^2] := by
  have p4 : p%4=3 := hp.2
  have ps4 : p^2%4=1 := by rw [square_mod_four]; omega
  have inverse : 4*((3*p^2+1)/4)=3*p^2+1 := by omega
  let v := 4*c+p-u
  have sum : v+u=4*c+p := by dsimp [v]; omega
  change 4*(((3*p^2+1)/4)*v)+u ≡ 4*c+p [MOD p^2]
  rw [← Nat.mul_assoc,inverse]
  have shape : (3*p^2+1)*v+u = p^2*(3*v)+(4*c+p) := by
    calc
      (3*p^2+1)*v+u = p^2*(3*v)+(v+u) := by ring
      _ = _ := by rw [sum]
  rw [shape]
  have multiple : p^2*(3*v) ≡ 0 [MOD p^2] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  simpa only [zero_add] using multiple.add (Nat.ModEq.refl (4*c+p))

/-- Any fixed bound on the fourth-power variable leaves arbitrarily large omissions. -/
theorem bounded_fourth_power_fails (cap minimum : ℕ) :
    ∃ n > minimum, ∀ x y z : ℕ, z ≤ cap →
      x^2+y^2/4+z^4/6 ≠ n := by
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
  let offset (i : Index) := i.1.val^4/6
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
  have ySmall : y^2%4 < 2 := by rw [square_mod_four]; omega
  let i : Index := (⟨z,by omega⟩,⟨y^2%4,ySmall⟩)
  have sq : (2*x)^2 = 4*x^2 := by ring
  have arithmetic : 4*n+i.2.val = (2*x)^2+y^2+4*offset i := by
    change 4*n+y^2%4 = (2*x)^2+y^2+4*(z^4/6)
    rw [sq,← representation]
    omega
  have together : 4*n+i.2.val ≡ 4*offset i+p i [MOD modulus i] := by
    have substitute := ((selected i).mul_left 4).add (Nat.ModEq.refl i.2.val)
    exact substitute.trans (residue_correct (offset i) (good i) i.2.isLt)
  rw [arithmetic,add_comm (4*offset i) (p i)] at together
  have residue : (2*x)^2+y^2 ≡ p i [MOD (p i)^2] :=
    Nat.ModEq.add_right_cancel' (4*offset i) together
  have primeDivisor : p i ∣ (p i)^2 := ⟨p i,by ring⟩
  have onePrime : p i ∣ (2*x)^2+y^2 := Nat.modEq_zero_iff_dvd.mp
    ((residue.of_dvd primeDivisor).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have twoPrimes := sum_of_squares_divisor (good i) onePrime
  have impossible : (p i)^2 ∣ p i := Nat.modEq_zero_iff_dvd.mp
    (residue.symm.trans (Nat.modEq_zero_iff_dvd.mpr twoPrimes))
  have tooSmall := Nat.le_of_dvd (prime i).pos impossible
  have tooLarge : p i < (p i)^2 := by
    simpa only [pow_two, Nat.mul_one] using
      Nat.mul_lt_mul_of_pos_left (prime i).one_lt (prime i).pos
  exact (not_lt_of_ge tooSmall) tooLarge

end OMA.R_oeis_a343391_R1_H2_R1
