import OMAStatements.S_oeis_a266985

/-!
# Remaining thirtieth-power-free instances of Sun's A266985

Sun asks whether every integer m is y²+z⁵−x³ with x,y,z positive integers.
Two explicit polynomial families handle arithmetic progressions of both signs.
In particular every multiple of the fixed integer 29*58^25 is represented.
Weighted scaling of the three coordinates removes every thirtieth-power factor.
The two open hypotheses are the remaining negative and positive inputs.

The families come from expanding (t³+t²+t−1/2)²+t⁵−(t²+t)³=1/4−t
and (t³+t²+7t+11/2)²+t⁵−(t²+t+4)³=29t−135/4.
Source: https://oeis.org/A266985
Credit: @jh005479-sudo.
-/
namespace OMA.R_oeis_a266985_R1

def H1 : Prop := ∀ n : ℕ, 0<n → (∀ k : ℕ, 2≤k → ¬k^30 ∣ n) → ¬2^25 ∣ n →
  ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ -(n:ℤ)+x^3=y^2+z^5

def H2 : Prop := ∀ n : ℕ, 0<n → (∀ k : ℕ, 2≤k → ¬k^30 ∣ n) →
  ¬29*58^25 ∣ n → (¬∃ a : ℕ, n=2^25*(29*a+22)) →
  ∃ x y z : ℤ, 0<x ∧ 0<y ∧ 0<z ∧ (n:ℤ)+x^3=y^2+z^5

section

/-- Every nonpositive multiple of 2^25 has a positive integral representation. -/
private theorem negative_progression (n : Nat) : ∃ x y z : Int, 0<x ∧ 0<y ∧ 0<z ∧ (-(2^25)*(n:Int))+x^3=y^2+z^5 := by
  -- In the first identity scale coordinates by 2^10, 2^15, 2^6 and take z=2t.
  let t : Int := 8+n
  let x := t^2+32*t
  let y := t^3+32*t^2+1024*t-16384
  have pt : 8≤t := by dsimp [t];omega
  have ysq := Int.sq_nonneg t
  have nz : y≠0 := by
    by_cases small : t<11
    · have cases : t=8 ∨ t=9 ∨ t=10 := by omega
      rcases cases with ht|ht|ht <;> dsimp [y] <;> rw [ht] <;> decide
    · have z : 0≤t-11 := by omega
      have sq := Int.sq_nonneg (t-11)
      have cu := Int.mul_nonneg sq z
      have exp : y=(t-11)^2*(t-11)+65*(t-11)^2+2091*(t-11)+83 := by dsimp [y];grind
      omega
  have knot : -(2^25)*(n:Int)+x^3=y^2+(2*t)^5 := by
    dsimp [x,y,t];grind
  by_cases p : 0<y
  · exact ⟨x,y,2*t,by dsimp [x];omega,p,by omega,knot⟩
  · exact ⟨x,-y,2*t,by dsimp [x];omega,by omega,by omega,by rw [show (-y)^2=y^2 by grind];exact knot⟩

/-- All positive multiples of 2^25 whose quotient is 22 modulo 29. -/
private theorem positive_progression (n : Nat) : ∃ x y z : Int, 0<x ∧ 0<y ∧ 0<z ∧ (2^25*(29*(n:Int)+22))+x^3=y^2+z^5 := by
  let t : Int := 38+n
  have pt : 0<t := by dsimp [t];omega
  have sq := Int.sq_nonneg t
  have cu := Int.mul_nonneg sq (show 0≤t by omega)
  refine ⟨t^2+32*t+4096,t^2*t+32*t^2+7168*t+180224,2*t,by omega,by omega,by omega,?_⟩
  dsimp [t];grind

/-- One fixed multiplier works for every input of either sign. -/
private theorem uniform_dilation (m : Int) : ∃ x y z : Int, 0<x ∧ 0<y ∧ 0<z ∧ (29*58^25*m)+x^3=y^2+z^5 := by
  by_cases neg : m≤0
  · have e := negative_progression ((-m).toNat*29^26)
    have em : ((-m).toNat:Int)= -m := by omega
    simp only [Int.natCast_mul,Int.natCast_pow] at e
    rw [em] at e
    have same : -(2^25)*(-m*(29:Nat)^26) = 29*58^25*m := by grind
    rwa [same] at e
  · -- The shift below is 135*58^5/(4*29), from the second polynomial identity.
    let t := m+763863480
    have pt : 0<t := by dsimp [t];omega
    have sq := Int.sq_nonneg t
    have cu := Int.mul_nonneg sq (show 0≤t by omega)
    refine ⟨t^2+58^5*t+4*58^10,t^2*t+58^5*t^2+7*58^10*t+11*(58^15/2),
      58*t,by omega,by omega,by omega,?_⟩
    dsimp [t];grind

private theorem multiply_coords {m : Int} (r : Nat) (hr : 0<r)
    (ht : ∃ x y z : Int, 0<x ∧ 0<y ∧ 0<z ∧ m+x^3=y^2+z^5) :
    ∃ x y z : Int, 0<x ∧ 0<y ∧ 0<z ∧ (r:Int)^30*m+x^3=y^2+z^5 := by
  obtain ⟨x,y,z,px,py,pz,eq⟩ := ht
  have pos : 0<(r:Int) := by omega
  refine ⟨(r:Int)^10*x,(r:Int)^15*y,(r:Int)^6*z,
    Int.mul_pos (Int.pow_pos pos) px,Int.mul_pos (Int.pow_pos pos) py,
    Int.mul_pos (Int.pow_pos pos) pz,?_⟩
  calc (r:Int)^30*m+((r:Int)^10*x)^3 = (r:Int)^30*(m+x^3) := by grind
       _ = (r:Int)^30*(y^2+z^5) := by rw [eq]
       _ = _ := by grind

private theorem remove_powers (P : Nat → Prop)
    (scale : ∀ k t : Nat, 2≤k → P t → P (k^30*t))
    (primitive : ∀ n : Nat, 0<n → (∀ k : Nat, 2≤k → ¬k^30 ∣ n) → P n)
    (n : Nat) (hn : 0<n) : P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases free : ∀ k : Nat, 2≤k → ¬k^30 ∣ n
    · exact primitive n hn free
    · apply Classical.byContradiction
      intro no
      apply free
      intro k hk
      rintro ⟨t,eq⟩
      have gt : 1<k^30 := by
        have := Nat.pow_le_pow_left hk 30
        omega
      have pt : 0<t := by
        apply Classical.byContradiction;intro nt
        have zero : t=0 := by omega
        rw [zero,Nat.mul_zero] at eq;omega
      have less : t<n := by
        have := Nat.mul_lt_mul_of_pos_right gt pt
        omega
      exact no (eq ▸ scale k t hk (ih t less pt))

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266985.main := by
  have c2 : ((2:Nat):Int)=2 := rfl
  have c22 : ((22:Nat):Int)=22 := rfl
  have c29 : ((29:Nat):Int)=29 := rfl
  have c58 : ((58:Nat):Int)=58 := rfl
  intro h1 h2 m
  by_cases sign : m≤0
  · let P (n : Nat) := ∃ x y z : Int, 0<x ∧ 0<y ∧ 0<z ∧ -(n:Int)+x^3=y^2+z^5
    have build (n : Nat) (hn : 0<n) : P n := by
      apply remove_powers P _ _ n hn
      · intro k t hk ht
        have v := multiply_coords k (by omega) ht
        have e : (k:Int)^30*(-(t:Int))= -((k^30*t:Nat):Int) := by
          simp only [Int.natCast_mul,Int.natCast_pow];grind
        rw [e] at v;exact v
      · intro t pt free
        by_cases d : 2^25∣t
        · obtain ⟨a,eq⟩ := d
          have v := negative_progression a
          rw [eq];simpa only [P,Int.natCast_mul,Int.natCast_pow,c2,Int.neg_mul] using v
        · exact h1 t pt free d
    by_cases zero : m=0
    · subst m;exact ⟨7,10,3,by decide,by decide,by decide,by decide⟩
    · have v := build (-m).toNat (by omega)
      have e : -(((-m).toNat):Int)=m := by omega
      dsimp only [P] at v;rw [e] at v;exact v
  · let P (n : Nat) := ∃ x y z : Int, 0<x ∧ 0<y ∧ 0<z ∧ (n:Int)+x^3=y^2+z^5
    have build (n : Nat) (hn : 0<n) : P n := by
      apply remove_powers P _ _ n hn
      · intro k t hk ht
        have v := multiply_coords k (by omega) ht
        simpa only [P,Int.natCast_mul,Int.natCast_pow] using v
      · intro t pt free
        by_cases big : 29*58^25∣t
        · obtain ⟨a,eq⟩ := big
          rw [eq]
          simpa only [P,Int.natCast_mul,Int.natCast_pow,c29,c58] using uniform_dilation (a:Int)
        · by_cases good : ∃ a : Nat, t=2^25*(29*a+22)
          · obtain ⟨a,eq⟩ := good
            rw [eq]
            simpa only [P,Int.natCast_mul,Int.natCast_add,Int.natCast_pow,c2,c29,c22] using positive_progression a
          · exact h2 t pt free big good
    have v := build m.toNat (by omega)
    have e : (m.toNat:Int)=m := by omega
    dsimp only [P] at v;rw [e] at v;exact v

end OMA.R_oeis_a266985_R1
