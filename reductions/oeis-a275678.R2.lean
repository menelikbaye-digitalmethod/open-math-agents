import OMAStatements.S_oeis_a275678

namespace OMA.R_oeis_a275678_R2

open OMA.S_oeis_a275678

/-- The nonexceptional direction of Legendre's three-square theorem. -/
def H1 : Prop := ∀ m : ℕ, (¬∃ s t : ℕ, m = 4^s * (8*t+7)) →
  ∃ u v w : ℕ, u^2 + v^2 + w^2 = m

/-- What remains at indices 4m+1 when m has Legendre's exceptional shape. -/
def H2 : Prop := ∀ s t : ℕ,
  (¬ ∃ a b : ℕ, a^2+b^2+3 = 4*(4^s*(8*t+7))) →
  ∃ k x y w : ℕ, x ≤ y ∧
  4^k * (1 + 4*x^2 + y^2) + w*(w+1) = 4^s * (8*t+7)

/-- The two odd squares at an index 4m+3 give two oblong numbers. -/
def H3 : Prop := ∀ m : ℕ, m % 3 = 2 → ∃ x u v : ℕ, x ≤ 2*u+1 ∧
  x^2 + u*(u+1) + v*(v+1) = m

/-- Multiplying an index by four gives a bijection, even at index zero. -/
theorem scale_four (n : ℕ) : a (4*n) = a n := by
  symm
  unfold a
  apply Set.ncard_congr (fun t _ => (t.1+1, t.2.1, t.2.2.1, 2*t.2.2.2))
  · rintro ⟨k,x,y,z⟩ ⟨hxy,h⟩
    change 4^k * (1 + 4*x^2 + y^2) + z^2 = n at h
    refine ⟨hxy, ?_⟩
    change 4^(k+1) * (1 + 4*x^2 + y^2) + (2*z)^2 = 4*n
    rw [h.symm,pow_succ]
    ring
  · rintro ⟨k,x,y,z⟩ ⟨l,u,v,w⟩ _ _ h
    simpa using h
  · rintro ⟨k,x,y,z⟩ ⟨hxy,h⟩
    change 4^k * (1 + 4*x^2 + y^2) + z^2 = 4*n at h
    cases k with
    | zero =>
      simp only [pow_zero, one_mul] at h
      obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' y <;>
        obtain ⟨v, rfl | rfl⟩ := Nat.even_or_odd' z <;> ring_nf at h <;> omega
    | succ k =>
      rw [pow_succ] at h
      obtain ⟨w,rfl | rfl⟩ := Nat.even_or_odd' z
      · refine ⟨(k,x,y,w), ⟨hxy, ?_⟩, rfl⟩
        change 4^k * (1 + 4*x^2 + y^2) + w^2 = n
        nlinarith only [h]
      · ring_nf at h
        omega

theorem finite_quadruples (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | t.2.1 ≤ t.2.2.1 ∧
      4^t.1 * (1 + 4*t.2.1^2 + t.2.2.1^2) + t.2.2.2^2 = n}.Finite := by
  apply (Set.finite_Iic (n, n, n, n)).subset
  rintro ⟨k, x, y, z⟩ ⟨hxy, heq⟩
  change x ≤ y at hxy
  change 4^k * (1 + 4*x^2 + y^2) + z^2 = n at heq
  change k ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  have hk : k < 4^k := Nat.lt_pow_self (by decide)
  have hp : 0 < 4^k := by positivity
  have hbase : 1 + 4*x^2 + y^2 ≤ 4^k * (1 + 4*x^2 + y^2) := Nat.le_mul_of_pos_left _ hp
  have hy := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have hz := Nat.le_self_pow (by decide : 2 ≠ 0) z
  have hpow : 4^k ≤ 4^k * (1 + 4*x^2 + y^2) := Nat.le_mul_of_pos_right _ (by positivity)
  omega

theorem twice_mod_four (m : ℕ) (h : ∃ a b c : ℕ, a^2 + b^2 + c^2 = 4*m+1) :
    ∃ x y z : ℕ, x ≤ y ∧ 1 + 4*x^2 + y^2 + z^2 = 4*m+2 := by
  obtain ⟨a, b, c, hs⟩ := h
  have square_mod (n : ℕ) : n^2 % 4 = n % 2 := by
    rw [Nat.pow_mod]
    have : n % 2 = (n % 4) % 2 := by omega
    rw [this]
    have : n % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases n % 4 <;> decide
  have pair : (a % 2 = 0 ∧ b % 2 = 0) ∨ (a % 2 = 0 ∧ c % 2 = 0) ∨
      (b % 2 = 0 ∧ c % 2 = 0) := by
    have ha := square_mod a
    have hb := square_mod b
    have hc := square_mod c
    omega
  have build (u v w : ℕ) (hu : u % 2 = 0) (hv : v % 2 = 0)
      (hsum : u^2 + v^2 + w^2 = 4*m+1) :
      ∃ x y z : ℕ, x ≤ y ∧ 1 + 4*x^2 + y^2 + z^2 = 4*m+2 := by
    by_cases huv : u ≤ v
    · refine ⟨u / 2, v, w, by omega, ?_⟩
      have he : u = 2 * (u / 2) := by omega
      nlinarith only [hsum, congrArg (fun t : ℕ => t^2) he]
    · refine ⟨v / 2, u, w, by omega, ?_⟩
      have he : v = 2 * (v / 2) := by omega
      nlinarith only [hsum, congrArg (fun t : ℕ => t^2) he]
  rcases pair with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · exact build a b c ha hb hs
  · exact build a c b ha hc (by omega)
  · exact build b c a hb hc (by omega)

theorem positive_of_witness {n k x y z : ℕ} (hxy : x ≤ y)
    (h : 4^k * (1 + 4*x^2 + y^2) + z^2 = n) : 0 < a n :=
  (Set.ncard_pos (finite_quadruples n)).mpr ⟨(k,x,y,z), hxy, h⟩

/-- Every index congruent to one modulo four lies outside the exceptional set. -/
theorem regular (m : ℕ) : ¬∃ s t : ℕ, 4*m+1 = 4^s * (8*t+7) := by
  rintro ⟨s,t,h⟩
  cases s with
  | zero => simp only [pow_zero, one_mul] at h; omega
  | succ s => rw [pow_succ] at h; ring_nf at h; omega

/-- A three-square representation of m provides one of 4m+1 at exponent zero. -/
theorem one_of_squares {m a b c : ℕ} (h : a^2+b^2+c^2=m) :
    0 < OMA.S_oeis_a275678.a (4*m+1) := by
  by_cases hab : a ≤ b
  · apply positive_of_witness (k := 0) (x := a) (y := 2*b) (z := 2*c) (by omega)
    simp only [pow_zero, one_mul]
    nlinarith only [h]
  · apply positive_of_witness (k := 0) (x := b) (y := 2*a) (z := 2*c) (by omega)
    simp only [pow_zero, one_mul]
    nlinarith only [h]

namespace Exceptional275678

theorem odd_exceptional (dickson : ∀ n : ℕ, ∃ z y x : ℕ, z^2+4*y^2+16*x^2=4*n+1) (t : ℕ) : ∃ x y w : ℕ, x ≤ y ∧ 1+4*x^2+y^2+w*(w+1) = 4^0*(8*t+7) := by
  obtain ⟨z,y,x,h⟩ := dickson (8*t+6)
  obtain ⟨w, rfl | rfl⟩ := Nat.even_or_odd' z
  · ring_nf at h
    omega
  obtain ⟨v, rfl | rfl⟩ := Nat.even_or_odd' y
  · by_cases hx : x ≤ 2*v
    · refine ⟨x, 2*v, w, hx, ?_⟩
      simp only [pow_zero, one_mul]
      nlinarith only [h]
    · refine ⟨v, 2*x, w, by omega, ?_⟩
      simp only [pow_zero, one_mul]
      nlinarith only [h]
  · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' w <;> ring_nf at h <;> omega

/-- A two-square witness suffices for every exponent s, with x and k both zero. -/
theorem of_two_squares {s t p : ℕ} (he : p+3 = 4*(4^s*(8*t+7)))
    (hs : ∃ a b : ℕ, a^2+b^2=p) : (∃ x y w : ℕ, x ≤ y ∧ 1+4*x^2+y^2+w*(w+1) = 4^s*(8*t+7)) := by
  obtain ⟨a,b,rfl⟩ := hs
  obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' a <;>
    obtain ⟨v, rfl | rfl⟩ := Nat.even_or_odd' b
  · ring_nf at he
    omega
  · exact ⟨0,u,v, Nat.zero_le _, by nlinarith only [he]⟩
  · exact ⟨0,v,u, Nat.zero_le _, by nlinarith only [he]⟩
  · ring_nf at he
    omega

theorem unbounded_prime_cases (s N : ℕ) :
    ∃ t > N, (4*(4^s*(8*t+7))-3).Prime ∧ (∃ x y w : ℕ, x ≤ y ∧ 1+4*x^2+y^2+w*(w+1) = 4^s*(8*t+7)) := by
  let d := 4^s
  let q := 32*d
  let a := 28*d-3
  have hd : 0 < d := by dsimp [d]; positivity
  have ha : a+3 = 28*d := by dsimp [a]; omega
  have haq : a < q := by dsimp [q]; omega
  have ha2 : a.Coprime 2 := Nat.coprime_two_right.mpr (by exact ⟨14*d-2, by omega⟩)
  have hc32 : a.Coprime 32 := ha2.pow_right 5
  have hc4 : a.Coprime 4 := ha2.pow_right 2
  have hc : a.Coprime q := hc32.mul_right (hc4.pow_right s)
  obtain ⟨p, hlt, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (a+q*N)
    (q := q) (a := a) (by dsimp [q]; positivity) hc
  have hmod' : p % q = a := Eq.trans hmod (Nat.mod_eq_of_lt haq)
  have hdecomp := Nat.mod_add_div p q
  rw [hmod'] at hdecomp
  let t := p / q
  change a+q*t=p at hdecomp
  have hgt : N < t := by
    by_contra! h
    have := Nat.mul_le_mul_left q h
    omega
  have he : p+3 = 4*(4^s*(8*t+7)) := by
    change p+3 = 4*(d*(8*t+7))
    dsimp [q] at hdecomp
    nlinarith only [ha, hdecomp]
  have hprime : (4*(4^s*(8*t+7))-3).Prime := by
    rwa [show 4*(4^s*(8*t+7))-3 = p by omega]
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨t,hgt,hprime,of_two_squares he (Nat.Prime.sq_add_sq (by omega))⟩

end Exceptional275678

namespace OrderedOblong

theorem initial_squares (m : ℕ)
    (three : ∀ M : ℕ, (¬ ∃ s t : ℕ, M = 4^s * (8*t+7)) →
      ∃ u v w : ℕ, u^2 + v^2 + w^2 = M) :
    ∃ e a b : ℤ, 0 ≤ e ∧ Even e ∧ Odd a ∧ Odd b ∧ e^2 + a^2 + b^2 = 4*(m:ℤ) + 2 := by
  have allowed : ¬ ∃ s t : ℕ, 4*m + 2 = 4^s * (8*t + 7) := by
    rintro ⟨s,t,eq⟩
    cases s with
    | zero => simp at eq; omega
    | succ s =>
      rw [pow_succ, show 4^s * 4 * (8*t+7) = 4 * (4^s * (8*t+7)) by ring] at eq
      omega
  obtain ⟨u,v,w,hs⟩ := three (4*m + 2) allowed
  have sq (x : ℕ) : x^2 % 4 = x % 2 := by
    obtain ⟨k,rfl | rfl⟩ := Nat.even_or_odd' x
    · rw [show (2*k)^2 = 4*k^2 by ring]
      omega
    · rw [show (2*k+1)^2 = 4*(k^2+k)+1 by ring]
      omega
  have par : u%2 + v%2 + w%2 = 2 := by
    have := sq u
    have := sq v
    have := sq w
    omega
  have ev (x : ℕ) (h : x%2 = 0) : Even (x:ℤ) := by
    refine ⟨((x / 2 : ℕ) : ℤ), ?_⟩
    exact_mod_cast (show x = x/2 + x/2 by omega)
  have od (x : ℕ) (h : x%2 = 1) : Odd (x:ℤ) := by
    refine ⟨((x / 2 : ℕ) : ℤ), ?_⟩
    exact_mod_cast (show x = 2*(x/2) + 1 by omega)
  have castEq : (u:ℤ)^2 + (v:ℤ)^2 + (w:ℤ)^2 = 4*(m:ℤ)+2 := by exact_mod_cast hs
  by_cases hu : u % 2 = 0
  · exact ⟨u,v,w,by positivity,ev u hu,od v (by omega),od w (by omega),castEq⟩
  by_cases hv : v % 2 = 0
  · exact ⟨v,u,w,by positivity,ev v hv,od u (by omega),od w (by omega),by linarith⟩
  exact ⟨w,u,v,by positivity,ev w (by omega),od u (by omega),od v (by omega),by linarith⟩

end OrderedOblong

namespace OrderedOblong

/-- Over the three residue classes one can sign the last two coordinates to obtain
a zero coordinate sum unless exactly one coordinate is nonzero. -/
theorem signs_mod_three (e a b : ℤ) (h : (e^2+a^2+b^2)%3 ≠ 1) :
    ∃ A B : ℤ, (A=a ∨ A= -a) ∧ (B=b ∨ B= -b) ∧ 3 ∣ e+A+B := by
  have table : ∀ E A B : ZMod 3, E^2+A^2+B^2 ≠ 1 →
      E+A+B=0 ∨ E+A+(-B)=0 ∨ E+(-A)+B=0 ∨ E+(-A)+(-B)=0 := by decide
  have ne : (e : ZMod 3)^2+(a : ZMod 3)^2+(b : ZMod 3)^2 ≠ 1 := by
    intro eq
    apply h
    apply (ZMod.intCast_eq_intCast_iff' (e^2+a^2+b^2) 1 3).mp
    simpa using eq
  have lift (A B : ℤ) (hz : (e : ZMod 3)+(A : ZMod 3)+(B : ZMod 3)=0) :
      3 ∣ e+A+B := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    simpa using hz
  rcases table e a b ne with hz | hz | hz | hz
  · exact ⟨a,b,Or.inl rfl,Or.inl rfl,lift a b hz⟩
  · exact ⟨a,-b,Or.inl rfl,Or.inr rfl,lift a (-b) (by simpa using hz)⟩
  · exact ⟨-a,b,Or.inr rfl,Or.inl rfl,lift (-a) b (by simpa using hz)⟩
  · exact ⟨-a,-b,Or.inr rfl,Or.inr rfl,lift (-a) (-b) (by simpa using hz)⟩

end OrderedOblong

namespace OrderedOblong

/-- A balanced three-square representation of `4m+2` gives an ordered square
and two oblongs. Use the larger odd absolute value for the first oblong. -/
theorem of_balanced (m : ℕ) (e a b : ℤ) (he : Even e) (ha : Odd a) (hb : Odd b)
    (norm : e ^ 2 + a ^ 2 + b ^ 2 = 4 * (m : ℤ) + 2)
    (bal : |e| ≤ 2 * max |a| |b|) :
    ∃ x u v : ℕ, x ≤ 2 * u + 1 ∧ x ^ 2 + u * (u + 1) + v * (v + 1) = m := by
  obtain ⟨x, hx⟩ := he.natAbs
  obtain ⟨u, hu⟩ := ha.natAbs
  obtain ⟨v, hv⟩ := hb.natAbs
  have squares : (e.natAbs : ℤ) ^ 2 + (a.natAbs : ℤ) ^ 2 + (b.natAbs : ℤ) ^ 2 =
      4 * (m : ℤ) + 2 := by
    simpa only [Int.natCast_natAbs, sq_abs] using norm
  rw [hx, hu, hv] at squares
  push_cast at squares
  have repr : x ^ 2 + u * (u + 1) + v * (v + 1) = m := by
    zify
    nlinarith only [squares]
  have bound : e.natAbs ≤ 2 * max a.natAbs b.natAbs := by
    have h : (e.natAbs : ℤ) ≤ 2 * max (a.natAbs : ℤ) (b.natAbs : ℤ) := by
      simpa only [Int.natCast_natAbs] using bal
    exact_mod_cast h
  rw [hx, hu, hv] at bound
  by_cases h : v ≤ u
  · rw [max_eq_left (by omega)] at bound
    exact ⟨x, u, v, by omega, repr⟩
  · rw [max_eq_right (by omega)] at bound
    exact ⟨x, v, u, by omega, by omega⟩

end OrderedOblong

namespace OrderedOblong

/-- Reflecting across the diagonal line redistributes a dominant even coordinate.
The divisibility condition on the signed sum makes the reflection integral. -/
theorem reflect_balances (e A B q : ℤ) (ee : Even e)
    (oa : Odd A) (ob : Odd B) (domA : 2 * |A| < e) (domB : 2 * |B| < e)
    (hs : e + A + B = 3 * q) :
    ∃ E C D : ℤ, Even E ∧ Odd C ∧ Odd D ∧
      E^2 + C^2 + D^2 = e^2 + A^2 + B^2 ∧ |E| ≤ 2 * max |C| |D| := by
  refine ⟨2*q-e, 2*q-A, 2*q-B, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := ee
    exact ⟨q-t, by omega⟩
  · obtain ⟨t, ht⟩ := oa
    exact ⟨q-t-1, by omega⟩
  · obtain ⟨t, ht⟩ := ob
    exact ⟨q-t-1, by omega⟩
  · have h := congrArg (fun z : ℤ => z*q) hs
    nlinarith only [h]
  · have hq : 0 ≤ q ∧ q ≤ e := by
      have ha := le_abs_self A
      have na := neg_le_abs A
      have hb := le_abs_self B
      have nb := neg_le_abs B
      omega
    have small : |2*q-e| ≤ e := abs_le.mpr ⟨by omega, by omega⟩
    have l : 2*q-A ≤ max |2*q-A| |2*q-B| :=
      (le_abs_self _).trans (le_max_left _ _)
    have r : 2*q-B ≤ max |2*q-A| |2*q-B| :=
      (le_abs_self _).trans (le_max_right _ _)
    omega

private theorem signed_facts {a A : ℤ} (h : A = a ∨ A = -a) :
    A^2 = a^2 ∧ |A| = |a| ∧ (Odd a → Odd A) := by
  rcases h with rfl | rfl <;> simp

/-- Legendre's three-square theorem gives the ordered oblong representation
whenever m is zero or one modulo three. -/
theorem two_residue_classes
    (three : ∀ M : ℕ, (¬ ∃ s t : ℕ, M = 4^s * (8*t+7)) →
      ∃ u v w : ℕ, u^2 + v^2 + w^2 = M)
    (m : ℕ) (hm : m % 3 ≠ 2) :
    ∃ x u v : ℕ, x ≤ 2*u+1 ∧ x^2 + u*(u+1) + v*(v+1) = m := by
  obtain ⟨e,a,b,he,ee,oa,ob,norm⟩ := initial_squares m three
  by_cases bal : |e| ≤ 2 * max |a| |b|
  · exact of_balanced m e a b ee oa ob norm bal
  · have hmod : (e^2+a^2+b^2)%3 ≠ 1 := by rw [norm]; omega
    obtain ⟨A,B,hA,hB,q,hs⟩ := signs_mod_three e a b hmod
    obtain ⟨sqA, absA, oddA⟩ := signed_facts hA
    obtain ⟨sqB, absB, oddB⟩ := signed_facts hB
    rw [abs_of_nonneg he] at bal
    have da : 2 * |A| < e := by rw [absA]; have := le_max_left |a| |b|; omega
    have db : 2 * |B| < e := by rw [absB]; have := le_max_right |a| |b|; omega
    obtain ⟨E,C,D,hE,hC,hD,sq,good⟩ :=
      reflect_balances e A B q ee (oddA oa) (oddB ob) da db hs
    apply of_balanced m E C D hE hC hD _ good
    simpa only [sq, sqA, sqB] using norm

end OrderedOblong

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275678.main := by
  intro three exceptional oddPair n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨m, rfl | rfl | rfl | rfl⟩ : ∃ m, n=4*m ∨ n=4*m+1 ∨ n=4*m+2 ∨ n=4*m+3 := by
      exact ⟨n/4, by omega⟩
    · rw [scale_four]
      exact ih m (by omega) (by omega)
    · by_cases hex : ∃ s t : ℕ, m = 4^s*(8*t+7)
      · obtain ⟨s,t,hm⟩ := hex
        have rep : ∃ k x y w : ℕ, x ≤ y ∧
            4^k * (1+4*x^2+y^2) + w*(w+1) = 4^s*(8*t+7) := by
          by_cases two : ∃ a b : ℕ, a^2+b^2+3 = 4*(4^s*(8*t+7))
          · obtain ⟨a,b,h⟩ := two
            obtain ⟨x,y,w,hxy,hw⟩ := Exceptional275678.of_two_squares h ⟨a,b,rfl⟩
            exact ⟨0,x,y,w,hxy,by simpa using hw⟩
          · exact exceptional s t two
        obtain ⟨k,x,y,w,hxy,h⟩ := rep
        apply positive_of_witness (k := k+1) (z := 2*w+1) hxy
        rw [pow_succ, hm, ← h]
        ring
      · obtain ⟨u,v,w,h⟩ := three m hex
        exact one_of_squares h
    · obtain ⟨x,y,z,hxy,h⟩ := twice_mod_four m (three _ (regular m))
      exact positive_of_witness (k := 0) hxy (by simpa using h)
    · have rep : ∃ x u v : ℕ, x ≤ 2*u+1 ∧ x^2 + u*(u+1) + v*(v+1) = m := by
        by_cases hm : m % 3 = 2
        · exact oddPair m hm
        · exact OrderedOblong.two_residue_classes three m hm
      obtain ⟨x,u,v,hxu,h⟩ := rep
      apply positive_of_witness (k := 0) (z := 2*v+1) hxu
      simp only [pow_zero, one_mul]
      nlinarith only [h]

private theorem square_residue (n : ℕ) :
    n^2 % 8 = 0 ∨ n^2 % 8 = 1 ∨ n^2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt n (by decide : 0 < 8)
  interval_cases n % 8 <;> decide

private theorem square_mod_four (n : ℕ) : n^2 % 4 = n % 2 := by
  rw [Nat.pow_mod]
  have hr : n % 2 = (n % 4) % 2 := by omega
  rw [hr]
  have := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases n % 4 <;> decide

/-- The elementary obstruction direction of the three-square theorem. -/
theorem exceptional_not_three (s t u v w : ℕ) :
    u^2 + v^2 + w^2 ≠ 4^s * (8*t+7) := by
  induction s generalizing u v w with
  | zero =>
    simp only [pow_zero, one_mul]
    have hu := square_residue u
    have hv := square_residue v
    have hw := square_residue w
    omega
  | succ s ih =>
    intro h
    rw [pow_succ 4 s] at h
    have h' : u^2 + v^2 + w^2 = 4 * (4^s * (8*t+7)) := by nlinarith only [h]
    have hu := square_mod_four u
    have hv := square_mod_four v
    have hw := square_mod_four w
    have eu : u = 2 * (u/2) := by omega
    have ev : v = 2 * (v/2) := by omega
    have ew : w = 2 * (w/2) := by omega
    apply ih (u/2) (v/2) (w/2)
    nlinarith only [h', congrArg (fun i : ℕ => i^2) eu,
      congrArg (fun i : ℕ => i^2) ev, congrArg (fun i : ℕ => i^2) ew]

private theorem extract_rep {n : ℕ} (h : 0 < a n) :
    ∃ k x y z : ℕ, x ≤ y ∧ 4^k * (1+4*x^2+y^2) + z^2 = n := by
  obtain ⟨⟨k,x,y,z⟩, hxy, heq⟩ := (Set.ncard_pos (finite_quadruples n)).mp h
  exact ⟨k,x,y,z,hxy,heq⟩

theorem exceptional_necessary (h : type_of% @OMA.S_oeis_a275678.main) : H2 := by
  intro s t _
  let m := 4^s * (8*t+7)
  obtain ⟨k,x,y,z,hxy,heq⟩ := extract_rep (h (4*m+1) (by omega))
  cases k with
  | zero =>
    simp only [pow_zero, one_mul] at heq
    have hy := square_mod_four y
    have hz := square_mod_four z
    have ey : y = 2*(y/2) := by omega
    have ez : z = 2*(z/2) := by omega
    exfalso
    apply exceptional_not_three s t x (y/2) (z/2)
    change x^2+(y/2)^2+(z/2)^2=m
    nlinarith only [heq, congrArg (fun i : ℕ => i^2) ey, congrArg (fun i : ℕ => i^2) ez]
  | succ k =>
    rw [pow_succ] at heq
    have he : 4*(4^k*(1+4*x^2+y^2)) + z^2 = 4*m+1 := by nlinarith only [heq]
    have hz := square_mod_four z
    have ez : z = 2*(z/2)+1 := by omega
    refine ⟨k,x,y,z/2,hxy,?_⟩
    change _ = m
    nlinarith only [he, congrArg (fun i : ℕ => i^2) ez]

theorem ordered_necessary (h : type_of% @OMA.S_oeis_a275678.main) : H3 := by
  intro m _
  obtain ⟨k,x,y,z,hxy,heq⟩ := extract_rep (h (4*m+3) (by omega))
  have hz := square_mod_four z
  cases k with
  | zero =>
    simp only [pow_zero, one_mul] at heq
    have hy := square_mod_four y
    have ey : y = 2*(y/2)+1 := by omega
    have ez : z = 2*(z/2)+1 := by omega
    refine ⟨x,y/2,z/2,by omega,?_⟩
    nlinarith only [heq, congrArg (fun i : ℕ => i^2) ey, congrArg (fun i : ℕ => i^2) ez]
  | succ k =>
    rw [pow_succ] at heq
    have he : 4*(4^k*(1+4*x^2+y^2)) + z^2 = 4*m+3 := by nlinarith only [heq]
    omega

theorem conjecture_iff_representations (legendre : H1) :
    (type_of% @OMA.S_oeis_a275678.main) ↔ H2 ∧ H3 :=
  ⟨fun h => ⟨exceptional_necessary h, ordered_necessary h⟩, fun h => main legendre h.1 h.2⟩

end OMA.R_oeis_a275678_R2
