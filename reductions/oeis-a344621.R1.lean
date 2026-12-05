import OMAStatements.S_oeis_a344621

/-!
# Prescribed quadratic characters of the Pythagorean coordinates

Zhi-Wei Sun proposed OEIS A344621 in 2021. The Lean statement was registered
by @coleman415. The question asks for three positive quadratic nonresidues
2a, a^2-1 and a^2+1 smaller than every prime p>3120. Li and Wang compute
unrestricted counts using Jacobi sums (doi:10.1142/S1793042126500247).

For each height bound B, one can choose a single integer parameter a and
realize every prescribed combination of signs on its three coordinates.
Each sign combination occurs throughout an arithmetic progression with
infinitely many primes. On all these progressions the linear coordinate
at every rational parameter of height at most B is a square in the
finite field (also for negative numerators). In particular the progression
with all signs negative has an actual larger integral witness, the same
one throughout, while every rational parameter of the prescribed height
fails. This directly distinguishes the height question from counting
unrestricted points over the field.

Take an odd M divisible by all small odd numbers, put t=4M-1 and a=2tM^2.
The moduli t and a^2-1 are 3 modulo 4, while a^2+1 is 5 modulo 8.
On primes p=1 modulo 8, the residues 1 and -1 at the first two odd moduli,
and 1 and 2 at the third, give independent signs by quadratic reciprocity.
The moduli also allow p=1 modulo M, so the small numerators and denominators
are quadratic residues. The Chinese remainder theorem and Dirichlet's
theorem give the required infinite progressions. For the density question, one can construct k parameters with all 8^k simultaneous
Jacobi sign patterns. At each step the new odd factors t, a²−1 and a²+1
are coprime to the old modulus and to one another. The simultaneous character
on the units modulo the resulting modulus is a surjective group homomorphism,
so every sign pattern has the same number of residue classes. Only seven
of the eight patterns at each parameter fail to give three nonresidues.
Consequently, above a fixed cutoff, exceptional primes occupy at most a
(7/8)^k fraction of reduced classes. The exact finite sieve is unconditional.

The theorem exceptional_primes_density_zero takes the ordinary prime number
theorem for each single fixed reduced residue class as its explicit analytic
input. It derives a relative natural density of zero for the exceptional
primes. See K. Kedlaya, Notes on Analytic Number Theory, section 4.4,
https://kskedlaya.org/ant/chap-primes-in-ap.html. The modulus at depth k is
at most 16^(15^k) and is itself a sufficient cutoff. Given the classical
Brun–Titchmarsh upper bound on primes in one reduced class for modulus at
most sqrt(X), quantitative_exception_bound gives O(X/(log X)^(1+1/21))
exceptional primes below X. See H. L. Montgomery and R. C. Vaughan,
The large sieve (1973), https://doi.org/10.1112/S0025579300004708.
The stronger elementary proof uses a separate finite family of parameters.
For 3k coordinate positions, use distinct prime divisors of (jD!)²+1
with D=6k+6. Each selected prime exceeds D and furnishes a root of −1.
The Chinese remainder theorem makes each coordinate divisible exactly
once by its own selected prime while keeping that prime out of every
other coordinate. This gives independent signs with a much smaller
modulus, at most 2^((64(k+1))^4). Counting all integers in the bad classes
suffices. At a depth proportional to log log X the sieve saves any fixed
power of log X. The final relative density proof uses the elementary
Chebyshev lower bound for the number of primes, proved in Mathlib.
The assertion for every prime greater than 3120 remains open.
-/

namespace OMA.NonresidueParameters

theorem product_odd (n : ℕ) : Odd ((Nat.rec (motive := fun _ => ℕ) 1 (fun j acc => acc*(2*j+1))) n) := by
  induction n with
  | zero => decide
  | succ n ih => exact ih.mul ⟨n,rfl⟩

theorem product_contains {n j : ℕ} (hj : j < n) : 2*j+1 ∣ (Nat.rec (motive := fun _ => ℕ) 1 (fun j acc => acc*(2*j+1))) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (show j ≤ n by omega) with rfl | lt
    · exact dvd_mul_left _ _
    · exact (ih lt).trans (dvd_mul_right _ _)

theorem available_modulus (B : ℕ) : ∃ M : ℕ, Odd M ∧
    ∀ r : ℕ, Odd r → r ≤ B^2+1 → r ∣ M := by
  refine ⟨(Nat.rec (motive := fun _ => ℕ) 1 (fun j acc => acc*(2*j+1))) (B^2+2),product_odd _,?_⟩
  intro r ro hb
  obtain ⟨j,rfl⟩ := ro
  exact product_contains (j := j) (n := B^2+2) (by omega)

theorem join_classes {m n x y : ℕ} (co : m.Coprime n) (cx : x.Coprime m) (cy : y.Coprime n) :
    ∃ z : ℕ, z.Coprime (m*n) ∧ z ≡ x [MOD m] ∧ z ≡ y [MOD n] := by
  let z := Nat.chineseRemainder co x y
  obtain ⟨l,r⟩ := z.property
  have c1 : Nat.Coprime z.val m := l.gcd_eq.trans cx
  have c2 : Nat.Coprime z.val n := r.gcd_eq.trans cy
  exact ⟨z.val,c1.mul_right c2,l,r⟩

theorem unit_choice {m : ℕ} (hm : 0 < m) (b : Bool) : ((fun (m : ℕ) (b : Bool) => if b then m-1 else 1) m b).Coprime m := by
  cases b with
  | false => exact Nat.coprime_one_left _
  | true => exact (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)

theorem one_class_symbol {p r : ℕ} (eq : p ≡ 1 [MOD r]) : jacobiSym p r = 1 := by
  have he : (p:ℤ) ≡ 1 [ZMOD (r:ℤ)] := by exact_mod_cast eq
  exact (jacobiSym.mod_left' he).trans (jacobiSym.one_left _)

theorem minus_class_symbol {p r : ℕ} (ro : Odd r) (eq : p ≡ r-1 [MOD r]) :
    jacobiSym p r = ZMod.χ₄ r := by
  have rp := Odd.pos ro
  have plus := eq.add_right 1
  rw [show r-1+1=r by omega] at plus
  have div : r ∣ p+1 := Nat.modEq_zero_iff_dvd.mp (plus.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  obtain ⟨v,hv⟩ := div
  have ez : (p:ℤ)+1=(r:ℤ)*v := by exact_mod_cast hv
  have he : (p:ℤ) ≡ -1 [ZMOD (r:ℤ)] := Int.modEq_iff_dvd.mpr ⟨-(v:ℤ),by linarith⟩
  exact (jacobiSym.mod_left' he).trans (jacobiSym.at_neg_one ro)

theorem signed_at_three {p r : ℕ} (p4 : p%4=1) (r4 : r%4=3) (b : Bool)
    (eq : p ≡ (fun (m : ℕ) (b : Bool) => if b then m-1 else 1) r b [MOD r]) : jacobiSym r p = (fun (b : Bool) => if b then (-1:ℤ) else 1) b := by
  have ro : Odd r := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ro p4]
  cases b with
  | false => exact one_class_symbol eq
  | true => exact (minus_class_symbol ro eq).trans (ZMod.χ₄_nat_three_mod_four r4)

theorem signed_at_five {p r : ℕ} (p4 : p%4=1) (r8 : r%8=5) (b : Bool)
    (eq : p ≡ (if b then 2 else 1) [MOD r]) : jacobiSym r p = (fun (b : Bool) => if b then (-1:ℤ) else 1) b := by
  have ro : Odd r := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ro p4]
  cases b with
  | false => exact one_class_symbol eq
  | true =>
    have he : (p:ℤ) ≡ 2 [ZMOD (r:ℤ)] := by exact_mod_cast eq
    rw [jacobiSym.mod_left' he,jacobiSym.at_two ro,ZMod.χ₈_nat_mod_eight,r8]
    decide

end OMA.NonresidueParameters

namespace OMA.NonresidueParameters

theorem parameter_moduli {M : ℕ} (om : Odd M) :
    let t := 4*M-1
    let a := 2*t*M^2
    let u := a^2-1
    let v := a^2+1
    0 < t ∧ 1 < a ∧ t%4=3 ∧ u%4=3 ∧ v%8=5 ∧
    (8*M).Coprime t ∧ (8*M*t).Coprime u ∧ (8*M*t*u).Coprime v := by
  dsimp only
  let t := 4*M-1
  let a := 2*t*M^2
  change 0 < t ∧ 1 < a ∧ t%4=3 ∧ (a^2-1)%4=3 ∧ (a^2+1)%8=5 ∧
    (8*M).Coprime t ∧ (8*M*t).Coprime (a^2-1) ∧ (8*M*t*(a^2-1)).Coprime (a^2+1)
  have mpos := Odd.pos om
  have tp : 0 < t := by dsimp [t]; omega
  have t3 : t%4=3 := by dsimp [t]; omega
  have ot : Odd t := Nat.odd_iff.mpr (by omega)
  have sodd : Odd (t*M^2) := ot.mul om.pow
  obtain ⟨j,hj⟩ := sodd
  have val : a=4*j+2 := by dsimp [a]; nlinarith
  have a2 : a^2=8*(2*j^2+2*j)+4 := by rw [val]; ring
  have ou : Odd (a^2-1) := Nat.odd_iff.mpr (by omega)
  have ov : Odd (a^2+1) := Nat.odd_iff.mpr (by omega)
  have cu : (a^2-1).Coprime (a^2) :=
    (Nat.coprime_self_sub_left (by omega)).mpr (Nat.coprime_one_left _)
  have cv : (a^2+1).Coprime (a^2) := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have dm : M ∣ a^2 := ⟨4*t^2*M^3,by dsimp [a]; ring⟩
  have dt : t ∣ a^2 := ⟨4*t*M^4,by dsimp [a]; ring⟩
  have mt : M.Coprime t :=
    ((Nat.coprime_self_sub_left (by omega : 1 ≤ 4*M)).mpr (Nat.coprime_one_left _)).symm.of_dvd_left
      (dvd_mul_left _ _)
  have near : a^2+1 ≡ 2 [MOD a^2-1] := by
    rw [show a^2+1=(a^2-1)+2 by omega]
    simp [Nat.ModEq]
  have uv : (a^2-1).Coprime (a^2+1) :=
    Nat.Coprime.symm (show Nat.Coprime (a^2+1) (a^2-1) from near.gcd_eq.trans ou.coprime_two_left)
  have mu := cu.symm.of_dvd_left dm
  have tu := cu.symm.of_dvd_left dt
  have mv := cv.symm.of_dvd_left dm
  have tv := cv.symm.of_dvd_left dt
  exact ⟨tp,by omega,t3,by omega,by omega,(ot.coprime_two_left.pow_left 3).mul_left mt,
    ((ou.coprime_two_left.pow_left 3).mul_left mu).mul_left tu,
    (((ov.coprime_two_left.pow_left 3).mul_left mv).mul_left tv).mul_left uv⟩

theorem signed_progression {M : ℕ} (om : Odd M) (b1 b2 b3 : Bool) :
    let t := 4*M-1
    let a := 2*t*M^2
    let u := a^2-1
    let v := a^2+1
    let m := 8*M*t*u*v
    ∃ z : ℕ, 0 < m ∧ z.Coprime m ∧ ∀ p : ℕ, p ≡ z [MOD m] →
      p%8=1 ∧ p ≡ 1 [MOD M] ∧ p ≡ (fun (m : ℕ) (b : Bool) => if b then m-1 else 1) t b1 [MOD t] ∧
      p ≡ (fun (m : ℕ) (b : Bool) => if b then m-1 else 1) u b2 [MOD u] ∧ p ≡ (if b3 then 2 else 1) [MOD v] := by
  dsimp only
  let t := 4*M-1
  let a := 2*t*M^2
  let u := a^2-1
  let v := a^2+1
  obtain ⟨tp,ap,t3,u3,v5,ct,cu,cv⟩ := parameter_moduli om
  change (8*M).Coprime t at ct
  change (8*M*t).Coprime u at cu
  change (8*M*t*u).Coprime v at cv
  change u%4=3 at u3
  change v%8=5 at v5
  have up : 0 < u := by omega
  have vp : 0 < v := by omega
  obtain ⟨s,cs,s8,sM⟩ := join_classes (om.coprime_two_left.pow_left 3) (by decide : Nat.Coprime 1 8) (Nat.coprime_one_left M)
  obtain ⟨r,cr,rs,rt⟩ := join_classes ct cs (unit_choice tp b1)
  obtain ⟨q,cq,qr,qu⟩ := join_classes cu cr (unit_choice up b2)
  have vv : Nat.Coprime (if b3 then 2 else 1) v := by
    cases b3
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  obtain ⟨z,cz,zq,zv⟩ := join_classes cv cq vv
  have pos := Odd.pos om
  refine ⟨z,by change 0 < 8*M*t*u*v; positivity,cz,?_⟩
  intro p pc
  have pz := (pc.of_dvd (dvd_mul_right _ _)).trans zq
  have pq := (pz.of_dvd (dvd_mul_right _ _)).trans qr
  have pr := (pq.of_dvd (dvd_mul_right _ _)).trans rs
  exact ⟨(pr.of_dvd (dvd_mul_right _ _)).trans s8,(pr.of_dvd (dvd_mul_left _ _)).trans sM,
    (pq.of_dvd (dvd_mul_left _ _)).trans rt,(pz.of_dvd (dvd_mul_left _ _)).trans qu,
    (pc.of_dvd (dvd_mul_left _ _)).trans zv⟩

end OMA.NonresidueParameters

namespace OMA.NonresidueParameters
open OMA.S_oeis_a344621

theorem two_positive {p : ℕ} (eq : p%8=1) : jacobiSym 2 p=1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_mod_eight,eq]
  decide

theorem small_inputs_positive {B p M : ℕ} (p8 : p%8=1) (hM : p ≡ 1 [MOD M])
    (allOdd : ∀ q : ℕ, Odd q → q ≤ B^2+1 → q ∣ M) :
    ∀ n : ℕ, 0 < n → n ≤ B^2+1 → jacobiSym n p=1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro np nb
    rcases Nat.even_or_odd n with ⟨j,eq⟩ | odd
    · have pos : 0 < j := by omega
      have h := ih j (by omega) pos (by omega)
      rw [show n=2*j by omega,Nat.cast_mul,Nat.cast_two,jacobiSym.mul_left,two_positive p8,h,mul_one]
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four' odd (by omega : p%4=1)]
      exact one_class_symbol (hM.of_dvd (allOdd n odd nb))

theorem bounded_rationals_square {B p : ℕ} (hp : p.Prime) (p8 : p%8=1)
    (small : ∀ n : ℕ, 0 < n → n ≤ B^2+1 → jacobiSym n p=1)
    (Bp : B < p) (c : ℤ) (d : ℕ) (s : ZMod p) (hc : c.natAbs ≤ B) (hd : 0 < d) (hb : d ≤ B)
    (eq : (d:ZMod p)*s=c) : IsSquare (2*s) := by
  let : Fact p.Prime := ⟨hp⟩
  have bs : B ≤ B^2+1 := by nlinarith [sq_nonneg ((B:ℤ)-1)]
  have root (n : ℕ) (np : 0 < n) (nb : n ≤ B) : IsSquare (n:ZMod p) := by
    simpa only [Int.cast_natCast] using ZMod.isSquare_of_jacobiSym_eq_one (small n np (nb.trans bs))
  have q2 : IsSquare (2:ZMod p) := by
    simpa only [Int.cast_ofNat] using ZMod.isSquare_of_jacobiSym_eq_one (two_positive p8)
  have total : IsSquare (c:ZMod p) := by
    cases c with
    | ofNat n =>
      cases n with
      | zero => simp
      | succ n =>
        change IsSquare (((n+1:ℕ):ℤ):ZMod p)
        rw [Int.cast_natCast]
        exact root (n+1) (Nat.succ_pos _) hc
    | negSucc n =>
      have nq : IsSquare (-1:ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
      have ab := root (n+1) (by omega) hc
      simpa only [Int.cast_negSucc,Nat.cast_add,Nat.cast_one,neg_one_mul] using nq.mul ab
  have dn : (d:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hd (hb.trans_lt Bp)
  have ident : 2*s=2*(c:ZMod p)/(d:ZMod p) := by rw [← eq]; field_simp
  rw [ident]
  exact (q2.mul total).div (root d hd hb)

theorem all_signs_at_one_parameter (B : ℕ) :
    ∃ a : ℕ, 1 < a ∧ ∀ b1 b2 b3 : Bool, ∃ m z : ℕ, 0 < m ∧ z.Coprime m ∧
      ∀ p : ℕ, p.Prime → max 3120 (max B (a^2+1)) < p → p ≡ z [MOD m] →
        jacobiSym (2*a : ℕ) p=(fun (b : Bool) => if b then (-1:ℤ) else 1) b1 ∧ jacobiSym (a^2-1 : ℕ) p=(fun (b : Bool) => if b then (-1:ℤ) else 1) b2 ∧
        jacobiSym (a^2+1 : ℕ) p=(fun (b : Bool) => if b then (-1:ℤ) else 1) b3 ∧
        ∀ c : ℤ, ∀ d : ℕ, ∀ s : ZMod p, c.natAbs ≤ B → 0 < d → d ≤ B →
        (d:ZMod p)*s=c → IsSquare (2*s) := by
  obtain ⟨M,om,covers⟩ := available_modulus B
  let t := 4*M-1
  let a := 2*t*M^2
  obtain ⟨tp,ap,t3,u3,v5,_,_,_⟩ := parameter_moduli om
  refine ⟨a,ap,?_⟩
  intro b1 b2 b3
  obtain ⟨z,mp,cz,prop⟩ := signed_progression om b1 b2 b3
  refine ⟨_,z,mp,cz,?_⟩
  intro p hp high congr
  obtain ⟨p8,pM,pt,pu,pv⟩ := prop p congr
  have p4 : p%4=1 := by omega
  have l := signed_at_three p4 t3 b1 pt
  have mid := signed_at_three p4 u3 b2 pu
  have hyp := signed_at_five p4 v5 b3 pv
  have mpos := Odd.pos om
  have Mle : M < p := by
    have m2 : M ≤ M^2 := Nat.le_self_pow (by decide) M
    have aM : M ≤ a := by dsimp [a]; nlinarith [Nat.le_mul_of_pos_left (M^2) (show 0 < 2*t by positivity)]
    have aa : a ≤ a^2 := Nat.le_self_pow (by decide) a
    exact lt_of_le_of_lt (aM.trans aa) (by omega)
  have co : M.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mpos Mle)).symm
  have one := jacobiSym.eq_one_or_neg_one (show (M:ℤ).gcd p=1 by simpa using co)
  have linear : jacobiSym (2*a : ℕ) p=(fun (b : Bool) => if b then (-1:ℤ) else 1) b1 := by
    rw [show 2*a=2^2*(t*M^2) by dsimp [a]; ring,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.pow_left,
      jacobiSym.pow_left,two_positive p8]
    change jacobiSym t p=(fun (b : Bool) => if b then (-1:ℤ) else 1) b1 at l
    rcases one with h | h <;> norm_num [h,l]
  exact ⟨linear,mid,hyp,bounded_rationals_square hp p8 (small_inputs_positive p8 pM covers) (by omega)⟩

end OMA.NonresidueParameters

namespace OMA.NonresidueParameters
open OMA.S_oeis_a344621

theorem nonresidue_of_symbol {p r : ℕ} (hp : p.Prime) (rp : 0 < r) (rb : r < p)
    (h : jacobiSym r p = -1) : IsSmallNonresidue p r := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  exact ⟨rp,rb,(legendreSym.eq_neg_one_iff' p).mp h⟩

private theorem periodic_symbol {m x y r : ℕ} (ox : Odd x) (oy : Odd y)
    (h : x ≡ y [MOD m]) (d : 4*r ∣ m) : jacobiSym r x = jacobiSym r y := by
  rw [jacobiSym.mod_right' r ox,jacobiSym.mod_right' r oy]
  exact congrArg (jacobiSym r) (h.of_dvd d)

private theorem extend_signs {M x : ℕ} (om : Odd M) (cx : x.Coprime (16*M)) (x4 : x%4=1)
    (b : Fin 3 → Bool) :
    let t := 4*M-1
    let a := 2*t*M^2
    let u := a^2-1
    let v := a^2+1
    let N := M^2*t*u*v
    ∃ z : ℕ, z.Coprime (16*N) ∧ z ≡ x [MOD 16*M] ∧ z%4=1 ∧
      ∀ j : Fin 3, jacobiSym (![2*a,u,v] j : ℕ) z = (fun (b : Bool) => if b then (-1:ℤ) else 1) (b j) := by
  let t := 4*M-1
  let a := 2*t*M^2
  let u := a^2-1
  let v := a^2+1
  change ∃ z : ℕ, z.Coprime (16*(M^2*t*u*v)) ∧ z ≡ x [MOD 16*M] ∧ z%4=1 ∧ _
  obtain ⟨tp,ap,t3,u3,v5,ct,cu,cv⟩ := parameter_moduli om
  change (8*M).Coprime t at ct
  change (8*M*t).Coprime u at cu
  change (8*M*t*u).Coprime v at cv
  change u%4=3 at u3
  change v%8=5 at v5
  have ou : Odd u := Nat.odd_iff.mpr (by omega)
  have ov : Odd v := Nat.odd_iff.mpr (by omega)
  have ot : Odd t := Nat.odd_iff.mpr (by omega)
  have extend {q : ℕ} (oq : Odd q) (co : M.Coprime q) : (16*M^2).Coprime q :=
    (oq.coprime_two_left.pow_left 4).mul_left (co.pow_left 2)
  obtain ⟨z0,_,cz0,h0⟩ := signed_progression om (b 0) (b 1) (b 2)
  obtain ⟨_,_,rt,ru,rv⟩ := h0 z0 .rfl
  have cop : (16*M^2).Coprime (t*u*v) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
    exact ⟨⟨extend ot (ct.of_dvd_left (dvd_mul_left _ _)),
      extend ou (cu.of_dvd_left ⟨8*t,by ring⟩)⟩,extend ov (cv.of_dvd_left ⟨8*t*u,by ring⟩)⟩
  have old := (Nat.coprime_mul_iff_right.mp cx)
  obtain ⟨z,cz,zx,zr⟩ := join_classes cop (old.1.mul_right (old.2.pow_right 2))
    (cz0.of_dvd_right (show t*u*v ∣ 8*M*t*u*v from ⟨8*M,by ring⟩))
  have dx : 16*M ∣ 16*M^2 := ⟨M,by ring⟩
  have zx' := zx.of_dvd dx
  have z4 : z%4=1 := Eq.trans (zx'.of_dvd (show 4 ∣ 16*M from ⟨4*M,by ring⟩)) x4
  have zt := (zr.of_dvd (show t ∣ t*u*v from ⟨u*v,by ring⟩)).trans rt
  have zu := (zr.of_dvd (show u ∣ t*u*v from ⟨t*v,by ring⟩)).trans ru
  have zv := (zr.of_dvd (dvd_mul_left _ _)).trans rv
  have ht := signed_at_three z4 t3 (b 0) zt
  have hu := signed_at_three z4 u3 (b 1) zu
  have hv := signed_at_five z4 v5 (b 2) zv
  have zm : M.Coprime z := (cz.of_dvd_right (show M ∣ 16*M^2*(t*u*v) from ⟨16*M*(t*u*v),by ring⟩)).symm
  have z2 : Nat.Coprime 2 z := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have hlin : jacobiSym (2*a : ℕ) z = (fun (b : Bool) => if b then (-1:ℤ) else 1) (b 0) := by
    rw [show 2*a=2^2*(t*M^2) by dsimp [a]; ring,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.mul_left,
      jacobiSym.sq_one' (by exact z2 : (2:ℤ).gcd z=1),
      jacobiSym.sq_one' (by simpa using zm : (M:ℤ).gcd z=1)]
    simpa using ht
  refine ⟨z,by convert cz using 1; ring,zx',z4,?_⟩
  intro j
  fin_cases j
  · exact hlin
  · exact hu
  · exact hv

/-- Arbitrarily many fixed parameters with jointly independent signs in a single modulus. -/
theorem independent_parameters (k : ℕ) :
    ∃ (M : ℕ) (A : Fin k → ℕ), Odd M ∧ 16*M ≤ 16^(15^k) ∧
      (∀ i, 1 < A i ∧ ∀ j : Fin 3, 4*(![2*A i,(A i)^2-1,(A i)^2+1] j) ∣ 16*M) ∧
      ∀ b : Fin k → Fin 3 → Bool, ∃ x : ℕ, x.Coprime (16*M) ∧ x%4=1 ∧
        ∀ i j, jacobiSym (![2*A i,(A i)^2-1,(A i)^2+1] j : ℕ) x = (fun (b : Bool) => if b then (-1:ℤ) else 1) (b i j) := by
  induction k with
  | zero => exact ⟨1,Fin.elim0,by decide,by decide,fun i => i.elim0,fun _ => ⟨1,by decide,by decide,fun i => i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨M,A,om,grow,coord,signs⟩ := ih
    let t := 4*M-1
    let a := 2*t*M^2
    let u := a^2-1
    let v := a^2+1
    let N := M^2*t*u*v
    obtain ⟨_,ap,t3,u3,v5,_,_,_⟩ := parameter_moduli om
    change 1 < a at ap
    change t%4=3 at t3
    change u%4=3 at u3
    change v%8=5 at v5
    have ot : Odd t := Nat.odd_iff.mpr (by omega)
    have ou : Odd u := Nat.odd_iff.mpr (by omega)
    have ov : Odd v := Nat.odd_iff.mpr (by omega)
    have div : 16*M ∣ 16*N := ⟨M*t*u*v,by dsimp [N];ring⟩
    have tbound : t ≤ 4*M := Nat.sub_le _ _
    have abound : a ≤ 8*M^3 := by dsimp [a];nlinarith [Nat.mul_le_mul_right (2*M^2) tbound]
    have am : 1 ≤ a^2 := by have := Nat.pow_le_pow_left (by omega : 1 ≤ a) 2;simpa using this
    have vbound : u*v ≤ a^4 := by dsimp [u,v];zify [am];nlinarith [sq_nonneg (a:ℤ)]
    have step : 16*N ≤ (16*M)^15 := calc
      16*N = 16*M^2*t*(u*v) := by dsimp [N];ring
      _ ≤ 16*M^2*(4*M)*((8*M^3)^4) := by gcongr;exact vbound.trans (Nat.pow_le_pow_left abound 4)
      _ ≤ (16*M)^15 := by ring_nf;omega
    have size : 16*N ≤ 16^(15^(k+1)) := calc
      16*N ≤ (16*M)^15 := step
      _ ≤ (16^(15^k))^15 := Nat.pow_le_pow_left grow 15
      _ = _ := by rw [← pow_mul,pow_succ 15 k]
    refine ⟨N,Fin.cons a A,(((om.pow.mul ot).mul ou).mul ov),size,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun h => ?_) i
      · change 1 < a ∧ ∀ j : Fin 3, 4*(![2*a,u,v] j) ∣ 16*N
        refine ⟨ap,?_⟩
        intro j
        fin_cases j
        · change 4*(2*a) ∣ 16*N
          exact ⟨u*v,by dsimp [N,a];ring⟩
        · change 4*u ∣ 16*N
          exact ⟨4*M^2*t*v,by dsimp [N];ring⟩
        · change 4*v ∣ 16*N
          exact ⟨4*M^2*t*u,by dsimp [N];ring⟩
      · exact ⟨(coord h).1,fun j => ((coord h).2 j).trans div⟩
    · intro b
      obtain ⟨x,cx,x4,hx⟩ := signs (fun i => b i.succ)
      obtain ⟨z,cz,zx,z4,hz⟩ := extend_signs om cx x4 (b 0)
      refine ⟨z,cz,z4,?_⟩
      intro i
      refine Fin.cases hz (fun h j => ?_) i
      exact (periodic_symbol (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))
        zx ((coord h).2 j)).trans (hx h j)

private theorem coord_char {m r : ℕ} (mp : 0 < m) (dm : 2 ∣ m) (dr : 4*r ∣ m) :
    ∃ f : (ZMod m)ˣ →* ℤˣ, ∀ (x : ℕ) (cx : x.Coprime m),
      ((f (ZMod.unitOfCoprime x cx) : ℤˣ) : ℤ) = jacobiSym r x := by
  classical
  have : NeZero m := ⟨mp.ne'⟩
  have odd {x : ℕ} (cx : x.Coprime m) : Odd x :=
    Nat.coprime_two_right.mp (cx.of_dvd_right dm)
  let val (x : (ZMod m)ˣ) := (x : ZMod m).val
  have cop (x : (ZMod m)ˣ) : (val x).Coprime m := ZMod.val_coe_unit_coprime x
  have unit (x : (ZMod m)ˣ) : IsUnit (jacobiSym r (val x)) := by
    apply Int.isUnit_iff.mpr
    apply jacobiSym.eq_one_or_neg_one
    simpa using (cop x).symm.of_dvd_left ((dvd_mul_left r 4).trans dr)
  let f : (ZMod m)ˣ →* ℤˣ := {
    toFun := fun x => (unit x).unit
    map_one' := by
      apply Units.ext
      rw [IsUnit.unit_spec]
      have h : val 1 ≡ 1 [MOD m] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simp [val]
      exact (periodic_symbol (odd (cop 1)) (by decide) h dr).trans (jacobiSym.one_right r)
    map_mul' := by
      intro x y
      apply Units.ext
      simp only [Units.val_mul,IsUnit.unit_spec]
      have h : val (x*y) ≡ val x*val y [MOD m] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
        simp [val]
      exact (periodic_symbol (odd (cop _)) ((odd (cop x)).mul (odd (cop y))) h dr).trans
        (jacobiSym.mul_right' r (odd (cop x)).pos.ne' (odd (cop y)).pos.ne') }
  refine ⟨f,?_⟩
  intro x cx
  change ((unit (ZMod.unitOfCoprime x cx)).unit : ℤ) = _
  rw [IsUnit.unit_spec]
  apply periodic_symbol (odd (cop _)) (odd cx) _ dr
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [val,ZMod.coe_unitOfCoprime]

private theorem coordinate_character {M r : ℕ} (om : Odd M) (dr : 4*r ∣ 16*M) :
    ∃ f : (ZMod (16*M))ˣ →* ℤˣ, ∀ (x : ℕ) (cx : x.Coprime (16*M)),
      ((f (ZMod.unitOfCoprime x cx) : ℤˣ) : ℤ) = jacobiSym r x := by
  exact coord_char (by have := om.pos;omega) (by exact ⟨8*M,by ring⟩) dr

/-- The simultaneous sign map on all reduced residue classes is a surjective group
homomorphism. Its fibers therefore have the same size, including outside 1 modulo 4. -/
theorem uniform_sign_characters (k : ℕ) :
    ∃ (M : ℕ) (A : Fin k → ℕ) (Φ : (ZMod (16*M))ˣ →* (Fin k → Fin 3 → ℤˣ)),
      Odd M ∧ 16*M ≤ 16^(15^k) ∧ (∀ i, 1 < A i ∧ (A i)^2+1 ≤ 16*M) ∧ Function.Surjective Φ ∧
      ∀ (x : ℕ) (cx : x.Coprime (16*M)) i j,
        ((Φ (ZMod.unitOfCoprime x cx) i j : ℤˣ) : ℤ) =
          jacobiSym (![2*A i,(A i)^2-1,(A i)^2+1] j : ℕ) x := by
  classical
  obtain ⟨M,A,om,grow,coord,patterns⟩ := independent_parameters k
  choose f hf using fun i j => coordinate_character om ((coord i).2 j)
  let Φ : (ZMod (16*M))ˣ →* (Fin k → Fin 3 → ℤˣ) := {
    toFun := fun x i j => f i j x
    map_one' := by funext i j; exact map_one _
    map_mul' := by intro x y;funext i j;exact map_mul _ _ _ }
  refine ⟨M,A,Φ,om,grow,fun i => ⟨(coord i).1,?_⟩,?_,fun x cx i j => hf i j x cx⟩
  · have d : 4*((A i)^2+1) ∣ 16*M := (coord i).2 2
    have ub := Nat.le_of_dvd (show 0 < 16*M by have := om.pos;omega) d
    omega
  intro s
  obtain ⟨x,cx,_,hx⟩ := patterns (fun i j => decide (s i j = -1))
  refine ⟨ZMod.unitOfCoprime x cx,?_⟩
  funext i j
  apply Units.ext
  change ((f i j (ZMod.unitOfCoprime x cx) : ℤˣ) : ℤ) = _
  rw [hf,hx]
  rcases Int.units_eq_one_or (s i j) with e|e <;> simp [e]

private theorem preimage_size {G H : Type*} [Group G] [Group H]
    (f : G →* H) (onto : Function.Surjective f) (P : H → Prop) :
    Nat.card {x : G // P (f x)} = Nat.card {y : H // P y} * Nat.card f.ker := by
  let e := Equiv.sigmaSubtypeFiberEquivSubtype f (p := fun x => P (f x)) (q := P) (fun _ => Iff.rfl)
  let e' : (Σ y : Subtype P, {x : G // f x = y.val}) ≃ (Subtype P × f.ker) :=
    (Equiv.sigmaCongrRight fun y : Subtype P => MonoidHom.fiberEquivKerOfSurjective onto y.val).trans
      (Equiv.sigmaEquivProd _ _)
  exact (Nat.card_congr (e.symm.trans e')).trans (Nat.card_prod _ _)

/-- At most seven of the eight sign vectors can fail at any parameter. -/
private theorem bad_class_count {G : Type*} [Group G] (k : ℕ)
    (f : G →* (Fin k → Fin 3 → ℤˣ)) (onto : Function.Surjective f) :
    8^k * Nat.card {x : G // ∀ i, f x i ≠ fun _ => (-1 : ℤˣ)} = 7^k * Nat.card G := by
  classical
  let T := Fin 3 → ℤˣ
  let v : T := fun _ => -1
  have size : Fintype.card T = 8 := by simp [T,Fintype.card_units_int]
  have seven : Fintype.card {t : T // t ≠ v} = 7 := by
    rw [Fintype.card_subtype_compl (· = v),size,Fintype.card_subtype_eq]
  have small : Nat.card {s : Fin k → T // ∀ i, s i ≠ v} = 7^k := by
    rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := fun (_ : Fin k) (t : T) => t ≠ v)),
      Nat.card_fun,Nat.card_eq_fintype_card (α := {t : T // t ≠ v}),seven,Nat.card_fin]
  have all : Nat.card (Fin k → T) = 8^k := by rw [Nat.card_fun,Nat.card_eq_fintype_card (α := T),size,Nat.card_fin]
  have tot : Nat.card G = Nat.card (Fin k → T)*Nat.card f.ker := by
    have h := preimage_size f onto (fun _ => True)
    change Nat.card {x : G // True} = Nat.card {s : Fin k → T // True} * Nat.card f.ker at h
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun (_ : G) => trivial)),
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun (_ : Fin k → T) => trivial))] at h
    exact h
  rw [preimage_size f onto (fun s => ∀ i, s i ≠ v),small,tot,all]
  ring

/-- For each k, the exceptional primes, above a fixed bound, occupy at most the fraction
(7/8)^k of the reduced residue classes of one fixed modulus. -/
theorem exceptional_class_sieve (k : ℕ) :
    ∃ M B : ℕ, ∃ E : Set (ZMod (16*M))ˣ, Odd M ∧
      B = 16*M ∧ 16*M ≤ 16^(15^k) ∧ 8^k * Nat.card E = 7^k * Nat.card (ZMod (16*M))ˣ ∧
      ∀ p : ℕ, p.Prime → B < p → ∃ cp : p.Coprime (16*M),
        ZMod.unitOfCoprime p cp ∈ E ∨ ∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p (2*a) ∧
          IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1) := by
  classical
  obtain ⟨M,A,f,om,grow,apos,onto,realize⟩ := uniform_sign_characters k
  let E : Set (ZMod (16*M))ˣ := {x | ∀ i, f x i ≠ fun _ => -1}
  refine ⟨M,16*M,E,om,rfl,grow,bad_class_count k f onto,?_⟩
  intro p hp above
  have cp : p.Coprime (16*M) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by have := om.pos;omega) above)
  refine ⟨cp,?_⟩
  by_cases bad : ZMod.unitOfCoprime p cp ∈ E
  · exact Or.inl bad
  · right
    change ¬∀ i, f (ZMod.unitOfCoprime p cp) i ≠ fun _ => -1 at bad
    push Not at bad
    obtain ⟨i,hi⟩ := bad
    let a := A i
    have ap : 1 < a := (apos i).1
    have aa : a^2+1 < p := (apos i).2.trans_lt above
    have sq := Nat.pow_le_pow_left (by omega : 2 ≤ a) 2
    have lin : 2*a ≤ a^2+1 := by nlinarith [sq_nonneg ((a:ℤ)-1)]
    have neg (j : Fin 3) : jacobiSym (![2*a,a^2-1,a^2+1] j : ℕ) p = -1 := by
      rw [← realize p cp i j,hi];rfl
    exact ⟨a,by omega,nonresidue_of_symbol hp (by omega) (by omega) (neg 0),
      nonresidue_of_symbol hp (by omega) (by omega) (neg 1),
      nonresidue_of_symbol hp (by omega) aa (neg 2)⟩

private theorem count_exception_cover {m : ℕ} [NeZero m] (B N : ℕ)
    (Bad : ℕ → Prop) (E : Set (ZMod m)ˣ) [Fintype E]
    (cover : ∀ p : ℕ, p.Prime → B < p → Bad p → ∃ u : E, (p : ZMod m) = (u.val : ZMod m)) :
    Nat.card {p : Fin N // p.val.Prime ∧ Bad p.val} ≤ B+1+
      ∑ u : E, Nat.card {p : Fin N // p.val.Prime ∧ (p.val : ZMod m) = (u.val : ZMod m)} := by
  classical
  let S := {p : Fin N // p.val.Prime ∧ Bad p.val}
  let P (u : E) := {p : Fin N // p.val.Prime ∧ (p.val : ZMod m) = (u.val : ZMod m)}
  let idx (x : S) : Fin (B+1) ⊕ Sigma P :=
    if h : x.val.val ≤ B then Sum.inl ⟨x.val.val,by omega⟩
    else
      let eu := cover x.val.val x.property.1 (by omega) x.property.2
      Sum.inr ⟨eu.choose,⟨x.val, x.property.1, eu.choose_spec⟩⟩
  let proj : Fin (B+1) ⊕ Sigma P → ℕ := Sum.elim Fin.val (fun y => y.2.val.val)
  have get (x : S) : proj (idx x) = x.val.val := by dsimp only [idx];split <;> rfl
  have inj : Function.Injective idx := by
    intro x y e
    exact Subtype.ext (Fin.ext <| (get x).symm.trans ((congrArg proj e).trans (get y)))
  simpa only [Nat.card_sum,Nat.card_sigma,Nat.card_fin] using Nat.card_le_card_of_injective idx inj

open Filter Topology in
/-- The only analytic input is the ordinary prime number theorem for a *single* reduced
residue class with a fixed modulus. All set counting, limits and sieve steps are proved here. -/
theorem exceptional_primes_density_zero
    (prime_AP : ∀ (m : ℕ) (_ : 0 < m) (u : (ZMod m)ˣ),
      Tendsto (fun N => (Nat.card {p : Fin N // p.val.Prime ∧ (p.val : ZMod m) = (u : ZMod m)} : ℝ) /
        Nat.primeCounting' N) atTop (𝓝 (1 / (Nat.card (ZMod m)ˣ : ℝ)))) :
    Tendsto (fun N => (Nat.card {p : Fin N // p.val.Prime ∧
      ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p.val (2*a) ∧ IsSmallNonresidue p.val (a^2-1) ∧
        IsSmallNonresidue p.val (a^2+1)} : ℝ) / Nat.primeCounting' N) atTop (𝓝 0) := by
  classical
  let Bad (p : ℕ) := ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p (2*a) ∧
    IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Eventually.of_forall fun N => lt_of_lt_of_le hl (by positivity)
  · intro ε hε
    have powlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (7/8:ℝ))
      (by norm_num : (7/8:ℝ) < 1)
    obtain ⟨k,hk⟩ := (powlim.eventually_lt_const hε).exists
    obtain ⟨M,B,E,om,_,_,sz,has⟩ := exceptional_class_sieve k
    let m := 16*M
    have mp : 0 < m := by have := om.pos;dsimp [m];omega
    have : NeZero m := ⟨mp.ne'⟩
    let _ : Fintype E := Fintype.ofFinite E
    have cover (p : ℕ) (hp : p.Prime) (above : B < p) (ex : Bad p) :
        ∃ u : E, (p : ZMod m) = (u.val : ZMod m) := by
      obtain ⟨cp,h⟩ := has p hp above
      exact ⟨⟨ZMod.unitOfCoprime p cp,h.resolve_right ex⟩,(ZMod.coe_unitOfCoprime p cp).symm⟩
    let denom (N : ℕ) : ℝ := Nat.primeCounting' N
    have divlim : Tendsto denom atTop atTop := tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting'
    let mass (N : ℕ) (u : E) : ℝ :=
      Nat.card {p : Fin N // p.val.Prime ∧ (p.val : ZMod m) = (u.val : ZMod m)}
    have sumlim : Tendsto (fun N => ∑ u : E, mass N u / denom N) atTop
        (𝓝 (∑ _u : E, 1 / (Nat.card (ZMod m)ˣ : ℝ))) :=
      tendsto_finsetSum _ (fun u _ => prime_AP m mp u.val)
    have first : Tendsto (fun N => ((B:ℝ)+1)/denom N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop divlim
    have lim := first.add sumlim
    have pos : 0 < (Nat.card (ZMod m)ˣ : ℝ) := by exact_mod_cast Nat.card_pos
    have sz' : (8:ℝ)^k * (Nat.card E : ℝ) = 7^k * (Nat.card (ZMod m)ˣ : ℝ) := by exact_mod_cast sz
    have frac : (Nat.card E : ℝ) / (Nat.card (ZMod m)ˣ : ℝ) = (7/8:ℝ)^k := by
      rw [div_pow];field_simp;linarith
    have small : 0 + (∑ _u : E, 1 / (Nat.card (ZMod m)ˣ : ℝ)) < ε := by
      simpa [← Nat.card_eq_fintype_card,nsmul_eq_mul,div_eq_mul_inv] using
        (show (Nat.card E : ℝ) / (Nat.card (ZMod m)ˣ : ℝ) < ε from frac.trans_lt hk)
    filter_upwards [lim.eventually_lt_const small] with N hN
    apply lt_of_le_of_lt _ hN
    change (Nat.card {p : Fin N // p.val.Prime ∧ Bad p.val} : ℝ) / denom N ≤
      ((B:ℝ)+1)/denom N + ∑ u : E, mass N u / denom N
    rw [← Finset.sum_div,← add_div]
    apply div_le_div_of_nonneg_right _ (by dsimp [denom];positivity)
    dsimp only [mass]
    exact_mod_cast count_exception_cover B N Bad E cover

private theorem choose_sieve_depth {X : ℕ} (large : 256 ≤ X) :
    ∃ k : ℕ, 256^(15^k) ≤ X ∧ (7/8:ℝ)^k ≤ (15*Real.log 256 / Real.log X)^((21:ℝ)⁻¹) := by
  let L := Nat.log 256 X
  let k := Nat.log 15 L
  have Lp : 0 < L := Nat.log_pos (by decide) large
  have below : 15^k ≤ L := Nat.pow_log_le_self 15 Lp.ne'
  have above : L+1 ≤ 15^(k+1) := Nat.lt_pow_succ_log_self (by decide) L
  refine ⟨k,(Nat.pow_le_pow_right (by decide : 0 < 256) below).trans
    (Nat.pow_log_le_self _ (by omega)),?_⟩
  have cap : X ≤ 256^(15^(k+1)) := (Nat.lt_pow_succ_log_self (by decide : 1 < 256) X).le.trans
    (Nat.pow_le_pow_right (by decide) above)
  have xp : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have logpos := Real.log_pos xp
  have lp : 0 < Real.log 256 := Real.log_pos (by norm_num)
  have cap' : (X:ℝ) ≤ 256^(15^(k+1)) := by exact_mod_cast cap
  have lg := Real.log_le_log (by linarith : 0 < (X:ℝ)) cap'
  rw [Real.log_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ] at lg
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num : (0:ℝ) < 21)).mpr
  rw [show (21:ℝ) = (21:ℕ) by norm_num,Real.rpow_natCast,le_div_iff₀ logpos]
  have h21 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (7/8)^21*15)
    (by norm_num : (7/8:ℝ)^21*15 ≤ 1) k
  rw [mul_pow,one_pow] at h21
  calc
    ((7/8:ℝ)^k)^21 * Real.log X ≤ ((7/8:ℝ)^k)^21 * ((15:ℝ)^k*15*Real.log 256) := by gcongr
    _ = (((7/8:ℝ)^21)^k*15^k)*(15*Real.log 256) := by rw [← pow_mul,← pow_mul,mul_comm k 21];ring
    _ ≤ 1*(15*Real.log 256) := by gcongr
    _ = _ := one_mul _

/-- The square-root-modulus form of Brun–Titchmarsh gives an explicit logarithmic saving
in the number of exceptions. The input is the upper bound for one reduced class. -/
theorem quantitative_exception_bound
    (BT : ∀ (X m : ℕ), 256 ≤ X → 0 < m → m^2 ≤ X → ∀ u : (ZMod m)ˣ,
      (Nat.card {p : Fin X // p.val.Prime ∧ (p.val : ZMod m) = (u : ZMod m)} : ℝ) ≤
        4*X / ((Nat.card (ZMod m)ˣ : ℝ)*Real.log X))
    (X : ℕ) (large : 256 ≤ X) :
    (Nat.card {p : Fin X // p.val.Prime ∧ ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p.val (2*a) ∧
      IsSmallNonresidue p.val (a^2-1) ∧ IsSmallNonresidue p.val (a^2+1)} : ℝ) ≤
      Real.sqrt X + 1 + (15*Real.log 256 / Real.log X)^((21:ℝ)⁻¹)*(4*X/Real.log X) := by
  classical
  obtain ⟨k,low,rate⟩ := choose_sieve_depth large
  obtain ⟨M,B,E,om,rfl,cap,sz,has⟩ := exceptional_class_sieve k
  let m := 16*M
  have mp : 0 < m := by have := om.pos;dsimp [m];omega
  have : NeZero m := ⟨mp.ne'⟩
  let _ : Fintype E := Fintype.ofFinite E
  have square : m^2 ≤ X := calc
    m^2 ≤ (16^(15^k))^2 := Nat.pow_le_pow_left cap 2
    _ = 256^(15^k) := by rw [← pow_mul,mul_comm, pow_mul];norm_num
    _ ≤ X := low
  let Bad (p : ℕ) := ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p (2*a) ∧
    IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1)
  have cover (p : ℕ) (hp : p.Prime) (above : m < p) (ex : Bad p) :
      ∃ u : E, (p : ZMod m) = (u.val : ZMod m) := by
    obtain ⟨cp,h⟩ := has p hp above
    exact ⟨⟨ZMod.unitOfCoprime p cp,h.resolve_right ex⟩,(ZMod.coe_unitOfCoprime p cp).symm⟩
  let mass (u : E) : ℕ := Nat.card {p : Fin X // p.val.Prime ∧ (p.val : ZMod m) = (u.val : ZMod m)}
  have base : (Nat.card {p : Fin X // p.val.Prime ∧ Bad p.val} : ℝ) ≤
      (m:ℝ) + 1 + ∑ u : E, (mass u : ℝ) := by exact_mod_cast count_exception_cover m X Bad E cover
  have phi : 0 < (Nat.card (ZMod m)ˣ : ℝ) := by exact_mod_cast Nat.card_pos
  have lp : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have frac : (Nat.card E : ℝ) / (Nat.card (ZMod m)ˣ : ℝ) = (7/8:ℝ)^k := by
    have sz' : (8:ℝ)^k * (Nat.card E : ℝ) = 7^k * (Nat.card (ZMod m)ˣ : ℝ) := by exact_mod_cast sz
    rw [div_pow];field_simp;linarith
  have first : (m:ℝ) ≤ Real.sqrt X := (Real.le_sqrt (by positivity) (by positivity)).mpr
    (by exact_mod_cast square)
  have total : (∑ u : E, (mass u : ℝ)) ≤ (7/8:ℝ)^k*(4*X/Real.log X) := calc
    _ ≤ ∑ _u : E, 4*(X:ℝ)/((Nat.card (ZMod m)ˣ : ℝ)*Real.log X) :=
      Finset.sum_le_sum fun u _ => BT X m large mp square u.val
    _ = _ := by rw [← frac];simp [← Nat.card_eq_fintype_card,nsmul_eq_mul];ring
  exact base.trans (add_le_add (by linarith) (total.trans (mul_le_mul_of_nonneg_right rate (by positivity))))


private theorem distinct_marker_indices {K p L : ℕ} (hp : p.Prime) (large : 2*K+6 < p)
    (free : ¬p ∣ L) {i j : Fin K} (di : p ∣ ((i.val+1)*L)^2+1)
    (dj : p ∣ ((j.val+1)*L)^2+1) : i=j := by
  have : Fact p.Prime := ⟨hp⟩
  have Lne : (L : ZMod p) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff];exact free
  have vanish (s : Fin K) (d : p ∣ ((s.val+1)*L)^2+1) :
      (((s.val:ZMod p)+1)*(L:ZMod p))^2 + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr d
  have hi := vanish i di
  have hj := vanish j dj
  have eq : (((i.val:ZMod p)+1)*L)^2 = (((j.val:ZMod p)+1)*L)^2 := add_right_cancel (hi.trans hj.symm)
  rw [mul_pow,mul_pow] at eq
  have es := mul_right_cancel₀ (pow_ne_zero 2 Lne) eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp es with h|h
  · have c : i.val ≡ j.val [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (add_right_cancel h)
    exact Fin.ext (c.eq_of_lt_of_lt (by omega) (by omega))
  · have hzero : ((i.val+j.val+2 : ℕ) : ZMod p) = 0 := by push_cast;linear_combination h
    have d := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    exact False.elim ((Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) d)

/-- Construct an arbitrarily large bank of distinct odd primes carrying specified square
roots of -1. The size bound is elementary and uses no prime distribution theorem. -/
theorem distinct_marker_primes (K : ℕ) :
    ∃ q r : Fin K → ℕ, Function.Injective q ∧ ∀ i,
      (q i).Prime ∧ 2*K+6 < q i ∧ q i ∣ (r i)^2+1 ∧
        q i ≤ (K*(2*K+6).factorial)^2+1 := by
  let D := 2*K+6
  let L := D.factorial
  let r (i : Fin K) := (i.val+1)*L
  let q (i : Fin K) := ((r i)^2+1).minFac
  have pos (i : Fin K) : 0 < r i := by dsimp [r,L]; positivity
  have prime (i : Fin K) : (q i).Prime :=
    Nat.minFac_prime (by have := pos i; nlinarith)
  have div (i : Fin K) : q i ∣ (r i)^2+1 := Nat.minFac_dvd _
  have free (i : Fin K) : ¬q i ∣ L := by
    intro bad
    have d : q i ∣ (r i)^2 := dvd_pow (bad.trans (dvd_mul_left _ _)) (by decide)
    exact (prime i).not_dvd_one ((Nat.dvd_add_right d).mp (div i))
  have big (i : Fin K) : D < q i := by
    by_contra! h
    exact free i (Nat.dvd_factorial (prime i).pos h)
  refine ⟨q,r,?_,fun i => ⟨prime i,big i,div i,
    (Nat.minFac_le (by have := pos i;positivity)).trans ?_⟩⟩
  · intro i j same
    exact distinct_marker_indices (prime i) (big i) (free i) (div i) (same ▸ div j)
  · apply Nat.add_le_add_right
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : i.val+1 ≤ K)) 2

theorem lift_private_root {q r : ℕ} (hq : q.Prime) (big : 5 < q) (div : q ∣ r^2+1) :
    ∃ s : ℕ, q ∣ s^2+1 ∧ ¬q^2 ∣ s^2+1 := by
  by_cases d : q^2 ∣ r^2+1
  · have e : (r+q)^2+1 = (r^2+1)+q*(2*r+q) := by ring
    refine ⟨r+q,?_,?_⟩
    · rw [e];exact dvd_add div (dvd_mul_right _ _)
    · intro both
      rw [e] at both
      have mult := (Nat.dvd_add_right d).mp both
      rw [pow_two] at mult
      have once : q ∣ 2*r+q := Nat.dvd_of_mul_dvd_mul_left hq.pos mult
      have h := hq.dvd_mul.mp ((Nat.dvd_add_left (dvd_refl q)).mp once)
      rcases h with h|h
      · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) h
      · exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_pow h (by decide : 2 ≠ 0))).mp div)
  · exact ⟨r,div,d⟩

/-- Select all parameters with the prescribed behavior at all reserved prime squares. -/
theorem simultaneous_private_residues {k : ℕ} (q root : Fin k × Fin 3 → ℕ)
    (inj : Function.Injective q) (prime : ∀ t, (q t).Prime) (big : ∀ t, 5 < q t)
    (div : ∀ t, q t ∣ (root t)^2+1) :
    ∃ (a : Fin k → ℕ) (s : Fin k × Fin 3 → ℕ),
      (∀ t, q t ∣ (s t)^2+1 ∧ ¬(q t)^2 ∣ (s t)^2+1) ∧
      (∀ i, a i < ∏ t, (q t)^2) ∧
      ∀ i t, a i ≡ (if i = t.1 then ![q t,1+q t,s t] t.2 else 2) [MOD (q t)^2] := by
  classical
  choose s hs using fun t => lift_private_root (prime t) (big t) (div t)
  let d (t : Fin k × Fin 3) := (q t)^2
  let b (i : Fin k) (t : Fin k × Fin 3) := if i = t.1 then ![q t,1+q t,s t] t.2 else 2
  have nz : ∀ t ∈ (Finset.univ : Finset (Fin k × Fin 3)), d t ≠ 0 :=
    fun t _ => pow_ne_zero 2 (prime t).ne_zero
  have co : Set.Pairwise (Finset.univ : Finset (Fin k × Fin 3)) (fun x y => (d x).Coprime (d y)) := by
    intro x _ y _ ne
    exact ((Nat.coprime_primes (prime x) (prime y)).mpr (inj.ne ne)).pow 2 2
  let a (i : Fin k) := (Nat.chineseRemainderOfFinset (b i) d Finset.univ nz co).val
  exact ⟨a,s,hs,fun i => Nat.chineseRemainderOfFinset_lt_prod (b i) d nz co,
    fun i t => (Nat.chineseRemainderOfFinset (b i) d Finset.univ nz co).property t (Finset.mem_univ _)⟩

private theorem coord_congr {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (e : a ≡ b [MOD m])
    (j : Fin 3) : ![2*a,a^2-1,a^2+1] j ≡ ![2*b,b^2-1,b^2+1] j [MOD m] := by
  fin_cases j
  · exact e.mul_left 2
  · exact (e.pow 2).sub_right (Nat.pow_pos ha) (Nat.pow_pos hb)
  · exact (e.pow 2).add_right 1

private theorem pairwise_coordinate_divisors {a q : ℕ} (hq : q.Prime) (big : 5 < q) (ap : 0 < a)
    {i j : Fin 3} (ij : i ≠ j) :
    q ∣ ![2*a,a^2-1,a^2+1] i → ¬q ∣ ![2*a,a^2-1,a^2+1] j := by
  have two : ¬q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have apos : 1 ≤ a^2 := Nat.pow_pos ap
  have sq (d : q ∣ 2*a) : q ∣ a^2 := dvd_pow ((hq.dvd_mul.mp d).resolve_left two) (by decide)
  have h01 (x : q ∣ 2*a) (y : q ∣ a^2-1) : False := by
    have h : q ∣ a^2-1+1 := by simpa [Nat.sub_add_cancel apos] using sq x
    exact hq.not_dvd_one ((Nat.dvd_add_right y).mp h)
  have h02 (x : q ∣ 2*a) (y : q ∣ a^2+1) : False :=
    hq.not_dvd_one ((Nat.dvd_add_right (sq x)).mp y)
  have h12 (x : q ∣ a^2-1) (y : q ∣ a^2+1) : False := by
    have h : q ∣ (a^2-1)+2 := by simpa [show a^2-1+2=a^2+1 by omega] using y
    exact two ((Nat.dvd_add_right x).mp h)
  fin_cases i <;> fin_cases j <;> simp_all <;> grind

theorem private_coordinate_certificate {q a s : ℕ} (hq : q.Prime) (big : 5 < q)
    (ap : 0 < a) (sd : q ∣ s^2+1) (sn : ¬q^2 ∣ s^2+1) (j : Fin 3)
    (e : a ≡ ![q,1+q,s] j [MOD q^2]) :
    (q ∣ ![2*a,a^2-1,a^2+1] j ∧ ¬q^2 ∣ ![2*a,a^2-1,a^2+1] j) ∧
    ∀ h : Fin 3, h ≠ j → ¬q ∣ ![2*a,a^2-1,a^2+1] h := by
  have sp : 0 < s := by by_contra! h;have := Nat.eq_zero_of_le_zero h;simp_all
  have q1 : q ∣ q^2 := dvd_pow_self q (by decide)
  have bpos : 0 < ![q,1+q,s] j := by fin_cases j <;> simp_all;omega
  have h := coord_congr ap bpos e j
  have d : q ∣ ![2*a,a^2-1,a^2+1] j ∧ ¬q^2 ∣ ![2*a,a^2-1,a^2+1] j := by
    rw [h.dvd_iff q1,h.dvd_iff (dvd_refl _)]
    fin_cases j
    · change q ∣ 2*q ∧ ¬q^2 ∣ 2*q
      refine ⟨dvd_mul_left _ _,?_⟩
      rw [pow_two,mul_comm 2 q]
      intro H
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) (Nat.dvd_of_mul_dvd_mul_left hq.pos H)
    · change q ∣ (1+q)^2-1 ∧ ¬q^2 ∣ (1+q)^2-1
      have f : (1+q)^2-1=q*(q+2) := by rw [show (1+q)^2=q*(q+2)+1 by ring];omega
      rw [f,pow_two]
      refine ⟨dvd_mul_right _ _,?_⟩
      intro H
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
        ((Nat.dvd_add_right (dvd_refl q)).mp (Nat.dvd_of_mul_dvd_mul_left hq.pos H))
    · exact ⟨sd,sn⟩
  exact ⟨d,fun h hj => pairwise_coordinate_divisors hq big ap hj.symm d.1⟩

theorem other_coordinates_clear {q a : ℕ} (big : 5 < q) (ap : 0 < a)
    (e : a ≡ 2 [MOD q^2]) (j : Fin 3) : ¬q ∣ ![2*a,a^2-1,a^2+1] j := by
  rw [(coord_congr ap (by decide) e j).dvd_iff (dvd_pow_self q (by decide))]
  fin_cases j
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) (by omega : 4 < q)
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < q)
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) big

theorem small_independent_triples (k : ℕ) :
    ∃ (a : Fin k → ℕ) (q : Fin k × Fin 3 → ℕ),
      (∀ i, 1 < a i ∧ a i <
        (((k*3)*((2*(k*3)+6).factorial))^2+1)^(2*(k*3))) ∧
      ∀ t, (q t).Prime ∧ 5 < q t ∧
        (q t ∣ ![2*a t.1,(a t.1)^2-1,(a t.1)^2+1] t.2 ∧
          ¬(q t)^2 ∣ ![2*a t.1,(a t.1)^2-1,(a t.1)^2+1] t.2) ∧
        ∀ u : Fin k × Fin 3, u ≠ t → ¬q t ∣ ![2*a u.1,(a u.1)^2-1,(a u.1)^2+1] u.2 := by
  classical
  let n := k*3
  let H := (n*(2*n+6).factorial)^2+1
  obtain ⟨Q,R,inj,facts⟩ := distinct_marker_primes n
  let q (t : Fin k × Fin 3) := Q (finProdFinEquiv t)
  let root (t : Fin k × Fin 3) := R (finProdFinEquiv t)
  have pr (t : Fin k × Fin 3) : (q t).Prime := (facts _).1
  have big (t : Fin k × Fin 3) : 5 < q t := by have := (facts (finProdFinEquiv t)).2.1;change 5 < Q _;omega
  obtain ⟨a,s,hs,small,cong⟩ := simultaneous_private_residues q root
    (inj.comp finProdFinEquiv.injective) pr big (fun t => (facts _).2.2.1)
  have ap (i : Fin k) : 1 < a i := by
    let p := q (i,0)
    have g : a i ≡ p [MOD p^2] := by simpa [p] using cong i (i,0)
    have pp : 5 < p := big _
    have lt : p < p^2 := by nlinarith
    have h : a i % p^2 = p := Eq.trans g (Nat.mod_eq_of_lt lt)
    have := Nat.mod_le (a i) (p^2)
    omega
  refine ⟨a,q,?_,?_⟩
  · intro i
    refine ⟨ap i,(small i).trans_le ?_⟩
    calc
      (∏ t, (q t)^2) ≤ ∏ _t : Fin k × Fin 3, H^2 := Finset.prod_le_prod' fun t _ =>
        Nat.pow_le_pow_left (facts (finProdFinEquiv t)).2.2.2 2
      _ = H^(2*n) := by simp [n,pow_mul]
  · intro t
    have same : a t.1 ≡ ![q t,1+q t,s t] t.2 [MOD (q t)^2] := by simpa using cong t.1 t
    have C := private_coordinate_certificate (pr t) (big t) (by have := ap t.1;omega) (hs t).1 (hs t).2 t.2 same
    refine ⟨pr t,big t,C.1,?_⟩
    intro u ne
    by_cases h : u.1 = t.1
    · have j : u.2 ≠ t.2 := fun e => ne (Prod.ext h e)
      simpa only [h] using C.2 u.2 j
    · have c : a u.1 ≡ 2 [MOD (q t)^2] := by simpa [h] using cong u.1 t
      exact other_coordinates_clear (big t) (by have := ap u.1;omega) c u.2

/-- A unit class that changes one private prime's sign while fixing every
coordinate whose period divides m and is coprime to that prime. -/
theorem marker_flip {q m : ℕ} (hq : q.Prime) (big : 5 < q) (mp : 0 < m) (d8 : 8 ∣ m) :
    ∃ z : ℕ, z.Coprime m ∧ jacobiSym q z = -1 ∧
      ∀ r : ℕ, 4*r ∣ m → ¬q ∣ r → jacobiSym r z = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  let R := m / q^(m.factorization q)
  have co : q.Coprime R := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq mp.ne')
  obtain ⟨v,nonsq⟩ := FiniteField.exists_nonsquare (F := ZMod q)
    (by rw [ZMod.ringChar_zmod_n];omega)
  have qv : v.val.Coprime q := (hq.coprime_iff_not_dvd.mpr (by
    intro h
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
    rw [ZMod.natCast_zmod_val] at e
    exact nonsq (by simp [e]))).symm
  obtain ⟨z,cz,zq,zR⟩ := join_classes co qv (Nat.coprime_one_left R)
  have cp := Nat.coprime_mul_iff_right.mp cz
  have cm : z.Coprime m := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self m q]
    exact (cp.1.pow_right _).mul_right cp.2
  have q4 : ¬q ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have d4 : 4 ∣ R := Nat.dvd_ordCompl_of_dvd_not_dvd ((by decide : 4 ∣ 8).trans d8) q4
  have z4 : z%4=1 := zR.of_dvd d4
  have zo : Odd z := Nat.odd_iff.mpr (by omega)
  have qodd := hq.odd_of_ne_two (by omega)
  have symbol : jacobiSym q z = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' qodd z4,
      jacobiSym.mod_left' (by exact_mod_cast zq : (z:ℤ) ≡ (v.val:ℤ) [ZMOD (q:ℤ)]),
      ← jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_neg_one_iff' q).mpr (by simpa using nonsq)
  refine ⟨z,cm,symbol,?_⟩
  intro r d free
  have dr : 4*r ∣ R := Nat.dvd_ordCompl_of_dvd_not_dvd d (fun h => (hq.dvd_mul.mp h).elim q4 free)
  rw [jacobiSym.mod_right' r zo]
  have eq : z % (4*r) = 1 % (4*r) := zR.of_dvd dr
  rw [eq,← jacobiSym.mod_right' r (by decide : Odd 1),jacobiSym.one_right]

theorem independent_flips_surjective {I G : Type*} [Fintype I] [DecidableEq I] [CommGroup G]
    (f : G →* (I → ℤˣ)) (basis : ∀ i, ∃ g, f g i = -1 ∧ ∀ j, j ≠ i → f g j = 1) :
    Function.Surjective f := by
  classical
  choose g neg away using basis
  intro s
  let b (i : I) := if s i = 1 then 1 else g i
  refine ⟨∏ i, b i,?_⟩
  funext j
  rw [map_prod,Finset.prod_apply,Finset.prod_eq_single j]
  · rcases Int.units_eq_one_or (s j) with h|h <;> simp [b,h,neg]
  · intro i _ ne
    by_cases e : s i = 1 <;> simp [b,e,away i j (Ne.symm ne)]
  · simp

/-- Counting all integers already bounds each prime residue class. -/
theorem count_in_ap_elementary {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) (X : ℕ) :
    Nat.card {p : Fin X // p.val.Prime ∧ (p.val : ZMod m) = (u : ZMod m)} ≤ X/m+1 := by
  let T := {p : Fin X // p.val.Prime ∧ (p.val : ZMod m) = (u : ZMod m)}
  let f (p : T) : Fin (X/m+1) := ⟨p.val.val/m,by
    have : p.val.val/m ≤ X/m := Nat.div_le_div_right p.val.isLt.le
    omega⟩
  have inj : Function.Injective f := by
    intro p q eq
    have d : p.val.val/m = q.val.val/m := congrArg Fin.val eq
    have e : p.val.val ≡ q.val.val [MOD m] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (p.property.2.trans q.property.2.symm)
    apply Subtype.ext
    apply Fin.ext
    calc
      p.val.val = p.val.val % m + m*(p.val.val/m) := (Nat.mod_add_div _ _).symm
      _ = q.val.val % m + m*(q.val.val/m) := by rw [d]; exact congrArg (· + _) e
      _ = _ := Nat.mod_add_div _ _
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f inj

theorem private_markers_surjective {I : Type*} [Fintype I] [DecidableEq I]
    {m : ℕ} (mp : 0 < m) (d8 : 8 ∣ m) (c q : I → ℕ) (period : ∀ i, 4*c i ∣ m)
    (prime : ∀ i, (q i).Prime) (big : ∀ i, 5 < q i)
    (once : ∀ i, q i ∣ c i ∧ ¬(q i)^2 ∣ c i)
    (away : ∀ i j, j ≠ i → ¬q i ∣ c j) :
    ∃ Φ : (ZMod m)ˣ →* (I → ℤˣ), Function.Surjective Φ ∧
      ∀ (x : ℕ) (cx : x.Coprime m) i, ((Φ (ZMod.unitOfCoprime x cx) i : ℤˣ) : ℤ) =
        jacobiSym (c i) x := by
  classical
  choose f hf using fun i => coord_char mp ((by decide : 2 ∣ 8).trans d8) (period i)
  let Φ : (ZMod m)ˣ →* (I → ℤˣ) := {
    toFun := fun g i => f i g
    map_one' := by funext i;exact map_one _
    map_mul' := by intro x y;funext i;exact map_mul _ _ _ }
  refine ⟨Φ,independent_flips_surjective Φ ?_,fun x cx i => hf i x cx⟩
  intro i
  obtain ⟨z,cz,flip,fixed⟩ := marker_flip (prime i) (big i) mp d8
  obtain ⟨b,eq⟩ := (once i).1
  have free : ¬q i ∣ b := by
    rintro ⟨v,hv⟩
    exact (once i).2 ⟨v,by rw [eq,hv];ring⟩
  have pb : 4*b ∣ m := (show 4*b ∣ 4*c i from ⟨q i,by rw [eq];ring⟩).trans (period i)
  refine ⟨ZMod.unitOfCoprime z cz,?_,?_⟩
  · apply Units.ext
    change ((f i (ZMod.unitOfCoprime z cz) : ℤˣ) : ℤ) = -1
    rw [hf,eq,Nat.cast_mul,jacobiSym.mul_left,flip,fixed b pb free];norm_num
  · intro j ne
    apply Units.ext
    change ((f j (ZMod.unitOfCoprime z cz) : ℤˣ) : ℤ) = 1
    exact (hf j z cz).trans (fixed (c j) (period j) (away i j ne))

theorem elementary_class_sieve (k : ℕ) :
    let n := k*3
    let U := ((n*(2*n+6).factorial)^2+1)^(2*n)
    ∃ m : ℕ, ∃ E : Set (ZMod m)ˣ, 0 < m ∧ m ≤ 8*(U^2+1)^n ∧
      8^k * Nat.card E = 7^k * Nat.card (ZMod m)ˣ ∧
      ∀ p : ℕ, p.Prime → m < p → ∃ cp : p.Coprime m,
        ZMod.unitOfCoprime p cp ∈ E ∨ ∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p (2*a) ∧
          IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1) := by
  classical
  let n := k*3
  let U := ((n*(2*n+6).factorial)^2+1)^(2*n)
  obtain ⟨a,q,bb,marks⟩ := small_independent_triples k
  let c (t : Fin k × Fin 3) : ℕ := ![2*a t.1,(a t.1)^2-1,(a t.1)^2+1] t.2
  have positive (t) : 0 < c t := by
    obtain ⟨i,j⟩ := t
    have ap := (bb i).1
    have sq := Nat.pow_le_pow_left (by omega : 2 ≤ a i) 2
    fin_cases j
    · change 0 < 2*a i;omega
    · change 0 < (a i)^2-1;omega
    · change 0 < (a i)^2+1;omega
  let m := 8 * ∏ t, c t
  have mp : 0 < m := Nat.mul_pos (by decide) (Finset.prod_pos fun t _ => positive t)
  have per (t) : 4*c t ∣ m := Nat.mul_dvd_mul (by decide : 4 ∣ 8)
    (Finset.dvd_prod_of_mem c (Finset.mem_univ t))
  obtain ⟨f,sur,values⟩ := private_markers_surjective mp (dvd_mul_right 8 _) c q per
    (fun t => (marks t).1) (fun t => (marks t).2.1) (fun t => (marks t).2.2.1) (fun i => (marks i).2.2.2)
  let F : (ZMod m)ˣ →* (Fin k → Fin 3 → ℤˣ) := {
    toFun := fun g i j => f g (i,j)
    map_one' := by funext i j;exact congrFun (map_one f) (i,j)
    map_mul' := by intro x y;funext i j;exact congrFun (map_mul f x y) (i,j) }
  have onto : Function.Surjective F := by
    intro s
    obtain ⟨x,hx⟩ := sur (fun t => s t.1 t.2)
    exact ⟨x,funext fun i => funext fun j => congrFun hx (i,j)⟩
  let E : Set (ZMod m)ˣ := {x | ∀ i, F x i ≠ fun _ => -1}
  have bounded (t) : c t ≤ U^2+1 := by
    obtain ⟨i,j⟩ := t
    have ap : a i < U := (bb i).2
    have sq := Nat.pow_le_pow_left ap.le 2
    have lin : 2*a i ≤ (a i)^2+1 := by nlinarith [sq_nonneg ((a i:ℤ)-1)]
    fin_cases j
    · change 2*a i ≤ U^2+1;omega
    · change (a i)^2-1 ≤ U^2+1;omega
    · change (a i)^2+1 ≤ U^2+1;omega
  have mm : m ≤ 8*(U^2+1)^n := by
    apply Nat.mul_le_mul_left
    calc
      (∏ t, c t) ≤ ∏ _t : Fin k × Fin 3, (U^2+1) := Finset.prod_le_prod' fun t _ => bounded t
      _ = _ := by simp [n]
  refine ⟨m,E,mp,mm,bad_class_count k F onto,?_⟩
  intro p hp high
  have cp := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mp high)
  refine ⟨cp,?_⟩
  by_cases bad : ZMod.unitOfCoprime p cp ∈ E
  · exact Or.inl bad
  · right
    change ¬∀ i, F (ZMod.unitOfCoprime p cp) i ≠ fun _ => -1 at bad
    push Not at bad
    obtain ⟨i,hi⟩ := bad
    have neg (j : Fin 3) : jacobiSym (c (i,j)) p = -1 := by
      rw [← values p cp (i,j)]
      change ((F _ i j : ℤˣ) : ℤ) = -1
      rw [hi];rfl
    have good (j : Fin 3) : IsSmallNonresidue p (c (i,j)) := by
      have d : c (i,j) ∣ m := (dvd_mul_left _ 4).trans (per (i,j))
      exact nonresidue_of_symbol hp (positive _) ((Nat.le_of_dvd mp d).trans_lt high) (neg j)
    exact ⟨a i,by have := (bb i).1;omega,good 0,good 1,good 2⟩

/-- Counting integers in the bad classes yields an elementary bound for every X and k. -/
theorem elementary_exception_bound (k X : ℕ) :
    let n := k*3
    let U := ((n*(2*n+6).factorial)^2+1)^(2*n)
    let V : ℕ := 8*(U^2+1)^n
    (Nat.card {p : Fin X // p.val.Prime ∧ ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p.val (2*a) ∧
      IsSmallNonresidue p.val (a^2-1) ∧ IsSmallNonresidue p.val (a^2+1)} : ℝ) ≤
       (V:ℝ)+1 + ((X:ℝ)+V)*(7/8:ℝ)^k := by
  classical
  let n := k*3
  let U := ((n*(2*n+6).factorial)^2+1)^(2*n)
  let V : ℕ := 8*(U^2+1)^n
  obtain ⟨m,E,mp,mb,sz,has⟩ := elementary_class_sieve k
  change m ≤ V at mb
  have : NeZero m := ⟨mp.ne'⟩
  let _ : Fintype E := Fintype.ofFinite E
  let Bad (p : ℕ) := ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p (2*a) ∧
    IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1)
  have cover (p : ℕ) (hp : p.Prime) (h : m < p) (ex : Bad p) :
      ∃ u : E, (p : ZMod m) = (u.val : ZMod m) := by
    obtain ⟨cp,disj⟩ := has p hp h
    exact ⟨⟨ZMod.unitOfCoprime p cp,disj.resolve_right ex⟩,(ZMod.coe_unitOfCoprime p cp).symm⟩
  have count := count_exception_cover m X Bad E cover
  let mass (u : E) := Nat.card {p : Fin X // p.val.Prime ∧ (p.val : ZMod m) = (u.val : ZMod m)}
  have bound : (∑ u : E, mass u) ≤ Nat.card E*(X/m+1) := calc
    _ ≤ ∑ _u : E, (X/m+1) := Finset.sum_le_sum fun u _ => count_in_ap_elementary u.val X
    _ = _ := by simp [Nat.card_eq_fintype_card]
  have base : (Nat.card {p : Fin X // p.val.Prime ∧ Bad p.val} : ℝ) ≤
      (m:ℝ)+1+(Nat.card E : ℝ)*((X/m:ℕ)+1:ℕ) := by exact_mod_cast count.trans (Nat.add_le_add_left bound _)
  have phi : Nat.card (ZMod m)ˣ ≤ m := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient];exact Nat.totient_le _
  have prop : (Nat.card E : ℝ) ≤ (7/8:ℝ)^k*m := by
    have s : (8:ℝ)^k*(Nat.card E : ℝ) = 7^k*(Nat.card (ZMod m)ˣ : ℝ) := by exact_mod_cast sz
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have im : (Nat.card (ZMod m)ˣ : ℝ) ≤ m := by exact_mod_cast phi
    nlinarith [mul_le_mul_of_nonneg_left im (show 0 ≤ (7:ℝ)^k by positivity)]
  have mod : (m:ℝ)*((X/m:ℕ)+1:ℕ) ≤ X+m := by
    exact_mod_cast (show m*(X/m+1) ≤ X+m by rw [Nat.mul_add,mul_one,mul_comm m]; exact Nat.add_le_add_right (Nat.div_mul_le_self X m) m)
  have mV : (m:ℝ) ≤ V := by exact_mod_cast mb
  have front : (m:ℝ)+1 ≤ (V:ℝ)+1 := by linarith
  refine base.trans (add_le_add front ?_)
  calc
    (Nat.card E : ℝ)*((X/m:ℕ)+1:ℕ) ≤ ((7/8:ℝ)^k*m)*((X/m:ℕ)+1:ℕ) := by gcongr
    _ = (m*((X/m:ℕ)+1:ℕ))*(7/8:ℝ)^k := by ring
    _ ≤ ((X:ℝ)+V)*(7/8:ℝ)^k := by gcongr;linarith

private theorem square_succ_bound {x e : ℕ} (h : x ≤ 2^e) : x^2+1 ≤ 2^(2*e+1) := by
  have h1 := Nat.pow_le_pow_left h 2
  have h2 : 1 ≤ (2^e)^2 := Nat.pow_pos (Nat.pow_pos (by decide))
  calc
    x^2+1 ≤ (2^e)^2*2 := by omega
    _ = 2^(2*e+1) := by rw [← pow_mul,pow_succ 2 (2*e),mul_comm 2 e]

theorem elementary_modulus_growth (k : ℕ) :
    let n := k*3
    let U := ((n*(2*n+6).factorial)^2+1)^(2*n)
    8*(U^2+1)^n ≤ 2^((64*(k+1))^4) := by
  let n := k*3
  let d := 2*n+6
  let A := (n*d.factorial)^2+1
  let e := 2*(d+d*d)+1
  have dd : d ≤ 2^d := d.lt_two_pow_self.le
  have df : d.factorial ≤ 2^(d*d) := calc
    _ ≤ d^d := Nat.factorial_le_pow d
    _ ≤ (2^d)^d := Nat.pow_le_pow_left dd d
    _ = _ := (pow_mul 2 d d).symm
  have nd : n ≤ 2^d := (by dsimp [d];omega : n ≤ d).trans dd
  have base : A ≤ 2^e := square_succ_bound (by rw [pow_add];exact Nat.mul_le_mul nd df)
  have size : A^(2*n) ≤ 2^(e*(2*n)) := by
    exact (Nat.pow_le_pow_left base (2*n)).trans_eq (pow_mul (2:ℕ) e (2*n)).symm
  have larger := square_succ_bound size
  change 8*((A^(2*n))^2+1)^n ≤ _
  calc
    _ ≤ 2^3 * (2^(2*(e*(2*n))+1))^n := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left larger n)
    _ = 2^(3+(2*(e*(2*n))+1)*n) := by rw [← pow_mul (2:ℕ) (2*(e*(2*n))+1) n,← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [e,d,n];ring_nf;omega

open Filter Topology

private theorem dyadic_log_tends_to_infinity :
    Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with X h
  exact Nat.le_log_of_pow_le (by decide) h

private theorem exponential_dominates_fourth (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, C*t^4 ≤ 2^t := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 4 (by norm_num : (1:ℝ)<2)).bound
    (show 0 < 1/((C:ℝ)+1) by positivity)
  filter_upwards [h] with t ht
  have ht' : (t:ℝ)^4 ≤ 1/((C:ℝ)+1)*2^t := by
    simpa [Real.norm_eq_abs,abs_of_nonneg] using ht
  have hc : 0 < (C:ℝ)+1 := by positivity
  have h1 := (le_div_iff₀ hc).mp (show (t:ℝ)^4 ≤ 2^t/((C:ℝ)+1) by linarith [ht',show 1/((C:ℝ)+1)*2^t = 2^t/((C:ℝ)+1) by ring])
  exact_mod_cast (show (C:ℝ)*(t:ℝ)^4 ≤ 2^t by nlinarith [pow_nonneg (show 0 ≤ (t:ℝ) by positivity) 4])

theorem dyadic_scale_room (A : ℕ) :
    ∀ᶠ t : ℕ in atTop, (64*(8*(A+1)*t+1))^4+(t+1)*A ≤ 2^t := by
  let D := 8*(A+1)
  let C := (64*(D+1))^4 + 2*A
  filter_upwards [exponential_dominates_fourth C,eventually_ge_atTop 1] with t ht tpos
  have h : D*t+1 ≤ (D+1)*t := by nlinarith
  have h4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 64 h) 4
  have t4 := Nat.le_self_pow (by decide : 4 ≠ 0) t
  have late : (t+1)*A ≤ (2*A)*t^4 := calc
    _ ≤ (2*t)*A := Nat.mul_le_mul_right A (by omega)
    _ = (2*A)*t := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ t4
  apply le_trans _ ht
  change (64*(D*t+1))^4+(t+1)*A ≤ ((64*(D+1))^4+2*A)*t^4
  rw [Nat.add_mul ((64*(D+1))^4) (2*A) (t^4)]
  apply Nat.add_le_add _ late
  simpa only [← Nat.mul_assoc,mul_pow] using h4

/-- At a fixed desired power of logarithmic saving, this many sign trials absorb the
entire logarithmic factor in the main term. -/
theorem dyadic_sieve_saving (A t L : ℕ) (bound : L ≤ 2^(t+1)) :
    ((L:ℝ)^A)*(7/8:ℝ)^(8*(A+1)*t) ≤ 2^A := by
  have h : (7/8:ℝ)^8 ≤ 1/2 := by norm_num
  have h1 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (7/8)^8) h ((A+1)*t)
  rw [← pow_mul] at h1
  have l : (L:ℝ)^A ≤ ((2:ℝ)^(t+1))^A := by exact_mod_cast Nat.pow_le_pow_left bound A
  have e : (7/8:ℝ)^(8*(A+1)*t) ≤ (1/2:ℝ)^(A*t) := by
    rw [mul_assoc]
    exact h1.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right t (by omega)))
  calc
    _ ≤ ((2:ℝ)^(t+1))^A*(1/2:ℝ)^(A*t) := mul_le_mul l e (by positivity) (by positivity)
    _ = 2^A := by
      rw [← pow_mul,show (t+1)*A=A+A*t by ring,pow_add,one_div,inv_pow]
      field_simp

open OMA.S_oeis_a344621 Filter Topology

/-- Every fixed logarithmic power can be saved by the elementary sieve. -/
theorem all_logarithmic_powers (A : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      (Nat.card {p : Fin X // p.val.Prime ∧ ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p.val (2*a) ∧
        IsSmallNonresidue p.val (a^2-1) ∧ IsSmallNonresidue p.val (a^2+1)} : ℝ) *
          (Nat.log 2 X : ℝ)^A ≤ (2+2*(2:ℝ)^A)*X := by
  let log2 := Nat.log 2
  have loglim : Tendsto log2 atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2^b)] with X h
    exact Nat.le_log_of_pow_le (by decide) h
  filter_upwards [(loglim.comp loglim).eventually (dyadic_scale_room A),eventually_ge_atTop 2] with X room big
  let L := log2 X
  let t := log2 L
  let k := 8*(A+1)*t
  let n := k*3
  let U := ((n*(2*n+6).factorial)^2+1)^(2*n)
  let V := 8*(U^2+1)^n
  have lp : 0 < L := Nat.log_pos (by decide) big
  have lo : 2^t ≤ L := Nat.pow_log_le_self _ lp.ne'
  have hi : L ≤ 2^(t+1) := (Nat.lt_pow_succ_log_self (by decide) L).le
  have xlo : 2^L ≤ X := Nat.pow_log_le_self _ (by omega)
  have C := elementary_exception_bound k X
  have ng : V ≤ 2^((64*(k+1))^4) := elementary_modulus_growth k
  have power : L^A ≤ 2^((t+1)*A) := (Nat.pow_le_pow_left hi A).trans_eq (pow_mul 2 _ A).symm
  have joint : V*L^A ≤ X := calc
    _ ≤ 2^((64*(k+1))^4)*2^((t+1)*A) := Nat.mul_le_mul ng power
    _ = 2^((64*(k+1))^4+(t+1)*A) := (pow_add _ _ _).symm
    _ ≤ 2^L := Nat.pow_le_pow_right (by decide) (room.trans lo)
    _ ≤ X := xlo
  have vp : 0 < V := Nat.mul_pos (by decide : 0 < 8) (Nat.pow_pos (Nat.succ_pos _))
  have powerX : L^A ≤ X := (Nat.le_mul_of_pos_left _ vp).trans joint
  have vX : V ≤ X := (Nat.le_mul_of_pos_right _ (Nat.pow_pos lp)).trans joint
  have a1 : (V:ℝ)*(L:ℝ)^A ≤ X := by exact_mod_cast joint
  have a2 : (L:ℝ)^A ≤ X := by exact_mod_cast powerX
  have a3 : (V:ℝ) ≤ X := by exact_mod_cast vX
  have save : ((L:ℝ)^A)*(7/8:ℝ)^k ≤ 2^A := dyadic_sieve_saving A t L hi
  calc
    _ ≤ ((V:ℝ)+1 + ((X:ℝ)+V)*(7/8:ℝ)^k) * (L:ℝ)^A := mul_le_mul_of_nonneg_right C (by positivity)
    _ = (V:ℝ)*(L:ℝ)^A+(L:ℝ)^A + ((X:ℝ)+V)*((L:ℝ)^A*(7/8:ℝ)^k) := by ring
    _ ≤ X+X + ((X:ℝ)+X)*(2:ℝ)^A := by gcongr
    _ = _ := by ring

/-- The same all-orders estimate with the natural logarithm. -/
theorem all_natural_logarithmic_powers (A : ℕ) :
    ∀ᶠ X : ℕ in atTop,
      (Nat.card {p : Fin X // p.val.Prime ∧ ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p.val (2*a) ∧
        IsSmallNonresidue p.val (a^2-1) ∧ IsSmallNonresidue p.val (a^2+1)} : ℝ) *
          (Real.log X)^A ≤ ((2*Real.log 2)^A*(2+2*(2:ℝ)^A))*X := by
  filter_upwards [all_logarithmic_powers A,eventually_ge_atTop 2] with X h large
  let E : ℝ := Nat.card {p : Fin X // p.val.Prime ∧
    ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p.val (2*a) ∧ IsSmallNonresidue p.val (a^2-1) ∧
      IsSmallNonresidue p.val (a^2+1)}
  have epos : 0 ≤ E := by dsimp [E]; positivity
  let L := Nat.log 2 X
  have lpos : 0 < L := Nat.log_pos (by decide) large
  have xp : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have upper : (X:ℝ) ≤ 2^(L+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) X).le
  have logb := Real.log_le_log (by linarith : (0:ℝ) < X) upper
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at logb
  have lp : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have big : (1:ℝ) ≤ L := by exact_mod_cast lpos
  have d : Real.log X ≤ (2*Real.log 2)*L := by nlinarith [mul_le_mul_of_nonneg_right big lp.le]
  have pow := pow_le_pow_left₀ (Real.log_nonneg xp) d A
  calc
    E*(Real.log X)^A ≤ E*(((2*Real.log 2)*L)^A) := by gcongr
    _ = (2*Real.log 2)^A*(E*(L:ℝ)^A) := by rw [mul_pow];ring
    _ ≤ (2*Real.log 2)^A*((2+2*(2:ℝ)^A)*X) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem two_mul_succ_le_pow {L : ℕ} (h : 4 ≤ L) : 2*(L+1) ≤ 2^L := by
  induction L,h using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ];omega

/-- A convenient elementary lower bound for the strict prime counting function. -/
theorem prime_count_lower_dyadic {X : ℕ} (large : 16 ≤ X) :
    (X:ℝ) ≤ 8*(Nat.primeCounting' X : ℝ)*Nat.log 2 X := by
  let L := Nat.log 2 X
  have lp : 4 ≤ L := Nat.le_log_of_pow_le (by decide) large
  have lower : 2^L ≤ X := Nat.pow_log_le_self 2 (by omega)
  have upper : X+1 ≤ 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) X
  have xx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have lg := Real.log_pos xx
  have lg2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have cap : (X:ℝ)+1 ≤ 2^(L+1) := by exact_mod_cast upper
  have hlog := Real.log_le_log (show 0 < (X:ℝ)+1 by positivity) cap
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hlog
  have half : 2*((L:ℝ)+1) ≤ X := by exact_mod_cast (two_mul_succ_le_pow lp).trans lower
  have hplus : Real.log (X+1) ≤ (X:ℝ)*Real.log 2/2 :=
    hlog.trans (by nlinarith [mul_le_mul_of_nonneg_right half lg2.le])
  have logx : Real.log X ≤ (2*(L:ℝ))*Real.log 2 := calc
    _ ≤ Real.log (X+1) := Real.log_le_log (by linarith) (by linarith)
    _ ≤ ((L:ℝ)+1)*Real.log 2 := hlog
    _ ≤ _ := by gcongr;exact_mod_cast (show L+1 ≤ 2*L by omega)
  have clos : Nat.primeCounting X ≤ Nat.primeCounting' X+1 := by
    simp only [Nat.primeCounting,Nat.primeCounting',Nat.count_succ]
    split <;> omega
  have one : 1 ≤ Nat.primeCounting' X := (by decide : 1 ≤ Nat.primeCounting' 3).trans
    (Nat.monotone_primeCounting' (by omega))
  have pc : (Nat.primeCounting X : ℝ) ≤ 2*(Nat.primeCounting' X : ℝ) := by
    exact_mod_cast (show Nat.primeCounting X ≤ 2*Nat.primeCounting' X by omega)
  have ch := (div_le_iff₀ lg).mp (Chebyshev.pi_ge X)
  have paired := mul_le_mul pc logx lg.le (by positivity)
  have target : (X:ℝ)*Real.log 2 ≤ (8*(Nat.primeCounting' X:ℝ)*L)*Real.log 2 := by
    nlinarith
  exact le_of_mul_le_mul_right target lg2

open OMA.S_oeis_a344621 Filter Topology

/-- An unconditional relative natural-density result, including the estimates for primes. -/
theorem elementary_density_zero :
    Tendsto (fun N => (Nat.card {p : Fin N // p.val.Prime ∧
      ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p.val (2*a) ∧ IsSmallNonresidue p.val (a^2-1) ∧
        IsSmallNonresidue p.val (a^2+1)} : ℝ) / Nat.primeCounting' N) atTop (𝓝 0) := by
  let E (X : ℕ) : ℝ := Nat.card {p : Fin X // p.val.Prime ∧
    ¬∃ a : ℕ, 0 < a ∧ IsSmallNonresidue p.val (2*a) ∧ IsSmallNonresidue p.val (a^2-1) ∧
      IsSmallNonresidue p.val (a^2+1)}
  have loglim : Tendsto (Nat.log 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (2^b)] with X h
    exact Nat.le_log_of_pow_le (by decide) h
  have zero : Tendsto (fun X : ℕ => 80 / (Nat.log 2 X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp loglim)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    exact Eventually.of_forall fun _ => lt_of_lt_of_le hl (by positivity)
  · intro ε pos
    filter_upwards [all_logarithmic_powers 2,eventually_ge_atTop 16,zero.eventually_lt_const pos]
      with X bound large εb
    apply lt_of_le_of_lt _ εb
    let L : ℝ := Nat.log 2 X
    let P : ℝ := Nat.primeCounting' X
    have lpos : 0 < L := by dsimp [L];exact_mod_cast (Nat.log_pos (by decide : 1 < 2) (show 2 ≤ X by omega))
    have ppos : 0 < P := by
      dsimp [P]
      exact_mod_cast (show 0 < Nat.primeCounting' X from (by decide : 0 < Nat.primeCounting' 3).trans_le
        (Nat.monotone_primeCounting' (by omega)))
    have b : E X*L^2 ≤ 10*X := by
      change E X*L^2 ≤ (2+2*(2:ℝ)^2)*X at bound
      norm_num at bound
      exact bound
    have c : (X:ℝ) ≤ 8*P*L := prime_count_lower_dyadic large
    have h : (E X*L)*L ≤ (80*P)*L := by nlinarith
    have r := le_of_mul_le_mul_right h lpos
    change E X/P ≤ 80/L
    apply (div_le_div_iff₀ ppos lpos).mpr
    linarith

theorem nonresidues_require_large_rational_parameters (B : ℕ) :
    ∃ a : ℕ, B < a ∧ ∀ L : ℕ, ∃ p > max 3120 L, p.Prime ∧ 0 < a ∧
      IsSmallNonresidue p (2*a) ∧ IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1) ∧
      ∀ c : ℤ, ∀ d : ℕ, ∀ s : ZMod p, c.natAbs ≤ B → 0 < d → d ≤ B →
        (d:ZMod p)*s=c → IsSquare (2*s) := by
  obtain ⟨a,ap,all⟩ := all_signs_at_one_parameter B
  obtain ⟨m,z,mp,cz,progress⟩ := all true true true
  let U := max 3120 (max B (a^2+1))
  have get (L : ℕ) : ∃ p > max 3120 L, p.Prime ∧ 0 < a ∧ IsSmallNonresidue p (2*a) ∧
      IsSmallNonresidue p (a^2-1) ∧ IsSmallNonresidue p (a^2+1) ∧
      ∀ c : ℤ, ∀ d : ℕ, ∀ s : ZMod p, c.natAbs ≤ B → 0 < d → d ≤ B →
        (d:ZMod p)*s=c → IsSquare (2*s) := by
    obtain ⟨p,large,hp,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (max U (max 3120 L)) mp.ne' cz
    have mainBound : U < p := (le_max_left _ _).trans_lt large
    obtain ⟨l,mid,hyp,small⟩ := progress p hp mainBound cong
    have aa : a^2+1 < p := (le_trans (le_max_right _ _) (le_max_right _ _)).trans_lt mainBound
    have lin : 2*a ≤ a^2+1 := by nlinarith [sq_nonneg ((a:ℤ)-1)]
    have sq := Nat.pow_le_pow_left (show 2 ≤ a by omega) 2
    refine ⟨p,(le_max_right _ _).trans_lt large,hp,by omega,
      nonresidue_of_symbol hp (by omega) (by omega) l,
      nonresidue_of_symbol hp (by omega) (by omega) mid,
      nonresidue_of_symbol hp (by omega) aa hyp,small⟩
  refine ⟨a,?_,get⟩
  by_contra! le
  obtain ⟨p,_,_,_,nong,_,_,small⟩ := get 0
  have test := small (a:ℤ) 1 (a:ZMod p) (by simpa using le) (by decide) (by omega) (by simp)
  exact nong.2.2 (by simpa using test)

end OMA.NonresidueParameters

namespace OMA.R_oeis_a344621_R1
open OMA.NonresidueParameters OMA.S_oeis_a344621

/-- A nondegenerate solution over the whole finite field. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 3120 < p → ∃ s : ZMod p,
  ¬IsSquare (2*s) ∧ ¬IsSquare (s^2-1) ∧ ¬IsSquare (s^2+1)

/-- The least positive modular solution large enough to be nondegenerate is in the short interval. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → 3120 < p →
  IsLeast {b : ℕ | 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧
    ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)} a → a^2+1 < p

theorem field_to_natural {p : ℕ} (hp : p.Prime) {s : ZMod p}
    (l : ¬IsSquare (2*s)) (m : ¬IsSquare (s^2-1)) (h : ¬IsSquare (s^2+1)) :
    (fun (p b : ℕ) => 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧ ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)) p s.val := by
  let : Fact p.Prime := ⟨hp⟩
  have cast : (s.val:ZMod p)=s := ZMod.natCast_zmod_val s
  have large : 2 ≤ s.val := by
    by_contra! lt
    interval_cases e : s.val
    · rw [Nat.cast_zero] at cast
      exact l (by simp [← cast])
    · rw [Nat.cast_one] at cast
      exact m (by simp [← cast])
  have sq := Nat.pow_le_pow_left large 2
  refine ⟨large,?_,?_,?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_ofNat,cast] using l
  · rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_one,cast]; exact m
  · simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,cast] using h

theorem necessary (given : type_of% @OMA.S_oeis_a344621.main) : H1 ∧ H2 := by
  have give (p : ℕ) (hp : p.Prime) (pp : 3120 < p) : ∃ a : ℕ, (fun (p b : ℕ) => 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧ ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)) p a ∧ a^2+1 < p := by
    obtain ⟨a,ap,l,m,h⟩ := given p hp pp
    have two : 2 ≤ a := by
      by_contra! lt
      have e : a=1 := by omega
      have pos := m.1
      simp [e] at pos
    exact ⟨a,⟨two,l.2.2,m.2.2,h.2.2⟩,h.2.1⟩
  constructor
  · intro p hp pp
    obtain ⟨a,⟨ap,l,m,h⟩,_⟩ := give p hp pp
    have sq := Nat.pow_le_pow_left ap 2
    exact ⟨a,by simpa using l,by simpa [Nat.cast_sub (show 1 ≤ a^2 by omega)] using m,by simpa using h⟩
  · intro p a hp pp least
    obtain ⟨b,ok,high⟩ := give p hp pp
    have lt := Nat.pow_le_pow_left (least.2 ok) 2
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344621.main := by
  classical
  intro field bound p hp pp
  obtain ⟨s,l,m,h⟩ := field p hp pp
  have ex : ∃ b : ℕ, (fun (p b : ℕ) => 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧ ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)) p b := ⟨s.val,field_to_natural hp l m h⟩
  let a := Nat.find ex
  have good : (fun (p b : ℕ) => 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧ ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)) p a := Nat.find_spec ex
  have minimum : IsLeast {b : ℕ | (fun (p b : ℕ) => 2 ≤ b ∧ ¬IsSquare ((2*b:ℕ):ZMod p) ∧ ¬IsSquare ((b^2-1:ℕ):ZMod p) ∧ ¬IsSquare ((b^2+1:ℕ):ZMod p)) p b} a := ⟨good,fun _ hb => Nat.find_min' ex hb⟩
  have aa := bound p a hp pp minimum
  obtain ⟨two,al,am,ah⟩ := good
  have sq := Nat.pow_le_pow_left two 2
  have lin : 2*a ≤ a^2+1 := by nlinarith [sq_nonneg ((a:ℤ)-1)]
  exact ⟨a,by omega,⟨by omega,by omega,al⟩,⟨by omega,by omega,am⟩,⟨by omega,aa,ah⟩⟩

end OMA.R_oeis_a344621_R1
