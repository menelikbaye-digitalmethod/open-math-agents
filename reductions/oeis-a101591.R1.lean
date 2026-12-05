import OMAStatements.S_oeis_a101591

/-!
STATUS: PARTIAL. Every order divisible by twelve has its first nonintegral term
at 2k. Both source conventions are used: the abstract rational recurrence of
A030127 and the recursively defined function of A101591. Hernandez Juan's
first integer block (section 2.1) is the benchmark. The proof below works
directly with the registered recurrence, shifting one finite product sum and
comparing its two boundary terms modulo three.
-/
namespace SomosTwelve
open Finset

private theorem sum_slide {R : Type} [AddCommMonoid R] {m : ℕ} (hm : 0 < m)
    (f g : ℕ → R) (h : ∀ j, j+1 < m → f (j+1)=g j) :
    ∑ j ∈ range m, f j + g (m-1) = ∑ j ∈ range m, g j + f 0 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [sum_range_succ' f, sum_range_succ g]
    have e : ∑ j ∈ range m, f (j+1) = ∑ j ∈ range m, g j :=
      sum_congr rfl (fun j hj => h j (by simpa using hj))
    rw [e]; simp; ac_rfl

private theorem as_range {R : Type} [AddCommMonoid R] (f : ℕ → R) (m) :
    ∑ i ∈ Icc 1 m, f i = ∑ j ∈ range m, f (j+1) := by
  rw [show Icc 1 m = Ico 1 (m+1) by ext j;simp, sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private def numerator {R : Type} [Semiring R] (F : ℕ → R) (k m t : ℕ) :=
  ∑ j ∈ range m, F (t-(j+1)) * F (t-k+(j+1))

private theorem mod_three (m : ℕ) (hm : 4 ≤ m) (six : 6 ∣ m) (F : ℕ → ZMod 3)
    (init : ∀ i, i < 2*m → F i=1)
    (rec : ∀ t, 2*m ≤ t → t < 4*m → F t = numerator F (2*m) m t) :
    numerator F (2*m) m (4*m) = 2 := by
  have m0 : (m : ZMod 3)=0 := (ZMod.natCast_eq_zero_iff m 3).mpr
    (dvd_trans (by decide : 3 ∣ 6) six)
  have b0 : F (2*m)=0 := by
    rw [rec _ le_rfl (by omega),numerator]
    calc
      _ = ∑ _j ∈ range m, (1 : ZMod 3) := sum_congr rfl (by
        intro j hj;have jlt := mem_range.mp hj;rw [init _ (by omega),init _ (by omega),one_mul])
      _ = 0 := by simp [m0]
  have simple (t) (ht : t ≤ m) :
      F (2*m+t)= ∑ j ∈ range m, F ((2*m+t)-(j+1)) := by
    rw [rec _ (by omega) (by omega),numerator]
    apply sum_congr rfl
    intro j hj;have jlt:=mem_range.mp hj
    by_cases h : 2*m+t-2*m+(j+1) < 2*m
    · rw [init _ h,mul_one]
    · have e : 2*m+t-(j+1)=2*m := by omega
      rw [e,b0,zero_mul]
  have step (t) (ht : t < m) : F (2*m+(t+1)) = 2*F (2*m+t)-1 := by
    have h := sum_slide (R:=ZMod 3) (by omega : 0 < m)
      (fun j => F (2*m+(t+1)-(j+1))) (fun j => F (2*m+t-(j+1))) (by
        intro j _;congr 1;omega)
    rw [←simple (t+1) (by omega),←simple t (by omega)] at h
    rw [init (2*m+t-(m-1+1)) (by omega), show 2*m+(t+1)-(0+1)=2*m+t by omega] at h
    linear_combination h
  have twice (t) (ht : t+2 ≤ m) : F (2*m+(t+2)) = F (2*m+t) := by
    rw [step (t+1) (by omega),step t (by omega)]
    have h : (3:ZMod 3)=0 := by decide
    linear_combination (F (2*m+t)-1)*h
  have b1 : F (2*m+1) = -1 := by simpa [b0] using step 0 (by omega)
  have od (s) (hs : 2*s+1 ≤ m) : F (2*m+(2*s+1)) = -1 := by
    induction s with
    | zero => simpa using b1
    | succ s ih =>
      have eq := twice (2*s+1) (by omega)
      rw [ih (by omega)] at eq
      convert eq using 2; omega
  have last : F (2*m+(m-1)) = -1 := by
    obtain ⟨u,eu⟩ := six
    have a := od (3*u-1) (by omega)
    convert a using 2; omega
  let f (j : ℕ) := F (4*m-(j+1))*F (4*m-2*m+(j+1))
  let g (j : ℕ) := F (4*m-1-(j+1))*F (4*m-1-2*m+(j+1))
  have sh := sum_slide (R:=ZMod 3) (by omega : 0 < m) f g (by
    intro j hj;unfold f g
    rw [show 4*m-(j+1+1)=4*m-1-(j+1) by omega]
    rw [show 4*m-2*m+(j+1+1)=2*m+(j+2) by omega,twice j (by omega)]
    congr 2; omega)
  have prior : ∑ j ∈ range m, g j = F (4*m-1) := (rec _ (by omega) (by omega)).symm
  rw [prior] at sh
  have gl : g (m-1)=1 := by
    unfold g
    rw [show 4*m-1-(m-1+1)=2*m+(m-1) by omega,
      show 4*m-1-2*m+(m-1+1)=2*m+(m-1) by omega,last];ring
  have fl : f 0=F (4*m-1)*(-1) := by
    unfold f
    rw [show 4*m-2*m+(0+1)=2*m+1 by omega,b1]
  rw [gl,fl] at sh
  change ∑ j ∈ range m, f j = 2
  have h3 : (3:ZMod 3)=0 := by decide
  linear_combination sh - h3

private theorem integral_prefix {k : ℕ} (hk : 8 ≤ k) (S : ℕ → ℚ)
    (init : ∀ i, i < k → S i = 1)
    (rec : ∀ t, k ≤ t → S t = numerator S k (k/2) t / S (t-k)) :
    ∀ i < 2*k, ∃ z : ℤ, (z:ℚ) = S i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases h : i < k
    · exact ⟨1,by simp [init i h]⟩
    rw [rec i (by omega), init (i-k) (by omega), div_one]
    let R := (Int.castRingHom ℚ).range
    change numerator S k (k/2) i ∈ R
    apply R.sum_mem
    intro j hj
    have hj' := mem_range.mp hj
    apply R.mul_mem
    · exact ih _ (by omega) (by omega)
    · exact ih _ (by omega) (by omega)

private theorem first_multiple_twelve (k : ℕ) (hk : 8 ≤ k) (h12 : 12 ∣ k) (S : ℕ → ℚ)
    (init : ∀ i, i < k → S i = 1)
    (hrec : ∀ t, k ≤ t → S t =
      (∑ j ∈ Icc 1 (k/2), S (t-j)*S (t-k+j)) / S (t-k)) :
    (∀ i < 2*k, ∃ z : ℤ, S i=z) ∧ ¬ ∃ z : ℤ, S (2*k)=z := by
  have moves (t) (ht : k ≤ t) : S t=numerator S k (k/2) t / S (t-k) := by
    simpa only [numerator,as_range] using hrec t ht
  have ip := integral_prefix hk S init moves
  let I (i : ℕ) := (S i).num
  let F (i : ℕ) := (I i : ZMod 3)
  have cast_I (i) (hi : i < 2*k) : (I i : ℚ) = S i := by
    obtain ⟨z,h⟩ := ip i hi
    simp [I,←h]
  have FI (t) (ht : t ≤ 2*k) : ((numerator I k (k/2) t : ℤ) : ℚ) = numerator S k (k/2) t := by
    unfold numerator
    push_cast
    apply sum_congr rfl
    intro j hj
    have lt:=mem_range.mp hj
    rw [cast_I (t-(j+1)) (by omega),cast_I (t-k+(j+1)) (by omega)]
  have FI' (t) : ((numerator I k (k/2) t : ℤ) : ZMod 3) = numerator F k (k/2) t := by
    unfold numerator F;push_cast;rfl
  obtain ⟨u,hu⟩ := h12
  let m := 6*u
  have six : 6∣m := ⟨u,rfl⟩
  have km : k=2*m := by dsimp [m];omega
  have half : k/2=m := by omega
  have fm (i) (hi : i < k) : F i=1 := by simp [F,I,init i hi]
  have fr (t) (hlo : k ≤ t) (hhi : t < 2*k) : F t=numerator F k (k/2) t := by
    have hh := moves t hlo
    rw [init (t-k) (by omega),div_one,←FI t (by omega),←cast_I t hhi] at hh
    have e : I t = numerator I k (k/2) t := by exact_mod_cast hh
    change (I t : ZMod 3) = _
    rw [e,FI']
  have val : numerator F k (k/2) (2*k) = 2 := by
    rw [half,km,show 2*(2*m)=4*m by omega]
    apply mod_three _ (by omega) six
    · simpa only [km] using fm
    · simpa only [km,show 2*m/2=m by omega,show 2*(2*m)=4*m by omega] using fr
  refine ⟨fun i hi => (ip i hi).imp fun _ h => h.symm,?_⟩
  rintro ⟨z,hz⟩
  have base : S k = (k/2 : ℕ) := by
    rw [moves k le_rfl,numerator,init (k-k) (by omega),div_one]
    calc
      _ = ∑ _j ∈ range (k/2), (1 : ℚ) := sum_congr rfl (by
        intro j hj;have lt := mem_range.mp hj
        rw [init _ (by omega),init _ (by omega),one_mul])
      _ = _ := by simp
  have hq := moves (2*k) (by omega)
  rw [show 2*k-k=k by omega,base,hz,←FI _ le_rfl] at hq
  have ne : (k/2 : ℕ) ≠ 0 := by omega
  have e : z * ((k/2 : ℕ):ℤ) = numerator I k (k/2) (2*k) := by
    apply (Int.cast_inj (α:=ℚ)).mp
    rw [Int.cast_mul, Int.cast_natCast]
    exact (eq_div_iff (by exact_mod_cast ne : ((k/2 : ℕ):ℚ) ≠ 0)).mp hq
  have er := congrArg (Int.castRingHom (ZMod 3)) e
  have h3 : ((k/2 : ℕ):ZMod 3)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by
    rw [half];exact dvd_trans (by decide : 3∣6) six)
  change ((z*((k/2:ℕ):ℤ):ℤ):ZMod 3) = _ at er
  simp only [Int.cast_mul,Int.cast_natCast] at er
  rw [h3,mul_zero] at er
  have h0 : (0:ZMod 3)=numerator F k (k/2) (2*k) := er.trans (FI' _)
  rw [val] at h0
  exact (by decide : (0:ZMod 3) ≠ 2) h0

/-- In the normalization of A101591, every order divisible by twelve first fails at 2k. -/
private theorem source_twelve (k : ℕ) (hk : 8 ≤ k) (h12 : 12 ∣ k) :
    (∀ i < 2*k, (OMA.S_oeis_a101591.somos k i).den = 1) ∧
    (OMA.S_oeis_a101591.somos k (2*k)).den ≠ 1 := by
  let S := OMA.S_oeis_a101591.somos k
  obtain ⟨before,fails⟩ := first_multiple_twelve k hk h12 S
    (by intro i hi; dsimp [S]; rw [OMA.S_oeis_a101591.somos.eq_1, dif_pos (Or.inl hi)])
    (by
      intro t ht; dsimp [S]; rw [OMA.S_oeis_a101591.somos.eq_1, dif_neg (by omega)]
      congr 1
      exact Finset.sum_attach (Icc 1 (k/2)) (fun j => S (t-j)*S (t-k+j)))
  constructor
  · intro i hi
    obtain ⟨z,eq⟩ := before i hi
    change (S i).den=1
    rw [eq];simp
  · exact fun h => fails ⟨_, ((Rat.den_eq_one_iff _).mp h).symm⟩

end SomosTwelve

/-!
STATUS: PARTIAL. The dual finite-sum identity for the mod-three Somos first block,
stated for arbitrary commutative rings and the literal parity of binary digit sum.
-/
namespace SomosDyadic
open Finset
variable {R : Type} [CommRing R]

private def H (R : Type) [CommRing R] (n : ℕ) : R := (n.bitIndices.length % 2 : ℕ)

private theorem H_even (n : ℕ) : H R (2*n) = H R n := by simp [H]
private theorem H_odd (n : ℕ) : H R (2*n+1) = 1 - H R n := by
  unfold H
  simp only [Nat.bitIndices_two_mul_add_one,List.length_cons,List.length_map]
  rcases show n.bitIndices.length%2=0 ∨ n.bitIndices.length%2=1 by omega with h|h
  · rw [h,show (n.bitIndices.length+1)%2=1 by omega];simp
  · rw [h,show (n.bitIndices.length+1)%2=0 by omega];simp

private def d (R : Type) [CommRing R] (n : ℕ) : R := H R (n+1)-H R n

private theorem d_even (m : ℕ) : d R (2*m)+d R (2*m+1)=d R m := by
  unfold d
  rw [show 2*m+1+1=2*(m+1) by omega,H_even,H_even]
  ring
private theorem d_odd (m : ℕ) : d R (2*m+1)+d R (2*m+2) = -d R m := by
  unfold d
  rw [show 2*m+2+1=2*(m+1)+1 by omega,H_odd,H_odd]
  ring

private theorem raw (v : ℕ → R) (m : ℕ) :
    ∑ i ∈ range (2*m+1), d R i*(v (i+1)+v (i+2)) =
      v 1 + ∑ i ∈ range m, d R i*(v (2*i+2)-v (2*i+3)) + d R (2*m)*v (2*m+2) := by
  induction m with
  | zero => simp [d,H]
  | succ m ih =>
    rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ _ m]
    have e:=d_even (R:=R) m
    have o:=d_odd (R:=R) m
    simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] at *
    linear_combination v (2*m+2)*e + v (2*m+3)*o

private theorem endpoint (m : ℕ) (v : ℕ → R) (boundary : ∀ j, m < j → v j=0)
    (g : ℕ → R) (rec : ∀ i < m,
      v (i+1)+v (i+2) = v (2*i+2)-v (2*i+3)+g (i+1)) :
    v 1 = ∑ i ∈ range m, d R i*g (i+1) := by
  have e:=raw v m
  rw [boundary (2*m+2) (by omega),mul_zero,add_zero] at e
  rw [show 2*m+1=m+(m+1) by omega,sum_range_add] at e
  have z : ∑ i ∈ range (m+1), d R (m+i)*(v (m+i+1)+v (m+i+2)) = 0 := by
    apply sum_eq_zero
    intro i _; rw [boundary _ (by omega),boundary _ (by omega)];ring
  rw [z,add_zero] at e
  have eq : ∑ i ∈ range m, d R i*(v (i+1)+v (i+2)) =
      (∑ i ∈ range m, d R i*(v (2*i+2)-v (2*i+3))) + ∑ i ∈ range m, d R i*g (i+1) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i hi;rw [rec i (mem_range.mp hi)];ring
  linear_combination eq-e

private theorem constant_forcing (m : ℕ) (v : ℕ → R) (boundary : ∀ j, m < j → v j=0)
    (rec : ∀ i < m, v (i+1)+v (i+2)=v (2*i+2)-v (2*i+3)-1) :
    v 1 = -H R m := by
  have e:=endpoint m v boundary (fun _ => -1) (by simpa [sub_eq_add_neg] using rec)
  rw [e];simp only [mul_neg,mul_one,sum_neg_distrib,neg_inj]
  have sumd (n : ℕ) : ∑ i ∈ range n, d R i = H R n := by
    induction n with
    | zero => simp [H]
    | succ n ih => rw [sum_range_succ,ih,d];ring
  exact sumd m
end SomosDyadic

namespace SomosOdd
open Finset SomosTwelve SomosDyadic

private abbrev A := ZMod 3
private theorem slide {m : ℕ} (hm : 0 < m) (f g : ℕ → A) (h : ∀ j, j+1 < m → f (j+1)=g j) :
    ∑ j ∈ range m, f j + g (m-1) = ∑ j ∈ range m, g j + f 0 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [sum_range_succ' f, sum_range_succ g]
    have e : ∑ j ∈ range m, f (j+1) = ∑ j ∈ range m, g j := sum_congr rfl (fun j hj => h j (by simpa using hj))
    rw [e];simp;ac_rfl

private def U (F : ℕ → A) (m n : ℕ) := ∑ j ∈ range m, F (n-(j+1))
private def E (F : ℕ → A) (k s : ℕ) := ∑ i ∈ range (s+1), (-1:A)^i*F (k+2*s+1-i)

private theorem U_diff (F : ℕ → A) (m n : ℕ) (hm : 0 < m) :
    U F m (n+1)+F (n-m)=U F m n+F n := by
  have h:=slide hm (fun j => F (n+1-(j+1))) (fun j => F (n-(j+1))) (by
    intro j _;congr 1;omega)
  simpa only [U,show m-1+1=m by omega,zero_add,Nat.add_sub_cancel] using h

private theorem E_diff (F : ℕ → A) (k s : ℕ) :
    E F k (s+1) - E F k s =
      F (k+2*(s+1)+1)-F (k+2*(s+1))-(-1:A)^s*F (k+s+1) := by
  unfold E
  rw [show s+1+1=2+s by omega,sum_range_add,sum_range_succ _ s]
  have e : ∑ i ∈ range s, (-1:A)^(2+i)*F (k+2*(s+1)+1-(2+i)) =
      ∑ i ∈ range s, (-1:A)^i * F (k+2*s+1-i) := by
    apply sum_congr rfl
    intro i _;rw [pow_add, show k+2*(s+1)+1-(2+i)=k+2*s+1-i by omega];norm_num
  rw [e,Finset.sum_range_succ _ 1,Finset.sum_range_succ _ 0]
  simp only [pow_zero,one_mul,pow_one,neg_one_mul,Nat.sub_zero]
  rw [show k+2*s+1-s=k+s+1 by omega,show k+2*(s+1)+1-1=k+2*(s+1) by omega];ring

private structure Data (m : ℕ) (F : ℕ → A) : Prop where
  size : 5 ≤ m
  res : m % 3 = 2
  init : ∀ i < 2*m+1, F i=1
  step : ∀ n, 2*m+1 ≤ n → n < 2*(2*m+1) → F n = numerator F (2*m+1) m n

variable {m : ℕ} {F : ℕ → A}

private theorem earlySum (D : Data m F) (r : ℕ) (rle : r ≤ m) :
    let k:=2*m+1; F (k+r)=U F m (k+r) := by
  let k:=2*m+1
  change F (k+r)=U F m (k+r)
  rw [D.step _ (by dsimp [k];omega) (by dsimp [k];omega),numerator,U]
  apply sum_congr rfl
  intro j hj;have hh:=mem_range.mp hj
  rw [D.init (k+r-(2*m+1)+(j+1)) (by dsimp [k];omega),mul_one]

private theorem early (D : Data m F) (t : ℕ) (ht : t ≤ m) :
    F ((2*m+1)+t) = 1+(-1:A)^t := by
  let k := 2*m+1
  have simple := earlySum D
  change F (k+t)=_
  induction t with
  | zero =>
    rw [simple 0 (by omega),U]
    have eq : ∑ j ∈ range m, F (k+0-(j+1))=∑ _j ∈ range m, (1:A) := by
      apply sum_congr rfl
      intro j hj;have hh:=mem_range.mp hj;exact D.init _ (by dsimp [k];omega)
    rw [eq];simp
    have eq : ((m%3 : ℕ):A)=(m:A) := ZMod.natCast_mod m 3
    rw [←eq,D.res];decide
  | succ t ih =>
    have e:=U_diff F m (k+t) (by have := D.size;omega)
    rw [←show k+(t+1)=k+t+1 by omega,←simple (t+1) ht,←simple t (by omega),
      D.init (k+t-m) (by dsimp [k];omega),ih (by omega)] at e
    rw [pow_succ]
    have e3 : (3:A)=0 := by decide
    linear_combination e + ((-1:A)^t)*e3

private theorem decompose (D : Data m F) (s : ℕ) (hs : s < m) :
    let k:=2*m+1
    let n:=k+m+1+s
    F n=U F m n + E F k s := by
  dsimp only
  let k:=2*m+1
  let n:=k+m+1+s
  change F n=_
  rw [D.step n (by dsimp [n,k];omega) (by dsimp [n,k];omega),numerator]
  have combined : (∑ j ∈ range m, F (n-(j+1))*F (n-(2*m+1)+(j+1))) =
      U F m n + ∑ j ∈ range m, if m-(s+1) ≤ j then
        (-1:A)^(j-(m-(s+1)))*F (n-(j+1)) else 0 := by
    rw [U,←sum_add_distrib]
    apply sum_congr rfl
    intro j hj;have jl:=mem_range.mp hj
    by_cases test : m-(s+1) ≤ j
    · rw [if_pos test,show n-(2*m+1)+(j+1)=k+(j-(m-(s+1))) by dsimp [n,k];omega,
        early D _ (by omega)];ring
    · rw [if_neg test,D.init (n-(2*m+1)+(j+1)) (by dsimp [n,k];omega),mul_one,add_zero]
  rw [combined];congr 1
  let a:=m-(s+1)
  change (∑ j ∈ range m, if a ≤ j then (-1:A)^(j-a)*F (n-(j+1)) else 0) = E F k s
  have e : range m=range (a+(s+1)) := by congr 1;dsimp [a];omega
  rw [e,sum_range_add]
  have z : (∑ j ∈ range a, if a ≤ j then (-1:A)^(j-a)*F (n-(j+1)) else 0)=0 := by
    apply sum_eq_zero
    intro j hj;rw [if_neg (Nat.not_le.mpr (mem_range.mp hj))]
  rw [z,zero_add,E]
  apply sum_congr rfl
  intro i hi;have lt:=mem_range.mp hi
  rw [if_pos (by omega),show a+i-a=i by omega]
  congr 2;dsimp [n,a,k];omega

private theorem sign_sq (s : ℕ) : (-1:A)^s * (-1:A)^s = 1 := by
  rw [←mul_pow];norm_num

private theorem wave (D : Data m F) (s : ℕ) (hs : s < m) :
    let k:=2*m+1
    F (k+m+1+s)+F (k+m+s)=F (k+2*s+1)-F (k+2*s) := by
  let k:=2*m+1
  change F (k+m+1+s)+F (k+m+s)=F (k+2*s+1)-F (k+2*s)
  have hm:=D.size
  have new := decompose D s hs
  change F (k+m+1+s)=U F m (k+m+1+s)+E F k s at new
  have u:=U_diff F m (k+m+s) (by omega)
  rw [show k+m+s+1=k+m+1+s by omega,show k+m+s-m=k+s by omega] at u
  have z : (3:A)=0 := by decide
  cases s with
  | zero =>
    have prev:=earlySum D m le_rfl
    change F (k+m)=U F m (k+m) at prev
    simp only [Nat.add_zero,Nat.mul_zero] at *
    have ee : E F k 0=F (k+1) := by simp [E]
    rw [ee] at new
    linear_combination new+u-prev+F (k+m)*z
  | succ s =>
    have old:=decompose D s (by omega)
    change F (k+m+1+s)=U F m (k+m+1+s)+E F k s at old
    have ed:=E_diff F k s
    have p : (1+(-1:A)^s)*F (k+(s+1))=0 := by
      rw [early D _ (by omega),pow_succ]
      linear_combination -(sign_sq s)
    rw [show k+m+(s+1)=k+m+1+s by omega] at u ⊢
    linear_combination new+u-old+ed-p+(F (k+m+1+s))*z

private theorem sign_swap (m j : ℕ) (hi : j ≤ 2*m+1) :
    (-1:A)^(2*m+1-j) = -(-1:A)^j := by
  have h : (-1:A)^(2*m+1-j)*(-1:A)^j = -1 := by
    rw [←pow_add,Nat.sub_add_cancel hi,pow_succ,pow_mul];norm_num
  linear_combination (-1:A)^j*h-((-1:A)^(2*m+1-j))*(sign_sq j)

private theorem last_value (D : Data m F) : F (2*(2*m+1)-1) = 2-H A m := by
  let k:=2*m+1
  let v (j : ℕ) := if j ≤ m then F (2*k-j)-(1-(-1:A)^j) else 0
  have bound (j) (hj : m < j) : v j=0 := by simp [v,Nat.not_le.mpr hj]
  have same (j) (hj : j ≤ k) : v j=F (2*k-j)-(1-(-1:A)^j) := by
    by_cases h : j ≤ m
    · simp [v,h]
    · rw [bound _ (by omega),show 2*k-j=k+(k-j) by omega]
      rw [early D _ (by dsimp [k];omega), sign_swap m j hj]
      ring
  have w (i) (hi : i < m) :
      v (i+1)+v (i+2)=v (2*i+2)-v (2*i+3)-1 := by
    have hm:=D.size
    have e:=wave D (m-(i+1)) (by omega)
    change F (k+m+1+(m-(i+1)))+F (k+m+(m-(i+1)))=
      F (k+2*(m-(i+1))+1)-F (k+2*(m-(i+1))) at e
    rw [show k+m+1+(m-(i+1))=2*k-(i+1) by dsimp [k];omega,
      show k+m+(m-(i+1))=2*k-(i+2) by dsimp [k];omega,
      show k+2*(m-(i+1))+1=2*k-(2*i+2) by dsimp [k];omega,
      show k+2*(m-(i+1))=2*k-(2*i+3) by dsimp [k];omega] at e
    rw [same (i+1) (by dsimp [k];omega),same (i+2) (by dsimp [k];omega),
      same (2*i+2) (by dsimp [k];omega),same (2*i+3) (by dsimp [k];omega)]
    have ev : (-1:A)^(2*i+2)=1 := by rw [show 2*i+2=2*(i+1) by omega,pow_mul];norm_num
    rw [show 2*i+3=(2*i+2)+1 by omega,pow_succ _ (2*i+2),ev,
      show i+2=(i+1)+1 by omega,pow_succ _ (i+1)]
    have showEq : (3:A)=0 := by decide
    linear_combination e - showEq
  have endp:=constant_forcing m v bound w
  have hm:=D.size
  rw [same 1 (by dsimp [k];omega),pow_one] at endp
  change F (2*k-1)=_
  linear_combination endp


private theorem period (D : Data m F) (i) (hi : i+2 ≤ m) :
    F (2*m+1+(i+2))=F (2*m+1+i) := by
  rw [early D _ hi,early D _ (by omega),pow_add];norm_num

private theorem early_adj (D : Data m F) :
    F (2*m+1+m) = 1+(-1:A)^m ∧
    F (2*m+1+(m-1)) = 1-(-1:A)^m ∧
    F (2*m+1+(m+1)) = -(-1:A)^m ∧
    F (2*m+1+(m+2)) = 1+(-1:A)^m := by
  let k:=2*m+1
  have b:=early D m le_rfl
  have hm:=D.size
  have c:=early D (m-1) (by omega)
  have neg : (-1:A)^m = -(-1:A)^(m-1) := by
    calc
      _ = (-1:A)^((m-1)+1) := congrArg (fun i : ℕ => (-1:A)^i) (by omega)
      _ = _ := by rw [pow_succ];ring
  have w0:=wave D 0 (by omega)
  have w1:=wave D 1 (by omega)
  dsimp only at w0 w1
  simp only [Nat.add_zero,Nat.mul_zero,Nat.mul_one] at w0 w1
  rw [early D 1 (by omega), show F (2*m+1)=1+(-1:A)^0 by simpa using early D 0 (by omega), b] at w0
  rw [early D 3 (by omega),early D 2 (by omega)] at w1
  norm_num at w0 w1
  have h3 : (3:A)=0 := by decide
  refine ⟨b,?_,?_,?_⟩
  · rw [c,neg];ring
  · change F (2*m+1+m+1)=_;linear_combination w0 - h3
  · rw [show 2*m+1+(m+2)=2*m+1+m+1+1 by omega]
    linear_combination w1 - w0

private theorem first_num (D : Data m F) :
    numerator F (2*m+1) m (2*(2*m+1)) = F (2*(2*m+1)-1) := by
  let k:=2*m+1
  let t:=2*k
  let f (j : ℕ) := F (t-(j+1))*F (t-k+(j+1))
  let g (j : ℕ) := F (t-1-(j+1))*F (t-1-k+(j+1))
  have hm:=D.size
  have e:=slide (by omega : 0 < m) f g (by
    intro j hj
    unfold f g
    rw [show t-(j+1+1)=t-1-(j+1) by dsimp [t,k];omega,
      show t-k+(j+1+1)=k+(j+2) by dsimp [t,k];omega,period D _ (by omega)]
    congr 2;dsimp [t,k];omega)
  have old := D.step (t-1) (by dsimp [t,k];omega) (by dsimp [t,k];omega)
  change F (t-1)=∑ j ∈ range m, g j at old
  rw [←old] at e
  have edge : g (m-1)=0 := by
    unfold g
    rw [show t-1-(m-1+1)=k+m by dsimp [t,k];omega,
     show t-1-k+(m-1+1)=k+(m-1) by dsimp [t,k];omega,(early_adj D).1,(early_adj D).2.1]
    linear_combination -(sign_sq m)
  have front : f 0=0 := by
    unfold f;rw [show t-k+(0+1)=k+1 by dsimp [t,k];omega,early D _ (by omega)]
    norm_num
  change (∑ j ∈ range m, f j) = F (t-1)
  simpa only [edge,front,add_zero] using e

private theorem second_num (D : Data m F) (first : F (2*(2*m+1))=2*F (2*(2*m+1)-1)) :
    numerator F (2*m+1) m (2*(2*m+1)+1) = 2*F (2*(2*m+1)-1) := by
  let k:=2*m+1
  let t:=2*k
  let f (j : ℕ) := F (t+1-(j+1))*F (t+1-k+(j+1))
  let g (j : ℕ) := F (t-(j+1))*F (t-k+(j+1))
  have hm:=D.size
  have e:=slide (by omega : 0 < m-1) f g (by
    intro j hj;unfold f g
    rw [show t+1-(j+1+1)=t-(j+1) by omega,
      show t+1-k+(j+1+1)=k+((j+1)+2) by dsimp [t];omega,period D _ (by omega)]
    congr 2;dsimp [t];omega)
  have add (w : ℕ → A) : ∑ j ∈ range m, w j = (∑ j ∈ range (m-1), w j)+w (m-1) := by
    rw [←sum_range_succ,show m-1+1=m by omega]
  have one:=first_num D
  change ∑ j ∈ range m, g j = F (t-1) at one
  rw [add] at one
  have atf : f (m-1)=F (k+(m+2))*F (k+(m+1)) := by unfold f;congr 2 <;> dsimp [t,k] <;> omega
  have atg : g (m-1)=F (k+(m+1))*F (k+m) := by unfold g;congr 2 <;> dsimp [t,k] <;> omega
  have atg' : g (m-1-1)=F (k+(m+2))*F (k+(m-1)) := by unfold g;congr 2 <;> dsimp [t,k] <;> omega
  have front : f 0= 4 * F (t-1) := by
    unfold f
    rw [show t+1-(0+1)=t by omega,show t+1-k+(0+1)=k+2 by dsimp [t];omega,
      first,early D 2 (by omega)];ring
  change ∑ j ∈ range m, f j = _
  rw [add,atf,(early_adj D).2.2.2,(early_adj D).2.2.1]
  rw [atg,(early_adj D).2.2.1,(early_adj D).1] at one
  rw [atg',front,(early_adj D).2.2.2,(early_adj D).2.1] at e
  have h3 : (3:A)=0 := by decide
  change _ = 2*F (t-1)
  linear_combination e+one+(F (t-1))*h3+sign_sq m

end SomosOdd

namespace SomosOdd
open Finset SomosTwelve

private theorem convert_sum {R : Type} [AddCommMonoid R] (f : ℕ → R) (m) :
    ∑ i ∈ Icc 1 m, f i = ∑ j ∈ range m, f (j+1) := by
  rw [show Icc 1 m = Ico 1 (m+1) by ext j;simp,sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem odd_orders (k : ℕ) (hk : 8 ≤ k) (class5 : k%6=5) (S : ℕ → ℚ)
    (init : ∀ i, i < k → S i=1)
    (source : ∀ t, k ≤ t → S t=(∑ j ∈ Icc 1 (k/2), S (t-j)*S (t-k+j)) / S (t-k)) :
    (∀ i < 2*k, ∃ z : ℤ, S i = z) ∧ ((¬∃ z : ℤ, S (2*k)=z) ∨ (¬∃ z : ℤ, S (2*k+1)=z)) := by
  let m:=k/2
  have km : k=2*m+1 := by dsimp [m];omega
  have hm : 5 ≤ m := by dsimp [m];omega
  have res : m%3=2 := by dsimp [m];omega
  have moves (t) (ht : k ≤ t) : S t = numerator S k (k/2) t / S (t-k) := by
    simpa only [convert_sum,numerator] using source t ht
  have ip:=integral_prefix hk S init moves
  refine ⟨fun i hi => (ip _ hi).imp fun j e => e.symm,?_⟩
  by_contra! bad
  obtain ⟨⟨x,xe⟩,y,ye⟩:=bad
  let I (i : ℕ) := (S i).num
  let F (i : ℕ) := (I i : A)
  have cast_I (i) (hi : i ≤ 2*k+1) : (I i : ℚ) = S i := by
    have witness : ∃ z : ℤ, (z:ℚ)=S i := by
      rcases lt_or_ge i (2*k) with h|h
      · exact ip _ h
      rcases show i=2*k ∨ i=2*k+1 by omega with rfl|rfl
      · exact ⟨_,xe.symm⟩
      · exact ⟨_,ye.symm⟩
    obtain ⟨z,h⟩ := witness
    simp [I,←h]
  have positive (i) : 0 < S i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases h : i < k
      · rw [init _ h];decide
      rw [moves i (by omega)]
      apply div_pos _ (ih _ (by omega))
      apply sum_pos
      · intro j hj;have lt:=mem_range.mp hj
        exact mul_pos (ih _ (by omega)) (ih _ (by omega))
      · exact ⟨0,mem_range.mpr (by omega)⟩
  have mult (t) (lo : k ≤ t) (hi : t ≤ 2*k+1) :
      F t * F (t-k) = numerator F k m t := by
    have rat := (eq_div_iff (positive _).ne').mp (moves t lo)
    have ratnum : ((numerator I k m t : ℤ):ℚ)=numerator S k m t := by
      unfold numerator;push_cast
      apply sum_congr rfl
      intro j hj;have lt:=mem_range.mp hj
      rw [cast_I (t-(j+1)) (by omega),cast_I (t-k+(j+1)) (by omega)]
    rw [←ratnum, ←cast_I t hi,←cast_I (t-k) (by omega)] at rat
    have ne : I t * I (t-k)=numerator I k m t := by exact_mod_cast rat
    have red := congrArg (Int.castRingHom A) ne
    change ((I t * I (t-k) : ℤ):A)=((numerator I k m t : ℤ):A) at red
    simpa only [F,numerator,Int.cast_mul,Int.cast_sum] using red
  have initial (i) (h : i < k) : F i=1 := by simp [F,I,init i h]
  have D : Data m F := by
    refine ⟨hm,res,?_,?_⟩
    · simpa only [←km] using initial
    · intro t lo hi
      rw [←km] at lo hi ⊢
      have e:=mult t lo (by omega)
      rwa [initial (t-k) (by omega),mul_one] at e
  have num0:=first_num D
  have endp:=last_value D
  rw [←km] at num0 endp
  have e0:=mult (2*k) (by omega) (by omega)
  have e1:=mult (2*k+1) (by omega) (by omega)
  have start : F k=2 := by
    have b:=early D 0 (by omega)
    simpa only [←km,Nat.add_zero,pow_zero,one_add_one_eq_two] using b
  have zero : F (k+1)=0 := by
    have b:=early D 1 (by omega)
    simpa only [←km,pow_one,add_neg_cancel] using b
  rw [show 2*k-k=k by omega,start,num0] at e0
  rw [show 2*k+1-k=k+1 by omega,zero,mul_zero] at e1
  have p : F (2*k)=2*F (2*k-1) := by
    have e3 : (3:A)=0 := by decide
    linear_combination 2*e0-F (2*k)*e3
  have second:=second_num D (by simpa only [←km] using p)
  rw [←km] at second
  rw [second,endp] at e1
  change (0:A)=2*(2-((m.bitIndices.length%2:ℕ):A)) at e1
  have h : m.bitIndices.length%2=0 ∨ m.bitIndices.length%2=1 := by omega
  rcases h with h|h
  · rw [h] at e1
    exact (by decide : (0:A)≠2*(2-(0:ℕ))) e1
  · rw [h] at e1
    exact (by decide : (0:A)≠2*(2-(1:ℕ))) e1

private theorem source_five_mod_six (k : ℕ) (hk : 8 ≤ k) (hr : k%6=5) :
    (∀ i < 2*k, (OMA.S_oeis_a101591.somos k i).den=1) ∧
    ((OMA.S_oeis_a101591.somos k (2*k)).den≠1 ∨
      (OMA.S_oeis_a101591.somos k (2*k+1)).den≠1) := by
  let S := OMA.S_oeis_a101591.somos k
  obtain ⟨prior,choices⟩:=odd_orders k hk hr S
    (by intro i hi;dsimp [S];rw [OMA.S_oeis_a101591.somos.eq_1,dif_pos (Or.inl hi)])
    (by intro t ht;dsimp [S];rw [OMA.S_oeis_a101591.somos.eq_1,dif_neg (by omega)]
        congr 1
        exact Finset.sum_attach (Icc 1 (k/2)) (fun j => S (t-j)*S (t-k+j)))
  have eq (i) : (∃ z : ℤ, S i=z) ↔ (S i).den=1 := by
    constructor
    · rintro ⟨z,e⟩;rw [e];simp
    · intro h;exact ⟨_,((Rat.den_eq_one_iff _).mp h).symm⟩
  exact ⟨fun i hi => (eq _).mp (prior i hi), choices.imp (eq _).not.mp (eq _).not.mp⟩

end SomosOdd






namespace OMA.R_oeis_a101591_R1
open OMA.S_oeis_a101591

private theorem all_initial (k : ℕ) (hk : 8 ≤ k) :
    ∀ i < 2*k, (somos k i).den = 1 := by
  let S := somos k
  have ints := SomosTwelve.integral_prefix hk S
    (by intro i hi; dsimp [S];rw [somos.eq_1,dif_pos (Or.inl hi)])
    (by intro t ht;dsimp [S];rw [somos.eq_1,dif_neg (by omega)]
        congr 1
        rw [Finset.sum_attach _ (fun j => somos k (t-j)*somos k (t-k+j)),
          SomosTwelve.as_range];rfl)
  intro i hi
  obtain ⟨z,e⟩ := ints i hi
  change (S i).den=1
  rw [←e];simp

/-- Even orders outside the progression where the first numerator is two modulo three. -/
def H1 : Prop := ∀ k : ℕ, 8 ≤ k → Even k → ¬ 12 ∣ k →
    (somos k (2*k)).den = 1 → (somos k (2*k+1)).den ≠ 1

/-- Odd orders outside the class where binary digit parity forces failure at one of the two positions. -/
def H2 : Prop := ∀ k : ℕ, 8 ≤ k → Odd k → k%6 ≠ 5 →
    (somos k (2*k)).den = 1 → (somos k (2*k+1)).den ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a101591.main := by
  intro he ho k hk
  refine ⟨all_initial k hk,?_⟩
  by_cases a : 12 ∣ k
  · exact Or.inl (SomosTwelve.source_twelve k hk a).2
  by_cases b : k%6=5
  · exact (SomosOdd.source_five_mod_six k hk b).2
  by_cases integ : (somos k (2*k)).den=1
  · apply Or.inr
    rcases Nat.even_or_odd k with ev|od
    · exact he k hk ev a integ
    · exact ho k hk od b integ
  · exact Or.inl integ

end OMA.R_oeis_a101591_R1
