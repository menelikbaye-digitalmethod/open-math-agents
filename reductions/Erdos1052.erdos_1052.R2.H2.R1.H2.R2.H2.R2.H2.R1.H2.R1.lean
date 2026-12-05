import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1

/-! Recover the unique marked prime and binary component from the remaining support.
Taking odd parts in the balance gives A*(1+X)*m = B*p. Since p is three modulo four
and X is a square, p cannot divide 1+X. It cannot divide its smaller cofactor m either.
On cancelling the gcd of A and B this identifies both reduced terms, eliminating the
divisor-pair search. A shift funded solely by the core has finitely many odd
cofactors at fixed e. Every other large candidate lies strictly between two
different support primes on a chain q ∣ p+1, p ∣ r+1. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1

open scoped BigOperators

/-- For each fixed core divisor d bound the valuation on its reconstructed candidates. -/
def H1 : Prop :=
  ∀ e : ℕ, 2 ≤ e → Odd e → ∀ d : ℕ, ∃ K : ℕ, ∀ T : Finset ℕ,
  let L := (1 + 5^e) * ∏ t ∈ T, (1+t)
  let R := 2 * 5^e * ∏ t ∈ T, t
  let A := ordCompl[2] L
  let B := ordCompl[2] R
  let g := A.gcd B
  let p := A/g
  let m := ordCompl[2] (1+p)
  let X := B/g/m-1
  let S := insert p T
  (1 + 5^e < p ∧ p ∉ T ∧ p % 12 = 7 ∧ 1 < m ∧
    X = 2^(Nat.log2 X) ∧ 5 ≤ Nat.log2 X ∧ Even (Nat.log2 X) ∧ 5 ∣ 1+X ∧
    4 ≤ S.card ∧ S ⊆ Finset.Icc 3 ((1+X)*(1+5^e)) ∧ 3 ∈ S ∧
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ X*5^e) ∧ (∀ t ∈ S, t % 3 ≠ 2) ∧
    L*(1+X)*(1+p) = R*X*p ∧ B/g = (1+X)*m) →
  d ∣ 5^e → m = d → (∃ r ∈ T, p < r ∧ p ∣ 1+r) → (1+p).factorization 2 ≤ K

/-- Bound the middle valuation on a three-prime chain in the reconstructed support. -/
def H2 : Prop :=
  ∀ e : ℕ, 2 ≤ e → Odd e → ∃ K : ℕ, ∀ T : Finset ℕ,
  let L := (1 + 5^e) * ∏ t ∈ T, (1+t)
  let R := 2 * 5^e * ∏ t ∈ T, t
  let A := ordCompl[2] L
  let B := ordCompl[2] R
  let g := A.gcd B
  let p := A/g
  let m := ordCompl[2] (1+p)
  let X := B/g/m-1
  let S := insert p T
  (1 + 5^e < p ∧ p ∉ T ∧ p % 12 = 7 ∧ 1 < m ∧
    X = 2^(Nat.log2 X) ∧ 5 ≤ Nat.log2 X ∧ Even (Nat.log2 X) ∧ 5 ∣ 1+X ∧
    4 ≤ S.card ∧ S ⊆ Finset.Icc 3 ((1+X)*(1+5^e)) ∧ 3 ∈ S ∧
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ X*5^e) ∧ (∀ t ∈ S, t % 3 ≠ 2) ∧
    L*(1+X)*(1+p) = R*X*p ∧ B/g = (1+X)*m) →
  (∃ q ∈ T, ∃ r ∈ T, q < p ∧ p < r ∧ q ∣ m ∧ p ∣ 1+r) →
    (1+p).factorization 2 ≤ K

theorem balance_of_pair {L R u v : ℕ} (h : L < R) (huv : u*v = L*R)
    (hu : R-L ∣ u+L) (hv : R-L ∣ v+L) :
    let X := (u+L)/(R-L)
    let p := (v+L)/(R-L)
    L*(1+X)*(1+p) = R*X*p := by
  let D := R-L
  let X := (u+L)/D
  let p := (v+L)/D
  change L*(1+X)*(1+p) = R*X*p
  have dpos : 0 < D := Nat.sub_pos_of_lt h
  have sum : D + L = R := Nat.sub_add_cancel h.le
  have hx : D*X = u+L := by
    exact (Nat.mul_comm D X).trans (Nat.div_mul_cancel hu)
  have hp : D*p = v+L := by
    exact (Nat.mul_comm D p).trans (Nat.div_mul_cancel hv)
  have expand : (D*X)*(D*p) + L*L = u*v + L*(D*X) + L*(D*p) := by rw [hx,hp]; ring
  rw [huv, ← sum] at expand
  have cancel : D*(D*X*p) = D*(L*(1+X+p)) := by nlinarith only [expand]
  have bal := Nat.eq_of_mul_eq_mul_left dpos cancel
  rw [← sum]
  nlinarith only [bal]

theorem reduced_terms {A B p W : ℕ} (ha : 0 < A) (hp : p.Prime)
    (hcop : ¬ p ∣ W) (bal : A*W = B*p) :
    A / A.gcd B = p ∧ B / A.gcd B = W := by
  have pd : p ∣ A*W := by rw [bal]; exact dvd_mul_left p B
  obtain ⟨c, hc⟩ := (hp.dvd_mul.mp pd).resolve_right hcop
  have cp : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro zero
    have bad : A = 0 := by rw [hc, zero, mul_zero]
    exact ha.ne' bad
  have hb : B = c*W := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc p*B = B*p := mul_comm _ _
         _ = A*W := bal.symm
         _ = p*(c*W) := by rw [hc]; ring
  have gc : A.gcd B = c := by
    rw [hc, hb, mul_comm p c, Nat.gcd_mul_left, (hp.coprime_iff_not_dvd.mpr hcop).gcd_eq_one, mul_one]
  rw [gc, hc, hb, Nat.mul_div_cancel _ cp, Nat.mul_div_cancel_left _ cp]
  exact ⟨rfl,rfl⟩

theorem identify {L R X p a k m : ℕ} (hL : 0 < L) (hp : p.Prime)
    (hp12 : p % 12 = 7) (hx : X = 2^a) (ha : 5 ≤ a) (evenA : Even a)
    (shift : 1+p = 2^k*m) (hm : Odd m) (hm1 : 1 < m)
    (bal : L*(1+X)*(1+p) = R*X*p) :
    let A := ordCompl[2] L
    let B := ordCompl[2] R
    let g := A.gcd B
    A/g = p ∧ B/g = (1+X)*m ∧ (ordCompl[2] (1+p)) = m ∧ m < p ∧
      (1+p).factorization 2 = k := by
  have oddM : ¬ 2 ∣ m := by have := Nat.odd_iff.mp hm; omega
  have oddP : ¬ 2 ∣ p := by omega
  have evenX : 2 ∣ X := by rw [hx]; exact dvd_pow_self 2 (by omega : a ≠ 0)
  have oddShiftX : ¬ 2 ∣ 1+X := by omega
  have kpos : 0 < k := by
    by_contra! hn
    have hk : k = 0 := by omega
    simp [hk] at shift
    omega
  have power : 2 ≤ 2^k := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) kpos : 2^1 ≤ 2^k)
  have small : m < p := by have := Nat.mul_le_mul_right m power; omega
  have nosquare : ¬ p ∣ 1+X := by
    rw [hx]
    rintro hd
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨j,hj⟩ := evenA
    have zero := (ZMod.natCast_eq_zero_iff (1+2^a) p).mpr hd
    push_cast at zero
    apply (ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := p) (y := (2 : ZMod p)^j) ?_) (by omega)
    rw [pow_two, ← pow_add, ← hj]
    linear_combination zero
  have noco : ¬ p ∣ (1+X)*m := fun hd => (hp.dvd_mul.mp hd).elim nosquare
    (fun h => (Nat.not_le_of_gt small) (Nat.le_of_dvd (by omega) h))
  have oP := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd p Nat.prime_two).mpr (Or.inr oddP)
  have oS := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd (1+X) Nat.prime_two).mpr (Or.inr oddShiftX)
  have oM : (ordCompl[2] (1+p)) = m := by rw [shift, Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two oddM]
  have oX : (ordCompl[2] X) = 1 := by rw [hx, Nat.ordCompl_self_pow Nat.prime_two]
  have eqn := congrArg (fun z : ℕ => ordCompl[2] z) bal
  change (ordCompl[2] (L*(1+X)*(1+p))) = (ordCompl[2] (R*X*p)) at eqn
  simp only [Nat.ordCompl_mul, oS, oM, oX, oP, mul_assoc, one_mul] at eqn
  obtain ⟨left,right⟩ := reduced_terms (Nat.ordCompl_pos 2 hL.ne') hp noco eqn
  refine ⟨left,right,oM,small,?_⟩
  rw [shift,Nat.factorization_mul (by positivity) (by omega : m ≠ 0),Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two,Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd oddM,add_zero]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1.H2 := by
  classical
  intro h1 h2 e he ho
  let bound (d : ℕ) := Classical.choose (h1 e he ho d)
  let core := (Finset.range (5^e+1)).sup bound
  obtain ⟨chain, hchain⟩ := h2 e he ho
  refine ⟨max (2+5^e) (max core chain), ?_⟩
  intro T u v k m
  let L := (1+5^e)*∏ t ∈ T, (1+t)
  let R := 2*5^e*∏ t ∈ T, t
  let X := (u+L)/(R-L)
  let p := (v+L)/(R-L)
  let S := insert p T
  dsimp only
  intro adm shift oddM hm
  obtain ⟨hlt,huv,hu,hv,hx,ha,ev,hd,out,modp,card,cap,three,primes,residues⟩ := adm
  change 1+p = 2^k*m at shift
  change p % 12 = 7 at modp
  change ∀ t ∈ S, t.Prime ∧ ¬ t ∣ X*5^e at primes
  have primeP := (primes p (Finset.mem_insert_self p T)).1
  have primeT (t) (ht : t ∈ T) := (primes t (Finset.mem_insert_of_mem ht)).1
  by_cases little : p ≤ 1+5^e
  · have divides : 2^k ∣ 1+p := by rw [shift]; exact dvd_mul_right (2^k) m
    have le : 2^k ≤ 1+p := Nat.le_of_dvd (by omega) divides
    exact (show k ≤ 2+5^e by have := k.lt_two_pow_self; omega).trans (le_max_left _ _)
  have big : 1+5^e < p := by omega
  have positive : 0 < L := Nat.mul_pos (by positivity) (Finset.prod_pos (fun t ht => by omega))
  have bal : L*(1+X)*(1+p) = R*X*p := balance_of_pair hlt huv hu hv
  let A := ordCompl[2] L
  let B := ordCompl[2] R
  let g := A.gcd B
  obtain ⟨pp,bb,mm,mp,vk⟩ := identify positive primeP modp hx ha ev shift oddM hm bal
  change A/g = p at pp
  change B/g = (1+X)*m at bb
  have xx : B/g/m-1 = X := by
    rw [bb, Nat.mul_div_cancel _ (by omega : 0 < m)]
    exact Nat.add_sub_cancel_left 1 X
  have pdiv : p ∣ A := by rw [← pp]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left A B)
  have pl : p ∣ L := pdiv.trans (Nat.ordCompl_dvd L 2)
  have pdprod : p ∣ ∏ t ∈ T, (1+t) := (primeP.dvd_mul.mp pl).resolve_left
    (fun h => (Nat.not_le_of_gt big) (Nat.le_of_dvd (by positivity) h))
  obtain ⟨r,hr,pr⟩ := (primeP.prime.dvd_finsetProd_iff (fun t : ℕ => 1+t)).mp pdprod
  have r3 : 3 ≤ r := (Finset.mem_Icc.mp (cap (Finset.mem_insert_of_mem hr))).1
  have rodd := Nat.odd_iff.mp ((primeT r hr).odd_of_ne_two (by omega))
  have prle := Nat.le_of_dvd (by omega : 0 < 1+r) pr
  have prlt : p < r := by
    have : r ≠ p := by rintro rfl; exact out hr
    omega
  let Good (z d y : ℕ) : Prop :=
    1+5^e < z ∧ z ∉ T ∧ z % 12 = 7 ∧ 1 < d ∧
    y = 2^(Nat.log2 y) ∧ 5 ≤ Nat.log2 y ∧ Even (Nat.log2 y) ∧ 5 ∣ 1+y ∧
    4 ≤ (insert z T).card ∧ insert z T ⊆ Finset.Icc 3 ((1+y)*(1+5^e)) ∧ 3 ∈ insert z T ∧
    (∀ t ∈ insert z T, t.Prime ∧ ¬ t ∣ y*5^e) ∧ (∀ t ∈ insert z T, t % 3 ≠ 2) ∧
    L*(1+y)*(1+z) = R*y*z ∧ B/g = (1+y)*d
  have ok : Good p m X :=
    ⟨big,out,modp,hm,hx,ha,ev,hd,card,cap,three,primes,residues,bal,bb⟩
  let P := A/g
  let M := ordCompl[2] (1+P)
  let Y := B/g/M-1
  have eP : P = p := pp
  have eM : M = m := by change (ordCompl[2] (1+P)) = m; rw [eP, mm]
  have eY : Y = X := by change B/g/M-1 = X; rw [eM, xx]
  by_cases child : ∃ q ∈ T, q ∣ m
  · obtain ⟨q,hq,qd⟩ := child
    have app := hchain T
    change Good P M Y → (∃ q ∈ T, ∃ r ∈ T, q < P ∧ P < r ∧ q ∣ M ∧ P ∣ 1+r) →
      (1+P).factorization 2 ≤ chain at app
    rw [eP,eM,eY] at app
    have qlt := lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < m) qd) mp
    have result := app ok ⟨q,hq,r,hr,qlt,prlt,qd,pr⟩
    rw [vk] at result
    exact result.trans ((le_max_right core chain).trans (le_max_right _ _))
  · have cop : m.Coprime (∏ t ∈ T, t) := Nat.Coprime.prod_right
      (fun t ht => ((primeT t ht).coprime_iff_not_dvd.mpr (fun h => child ⟨t,ht,h⟩)).symm)
    have divB : m ∣ B := (show m ∣ B/g by rw [bb]; exact dvd_mul_left _ _).trans
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right A B))
    have divR : m ∣ R := divB.trans (Nat.ordCompl_dvd R 2)
    have divCore : m ∣ 5^e :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp oddM; omega) : Nat.Coprime 2 m).symm.dvd_of_dvd_mul_left
        (cop.dvd_of_dvd_mul_right divR)
    have app := Classical.choose_spec (h1 e he ho m) T
    change Good P M Y → m ∣ 5^e → M = m → (∃ r ∈ T, P < r ∧ P ∣ 1+r) →
      (1+P).factorization 2 ≤ bound m at app
    rw [eP,eM,eY] at app
    have result := app ok divCore rfl ⟨r,hr,prlt,pr⟩
    rw [vk] at result
    have member : m ∈ Finset.range (5^e+1) := Finset.mem_range.mpr
      (by have := Nat.le_of_dvd (by positivity : 0 < 5^e) divCore; omega)
    have mc : bound m ≤ core := Finset.le_sup (f := bound) member
    exact result.trans (mc.trans ((le_max_left core chain).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1
