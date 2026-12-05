import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R3
import Mathlib.Tactic

/-!
# Separating the two prime forests in the residual abundancy equation

Starting at the large prime factors of each of the two seed integers, repeatedly
adjoin the large prime factors of each successor. Each edge at least halves the
prime minus one. The resulting forests stabilize after at most a-10 and 5e-10
rounds respectively. Each large prime has exactly one supplier, so the forests
are disjoint and exhaust the unknown support.

Cancel the primes separately in each forest. The two positive integer outputs
multiply to 4355 times a power of 2 times a power of 17. Write the odd part
of the binary output as N=d*17^j, where d divides 4355. Its normalized
abundancy lies strictly between 1 and 4355/4352, so the binary denominator is
the largest power of two D at most N. A candidate least prime must fit the
abundancy and the available factors of its own forest. A kernel calculation
for j below 342 leaves only j=7, d=335, D=2^37 and the least prime 2311.

The first child is a single-variable binary equation at that exceptional
ratio. The second matches the two separately computed forest balances
for j at least 342.
-/

-- Credit: @davidiach
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R3_H2_R1

namespace SuccessorSieve
open Finset

theorem clear {a e : ℕ} {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 0 < p)
    (eq : (1+1/(2:ℚ)^a)*(1+1/(17:ℚ)^e)*∏ p ∈ Q,(1+1/(p:ℚ)) = 4355/4352) :
    4352 * (2^a+1) * (17^e+1) * ∏ p ∈ Q,(p+1) = 4355 * 2^a * 17^e * ∏ p ∈ Q,p := by
  have factor (p : ℕ) (hp : p ∈ Q) : (1+1/(p:ℚ)) = ((p:ℚ)+1)/p := by
    have h : (p:ℚ) ≠ 0 := by exact_mod_cast (hQ p hp).ne'
    field_simp
  rw [Finset.prod_congr rfl factor, Finset.prod_div_distrib] at eq
  have nz : (∏ p ∈ Q,(p:ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hQ p hp).ne'
  have clearQ : (4352:ℚ) * (2^a+1) * (17^e+1) * ∏ p ∈ Q,((p:ℚ)+1) = 4355 * 2^a * 17^e * ∏ p ∈ Q,(p:ℚ) := by
    field_simp [nz] at eq
    linear_combination eq
  apply Nat.cast_injective (R := ℚ)
  push_cast
  exact clearQ

theorem supply {a e : ℕ} {Q : Finset ℕ} (pr : ∀ p ∈ Q, Nat.Prime p)
    (eq : 4352*(2^a+1)*(17^e+1)*∏ p ∈ Q,(p+1) = 4355*2^a*17^e*∏ p ∈ Q,p)
    {q : ℕ} (prime : Nat.Prime q) (ext : ¬ q ∣ 4355*2*17)
    (src : q ∣ 2^a+1 ∨ q ∣ 17^e+1 ∨ ∃ p ∈ Q, q ∣ p+1) : q ∈ Q := by
  have h : q ∣ 4352*(2^a+1)*(17^e+1)*∏ p ∈ Q,(p+1) := by
    rcases src with hs | hs | ⟨p,hp,hs⟩
    · exact ((hs.mul_left _).mul_right _).mul_right _
    · exact (hs.mul_left _).mul_right _
    · exact (hs.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hp)).mul_left _
  rw [eq] at h
  rcases prime.dvd_mul.mp h with hd|hp
  · exfalso
    apply ext
    rcases prime.dvd_mul.mp hd with hd|h17
    · rcases prime.dvd_mul.mp hd with h5|h2
      · exact (h5.mul_right _).mul_right _
      · exact ((prime.dvd_of_dvd_pow h2).mul_left _).mul_right _
    · exact (prime.dvd_of_dvd_pow h17).mul_left _
  · obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp hp
    exact ((Nat.prime_dvd_prime_iff_eq prime (pr p hp)).mp hd) ▸ hp

theorem predecessor {a e : ℕ} {Q : Finset ℕ}
    (pr : ∀ p ∈ Q, p.Prime ∧ 1450 < p)
    (eq : 4352*(2^a+1)*(17^e+1)*∏ p ∈ Q,(p+1) = 4355*2^a*17^e*∏ p ∈ Q,p)
    {q : ℕ} (hq : q∈Q) :
    q ∣ 2^a+1 ∨ q ∣ 17^e+1 ∨ ∃ p ∈ Q, q ∣ p+1 ∧ 2*(q-1)≤p-1 := by
  obtain ⟨qp,ql⟩ := pr q hq
  have hd := (Finset.dvd_prod_of_mem (fun x : ℕ => x) hq).mul_left (4355*2^a*17^e)
  rw [←eq] at hd
  rcases qp.dvd_mul.mp hd with hs|hp
  · rcases qp.dvd_mul.mp hs with hs|h
    · rcases qp.dvd_mul.mp hs with h|h
      · have : 4352=2^8*17 := by decide
        rw [this] at h
        rcases qp.dvd_mul.mp h with hh|hh
        · have := Nat.le_of_dvd (by decide : 0<2) (qp.dvd_of_dvd_pow hh); omega
        · have := Nat.le_of_dvd (by decide : 0<17) hh; omega
      · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨p,hp,d⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp hp
    obtain ⟨k,eqk⟩ := d
    have odd := (pr p hp).1.odd_of_ne_two (by have := (pr p hp).2; omega)
    have oq := qp.odd_of_ne_two (by omega)
    have kl : 2≤k := by
      by_contra! b
      interval_cases k <;> simp_all [Nat.odd_iff]
      omega
    have mul := Nat.mul_le_mul_left q kl
    exact Or.inr (Or.inr ⟨p,hp,⟨k,eqk⟩,by omega⟩)

theorem stage {x B : ℕ} (hx : x≤2^B+1) :
    let S := x.primeFactors.filter (1450 < ·)
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun p => (p+1).primeFactors.filter (1450 < ·))
    let T := step^[B-10] S
    S ⊆ T ∧ step T = T ∧ (∀ p ∈ T, p.Prime ∧ 1450<p) ∧
      (∀ p ∈ T, p∣x ∨ ∃ r∈T, p∣r+1 ∧ p<r) := by
  intro S step T
  let U := fun n : ℕ => step^[n] S
  have next (n : ℕ) : U (n+1)=step (U n) := Function.iterate_succ_apply' ..
  have incl (n : ℕ) : U n ⊆ U (n+1) := by rw [next]; exact Finset.subset_union_left
  have traits (n : ℕ) (p : ℕ) (h : p∈U n) : p.Prime ∧ 1450<p := by
    induction n with
    | zero => obtain ⟨hp,gt⟩ := Finset.mem_filter.mp h; exact ⟨(Nat.mem_primeFactors.mp hp).1,gt⟩
    | succ n ih =>
      rw [next] at h
      rcases Finset.mem_union.mp h with hp|hp
      · exact ih hp
      obtain ⟨r,_,hq⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hp,gt⟩ := Finset.mem_filter.mp hq
      exact ⟨(Nat.mem_primeFactors.mp hp).1,gt⟩
  have decrease {p r : ℕ} (pp : Nat.Prime p) (pl : 1450<p) (rp : Nat.Prime r) (rl : 1450<r)
      (hd : p∣r+1) : 2*(p-1)≤r-1 := by
    obtain ⟨k,eq⟩ := hd
    have ro := Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
    have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
    have kl : 2≤k := by by_contra! small; interval_cases k <;> simp_all <;> omega
    have := Nat.mul_le_mul_left p kl
    omega
  have fresh (n p : ℕ) (hp : p∈U n) (first : n=0 ∨ p∉U (n-1)) : 2^n*(p-1)≤2^B := by
    induction n generalizing p with
    | zero =>
      obtain ⟨fac,_⟩ := Finset.mem_filter.mp hp
      obtain ⟨_,hd,xz⟩ := Nat.mem_primeFactors.mp fac
      have le := Nat.le_of_dvd (Nat.pos_of_ne_zero xz) hd
      simpa using (Nat.sub_le_sub_right (le.trans hx) 1)
    | succ n ih =>
      simp only [Nat.add_one_sub_one, Nat.succ_ne_zero,false_or] at first
      rw [next] at hp
      obtain ⟨r,hr,child⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hp).resolve_left first)
      obtain ⟨fac,pl⟩ := Finset.mem_filter.mp child
      obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp fac
      obtain ⟨rp,rl⟩ := traits n r hr
      have earlier : n=0 ∨ r∉U (n-1) := by
        cases n with
        | zero => exact Or.inl rfl
        | succ n =>
          right
          intro rin
          apply first
          rw [next]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,rin,child⟩)
      have upper := ih r hr earlier
      have l := Nat.mul_le_mul_left (2^n) (decrease pp pl rp rl d)
      exact (show 2^(n+1)*(p-1)≤2^n*(r-1) by simpa [pow_succ,mul_assoc] using l).trans upper
  have stable : step T=T := by
    apply Finset.Subset.antisymm _ Finset.subset_union_left
    intro p hp
    by_contra missing
    have upper := fresh (B-10+1) p (by simpa only [next] using hp)
      (Or.inr (by simpa only [Nat.add_one_sub_one] using missing))
    have pl := (traits (B-10+1) p (by simpa only [next] using hp)).2
    have threshold : 2^B ≤ 2^(B-10+1)*1024 := calc
      2^B ≤ 2^(B-10+1+10) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_add]; rfl
    exact (not_lt_of_ge (upper.trans threshold))
      (Nat.mul_lt_mul_of_pos_left (by omega : 1024<p-1) (by positivity))
  have seed (n : ℕ) : S ⊆ U n := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => exact ih.trans (incl n)
  have src (n p : ℕ) (hp : p∈U n) : p∣x ∨ ∃ r∈U n, p∣r+1 ∧ p<r := by
    induction n with
    | zero => exact Or.inl (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
    | succ n ih =>
      rw [next] at hp
      rcases Finset.mem_union.mp hp with old|child
      · rcases ih old with d|⟨r,hr,f,l⟩
        · exact Or.inl d
        · exact Or.inr ⟨r,incl n hr,f,l⟩
      · obtain ⟨r,hr,child⟩ := Finset.mem_biUnion.mp child
        obtain ⟨fac,pl⟩ := Finset.mem_filter.mp child
        obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp fac
        obtain ⟨rp,rl⟩ := traits n r hr
        have := decrease pp pl rp rl d
        exact Or.inr ⟨r,incl n hr,d,by omega⟩
  exact ⟨seed _,stable,traits _,src _⟩

theorem primeAway {q : ℕ} (qp : Nat.Prime q) (ql : 1450<q) : ¬q∣4355*2*17 := by
  intro h
  have val : 4355*2*17=5*13*67*2*17 := by decide
  rw [val] at h
  rcases qp.dvd_mul.mp h with h|h
  · rcases qp.dvd_mul.mp h with h|h
    · rcases qp.dvd_mul.mp h with h|h
      · rcases qp.dvd_mul.mp h with h|h
        · have := Nat.le_of_dvd (by decide : 0<5) h; omega
        · have := Nat.le_of_dvd (by decide : 0<13) h; omega
      · have := Nat.le_of_dvd (by decide : 0<67) h; omega
    · have := Nat.le_of_dvd (by decide : 0<2) h; omega
  · have := Nat.le_of_dvd (by decide : 0<17) h; omega

theorem unique {a e : ℕ} {Q : Finset ℕ}
    (pr : ∀ p ∈ Q, p.Prime ∧ 1450<p)
    (eq : 4352*(2^a+1)*(17^e+1)*∏ p ∈ Q,(p+1) = 4355*2^a*17^e*∏ p ∈ Q,p)
    {q : ℕ} (hq : q∈Q) :
    let f := fun i : ℕ => if i=0 then 2^a+1 else if i=1 then 17^e+1 else i+1
    ∀ i∈insert 0 (insert 1 Q), ∀ j∈insert 0 (insert 1 Q), q∣f i → q∣f j → i=j := by
  intro f i hi j hj h1 h2
  by_contra ne
  obtain ⟨qp,ql⟩ := pr q hq
  have zero : 0∉Q := fun h => by have := (pr _ h).2; omega
  have one : 1∉Q := fun h => by have := (pr _ h).2; omega
  have tail : ∏ p∈Q,f p=∏ p∈Q,(p+1) := by
    apply Finset.prod_congr rfl
    intro p hp
    have large := (pr _ hp).2
    simp [f, show p≠0 by omega,show p≠1 by omega]
  have all : 4352*(∏ p∈insert 0 (insert 1 Q),f p)=4355*2^a*17^e*∏ p∈Q,p := by
    rw [Finset.prod_insert (by simp [zero] : 0∉insert 1 Q),Finset.prod_insert one,tail]
    simpa [f,mul_assoc] using eq
  have square : q*q∣∏ p∈insert 0 (insert 1 Q),f p := by
    rw [←Finset.mul_prod_erase _ f hi,←Finset.mul_prod_erase _ f (Finset.mem_erase.mpr ⟨Ne.symm ne,hj⟩),←mul_assoc]
    exact (mul_dvd_mul h1 h2).mul_right _
  have rhs := square.mul_left 4352
  rw [all, ←Finset.mul_prod_erase _ (fun p : ℕ => p) hq] at rhs
  have paired : q*q∣q*(4355*2^a*17^e*∏ p∈Q.erase q,p) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using rhs
  have once := Nat.dvd_of_mul_dvd_mul_left qp.pos paired
  rcases qp.dvd_mul.mp once with h|h
  · apply primeAway qp ql
    rcases qp.dvd_mul.mp h with h|h
    · rcases qp.dvd_mul.mp h with h|h
      · exact (h.mul_right _).mul_right _
      · exact ((qp.dvd_of_dvd_pow h).mul_left _).mul_right _
    · exact (qp.dvd_of_dvd_pow h).mul_left _
  · obtain ⟨p,hp,d⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp h
    obtain ⟨nq,mem⟩ := Finset.mem_erase.mp hp
    exact nq ((Nat.prime_dvd_prime_iff_eq qp (pr _ mem).1).mp d).symm

theorem separate {a e : ℕ} {Q : Finset ℕ}
    (pr : ∀ p ∈ Q, p.Prime ∧ 1450<p)
    (eq : 4352*(2^a+1)*(17^e+1)*∏ p ∈ Q,(p+1) = 4355*2^a*17^e*∏ p ∈ Q,p) :
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun p => (p+1).primeFactors.filter (1450 < ·))
    let X := step^[a-10] ((2^a+1).primeFactors.filter (1450 < ·))
    let Y := step^[5*e-10] ((17^e+1).primeFactors.filter (1450 < ·))
    Q=X∪Y ∧ Disjoint X Y := by
  intro step X Y
  let A := (2^a+1).primeFactors.filter (1450 < ·)
  let E := (17^e+1).primeFactors.filter (1450 < ·)
  have b17 : 17^e≤2^(5*e) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨ax,fx,propsX,srcX⟩ := stage (x:=2^a+1) (B:=a) le_rfl
  obtain ⟨ey,fy,propsY,srcY⟩ := stage (x:=17^e+1) (B:=5*e) (Nat.add_le_add_right b17 1)
  change A⊆X at ax
  change E⊆Y at ey
  change step X=X at fx
  change step Y=Y at fy
  have seedA : A ⊆ Q := by
    intro p hp
    obtain ⟨fac,pl⟩ := Finset.mem_filter.mp hp
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp fac
    exact supply (fun v hv => (pr v hv).1) eq pp (primeAway pp pl) (Or.inl d)
  have seedE : E ⊆ Q := by
    intro p hp
    obtain ⟨fac,pl⟩ := Finset.mem_filter.mp hp
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp fac
    exact supply (fun v hv => (pr v hv).1) eq pp (primeAway pp pl) (Or.inr (Or.inl d))
  have stages (S : Finset ℕ) (sub : S ⊆ Q) (k : ℕ) : step^[k] S ⊆ Q := by
    induction k with
    | zero => exact sub
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro p hp
      rcases Finset.mem_union.mp hp with old|new
      · exact ih old
      obtain ⟨r,hr,hp⟩ := Finset.mem_biUnion.mp new
      obtain ⟨fac,pl⟩ := Finset.mem_filter.mp hp
      obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp fac
      exact supply (fun v hv => (pr v hv).1) eq pp (primeAway pp pl) (Or.inr (Or.inr ⟨r,ih hr,d⟩))
  have xq : X ⊆ Q := stages A seedA _
  have yq : Y ⊆ Q := stages E seedE _
  have cover : Q ⊆ X∪Y := by
    intro t ht
    by_contra outside
    let M := Q \ (X∪Y)
    have non : M.Nonempty := ⟨t,Finset.mem_sdiff.mpr ⟨ht,outside⟩⟩
    let p := M.max' non
    obtain ⟨hp,away⟩ := Finset.mem_sdiff.mp (show p∈M from M.max'_mem non)
    obtain ⟨pp,pl⟩ := pr _ hp
    apply away
    rcases predecessor pr eq hp with d|d|⟨r,hr,d,gt⟩
    · exact Finset.mem_union_left _ (ax (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,d,by positivity⟩,pl⟩))
    · exact Finset.mem_union_right _ (ey (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,d,by positivity⟩,pl⟩))
    have inside : r∈X∪Y := by
      by_contra miss
      have upper : r≤p := M.le_max' r (Finset.mem_sdiff.mpr ⟨hr,miss⟩)
      omega
    have child : p∈(r+1).primeFactors.filter (1450 < ·) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,d,by omega⟩,pl⟩
    rcases Finset.mem_union.mp inside with rx|ry
    · apply Finset.mem_union_left
      rw [←fx]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,rx,child⟩)
    · apply Finset.mem_union_right
      rw [←fy]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,ry,child⟩)
  refine ⟨Finset.Subset.antisymm cover (Finset.union_subset xq yq),?_⟩
  apply Finset.disjoint_left.mpr
  intro t tx ty
  let I := X∩Y
  have non : I.Nonempty := ⟨t,Finset.mem_inter.mpr ⟨tx,ty⟩⟩
  let p := I.max' non
  obtain ⟨px,py⟩ := Finset.mem_inter.mp (show p∈I from I.max'_mem non)
  let f := fun i : ℕ => if i=0 then 2^a+1 else if i=1 then 17^e+1 else i+1
  have tag {i : ℕ} (hi : i∈Q) : i∈insert 0 (insert 1 Q) := by simp [hi]
  have val {i : ℕ} (hi : i∈Q) : f i=i+1 := by
    have large := (pr _ hi).2
    simp [f,show i≠0 by omega,show i≠1 by omega]
  have left : ∃ i∈insert 0 (insert 1 Q), p∣f i ∧ (i=0 ∨ i∈X ∧ p < i) := by
    rcases srcX p px with d|⟨i,hi,d,gt⟩
    · exact ⟨0,by simp,by simpa [f] using d,Or.inl rfl⟩
    · exact ⟨i,tag (xq hi),by rwa [val (xq hi)],Or.inr ⟨hi,gt⟩⟩
  have right : ∃ j∈insert 0 (insert 1 Q), p∣f j ∧ (j=1 ∨ j∈Y ∧ p < j) := by
    rcases srcY p py with d|⟨j,hj,d,gt⟩
    · exact ⟨1,by simp,by simpa [f] using d,Or.inl rfl⟩
    · exact ⟨j,tag (yq hj),by rwa [val (yq hj)],Or.inr ⟨hj,gt⟩⟩
  obtain ⟨i,hi,di,kind⟩ := left
  obtain ⟨j,hj,dj,kind'⟩ := right
  have same := unique pr eq (xq px) i hi j hj di dj
  subst j
  rcases kind with iz|⟨ix,gt⟩ <;> rcases kind' with io|⟨iy,gt'⟩
  · omega
  · omega
  · have := (pr _ (xq ix)).2; omega
  · have bound : i≤p := I.le_max' i (Finset.mem_inter.mpr ⟨ix,iy⟩)
    omega

theorem receipt {x B : ℕ} (hx : x≤2^B+1) (pos : 0<x) :
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun p => (p+1).primeFactors.filter (1450 < ·))
    let T := step^[B-10] (x.primeFactors.filter (1450 < ·))
    let U := x*(∏ p ∈ T,(p+1))/(∏ p ∈ T,p)
    U*(∏ p∈T,p)=x*(∏ p∈T,(p+1)) ∧ x≤U ∧
    (∀ r∈T, x*(r+1)≤U*r) ∧
    (∀ c : ℕ, c.Prime → c≤1450 → ∀ r∈T, c∣r+1 → c∣U) := by
  intro step T U
  obtain ⟨_,_,props,src⟩ := stage hx
  have den : 0<∏ p∈T,p := Finset.prod_pos (fun p hp => (props p hp).1.pos)
  have div : (∏ p∈T,p)∣x*∏ p∈T,(p+1) := by
    apply Finset.prod_primes_dvd _ (fun p hp => (props p hp).1.prime)
    intro p hp
    rcases src p hp with d|⟨r,hr,d,_⟩
    · exact d.mul_right _
    · exact (d.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hr)).mul_left _
  have eq : U*(∏ p∈T,p)=x*(∏ p∈T,(p+1)) := Nat.div_mul_cancel div
  have le : (∏ p∈T,p)≤∏ p∈T,(p+1) := Finset.prod_le_prod' fun _ _ => Nat.le_succ _
  refine ⟨eq,Nat.le_of_mul_le_mul_right (eq ▸ Nat.mul_le_mul_left _ le) den,?_,?_⟩
  · intro r hr
    let D := ∏ p∈T.erase r,p
    let N := ∏ p∈T.erase r,(p+1)
    have ld : D≤N := Finset.prod_le_prod' fun _ _ => Nat.le_succ _
    have dp : 0<D := Finset.prod_pos fun p hp => (props p (Finset.mem_of_mem_erase hp)).1.pos
    rw [←Finset.mul_prod_erase _ (fun p : ℕ => p) hr,←Finset.mul_prod_erase _ (fun p : ℕ => p+1) hr] at eq
    change U*(r*D)=x*((r+1)*N) at eq
    rw [←mul_assoc,←mul_assoc] at eq
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left (x*(r+1)) ld).trans_eq eq.symm) dp
  · intro c cp cl r hr cd
    have hd : c∣U*∏ p∈T,p := eq ▸ (cd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hr)).mul_left _
    rcases cp.dvd_mul.mp hd with good|bad
    · exact good
    obtain ⟨p,hp,h⟩ := (Prime.dvd_finsetProd_iff cp.prime _).mp bad
    have same := (Nat.prime_dvd_prime_iff_eq cp (props p hp).1).mp h
    have := (props p hp).2
    omega

theorem allocate {a e U V : ℕ} (a8 : 8≤a) (e1 : 1≤e)
    (eq : 4352*U*V=4355*2^a*17^e) :
    ∃ i j d z : ℕ, i≤a-8 ∧ j≤e-1 ∧ d*z=4355 ∧
      U=2^i*17^j*d ∧ V=2^(a-8-i)*17^(e-1-j)*z := by
  have pw2 : 2^a=2^8*2^(a-8) := by rw [←pow_add]; congr 1; omega
  have pw17 : 17^e=17*17^(e-1) := by
    change 17^e = 17^1*17^(e-1)
    rw [←pow_add]
    congr 1
    omega
  have total : U*V=2^(a-8)*17^(e-1)*4355 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<4352)
    rw [←mul_assoc,eq,pw2,pw17]
    ring
  have hd : U∣2^(a-8)*17^(e-1)*4355 := total ▸ dvd_mul_right U V
  obtain ⟨h,d,hdh,hdd,ueq⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨s,t,hs,ht,heq⟩ := exists_dvd_and_dvd_of_dvd_mul hdh
  obtain ⟨i,il,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hs
  obtain ⟨j,jl,hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).mp ht
  obtain ⟨z,ze⟩ := hdd
  have Ueq : U=2^i*17^j*d := by rwa [heq,hi,hj] at ueq
  have up : 0<U := by
    by_contra! h
    have uz : U=0 := by omega
    have gt : 0<2^(a-8)*17^(e-1)*4355 := by positivity
    simp_all
  refine ⟨i,j,d,z,il,jl,ze.symm,Ueq,?_⟩
  apply Nat.eq_of_mul_eq_mul_left up
  rw [total,Ueq,ze]
  have p2 : 2^(a-8)=2^i*2^(a-8-i) := by rw [←pow_add]; congr 1; omega
  have p17 : 17^(e-1)=17^j*17^(e-1-j) := by rw [←pow_add]; congr 1; omega
  rw [p2,p17]
  ring

theorem corridor {a e i j d U V : ℕ} (ia : i≤a)
    (ub : U=2^i*17^j*d) (ul : 2^a<U) (vl : 17^e<V)
    (eq : 4352*U*V=4355*2^a*17^e) :
    2^(a-i) < d*17^j ∧ 4352*(d*17^j) < 4355*2^(a-i) := by
  have pw : 2^a=2^i*2^(a-i) := by rw [←pow_add]; congr 1; omega
  have up : 0<4352*U := Nat.mul_pos (by decide) ((Nat.zero_le _).trans_lt ul)
  have full : 4352*U<4355*2^a := by
    exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_lt_mul_of_pos_left vl up).trans_eq eq)
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    simpa only [pw,ub,mul_assoc,mul_left_comm,mul_comm] using ul
  · apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    simpa only [pw,ub,mul_assoc,mul_left_comm,mul_comm] using full

theorem joinBalances {a e U V : ℕ} {Q X Y : Finset ℕ}
    (pr : ∀ p∈Q, Nat.Prime p) (cover : Q=X∪Y) (apart : Disjoint X Y)
    (eq : 4352*(2^a+1)*(17^e+1)*∏ p∈Q,(p+1) = 4355*2^a*17^e*∏ p∈Q,p)
    (ux : U*(∏ p∈X,p)=(2^a+1)*(∏ p∈X,(p+1)))
    (vy : V*(∏ p∈Y,p)=(17^e+1)*(∏ p∈Y,(p+1))) :
    4352*U*V=4355*2^a*17^e := by
  have pos : 0<∏ p∈Q,p := Finset.prod_pos fun p hp => (pr p hp).pos
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [cover,Finset.prod_union apart] at eq ⊢
  rw [Finset.prod_union apart] at eq
  calc
    _ = 4352*(U*(∏ p∈X,p))*(V*(∏ p∈Y,p)) := by ring
    _ = _ := by rw [ux,vy]; simpa only [mul_assoc,mul_left_comm,mul_comm] using eq

theorem scaled {a e i j d U V : ℕ} (ia : i≤a) (ub : U=2^i*17^j*d)
    (eq : 4352*U*V=4355*2^a*17^e) :
    2^(a-i)*U=(d*17^j)*2^a ∧ 4352*(d*17^j)*V=4355*2^(a-i)*17^e := by
  have pw : 2^a=2^i*2^(a-i) := by rw [←pow_add]; congr 1; omega
  constructor
  · rw [pw,ub]; ring
  · apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i)
    simpa only [pw,ub,mul_assoc,mul_left_comm,mul_comm] using eq

theorem tag {c p u v d : ℕ} (cp : c ∈ ([5,13,67] : List ℕ))
    (cd : c∣p+1) (hin : c∣p+1 → c∣2^u*17^v*d) : c∣d := by
  have pr : c.Prime ∧ ¬c∣2 ∧ ¬c∣17 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cp
    rcases cp with rfl|rfl|rfl <;> decide
  rcases pr.1.dvd_mul.mp (hin cd) with mix|good
  · rcases pr.1.dvd_mul.mp mix with two|sev
    · exact (pr.2.1 (pr.1.dvd_of_dvd_pow two)).elim
    · exact (pr.2.2 (pr.1.dvd_of_dvd_pow sev)).elim
  · exact good

theorem rootShares {a e i j d U V r : ℕ} (ia : i≤a) (ub : U=2^i*17^j*d)
    (eq : 4352*U*V=4355*2^a*17^e) :
    ((2^a+1)*(r+1)≤U*r → 2^(a-i)*(r+1)<d*17^j*r) ∧
    ((17^e+1)*(r+1)≤V*r → 4352*(d*17^j)*(r+1)<4355*2^(a-i)*r) := by
  have pw : 2^a=2^i*2^(a-i) := by rw [←pow_add]; congr 1; omega
  constructor
  · intro h
    have l := (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (2^a)) (Nat.succ_pos r)).trans_le h
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    simpa only [pw,ub,mul_assoc,mul_comm,mul_left_comm] using l
  · intro h
    have l := (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (17^e)) (Nat.succ_pos r)).trans_le h
    have nz : 0<U := by
      by_contra! no
      have uz : U=0 := by omega
      have pos : 0<4355*2^a*17^e := by positivity
      simp_all
    have t := Nat.mul_lt_mul_of_pos_left l (Nat.mul_pos (by decide : 0<4352) nz)
    have u : (4352*U*(r+1))*17^e < (4355*2^a*r)*17^e := calc
      _ = (4352*U)*(17^e*(r+1)) := by ring
      _ < (4352*U)*(V*r) := t
      _ = _ := by rw [←mul_assoc,eq]; ring
    have short := Nat.lt_of_mul_lt_mul_right u
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    simpa only [pw,ub,mul_assoc,mul_comm,mul_left_comm] using short

theorem smallTransfer {j d r t z : ℕ} (dz : d*z=4355)
    (root : r∈({1663,1741,2143,2311,2719,4159} : Finset ℕ))
    (lo : 2^t<d*17^j) (hi : 4352*(d*17^j)<4355*2^t)
    (whereRoot :
      (2^t*(r+1)<d*17^j*r ∧ (∀ c∈([5,13,67] : List ℕ), c∣r+1 → c∣d)) ∨
      (4352*(d*17^j)*(r+1)<4355*2^t*r ∧ (∀ c∈([5,13,67] : List ℕ), c∣r+1 → c∣z))) :
    (d*17^j).log2=t ∧ ((j=7 ∧ d=335 ∧ t=37 ∧ r=2311) ∨ 342≤j) := by
  have npos : d*17^j≠0 := by omega
  have tl : (d*17^j).log2=t := (Nat.log2_eq_iff npos).mpr ⟨lo.le,by rw [pow_succ]; omega⟩
  refine ⟨tl,?_⟩
  by_cases big : 342≤j
  · exact Or.inr big
  left
  let masks : List ℕ := [1,5,13,65,67,335,871,4355]
  let roots : List ℕ := [1663,1741,2143,2311,2719,4159]
  let marked := fun r d : ℕ => ([5,13,67] : List ℕ).all (fun c => decide (c∣r+1 → c∣d))
  have table : (List.range 342).all (fun j => masks.all (fun d =>
      let n := d*17^j
      let t := n.log2
      let b := 2^t
      decide (b<n ∧ 4352*n<4355*b → roots.all (fun r => decide (
        ((b*(r+1)<n*r ∧ marked r d=true) ∨
         (4352*n*(r+1)<4355*b*r ∧ marked r (4355/d)=true)) →
        j=7 ∧ d=335 ∧ t=37 ∧ r=2311))=true)))=true := by decide +kernel
  have dm : d∈masks := by
    have hd : d ∣ 4355 := ⟨z,dz.symm⟩
    have f : d ∈ (4355:ℕ).divisors := Nat.mem_divisors.mpr ⟨hd,by decide⟩
    have ds : (4355:ℕ).divisors = masks.toFinset := by decide +kernel
    rw [ds] at f
    exact List.mem_toFinset.mp f
  have rm : r∈roots := by simpa [roots] using root
  have dp : 0<d := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at dz; contradiction)
  have ze : 4355/d=z := by rw [←dz,Nat.mul_div_cancel_left _ dp]
  have check := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp table j (List.mem_range.mpr (by omega))) d dm)
  have ok := of_decide_eq_true (List.all_eq_true.mp (check (by simpa only [tl] using And.intro lo hi)) r rm)
  rw [tl,ze] at ok
  apply ok
  rcases whereRoot with ⟨l,m⟩|⟨l,m⟩
  · exact Or.inl ⟨l,List.all_eq_true.mpr (fun c h => decide_eq_true (m c h))⟩
  · exact Or.inr ⟨l,List.all_eq_true.mpr (fun c h => decide_eq_true (m c h))⟩

end SuccessorSieve

open Finset SuccessorSieve

/-- At the exceptional transfer the binary forest has an exactly prescribed rational
abundancy. Every member exceeds 5609 and avoids the successor factors 7 and 13. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ,
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun p => (p+1).primeFactors.filter (1450 < ·))
    let X := step^[a-10] ((2^a+1).primeFactors.filter (1450 < ·))
    20≤a → a%8=4 → a.Coprime 4849845 →
    (∀ p∈X, 5610≤p ∧ p%3=1 ∧ ¬7∣p+1 ∧ ¬13∣p+1) →
    2^37*((2^a+1)*(∏ p∈X,(p+1))) = (335*17^7)*2^a*(∏ p∈X,p) → a≤A

/-- Above the gap the two forests are generated independently and their two integer
balances meet at the same odd numerator and the immediately lower power of two. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ a e j d : ℕ,
    let step := fun T : Finset ℕ => T ∪ T.biUnion (fun p => (p+1).primeFactors.filter (1450 < ·))
    let X := step^[a-10] ((2^a+1).primeFactors.filter (1450 < ·))
    let Y := step^[5*e-10] ((17^e+1).primeFactors.filter (1450 < ·))
    let N := d*17^j
    let D := 2^N.log2
    20≤a → a%8=4 → a.Coprime 4849845 → 256≤e → e%256=0 →
    (∀ h∈({16384,65536,131072} : Finset ℕ), e%(2*h)≠h) →
    342≤j → j<e → d∣4355 → D<N → 4352*N<4355*D →
    Disjoint X Y → (∀ p∈X∪Y, p%3=1 ∧ ¬7∣p+1) →
    (∀ c∈({5,13,67} : Finset ℕ), ∃! p, p∈X∪Y ∧ c∣p+1) →
    (∃ r∈({1663,1741,2143,2311,2719,4159} : Finset ℕ), r∈X∪Y ∧ ∀ p∈X∪Y,r≤p) →
    D*((2^a+1)*(∏ p∈X,(p+1))) = N*2^a*(∏ p∈X,p) →
    4352*N*((17^e+1)*(∏ p∈Y,(p+1))) = 4355*D*17^e*(∏ p∈Y,p) → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R3.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro a e Q ha residue cop he em avoid traits suppliers least eq
  let step := fun T : Finset ℕ => T ∪ T.biUnion (fun p => (p+1).primeFactors.filter (1450 < ·))
  let X := step^[a-10] ((2^a+1).primeFactors.filter (1450 < ·))
  let Y := step^[5*e-10] ((17^e+1).primeFactors.filter (1450 < ·))
  let U := (2^a+1)*(∏ p∈X,(p+1))/(∏ p∈X,p)
  let V := (17^e+1)*(∏ p∈Y,(p+1))/(∏ p∈Y,p)
  have pr (p : ℕ) (h : p∈Q) : p.Prime ∧ 1450<p := ⟨(traits p h).1,(traits p h).2.1⟩
  have bal := clear (fun p h => (pr p h).1.pos) eq
  obtain ⟨cov,disj⟩ := separate pr bal
  change Q=X∪Y at cov
  change Disjoint X Y at disj
  have b17 : 17^e+1≤2^(5*e)+1 := by
    rw [pow_mul]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left (by decide) _) 1
  obtain ⟨ux,upos,um,utag⟩ := receipt (x:=2^a+1) (B:=a) le_rfl (by positivity)
  obtain ⟨vy,vpos,vm,vtag⟩ := receipt (x:=17^e+1) (B:=5*e) b17 (by positivity)
  change U*(∏ p∈X,p)=(2^a+1)*(∏ p∈X,(p+1)) at ux
  change V*(∏ p∈Y,p)=(17^e+1)*(∏ p∈Y,(p+1)) at vy
  change 2^a+1≤U at upos
  change 17^e+1≤V at vpos
  have total := joinBalances (fun p h => (pr p h).1) cov disj bal ux vy
  obtain ⟨i,j,d,z,il,jl,dz,ub,vb⟩ := allocate (by omega : 8≤a) (by omega : 1≤e) total
  have ia : i≤a := by omega
  obtain ⟨lo,hi⟩ := corridor ia ub upos vpos total
  obtain ⟨r,rlist,rq,rmin⟩ := least
  have whereR := Finset.mem_union.mp (cov ▸ rq)
  have smallPrime {c : ℕ} (hc : c∈([5,13,67] : List ℕ)) : c.Prime ∧ c≤1450 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl|rfl|rfl <;> decide
  have xt {p c : ℕ} (px : p∈X) (hc : c∈([5,13,67] : List ℕ)) (cd : c∣p+1) : c∣d := by
    obtain ⟨cp,cl⟩ := smallPrime hc
    exact tag hc cd (fun hd => ub ▸ (show c∣U from utag c cp cl p px hd))
  have yt {p c : ℕ} (py : p∈Y) (hc : c∈([5,13,67] : List ℕ)) (cd : c∣p+1) : c∣z := by
    obtain ⟨cp,cl⟩ := smallPrime hc
    exact tag hc cd (fun hd => vb ▸ (show c∣V from vtag c cp cl p py hd))
  have shares := rootShares (r:=r) ia ub total
  obtain ⟨level,split⟩ := smallTransfer dz rlist lo hi (whereR.imp
    (fun h => ⟨shares.1 (um r h),fun _ => xt h⟩)
    (fun h => ⟨shares.2 (vm r h),fun _ => yt h⟩))
  obtain ⟨su,sv⟩ := scaled ia ub total
  have ex : 2^(a-i)*((2^a+1)*(∏ p∈X,(p+1)))=(d*17^j)*2^a*(∏ p∈X,p) := by
    rw [←ux,←mul_assoc,su]
  have ey : 4352*(d*17^j)*((17^e+1)*(∏ p∈Y,(p+1)))=4355*2^(a-i)*17^e*(∏ p∈Y,p) := by
    rw [←vy,←mul_assoc,sv]
  have pmod (p : ℕ) (hp : p∈X∪Y) : p%3=1 ∧ ¬7∣p+1 := (traits p (cov.symm ▸ hp)).2.2.2
  rcases split with ⟨j7,d335,t37,_⟩|big
  · apply (le_max_left A B).trans'
    apply hA a ha residue cop
    · intro p hp
      have m := (rootShares (r:=p) ia ub total).1 (um p hp)
      rw [j7,d335,t37] at m
      norm_num at m
      obtain ⟨modulo,seven⟩ := pmod p (Finset.mem_union_left _ hp)
      refine ⟨by omega,modulo,seven,?_⟩
      intro thirteen
      have th := xt hp (by decide : 13∈([5,13,67] : List ℕ)) thirteen
      exact (by decide : ¬13∣335) (d335 ▸ th)
    · simpa only [j7,d335,t37] using ex
  · apply (le_max_right A B).trans'
    apply hB a e j d ha residue cop he em avoid big (by omega) ⟨z,dz.symm⟩
      (by simpa only [level] using lo) (by simpa only [level] using hi) disj pmod
    · exact cov ▸ suppliers
    · exact ⟨r,rlist,cov ▸ rq,cov ▸ rmin⟩
    · simpa only [level] using ex
    · simpa only [level] using ey

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R3_H2_R1
