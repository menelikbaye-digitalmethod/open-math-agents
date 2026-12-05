import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1

/-!
# Bounded terminal primes in the 19423 branch of Erdős 1052

The reciprocal mass left after the ten fixed simple primes forces a terminal
below eighteen million and a non-Mersenne terminal below one billion. The
second terminal yields either a repeated prime at most five hundred million
or one of fifteen explicit primes. The resulting cardinality bounds can be
posed for one fixed repeated prime or one fixed terminal at a time.

LordMike's terminal classification (#66314) bounds the exceptional simple
charges by four. The eighteen-million cutoff and its reciprocal argument
were proposed by cfopuser in public desk note 350207 and PR #81380 for the
identical parallel target. The argument here also bounds the total weight of
all Mersenne terminals in order to locate an explicitly non-Mersenne one.
-/

/- Terminal prime classification for the 19423 branch.
The four possible simple divisor charges and their uniqueness proof follow
@LordMike, open-math-agents PR #66314. Here every prime of the entire odd
part is classified, including on successors that contain repeated primes. -/

namespace OMA.ThinTerminalClassify

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open scoped Classical


theorem classify_full {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hm2 : 2∣n)
    (hmin : ∀ z∈S, 25000≤z)
    (hcore : ∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p∣n)
    (hsmall : ∀ p : ℕ, p.Prime → p∣n → ¬ p^2∣n → p < 41348 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=8191 ∨ p=19423)
    (hfloor : ∀ q : ℕ, 19423 < q ∧ q.Prime ∧ q∣n ∧ ¬q^2∣n → 126943≤q) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p^2∣n)
    let Q := P.filter (fun q => 19423 < q)
    let T := Q.filter (fun q => ∀ r ∈ Q, ¬r∣q+1)
    ∃ X : Finset ℕ, X ⊆ T ∧ X.card ≤ 4 ∧ ∀ q ∈ T,
      q.Prime ∧ 126943 ≤ q ∧ q%3=1 ∧ ∃ i v : ℕ,
        0 < i ∧ Odd v ∧ q+1=2^i*v ∧ ∀ z : ℕ, z.Prime → z∣v → z∉S →
          z∈({223,3967,8191,19423} : Finset ℕ) ∧ q∈X ∧ ¬z*z∣v := by
  classical
  intro P Q T
  let core : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
  let unused : Finset ℕ := {223,3967,8191,19423}
  let X := T.filter (fun q => ∃ r∈unused, r∣q+1)
  obtain ⟨K, K', P₀, hP₀, hK, _, _, E, mem⟩ := setup7 hn hS hm2
  obtain ⟨closure, _, unique, _, _, nosquare, _, _⟩ := facts hP₀ hK E
  have cdata : ∀ r ∈ core, Nat.Prime r ∧ r ≠ 2 ∧ r < 25000 := by
    intro r hr
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have coreSub : core ⊆ P₀ := by
    intro r hr
    obtain ⟨rp, r2, rl⟩ := cdata r hr
    refine (mem r).mpr ⟨rp, r2, ?_, fun hs => (not_le.mpr rl) (hmin r hs)⟩
    exact hcore r hr
  have coreMax : ∀ r ∈ core, r ≤ 19423 := by
    intro r hr
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have inP₀ {q : ℕ} (hq : q ∈ Q) : q ∈ P₀ := by
    obtain ⟨herr, hsqr⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
    obtain ⟨h2, hpf⟩ := Finset.mem_erase.mp herr
    exact (mem q).mpr ⟨Nat.prime_of_mem_primeFactors hpf, h2, Nat.dvd_of_mem_primeFactors hpf,
      fun hs => hsqr ((hS q).mp hs).2.2⟩
  let pick (q : ℕ) := if hq : q ∈ X then (Finset.mem_filter.mp hq).2.choose else 0
  have pickSpec {q : ℕ} (hq : q∈X) : pick q∈unused ∧ pick q∣q+1 := by
    simpa only [pick,dif_pos hq] using (Finset.mem_filter.mp hq).2.choose_spec
  have unusedData : ∀ r ∈ unused, Nat.Prime r ∧ r ≠ 2 ∧ r < 25000 := by
    intro r hr
    simp only [unused, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> norm_num
  have lbound : X.card ≤ 4 := by
    have cardUnused : unused.card = 4 := by decide
    rw [← cardUnused]
    refine Finset.card_le_card_of_injOn pick (fun _ hq => (pickSpec hq).1) ?_
    intro q hq t ht eq
    have qQ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have tQ := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    obtain ⟨rp, r2, rl⟩ := unusedData (pick q) (pickSpec hq).1
    have td : pick q ∣ t+1 := by
      rw [eq]
      exact (pickSpec ht).2
    exact unique (pick q) rp r2 (fun hs => (not_le.mpr rl) (hmin _ hs))
      q (inP₀ qQ) t (inP₀ tQ) (pickSpec hq).2 td
  refine ⟨X,Finset.filter_subset _ _,lbound, ?_⟩
  intro q hq
  obtain ⟨hqQ, terminal⟩ := Finset.mem_filter.mp hq
  have hqLarge := (Finset.mem_filter.mp hqQ).2
  obtain ⟨qp,q2,rn,qS⟩ := (mem q).mp (inP₀ hqQ)
  have fs : ¬q^2∣n := fun qr => qS ((hS q).mpr ⟨qp,q2,qr⟩)
  have qfloor := hfloor q ⟨hqLarge,qp,rn,fs⟩
  have n3 : ¬3∣q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h
    omega
  have n3s : ¬3∣q+1 := by
    intro h
    have eq := unique 3 Nat.prime_three (by decide) (fun hs => by have := hmin 3 hs; omega)
      q (inP₀ hqQ) 5 (coreSub (by decide)) h (by decide)
    omega
  refine ⟨qp,qfloor,by omega, ?_⟩
  obtain ⟨i,v,vo,succ⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
  have ip : 0 < i := by
    by_contra! h
    rw [show i=0 by omega,pow_zero,one_mul] at succ
    obtain ⟨j,hj⟩ := qp.odd_of_ne_two q2
    obtain ⟨k,hk⟩ := vo
    omega
  refine ⟨i,v,ip,vo,succ, ?_⟩
  intro r rp rv rS
  have r2 : r≠2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := vo
    omega
  have rd : r∣q+1 := by
    change r ∣ q.succ
    rw [succ]
    exact dvd_mul_of_dvd_right rv _
  have rP₀ := closure r rp r2 rS q (inP₀ hqQ) rd
  have rn := ((mem r).mp rP₀).2.2.1
  have rSquare : ¬ r ^ 2 ∣ n := fun hs => rS ((hS r).mpr ⟨rp, r2, hs⟩)
  have rSmall : r ≤ 19423 := by
    by_contra h
    have rQ : r ∈ Q := Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨r2, rp.mem_primeFactors rn hn.2.ne'⟩, rSquare⟩,
        Nat.lt_of_not_ge h⟩
    exact terminal r rQ rd
  have rCore : r ∈ core := by
    have rBelow : r < 41348 := lt_of_le_of_lt rSmall (by decide)
    have eq := (hsmall r rp rn rSquare rBelow).resolve_left r2
    simpa only [core, Finset.mem_insert, Finset.mem_singleton] using eq
  have exhausted (t : ℕ) (ht : t ∈ core) (hd : r ∣ t+1) : False := by
    have eq := unique r rp r2 rS q (inP₀ hqQ) t (coreSub ht) rd hd
    exact (ne_of_gt (lt_of_le_of_lt (coreMax t ht) hqLarge)) eq
  have ru : r∈unused := by
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at rCore
    rcases rCore with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (exhausted 5 (by decide) (by decide)).elim
    · exact (exhausted 19 (by decide) (by decide)).elim
    · exact (exhausted 223 (by decide) (by decide)).elim
    · exact (exhausted 607 (by decide) (by decide)).elim
    · exact (exhausted 3967 (by decide) (by decide)).elim
    · decide
    · exact (exhausted 19423 (by decide) (by decide)).elim
    · decide
    · decide
    · decide
  refine ⟨ru, Finset.mem_filter.mpr ⟨hq,r,ru,rd⟩, fun square => ?_⟩
  apply nosquare r rp r2 rS q (inP₀ hqQ)
  change r*r ∣ q.succ
  rw [succ]
  exact dvd_mul_of_dvd_right square _


theorem classify {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hm2 : 2∣n)
    (hmin : ∀ z∈S, 25000≤z)
    (hcore : ∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p∣n)
    (hsmall : ∀ p : ℕ, p.Prime → p∣n → ¬ p^2∣n → p < 41348 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=8191 ∨ p=19423)
    (hfloor : ∀ q : ℕ, 19423 < q ∧ q.Prime ∧ q∣n ∧ ¬q^2∣n → 126943≤q) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p^2∣n)
    let Q := P.filter (fun q => 19423 < q)
    let T := Q.filter (fun q => ∀ r ∈ Q, ¬r∣q+1)
    ∃ X : Finset ℕ, X ⊆ T ∧ X.card ≤ 4 ∧ ∀ q ∈ T,
      q.Prime ∧ 126943 ≤ q ∧ q%3=1 ∧ (q∉X → ∃ i v : ℕ,
        0 < i ∧ Odd v ∧ q+1=2^i*v ∧ ∀ z : ℕ, z.Prime → z∣v → z∈S) := by
  intro P Q T
  obtain ⟨X,sub,card,h⟩ := classify_full hn hS hm2 hmin hcore hsmall hfloor
  refine ⟨X,sub,card,?_⟩
  intro q hq
  obtain ⟨qp,lb,res,i,v,ip,vo,eq,cls⟩ := h q hq
  refine ⟨qp,lb,res,fun outside => ⟨i,v,ip,vo,eq,?_⟩⟩
  intro z zp zd
  by_contra notS
  exact outside (cls z zp zd notS).2.1


/-- A terminal whose odd successor part is a single kernel prime can only
use half of the dyadic exponents, determined by that prime modulo three. -/
theorem single_parity {q i z : ℕ} (hq : q%3=1) (he : q+1=2^i*z) :
    (z%3=1 ∧ Odd i) ∨ (z%3=2 ∧ Even i) := by
  have pow4 (k : ℕ) : 4^k%3=1 := by
    simpa [Nat.ModEq] using (show (4:ℕ) ≡ 1 [MOD 3] from by decide).pow k
  have eq : 2^i*z%3=2 := by omega
  rw [Nat.mul_mod] at eq
  rcases Nat.even_or_odd i with even | odd
  · obtain ⟨k,hk⟩ := even
    have ex : i=2*k := by omega
    have dy : 2^i%3=1 := by rw [ex,pow_mul]; exact pow4 k
    rw [dy,one_mul,Nat.mod_mod] at eq
    exact Or.inr ⟨eq,k,hk⟩
  · obtain ⟨k,hk⟩ := odd
    have dy : 2^i%3=2 := by
      rw [hk,pow_succ,pow_mul,Nat.mul_mod]
      change (4^k%3*(2%3))%3=2
      rw [pow4]
    rw [dy] at eq
    exact Or.inl ⟨by omega,k,hk⟩

end OMA.ThinTerminalClassify

/- Explicit bounded non-Mersenne terminals for the 19423 branch. -/

namespace OMA.ThinTerminalClassify

private theorem residue_table :
    ∀ U ∈ ({223,3967,8191,19423} : Finset ℕ).powerset,
      (∏ p ∈ U, p)%3 = 1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem prime_table :
    ∀ U ∈ ({223,3967,8191,19423} : Finset ℕ).powerset, ∀ i ∈ List.range 30,
      let d := ∏ p ∈ U, p
      let q := 2^i*d-1
      1 < d → 126943 ≤ q → q ≤ 1000000000 → q%3=1 →
      (∀ r ∈ ([5,7,11,13,17,37,97,149,461,1531,2693] : List ℕ), q%r≠0) → q ∈ ([126943,155383,262111,1048447,1769281,2031103,7077127,8662657,116916223,233803903,452936191,519962623,554410111,616408327,636452863] : List ℕ) := by
  decide +kernel

/-- If an ordinary terminal below one billion is not Mersenne, a repeated prime
at most 500000000 divides its successor, or it belongs to the certified list.
In the latter case its odd successor part is a nontrivial squarefree divisor of
the product of the four unused simple primes. -/
theorem bounded_terminal {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hm2 : 2∣n)
    (hmin : ∀ z∈S, 25000≤z)
    (hcore : ∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p∣n)
    (hsmall : ∀ p : ℕ, p.Prime → p∣n → ¬ p^2∣n → p < 41348 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=8191 ∨ p=19423)
    (hfloor : ∀ q : ℕ, 19423 < q ∧ q.Prime ∧ q∣n ∧ ¬q^2∣n → 126943≤q) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬p^2∣n)
    let Q := P.filter (fun q => 19423 < q)
    let T := Q.filter (fun q => ∀ r ∈ Q, ¬r∣q+1)
    ∀ q∈T, q ≤ 1000000000 → (¬∃ k : ℕ, q+1=2^k) →
      (∃ z∈S, z≤500000000 ∧ z∣q+1) ∨
      (q ∈ ([126943,155383,262111,1048447,1769281,2031103,7077127,8662657,116916223,233803903,452936191,519962623,554410111,616408327,636452863] : List ℕ) ∧ ∃ i d : ℕ, 1 ≤ i ∧ i ≤ 29 ∧ Odd i ∧
        1 < d ∧ Squarefree d ∧ d ∣ 223*3967*8191*19423 ∧ q+1=2^i*d) := by
  classical
  intro P Q T q hq upper nonmersenne
  obtain ⟨_,_,_,classifyT⟩ := classify_full hn hS hm2 hmin hcore hsmall hfloor
  obtain ⟨qp,lower,res,i,v,ip,vo,eq,cls⟩ := classifyT q hq
  have vp : 0 < v := by
    obtain ⟨j,hj⟩ := vo
    omega
  have dy : 2 ≤ 2^i :=
    (show (2:ℕ)^1 ≤ 2^i from Nat.pow_le_pow_right (by omega) ip)
  have vub : 2*v ≤ q+1 := eq ▸ Nat.mul_le_mul_right v dy
  by_cases hz : ∃ z∈S, z.Prime ∧ z∣v
  · obtain ⟨z,zs,_,zv⟩ := hz
    have zu := Nat.le_of_dvd vp zv
    have zd : z∣q+1 := by rw [eq]; exact dvd_mul_of_dvd_right zv _
    exact Or.inl ⟨z,zs,by omega,zd⟩
  right
  have nz {z : ℕ} (zp : z.Prime) (zv : z∣v) : z∉S := fun zs => hz ⟨z,zs,zp,zv⟩
  have sf : Squarefree v := Nat.squarefree_iff_prime_squarefree.mpr fun z zp sq => by
    have zv := (dvd_mul_right z z).trans sq
    exact (cls z zp zv (nz zp zv)).2.2 sq
  let U := v.primeFactors
  have vprod : ∏ p ∈ U, p = v := Nat.prod_primeFactors_of_squarefree sf
  have subset : U ⊆ ({223,3967,8191,19423} : Finset ℕ) := by
    intro z zm
    have zp := Nat.prime_of_mem_primeFactors zm
    have zv := Nat.dvd_of_mem_primeFactors zm
    exact (cls z zp zv (nz zp zv)).1
  have hU := Finset.mem_powerset.mpr subset
  have vb : 1 < v := by
    by_contra! h
    apply nonmersenne
    exact ⟨i, by simpa [show v=1 by omega] using eq⟩
  have vl : 2^i ≤ q+1 := eq ▸ Nat.le_mul_of_pos_right (2^i) vp
  have il : i < 30 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    calc 2^i ≤ q+1 := vl
         _ < 2^30 := by norm_num; omega
  have dres := residue_table U hU
  rw [vprod] at dres
  have io : Odd i := ((single_parity res eq).resolve_right (fun a => by omega)).2
  have dvdD := Finset.prod_dvd_prod_of_subset U _ (fun p : ℕ => p) subset
  have value : ∏ p ∈ ({223,3967,8191,19423} : Finset ℕ), p = 223*3967*8191*19423 := by decide +kernel
  rw [vprod,value] at dvdD
  have notcomp : ∀ r ∈ ([5,7,11,13,17,37,97,149,461,1531,2693] : List ℕ), q % r ≠ 0 := by
    intro r hr h
    have data : ∀ r ∈ ([5,7,11,13,17,37,97,149,461,1531,2693] : List ℕ), 1 < r ∧ r < 126943 := by decide +kernel
    obtain ⟨r1,rq⟩ := data _ hr
    obtain he | he := (Nat.dvd_prime qp).mp (Nat.dvd_of_mod_eq_zero h)
    · omega
    · omega
  have row := prime_table U hU i (List.mem_range.mpr il)
  dsimp only at row
  rw [vprod,show 2^i*v-1=q by omega] at row
  exact ⟨row vb lower upper res notcomp,i,v,ip,by omega,io,vb,sf,dvdD,eq⟩

end OMA.ThinTerminalClassify

/- Reciprocal bounds for separated terminal successors on the 19423 branch. -/

namespace OMA.ThinTailSpacing

private theorem geometric_sum (b : ℕ) (hb : 1 < b) (I : Finset ℕ) :
    (∑ j ∈ I, (1 / (b:ℚ)) ^ j) ≤ b / ((b:ℚ) - 1) := by
  have h : (1:ℚ) < b := by exact_mod_cast hb
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range I
  have hsum (l : ℕ) : (∑ j ∈ Finset.range l, (1 / (b:ℚ)) ^ j) =
      b / ((b:ℚ) - 1) * (1 - (1/(b:ℚ)) ^ l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      generalize (1/(b:ℚ))^l = u
      field_simp [sub_ne_zero.mpr h.ne', ne_of_gt (lt_trans zero_lt_one h)]
      ring
  calc
    _ ≤ ∑ j ∈ Finset.range n, (1 / (b:ℚ)) ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg hn (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [hsum]
      have hp : 0 ≤ (1/(b:ℚ))^n := by positivity
      have hdiv : 0 ≤ (b:ℚ)/(b-1) := by positivity
      nlinarith only [mul_nonneg hdiv hp]

/-- Each finite family on a common multiplicative progression has an explicit reciprocal tail,
with the correction for weighting the predecessor by 1/(q-1). -/
theorem progression {T : Finset ℕ} {A b : ℕ} (hA : 2 < A) (hb : 1 < b)
    (shape : ∀ q ∈ T, ∃ i : ℕ, q+1 = A*b^i) :
    (∑ q ∈ T, (1:ℚ)/((q:ℚ)-1)) ≤ b / (((b:ℚ)-1)*((A:ℚ)-2)) := by
  classical
  let idx (q : ℕ) := if h : q ∈ T then (shape q h).choose else 0
  have hi (q : ℕ) (hq : q ∈ T) : q+1=A*b^idx q := by
    simpa only [idx, dif_pos hq] using (shape q hq).choose_spec
  have hinj : Set.InjOn idx (T : Set ℕ) := by
    intro q hq r hr eq
    have h1 := hi q hq
    have h2 := hi r hr
    rw [eq] at h1
    omega
  have ha : (2:ℚ)<A := by exact_mod_cast hA
  have hbase : (1:ℚ)<b := by exact_mod_cast hb
  calc
    _ ≤ ∑ q ∈ T, (1/((A:ℚ)-2))*(1/(b:ℚ))^idx q := by
      refine Finset.sum_le_sum fun q hq => ?_
      have he : (q:ℚ)+1 = A*(b:ℚ)^idx q := by exact_mod_cast hi q hq
      have hp : (1:ℚ) ≤ (b:ℚ)^idx q := one_le_pow₀ hbase.le
      calc
        _ ≤ 1/(((A:ℚ)-2)*(b:ℚ)^idx q) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
        _ = _ := by simp [one_div, mul_inv_rev, inv_pow]; ring
    _ = (1/((A:ℚ)-2)) * ∑ i ∈ T.image idx, (1/(b:ℚ))^i := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ (1/((A:ℚ)-2)) * (b/((b:ℚ)-1)) :=
      mul_le_mul_of_nonneg_left (geometric_sum b hb _) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- At most four arbitrary terminals above a cutoff have total weight at most 4/L. -/
theorem four_exceptions {T : Finset ℕ} {L : ℕ} (hL : 0 < L) (hc : T.card ≤ 4)
    (hl : ∀ q ∈ T, L < q) : (∑ q ∈ T, (1:ℚ)/((q:ℚ)-1)) ≤ 4/L := by
  have pos : (0:ℚ)<L := by exact_mod_cast hL
  calc
    _ ≤ ∑ _q ∈ T, (1:ℚ)/L := by
      apply Finset.sum_le_sum
      intro q hq
      apply one_div_le_one_div_of_le pos
      have := (show (L:ℚ)+1 ≤ (q:ℚ) by exact_mod_cast hl q hq)
      linarith
    _ = T.card*(1:ℚ)/L := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      have card : (T.card:ℚ) ≤ 4 := by exact_mod_cast hc
      simpa only [mul_one] using (div_le_div_of_nonneg_right card pos.le)


/-- A uniform cutoff bound that uses just the fact that the successors are powers of two. -/
theorem mersenne_after_cutoff {T : Finset ℕ} {L : ℕ} (hL : 0 < L) (lower : ∀ q ∈ T, L < q)
    (shape : ∀ q ∈ T, ∃ j : ℕ, q+1=2^j) :
    (∑ q ∈ T, (1:ℚ)/((q:ℚ)-1)) ≤ 2/L := by
  classical
  by_cases hT : T.Nonempty
  · let p := T.min' hT
    have hp : p ∈ T := Finset.min'_mem T hT
    obtain ⟨k, hk⟩ := shape p hp
    have lp := lower p hp
    have family (q : ℕ) (hq : q ∈ T) : ∃ i : ℕ, q+1 = (p+1)*2^i := by
      obtain ⟨j, hj⟩ := shape q hq
      have le : p ≤ q := Finset.min'_le T q hq
      have kj : k ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (by omega)
      refine ⟨j-k, ?_⟩
      rw [hk, ← pow_add, show k+(j-k)=j by omega, hj]
    have bound := progression (by omega : 2 < p+1) (by decide) family
    have comp : (L:ℚ) ≤ p-1 := by
      have := (show (L:ℚ)+1 ≤ p by exact_mod_cast lp)
      linarith
    calc
      _ ≤ 2/((p:ℚ)-1) := by
        push_cast at bound
        convert bound using 1
        ring_nf
      _ ≤ 2/L := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hL) comp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
    simp only [Finset.sum_empty]
    positivity


/-- Large Mersenne primes use only odd exponents, so each successive candidate
at least quadruples its predecessor's successor. -/
theorem odd_mersenne_tail {T : Finset ℕ} {k : ℕ} (hk : k % 2 = 1) (klarge : 2 < 2^k)
    (prime : ∀ q ∈ T, q.Prime) (large : ∀ q ∈ T, 3 < q)
    (shape : ∀ q ∈ T, ∃ j : ℕ, k ≤ j ∧ q+1=2^j) :
    (∑ q ∈ T, (1:ℚ)/((q:ℚ)-1)) ≤ 4/(3*((2:ℚ)^k-2)) := by
  have form (q : ℕ) (hq : q ∈ T) : ∃ i : ℕ, q+1 = 2^k*4^i := by
    obtain ⟨j,lo,hj⟩ := shape q hq
    have odd : j % 2 = 1 := by
      by_contra! h
      have eq : j = 2*(j/2) := by omega
      have mod : 2^j % 3 = 1 := by
        rw [eq, pow_mul]
        change 4^(j/2) % 3 = 1
        rw [Nat.pow_mod]
        norm_num
      have dv : 3 ∣ q := by omega
      have eq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime q hq)).mp dv
      exact (large q hq).ne eq3
    refine ⟨(j-k)/2, hj.trans ?_⟩
    calc
      (2:ℕ)^j = 2^(k+2*((j-k)/2)) := congrArg (fun u : ℕ => 2^u) (by omega)
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  simpa only [Nat.cast_pow, Nat.cast_ofNat, show (4:ℚ)-1=3 by norm_num] using progression klarge (by decide : 1 < (4:ℕ)) form

/-- The global 126943 branch bound, allowing every Mersenne terminal above its initial cutoff. -/
theorem large_mersenne {T : Finset ℕ} (lower : ∀ q ∈ T, 126943 ≤ q)
    (prime : ∀ q ∈ T, q.Prime) (shape : ∀ q ∈ T, ∃ j : ℕ, q+1=2^j) :
    (∑ q ∈ T, (1:ℚ)/((q:ℚ)-1)) ≤ 51/5000000 := by
  apply le_trans (odd_mersenne_tail (k:=17) (by decide) (by decide) prime
    (fun q hq => (show 3 < 126943 by decide).trans_le (lower q hq)) ?_)
  · norm_num
  · intro q hq
    obtain ⟨j, hj⟩ := shape q hq
    refine ⟨j,?_,hj⟩
    by_contra! low
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show j ≤ 16 by omega)
    norm_num at this
    have := lower q hq
    omega

/-- The corresponding large-terminal estimate at the cutoff in desk note 350207. -/
theorem mersenne_18m {T : Finset ℕ} (lower : ∀ q ∈ T, 18000000 ≤ q)
    (prime : ∀ q ∈ T, q.Prime) (shape : ∀ q ∈ T, ∃ j : ℕ, q+1=2^j) :
    (∑ q ∈ T, (1:ℚ)/((q:ℚ)-1)) ≤ 4/(3*(2^25-2)) := by
  apply odd_mersenne_tail (k:=25) (by decide) (by decide) prime
    (fun q hq => (show 3 < 18000000 by decide).trans_le (lower q hq))
  intro q hq
  obtain ⟨j, hj⟩ := shape q hq
  refine ⟨j,?_,hj⟩
  by_contra! low
  have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show j ≤ 24 by omega)
  norm_num at this
  have := lower q hq
  omega

end OMA.ThinTailSpacing

/- Finite geometric bounds for terminals of the form 2^i z - 1 with fixed z. -/

namespace OMA.ThinRepeatedTail

private theorem sign (i : ℕ) : 2^i%3=if i%2=0 then 1 else 2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- All exponents in one family have the same parity. -/
theorem parity {i j z q r : ℕ} (hq : q%3=1) (hr : r%3=1)
    (eq : q+1=2^i*z) (er : r+1=2^j*z) : i%2=j%2 := by
  have qi : (2^i*z)%3=2 := by rw [← eq]; omega
  have rj : (2^j*z)%3=2 := by rw [← er]; omega
  rw [Nat.mul_mod, sign] at qi rj
  split_ifs at qi rj <;> omega

set_option maxHeartbeats 800000 in
/-- In a finite increasing family whose shifted entries grow by a factor of
at least four, summing inverse shifts costs at most four thirds of the first
available reciprocal. -/
theorem geometric (L : Finset ℕ) (D : ℕ) (hd : 0<D)
    (lo : ∀ q∈L, D≤q+1)
    (sep : ∀ q∈L, ∀ r∈L, q<r → 4*(q+1)≤r+1) :
    (∑ q ∈ L, (1:ℚ)/((q:ℚ)+1)) ≤ 4/(3*(D:ℚ)) := by
  classical
  induction L using Finset.strongInductionOn generalizing D with
  | _ L ih =>
    by_cases ne : L.Nonempty
    · let q := L.min' ne
      have qm : q∈L := L.min'_mem ne
      have ql := lo q qm
      have lower (r : ℕ) (hr : r∈L.erase q) : 4*(q+1)≤r+1 := by
        obtain ⟨rn,rm⟩ := Finset.mem_erase.mp hr
        have qr : q≤r := L.min'_le r rm
        exact sep q qm r rm (by omega)
      have rem := ih (L.erase q) (Finset.erase_ssubset qm) (4*(q+1)) (by omega)
        lower (fun x hx y hy => sep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      rw [← Finset.sum_erase_add _ _ qm]
      push_cast at rem
      have dq : (D:ℚ)≤q+1 := by exact_mod_cast ql
      calc
        _ ≤ 4/(3*(4*((q:ℚ)+1)))+1/((q:ℚ)+1) := add_le_add rem le_rfl
        _ = 4/(3*((q:ℚ)+1)) := by
          have hp : (q:ℚ)+1≠0 := by positivity
          field_simp
          ring
        _ ≤ 4/(3*(D:ℚ)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          linarith
    · simp only [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.sum_empty]
      positivity

/-- A single repeated odd prime contributes a uniformly bounded amount through
all terminals with shift 2^i z above a positive cutoff. -/
theorem shifted {L : Finset ℕ} {z C : ℕ} (hz : 0<z) (hC : 0<C) (oz : Odd z)
    (hL : ∀ q∈L, C<q ∧ q%3=1 ∧ Odd q ∧ ∃ i : ℕ, q+1=2^i*z) :
    (∑ q ∈ L, (1:ℚ)/((q:ℚ)+1)) ≤ (4/3:ℚ)/C ∧
    (∑ q ∈ L, (1:ℚ)/((q:ℚ)+1)) ≤ (2/3:ℚ)/z := by
  have sep (q : ℕ) (hq : q∈L) (r : ℕ) (hr : r∈L) (qr : q<r) : 4*(q+1)≤r+1 := by
    obtain ⟨_,q3,_,i,eq⟩ := hL q hq
    obtain ⟨_,r3,_,j,er⟩ := hL r hr
    have pp := parity q3 r3 eq er
    have ij : i<j := by
      by_contra! ji
      have := Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide : 0<2) ji)
      omega
    have := Nat.mul_le_mul_right z
      (Nat.pow_le_pow_right (by decide : 0<2) (show i+2≤j by omega))
    rw [eq, er]
    rw [pow_add] at this
    nlinarith
  have zlo (q : ℕ) (hq : q∈L) : 2*z≤q+1 := by
    obtain ⟨_,_,oq,i,eq⟩ := hL q hq
    have ine : i≠0 := by
      rintro rfl
      simp only [pow_zero, one_mul] at eq
      obtain ⟨k,hk⟩ := oq
      obtain ⟨l,hl⟩ := oz
      omega
    have low : 2≤2^i := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ i by omega)
    rw [eq]
    exact Nat.mul_le_mul_right _ low
  have cut := geometric L C hC (fun q hq => by have := (hL q hq).1; omega) sep
  have zz := geometric L (2*z) (by omega) zlo sep
  push_cast at zz
  constructor
  · simpa only [div_div] using cut
  · calc
      _ ≤ _ := zz
      _ = _ := by rw [div_div]; field_simp; ring

/-- Changing reciprocal shifts to reciprocal predecessors costs at most one part in ten thousand. -/
theorem fiber {L : Finset ℕ} {z C : ℕ} (hz : 0<z) (hC : 20000≤C) (oz : Odd z)
    (hL : ∀ q∈L, C<q ∧ q%3=1 ∧ Odd q ∧ ∃ i : ℕ, q+1=2^i*z) :
    (∑ q ∈ L, (1:ℚ)/((q:ℚ)-1)) ≤ (10001/10000:ℚ)*(4/3)/C ∧
    (∑ q ∈ L, (1:ℚ)/((q:ℚ)-1)) ≤ (10001/10000:ℚ)*(2/3)/z := by
  have dist : (∑ q ∈ L, (1:ℚ)/((q:ℚ)-1)) ≤
      (10001/10000:ℚ)*(∑ q ∈ L, (1:ℚ)/((q:ℚ)+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hc := (hL q hq).1
    have ql : (20001:ℚ)≤q := by exact_mod_cast (show 20001≤q by omega)
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  obtain ⟨cut,zc⟩ := shifted hz (show 0<C by omega) oz hL
  constructor
  · calc
      _ ≤ _ := dist
      _ ≤ (10001/10000:ℚ)*((4/3)/C) := mul_le_mul_of_nonneg_left cut (by norm_num)
      _ = _ := by ring
  · calc
      _ ≤ _ := dist
      _ ≤ (10001/10000:ℚ)*((2/3)/z) := mul_le_mul_of_nonneg_left zc (by norm_num)
      _ = _ := by ring

end OMA.ThinRepeatedTail

/- The admissible-product estimate follows the merged thin-product reduction
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H2.R2. -/

open scoped BigOperators

namespace OMA.TerminalReciprocals

private theorem linear_le_product (S : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ z ∈ S, 0 ≤ f z) :
    1 + ∑ z ∈ S, f z ≤ ∏ z ∈ S, (1 + f z) := by
  induction S using Finset.induction with
  | empty => simp
  | insert z T hz ih =>
    rw [Finset.sum_insert hz, Finset.prod_insert hz]
    have h := ih (fun t ht => hf t (Finset.mem_insert_of_mem ht))
    have hsum : 0 ≤ ∑ t ∈ T, f t :=
      Finset.sum_nonneg fun t ht => hf t (Finset.mem_insert_of_mem ht)
    have hz' := hf z (Finset.mem_insert_self z T)
    nlinarith [mul_nonneg hz' hsum, mul_le_mul_of_nonneg_left h hz']

theorem card_bound {S : Finset ℕ}
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101/2097) :
    ((S.card : ℚ) + 3) * (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4/2097 := by
  have cmp : ∏ z ∈ S, (1 + ((S.card : ℚ) + 3) / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hzk : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm z hz).2
    have hk0 : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
    have hden : 0 < (z : ℚ) - 2 - S.card := by linarith
    have hzpos : 0 < (z : ℚ) := by linarith
    rw [show 1 + ((S.card : ℚ) + 3) / (z : ℚ) = ((z : ℚ) + S.card + 3) / z by
      field_simp; ring]
    rw [div_le_div_iff₀ hzpos hden]
    nlinarith
  have lin := linear_le_product S (fun z => ((S.card : ℚ) + 3) / (z : ℚ))
    (fun _ _ => by positivity)
  have eqn : ∑ z ∈ S, (((S.card : ℚ) + 3) / (z : ℚ)) =
      ((S.card : ℚ) + 3) * (∑ z ∈ S, 1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

theorem thin_bound {S : Finset ℕ} (hprod : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001/5000) :
    (∑ z ∈ S, 1 / (z : ℚ)) ≤ 1/25000 := by
  have h := linear_le_product S (fun z => 5 / (z : ℚ)) (fun _ _ => by positivity)
  have eqn : ∑ z ∈ S, 5 / (z : ℚ) = 5 * (∑ z ∈ S, 1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

private theorem cutoff {k : ℕ} {X H : ℚ} (hX : X ≤ (2 / 3) * H) (hH : ((k : ℚ) + 3) * H ≤ 4/2097)
    {j : ℕ} (hj : j ≤ k) : X ≤ 8 / (6291 * ((j : ℚ) + 3)) := by
  by_cases hpos : 0 ≤ H
  · have hj' : (j : ℚ) ≤ k := by exact_mod_cast hj
    have prod := mul_le_mul_of_nonneg_right hj' hpos
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hX (show 0 ≤ (j : ℚ) + 3 by positivity)]
  · exact le_trans (by linarith : X ≤ 0) (by positivity)

theorem single_tail {k : ℕ} {X H : ℚ} (hX : X ≤ 4 * k / (3 * 18000000))
    (hX' : X ≤ (2 / 3) * H) (hH : ((k : ℚ) + 3) * H ≤ 4/2097) :
    X ≤ 8 / 836703 ∧ X < 1/101000 := by
  have b : X ≤ 8 / 836703 := by
    by_cases hk : k ≤ 129
    · have : (k : ℚ) ≤ 129 := by exact_mod_cast hk
      linarith
    · exact (cutoff hX' hH (show 130 ≤ k by omega)).trans (by norm_num)
  exact ⟨b, b.trans_lt (by norm_num)⟩

theorem billion_tail {k : ℕ} {X H : ℚ} (hX : X ≤ 4 * k / (3 * 1000000000))
    (hX' : X ≤ (2 / 3) * H) (hH : ((k : ℚ) + 3) * H ≤ 4/2097) :
    (10001 / 10000 : ℚ) * X < 1 / 725000 := by
  by_cases hk : k ≤ 975
  · have : (k : ℚ) ≤ 975 := by exact_mod_cast hk
    linarith
  · have b := cutoff hX' hH (show 976 ≤ k by omega)
    norm_num at b
    linarith

end OMA.TerminalReciprocals

/- Summing the bounds for the fibers of the map sending a terminal to its repeated prime. -/

open scoped BigOperators

namespace OMA.ThinSingleTotal

private theorem cover {S Q : Finset ℕ} {C : ℕ} (hC : 20000 ≤ C)
    (hp : ∀ z ∈ S, z.Prime) (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hQ : ∀ q ∈ Q, C < q ∧ q % 3 = 1 ∧ Odd q ∧ ∃ z ∈ S, ∃ i : ℕ, q + 1 = 2 ^ i * z) :
    (∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) - 1)) ≤
        S.card * ((10001/10000 : ℚ) * (4/3) / C) ∧
    (∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) - 1)) ≤
        ((10001/10000 : ℚ) * (2/3)) * ∑ z ∈ S, 1 / (z : ℚ) := by
  classical
  let tag (q : ℕ) := if h : q ∈ Q then Classical.choose ((hQ q h).2.2.2) else 0
  have tag_spec (q : ℕ) (hq : q ∈ Q) :
      tag q ∈ S ∧ ∃ i : ℕ, q + 1 = 2 ^ i * tag q := by
    simp only [tag, dif_pos hq]
    exact Classical.choose_spec ((hQ q hq).2.2.2)
  let W (q : ℕ) : ℚ := 1 / ((q : ℚ) - 1)
  have partition : (∑ z ∈ S, ∑ q ∈ Q with tag q = z, W q) = ∑ q ∈ Q, W q :=
    Finset.sum_fiberwise_of_maps_to (fun q hq => (tag_spec q hq).1) W
  have pieces (z : ℕ) (hz : z ∈ S) := OMA.ThinRepeatedTail.fiber
    (show 0 < z by have := (hadm z hz).1; omega) hC
    ((hp z hz).odd_of_ne_two (by have := (hadm z hz).1; omega))
    (L := Q.filter (fun q => tag q = z)) (by
      intro q hq
      obtain ⟨mem, heq⟩ := Finset.mem_filter.mp hq
      obtain ⟨hgt, hmod, hodd, _⟩ := hQ q mem
      exact ⟨hgt, hmod, hodd, heq ▸ (tag_spec q mem).2⟩)
  change (∑ q ∈ Q, W q) ≤ _ ∧ (∑ q ∈ Q, W q) ≤ _
  rw [← partition]
  constructor
  · calc
      _ ≤ ∑ _z ∈ S, ((10001/10000 : ℚ) * (4/3) / C) :=
        Finset.sum_le_sum (fun z hz => (pieces z hz).1)
      _ = _ := by simp [nsmul_eq_mul]
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun z hz => (pieces z hz).2.trans_eq (by ring))

theorem bound18 {S Q : Finset ℕ}
    (hp : ∀ z ∈ S, z.Prime) (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101/2097)
    (hQ : ∀ q ∈ Q, 18000000 < q ∧ q % 3 = 1 ∧ Odd q ∧ ∃ z ∈ S, ∃ i : ℕ, q+1 = 2^i*z) :
    (∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) - 1)) < 1/101000 := by
  let W : ℚ := ∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) - 1)
  let H : ℚ := ∑ z ∈ S, 1 / (z : ℚ)
  obtain ⟨h1, h2⟩ := cover (by decide) hp hadm hQ
  change W ≤ _ at h1
  change W ≤ (10001/10000 : ℚ) * (2/3) * H at h2
  change W < _
  have h3 : W / (10001/10000) ≤ 4 * (S.card : ℚ) / (3 * 18000000) := by
    norm_num at h1 ⊢
    linarith
  have h4 : W / (10001/10000) ≤ (2/3)*H := by linarith
  have ha := OMA.TerminalReciprocals.card_bound hadm hprod
  have hb := (OMA.TerminalReciprocals.single_tail h3 h4 ha).1
  linarith

theorem boundBillion {S Q : Finset ℕ}
    (hp : ∀ z ∈ S, z.Prime) (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101/2097)
    (hQ : ∀ q ∈ Q, 1000000000 < q ∧ q % 3 = 1 ∧ Odd q ∧ ∃ z ∈ S, ∃ i : ℕ, q+1 = 2^i*z) :
    (∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) - 1)) < 1/725000 := by
  let W : ℚ := ∑ q ∈ Q, (1 : ℚ) / ((q : ℚ) - 1)
  let H : ℚ := ∑ z ∈ S, 1 / (z : ℚ)
  obtain ⟨h1, h2⟩ := cover (by decide) hp hadm hQ
  change W ≤ _ at h1
  change W ≤ (10001/10000 : ℚ) * (2/3) * H at h2
  change W < _
  have h3 : W / (10001/10000) ≤ 4 * (S.card : ℚ) / (3 * 1000000000) := by
    norm_num at h1 ⊢
    linarith
  have h4 : W / (10001/10000) ≤ (2/3)*H := by linarith
  have ha := OMA.TerminalReciprocals.card_bound hadm hprod
  have hb := OMA.TerminalReciprocals.billion_tail h3 h4 ha
  linarith

end OMA.ThinSingleTotal

/- A finite reciprocal estimate for shifts with at least two odd factors in a thin set. -/

namespace OMA.ThinMulti

open Finset

private theorem pair_sum {α β : Type*} (A : Finset α) (B : Finset β)
    (f : α → ℚ) (g : β → ℚ) :
    ∑ u ∈ A ×ˢ B, f u.1*g u.2 = (∑ x ∈ A, f x)*(∑ y ∈ B, g y) := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

private def words (S : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => insert [] ((S ×ˢ words S n).image (fun t => t.1 :: t.2))

private theorem word_mem {S : Finset ℕ} {l : List ℕ} (n : ℕ) (hl : l.length ≤ n)
    (hs : ∀ z ∈ l, z∈S) : l ∈ words S n := by
  induction n generalizing l with
  | zero =>
    have he : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    simp [words]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons z l =>
      apply Finset.mem_insert.mpr
      right
      apply Finset.mem_image.mpr
      refine ⟨(z,l),Finset.mem_product.mpr ⟨hs z (by simp),ih ?_ ?_⟩,rfl⟩
      · simpa using hl
      · intro v hv
        exact hs v (by simp [hv])

private theorem word_mass (S : Finset ℕ) (hS : (∑ z ∈ S, (z:ℚ)⁻¹) ≤ 1/25000)
    (n : ℕ) : (∑ l ∈ words S n, (l.prod:ℚ)⁻¹) ≤ 25000/24999 := by
  induction n with
  | zero => norm_num [words]
  | succ n ih =>
    have inj : Set.InjOn (fun t : ℕ × List ℕ => t.1 :: t.2) (↑(S ×ˢ words S n)) := by
      rintro ⟨z,l⟩ _ ⟨v,k⟩ _ he
      simpa using he
    have hnil : [] ∉ (S ×ˢ words S n).image (fun t => t.1 :: t.2) := by simp
    rw [words,Finset.sum_insert hnil,Finset.sum_image inj]
    simp only [List.prod_nil, Nat.cast_one, inv_one, List.prod_cons, Nat.cast_mul, mul_inv_rev]
    rw [show (∑ u ∈ S ×ˢ words S n, (u.2.prod:ℚ)⁻¹*(u.1:ℚ)⁻¹)
        = (∑ u ∈ S ×ˢ words S n, (u.1:ℚ)⁻¹*(u.2.prod:ℚ)⁻¹) by
          apply Finset.sum_congr rfl; intro t _; exact mul_comm ..]
    rw [pair_sum S (words S n) (fun z => (z:ℚ)⁻¹) (fun l => (l.prod:ℚ)⁻¹)]
    have h := mul_le_mul hS ih (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
    linarith

private theorem dyadic_mass (n : ℕ) : (∑ i ∈ range n, (1/2:ℚ)^(i+1)) ≤ 1 := by
  simp_rw [pow_succ]
  rw [← Finset.sum_mul]
  have h := geom_sum_mul (1/2:ℚ) n
  have pos : 0 ≤ (1/2:ℚ)^n := by positivity
  linarith

/-- A shift of the form 2^(i+1) times a product of at least two members of S
is counted once, independent of the multiplicities of its factors. -/
theorem double_factor_bound (S Q : Finset ℕ) (hS : (∑ z ∈ S, (z:ℚ)⁻¹) ≤ 1/25000)
    (repr : ∀ q ∈ Q, ∃ (i : ℕ) (l : List ℕ), 2 ≤ l.length ∧
      (∀ z ∈ l, z∈S) ∧ q+1=2^(i+1)*l.prod) :
    (∑ q ∈ Q, 1/((q:ℚ)+1)) ≤ 2/1000000000 := by
  classical
  have rep : ∀ q : ℕ, ∃ (i z w : ℕ) (l : List ℕ), q∈Q →
      z∈S ∧ w∈S ∧ (∀ y∈l, y∈S) ∧ q+1=2^(i+1)*(z*(w*l.prod)) := by
    intro q
    by_cases hq : q∈Q
    · obtain ⟨i,l,hlen,hl,hval⟩ := repr q hq
      cases l with
      | nil => simp at hlen
      | cons z l =>
        cases l with
        | nil => simp at hlen
        | cons w l =>
          exact ⟨i,z,w,l,fun _ => ⟨hl _ (by simp),hl _ (by simp),
            fun y hy => hl y (by simp [hy]),by simpa using hval⟩⟩
    · exact ⟨0,0,0,[],fun h => (hq h).elim⟩
  choose I Z W L spec using rep
  let A := range (Q.sup I+1)
  let D := words S (Q.sup (fun q => (L q).length))
  let G := A ×ˢ (S ×ˢ (S ×ˢ D))
  let f := fun q => (I q,Z q,W q,L q)
  let mass := fun (u : ℕ × ℕ × ℕ × List ℕ) =>
    (1/2:ℚ)^(u.1+1)*((u.2.1:ℚ)⁻¹*((u.2.2.1:ℚ)⁻¹*(u.2.2.2.prod:ℚ)⁻¹))
  have val (q : ℕ) (hq : q∈Q) : 1/((q:ℚ)+1) = mass (f q) := by
    have e : ((q:ℚ)+1) = 2^(I q+1)*((Z q:ℚ)*((W q:ℚ)*((L q).prod:ℚ))) := by
      exact_mod_cast (spec q hq).2.2.2
    simp only [mass,f,e,one_div, mul_inv_rev, ← inv_pow]
    ring
  have inj : Set.InjOn f (↑Q) := by
    intro x hx y hy he
    have ee := congrArg (fun u : ℕ × ℕ × ℕ × List ℕ =>
      2^(u.1+1)*(u.2.1*(u.2.2.1*u.2.2.2.prod))) he
    change 2^(I x+1)*(Z x*(W x*(L x).prod)) =
      2^(I y+1)*(Z y*(W y*(L y).prod)) at ee
    rw [← (spec x hx).2.2.2,← (spec y hy).2.2.2] at ee
    omega
  have sub : Q.image f ⊆ G := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hq)),?_⟩
    apply Finset.mem_product.mpr
    refine ⟨(spec q hq).1,Finset.mem_product.mpr ⟨(spec q hq).2.1,?_⟩⟩
    exact word_mem _ (Finset.le_sup (f:=fun q => (L q).length) hq) (spec q hq).2.2.1
  calc
    (∑ q ∈ Q, 1/((q:ℚ)+1)) = ∑ u ∈ Q.image f, mass u := by
      rw [Finset.sum_image inj]
      exact Finset.sum_congr rfl val
    _ ≤ ∑ u ∈ G, mass u := Finset.sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _ => by dsimp [mass]; positivity)
    _ = (∑ i ∈ A, (1/2:ℚ)^(i+1))*((∑ z ∈ S, (z:ℚ)⁻¹)*
      ((∑ z ∈ S, (z:ℚ)⁻¹)*(∑ l ∈ D, (l.prod:ℚ)⁻¹))) := by
      dsimp only [G,mass]
      rw [pair_sum A (S ×ˢ (S ×ˢ D)) (fun i => (1/2:ℚ)^(i+1))
            (fun u => (u.1:ℚ)⁻¹*((u.2.1:ℚ)⁻¹*(u.2.2.prod:ℚ)⁻¹)),
          pair_sum S (S ×ˢ D) (fun z => (z:ℚ)⁻¹)
            (fun u => (u.1:ℚ)⁻¹*(u.2.prod:ℚ)⁻¹),
          pair_sum S D (fun z => (z:ℚ)⁻¹) (fun l => (l.prod:ℚ)⁻¹)]
    _ ≤ 1*((1/25000)*((1/25000)*(25000/24999))) := by
      gcongr
      · exact dyadic_mass _
      · exact word_mass S hS _
    _ ≤ 2/1000000000 := by norm_num

end OMA.ThinMulti

/- Bounds for the four disjoint classes of large terminal primes. -/

namespace OMA.ThinTerminalTail

open Finset
open scoped Classical

/-- After removing the binary part from a nontiny terminal, the remaining
factor either has one repeated prime or has at least two, with multiplicity. -/
theorem multiple_representation {S : Finset ℕ} {q : ℕ}
    (factor : ∃ i v : ℕ, 0 < i ∧ Odd v ∧ q+1=2^i*v ∧
      ∀ z : ℕ, z.Prime → z∣v → z∈S)
    (notPure : ¬∃ i : ℕ, q+1=2^i)
    (notOne : ¬∃ z ∈ S, ∃ i : ℕ, q+1=2^i*z) :
    ∃ j : ℕ, ∃ l : List ℕ, 2≤l.length ∧ (∀ z∈l,z∈S) ∧ q+1=2^(j+1)*l.prod := by
  obtain ⟨i,v,hi,ov,eq,support⟩ := factor
  have vpos : v ≠ 0 := by obtain ⟨m,hm⟩ := ov; omega
  have facts := Nat.prod_primeFactorsList vpos
  have inS (z : ℕ) (hz : z∈v.primeFactorsList) : z∈S := by
    have pair := (Nat.mem_primeFactorsList vpos).mp hz
    exact support z pair.1 pair.2
  refine ⟨i-1,v.primeFactorsList,?_,inS,?_⟩
  · cases hl : v.primeFactorsList with
    | nil =>
      simp only [hl,List.prod_nil] at facts
      exact (notPure ⟨i,by simpa only [← facts,Nat.mul_one] using eq⟩).elim
    | cons w l =>
      cases l with
      | nil =>
        have hw := inS w (by simp [hl])
        simp only [hl,List.prod_cons,List.prod_nil,Nat.mul_one] at facts
        exact (notOne ⟨w,hw,i,by simpa only [facts] using eq⟩).elim
      | cons b bs => simp
  · rw [facts,show i-1+1=i by omega,eq]

/-- For q above 20001, replacing q+1 by q−1 costs at most 1.0001. -/
theorem distort {Q : Finset ℕ} (lower : ∀ q∈Q, 20001≤q) :
    (∑ q∈Q, (1:ℚ)/((q:ℚ)-1)) ≤ (10001/10000:ℚ) * (∑ q∈Q, (1:ℚ)/((q:ℚ)+1)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have h : (20001:ℚ) ≤ q := by exact_mod_cast lower q hq
  rw [mul_div_assoc',mul_one]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

/-- If every non-Mersenne terminal exceeds L, only Mersenne terminals may
contribute to the reciprocal sum below L. The single repeated-prime and
multiple repeated-prime contributions are estimated separately. -/
theorem upper {S T X : Finset ℕ} {L : ℕ} {A B C D : ℚ}
    (hL : 20001≤L) (exceptional : X.card≤4)
    (classification : ∀ q∈T, q.Prime ∧ 126943≤q ∧ q%3=1 ∧
      (q∉X → ∃ i v : ℕ, 0 < i ∧ Odd v ∧ q+1=2^i*v ∧ ∀ z : ℕ, z.Prime → z∣v → z∈S))
    (large : ∀ q∈T, (¬∃ i : ℕ, q+1=2^i) → L < q)
    (pureBound : (∑ q∈T.filter (fun q => ∃ i : ℕ, q+1=2^i), (1:ℚ)/((q:ℚ)-1)) ≤ A)
    (excBound : ∀ U : Finset ℕ, U.card≤4 → (∀ q∈U,L < q) →
      (∑ q∈U,(1:ℚ)/((q:ℚ)-1)) ≤ B)
    (oneBound : ∀ U : Finset ℕ, (∀ q∈U, L < q ∧ q%3=1 ∧ Odd q ∧
      ∃ z∈S, ∃ i : ℕ, q+1=2^i*z) → (∑ q∈U,(1:ℚ)/((q:ℚ)-1)) ≤ C)
    (manyBound : ∀ U : Finset ℕ, (∀ q∈U, ∃ i : ℕ, ∃ l : List ℕ, 2≤l.length ∧
      (∀ z∈l,z∈S) ∧ q+1=2^(i+1)*l.prod) → (∑ q∈U,(1:ℚ)/((q:ℚ)+1)) ≤ D) :
    (∑ q∈T, (1:ℚ)/((q:ℚ)-1)) ≤ A+B+C+(10001/10000:ℚ)*D := by
  classical
  let M := T.filter (fun q => ∃ i : ℕ, q+1=2^i)
  let U := T.filter (fun q => ¬∃ i : ℕ, q+1=2^i)
  let E := U.filter (fun q=>q∈X)
  let V := U.filter (fun q=>q∉X)
  let J := V.filter (fun q=>∃ z∈S, ∃ i : ℕ, q+1=2^i*z)
  let K := V.filter (fun q=>¬∃ z∈S, ∃ i : ℕ, q+1=2^i*z)
  let w := fun q : ℕ => (1:ℚ)/((q:ℚ)-1)
  have et (q : ℕ) (hq : q∈U) := (Finset.mem_filter.mp hq)
  have ev (q : ℕ) (hq : q∈V) := (Finset.mem_filter.mp hq)
  have sum1 : (∑ q∈M,w q)+(∑ q∈U,w q)=∑ q∈T,w q :=
    Finset.sum_filter_add_sum_filter_not T _ w
  have sum2 : (∑ q∈E,w q)+(∑ q∈V,w q)=∑ q∈U,w q :=
    Finset.sum_filter_add_sum_filter_not U _ w
  have sum3 : (∑ q∈J,w q)+(∑ q∈K,w q)=∑ q∈V,w q :=
    Finset.sum_filter_add_sum_filter_not V _ w
  have eSub : E⊆X := fun q hq => (Finset.mem_filter.mp hq).2
  have smallE := excBound E ((Finset.card_le_card eSub).trans exceptional) (by
    intro q hq
    obtain ⟨ht,hn⟩ := et q (Finset.mem_filter.mp hq).1
    exact large q ht hn)
  have single := oneBound J (by
    intro q hq
    obtain ⟨hv,hz⟩ := Finset.mem_filter.mp hq
    obtain ⟨ht,hn⟩ := et q (ev q hv).1
    obtain ⟨qp,ql,qmod,_⟩ := classification q ht
    exact ⟨large q ht hn,qmod,qp.odd_of_ne_two (by omega),hz⟩)
  have many := manyBound K (by
    intro q hq
    obtain ⟨hv,notOne⟩ := Finset.mem_filter.mp hq
    obtain ⟨hu,hx⟩ := ev q hv
    obtain ⟨ht,hn⟩ := et q hu
    exact multiple_representation ((classification q ht).2.2.2 hx) hn notOne)
  have stretch := distort (Q:=K) (by
    intro q hq
    have hu := (ev q (Finset.mem_filter.mp hq).1).1
    have hqL := large q (et q hu).1 (et q hu).2
    omega)
  change (∑ q∈M,w q) ≤ A at pureBound
  change (∑ q∈E,w q) ≤ B at smallE
  change (∑ q∈J,w q) ≤ C at single
  change (∑ q∈K,w q) ≤ _ at stretch
  change (∑ q∈T,w q) ≤ _
  linarith

end OMA.ThinTerminalTail

/- Absolute cutoffs for terminal primes in the 19423 branch. -/

namespace OMA.ThinCutoffWitness

open scoped Classical

/-- The first terminal is below eighteen million. At least one terminal
with an odd factor in its shift is below one billion. -/
theorem witnesses {S T X : Finset ℕ} (hp : ∀ z∈S, z.Prime)
    (hadm : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (prod : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (thin : ∏ z∈S,(1+5/(z:ℚ)) ≤ 5001/5000)
    (floor : (1/85000:ℚ) < ∑ q∈T,(1:ℚ)/((q:ℚ)-1))
    (exceptional : X.card≤4)
    (classification : ∀ q∈T, q.Prime ∧ 126943≤q ∧ q%3=1 ∧
      (q∉X → ∃ i v : ℕ, 0 < i ∧ Odd v ∧ q+1=2^i*v ∧ ∀ z : ℕ, z.Prime → z∣v → z∈S)) :
    (∃ q∈T, q < 18000000) ∧ (∃ w∈T, w < 1000000000 ∧ ¬∃ i : ℕ, w+1=2^i) := by
  have many (U : Finset ℕ) (repr : ∀ q∈U, ∃ i : ℕ, ∃ l : List ℕ, 2≤l.length ∧
      (∀ z∈l,z∈S) ∧ q+1=2^(i+1)*l.prod) :
      (∑ q∈U, (1:ℚ)/((q:ℚ)+1)) ≤ 2/1000000000 :=
    ThinMulti.double_factor_bound S U (by simpa only [one_div] using
      (TerminalReciprocals.thin_bound thin)) repr
  have ne18 (q : ℕ) (hq : q∈T) : q≠18000000 := by
    intro eq
    have hp := (classification q hq).1
    rw [eq] at hp
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  have neB (q : ℕ) (hq : q∈T) : q≠1000000000 := by
    intro eq
    have hp := (classification q hq).1
    rw [eq] at hp
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    omega
  constructor
  · by_contra! no
    have large (q : ℕ) (hq : q∈T) : 18000000 < q := lt_of_le_of_ne (no q hq) (ne18 q hq).symm
    have pm := @ThinTailSpacing.mersenne_after_cutoff
      (T.filter (fun q => ∃ i : ℕ, q+1=2^i)) 18000000 (by decide)
      (fun q hq => large q (Finset.mem_filter.mp hq).1) (fun q hq => (Finset.mem_filter.mp hq).2)
    have ub := ThinTerminalTail.upper (L:=18000000) (by decide) exceptional classification
      (fun q hq _ => large q hq) pm
      (fun _ hc hg => ThinTailSpacing.four_exceptions (by decide) hc hg)
      (fun _ h => (ThinSingleTotal.bound18 hp hadm prod h).le) many
    exact (not_lt_of_ge (ub.trans (by norm_num))) floor
  · by_contra no
    have large (q : ℕ) (hq : q∈T) (other : ¬∃ i : ℕ, q+1=2^i) : 1000000000 < q := by
      by_contra! low
      exact no ⟨q,hq,lt_of_le_of_ne low (neB q hq),other⟩
    have pm := @ThinTailSpacing.large_mersenne (T.filter (fun q => ∃ i : ℕ, q+1=2^i))
      (fun q hq => (classification q (Finset.mem_filter.mp hq).1).2.1)
      (fun q hq => (classification q (Finset.mem_filter.mp hq).1).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
    have ub := ThinTerminalTail.upper (L:=1000000000) (by decide) exceptional classification
      large pm (fun _ hc hg => ThinTailSpacing.four_exceptions (by decide) hc hg)
      (fun _ h => (ThinSingleTotal.boundBillion hp hadm prod h).le) many
    exact (not_lt_of_ge (ub.trans (by norm_num))) floor

end OMA.ThinCutoffWitness

/- The exact contribution of the ten forced odd simple prime divisors. -/

namespace OMA.ThinTailFixedProduct

theorem fixed_ratio :
    (∏ p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), (1 + (p : ℚ)⁻¹)) =
      (281474976710656/140740892133313 : ℚ) := by decide +kernel

private theorem fixed_primes : ∀ p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p.Prime ∧ p ≠ 2 ∧ p ≤ 19423 := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ p ∈ S, 25000 ≤ p)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n) (h8191 : 8191 ∣ n)
    (h19423 : 19423 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q^2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨
      q = 3967 ∨ q = 8191 ∨ q = 19423) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun p => 19423 < p)
    (1+((2:ℚ)^padicValNat 2 n)⁻¹) * ((281474976710656/140740892133313 : ℚ) *
      (∏ q ∈ Q, (1+(q:ℚ)⁻¹)) * (∏ z ∈ S, (1+((z^(n.factorization z):ℕ):ℚ)⁻¹))) = 2 := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
  let Q := P.filter (fun p => 19423 < p)
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
  have tab : ∀ p ∈ F, p.Prime ∧ p ≠ 2 ∧ p ≤ 19423 := fixed_primes
  have forced : ∀ p ∈ F, p ∣ n := by
    simpa only [F, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] using
      (show 3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧
        607 ∣ n ∧ 3967 ∣ n ∧ 8191 ∣ n ∧ 19423 ∣ n from
        ⟨h3, h5, h7, h19, h31, h223, h607, h3967, h8191, h19423⟩)
  have base : F ⊆ P := by
    intro p hp
    obtain ⟨pr, no2, lo⟩ := tab p hp
    have dv := forced p hp
    have sq : ¬ p^2 ∣ n := fun h => by
      have large := hmin p ((hS p).mpr ⟨pr, no2, h⟩)
      exact (by decide : ¬25000 ≤ 19423) (large.trans lo)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨no2,
      Nat.mem_primeFactors.mpr ⟨pr, dv, hn.2.ne'⟩⟩, sq⟩
  have split : P = F ∪ Q := by
    apply Finset.Subset.antisymm
    · intro p hp
      by_cases large : 19423 < p
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, large⟩)
      · obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hp
        obtain ⟨ne2, pf⟩ := Finset.mem_erase.mp hm
        have h := hsmall p (Nat.prime_of_mem_primeFactors pf) (Nat.dvd_of_mem_primeFactors pf) hs ((le_of_not_gt large).trans_lt (by decide : 19423 < 41348))
        exact Finset.mem_union_left _ (by
          simpa only [F, Finset.mem_insert, Finset.mem_singleton] using h.resolve_left ne2)
    · exact Finset.union_subset base (Finset.filter_subset _ _)
  have disj : Disjoint F Q := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge (tab p hp).2.2) (Finset.mem_filter.mp hq).2
  have odd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1.odd_balance hn h2 S hS
  change (1+((2:ℚ)^padicValNat 2 n)⁻¹) * ((∏ p ∈ P, (1+(p:ℚ)⁻¹)) *
    (∏ z ∈ S, (1+((z^(n.factorization z):ℕ):ℚ)⁻¹))) = 2 at odd
  rw [split, Finset.prod_union disj, show (∏ p ∈ F, (1+(p:ℚ)⁻¹)) =
    (281474976710656/140740892133313 : ℚ) from fixed_ratio] at odd
  exact odd

end OMA.ThinTailFixedProduct

/- A simple odd prime can occur in the successor of at most one simple prime of a unitary perfect number. -/

namespace OMA.ThinTailForest

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem unique_supplier {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime ∧ p ∣ n ∧ ¬ p^2 ∣ n)
    (hr : r.Prime ∧ r ∣ n ∧ ¬ r^2 ∣ n)
    (hq : q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n)
    (q2 : q ≠ 2) (dqp : q ∣ p+1) (dqr : q ∣ r+1) : p = r := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have exp_one (t : ℕ) (ht : t.Prime ∧ t ∣ n ∧ ¬ t^2 ∣ n) : n.factorization t = 1 := by
    have hpos : 1 ≤ n.factorization t :=
      (ht.1.pow_dvd_iff_le_factorization hn0).mp (by simpa using ht.2.1)
    have hlt : ¬ 2 ≤ n.factorization t := fun h =>
      ht.2.2 ((ht.1.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  by_contra hne
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset_iff.mpr ⟨hp.1.mem_primeFactors hp.2.1 hn0,
      Finset.singleton_subset_iff.mpr (hr.1.mem_primeFactors hr.2.1 hn0)⟩
  have hprod := Finset.prod_dvd_prod_of_subset {p, r} n.primeFactors
    (fun t => 1 + t^n.factorization t) hsub
  rw [Finset.prod_pair hne, exp_one p hp, exp_one r hr, pow_one, pow_one,
    prod_eq_two_mul hn] at hprod
  have hsq : q^2 ∣ 2*n := by
    rw [sq]
    exact (mul_dvd_mul (by simpa [Nat.add_comm] using dqp)
      (by simpa [Nat.add_comm] using dqr)).trans hprod
  have hco := ((Nat.coprime_primes hq.1 Nat.prime_two).mpr q2).pow_left 2
  exact hq.2.2 (hco.dvd_of_dvd_mul_left hsq)


/-- Count every nonterminal against one distinct child with at least twice its weight. -/
theorem terminal_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    (∑ p ∈ Q, (1 : ℚ)/((p:ℚ)-1)) ≤ 2 * ∑ p ∈ terminals, (1 : ℚ)/((p:ℚ)-1) := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
  let Q := P.filter (fun q => 19423 < q)
  let T := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
  let w := fun p : ℕ => (1 : ℚ)/((p:ℚ)-1)
  change (∑ p ∈ Q, w p) ≤ 2 * ∑ p ∈ T, w p
  have simple {p : ℕ} (hp : p ∈ Q) : p.Prime ∧ p ∣ n ∧ ¬ p^2 ∣ n := by
    obtain ⟨inP,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨inEr,sq⟩ := Finset.mem_filter.mp inP
    have pf := Finset.mem_of_mem_erase inEr
    exact ⟨Nat.prime_of_mem_primeFactors pf, Nat.dvd_of_mem_primeFactors pf, sq⟩
  have large {p : ℕ} (hp : p ∈ Q) : 19423 < p := (Finset.mem_filter.mp hp).2
  have positive {p : ℕ} (hp : p ∈ Q) : 0 < (p:ℚ) - 1 := by
    have h := (simple hp).1.one_lt
    exact sub_pos.mpr (by exact_mod_cast h)
  let f (p : ℕ) := if h : ∃ q ∈ Q, q ∣ p+1 then h.choose else 0
  have chosen (p : ℕ) (hp : p ∈ Q \ T) : f p ∈ Q ∧ f p ∣ p+1 := by
    obtain ⟨hq,ht⟩ := Finset.mem_sdiff.mp hp
    have some : ∃ q ∈ Q, q ∣ p+1 := by
      by_contra missing
      exact ht (Finset.mem_filter.mpr ⟨hq, fun r hr d => missing ⟨r,hr,d⟩⟩)
    simpa only [f,dif_pos some] using some.choose_spec
  have inject : Set.InjOn f (↑(Q \ T) : Set ℕ) := by
    intro p hp r hr eq
    have hq := (chosen p hp).1
    exact unique_supplier hn (simple (Finset.mem_sdiff.mp hp).1) (simple (Finset.mem_sdiff.mp hr).1)
      (simple hq) (by have := large hq; omega) (chosen p hp).2 (eq ▸ (chosen r hr).2)
  have half (p : ℕ) (hp : p ∈ Q \ T) : 2*w p ≤ w (f p) := by
    obtain ⟨hq, div⟩ := chosen p hp
    have hP := (Finset.mem_sdiff.mp hp).1
    have cop : Nat.Coprime 2 (f p) :=
      (Nat.coprime_primes Nat.prime_two (simple hq).1).mpr (by have := large hq; omega)
    have odd := (simple hP).1.odd_of_ne_two (by have := large hP; omega)
    obtain ⟨u, hu⟩ := odd
    have even : 2 ∣ p+1 := ⟨u+1, by omega⟩
    have double : 2*(f p) ≤ p+1 :=
      Nat.le_of_dvd (by omega) (cop.mul_dvd_of_dvd_of_dvd even div)
    have dbl : (2:ℚ)*(f p) ≤ p+1 := by exact_mod_cast double
    dsimp [w]
    rw [mul_one_div, div_le_div_iff₀ (positive hP) (positive hq)]
    linarith
  have map : (Q \ T).image f ⊆ Q := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact (chosen p hp).1
  have nonterminal : 2 * (∑ p ∈ Q \ T, w p) ≤ ∑ p ∈ Q, w p := calc
    _ ≤ ∑ p ∈ Q \ T, w (f p) := by rw [Finset.mul_sum]; exact Finset.sum_le_sum half
    _ = ∑ p ∈ (Q \ T).image f, w p := (Finset.sum_image inject).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg map (fun p hp _ => by
      dsimp [w]; exact one_div_nonneg.mpr (positive hp).le)
  have partition := Finset.sum_sdiff (f := w) (show T ⊆ Q from Finset.filter_subset _ _)
  linarith

end OMA.ThinTailForest

/- Quantifying the reciprocal mass missing after the forced simple primes are removed. -/

namespace OMA.ThinTailPressure

open Finset

/-- Nonnegative individual excesses give a lower bound for the product. -/
theorem sum_lower (T : Finset ℕ) (w : ℕ → ℚ) (nonneg : ∀p∈T, 0≤w p) :
    1+∑p∈T,w p ≤ ∏p∈T,(1+w p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have rest := ih (fun q hq => nonneg q (mem_insert_of_mem hq))
    have wp := nonneg p (mem_insert_self _ _)
    have wt : 0 ≤ ∑q∈T,w q := sum_nonneg (fun q hq => nonneg q (mem_insert_of_mem hq))
    rw [sum_insert hp,prod_insert hp]
    have mul := mul_le_mul_of_nonneg_left rest (show 0≤1+w p by linarith)
    nlinarith only [mul,mul_nonneg wp wt]

/-- A harmonic upper bound yields an upper bound for a product. -/
theorem product_upper (T : Finset ℕ) (w : ℕ → ℚ) (nonneg : ∀p∈T, 0≤w p) :
    (∏p∈T,(1+w p))*(1-∑p∈T,w p) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have non (q : ℕ) (hq : q∈T) := nonneg q (mem_insert_of_mem hq)
    have rest := ih non
    have wp := nonneg p (mem_insert_self _ _)
    have wt := sum_nonneg non
    have prod : 0 ≤ ∏q∈T,(1+w q) := prod_nonneg (fun q hq => by linarith [non q hq])
    rw [sum_insert hp,prod_insert hp]
    nlinarith only [rest,mul_nonneg prod (mul_nonneg wp (add_nonneg wt wp))]

/-- A thin repeated support contributes at most one part in 625 million to first order. -/
theorem repeated_weight (S : Finset ℕ) (e : ℕ → ℕ)
    (large : ∀z∈S, 25000≤z) (many : ∀z∈S, 2≤e z)
    (thin : ∏z∈S,(1+5/(z:ℚ)) ≤ 5001/5000) :
    ∑z∈S, (((z^e z:ℕ):ℚ))⁻¹ ≤ 1/625000000 := by
  have budget := (sum_lower S (fun z => 5/(z:ℚ)) (fun _ _ => by positivity)).trans thin
  have per (z : ℕ) (hz : z∈S) : (((z^e z:ℕ):ℚ))⁻¹ ≤ (5/(z:ℚ))/125000 := by
    have lo : (25000:ℚ)≤z := by exact_mod_cast large z hz
    have pow := pow_le_pow_right₀ (show (1:ℚ)≤z by linarith) (many z hz)
    have sq : 25000*(z:ℚ) ≤ (z:ℚ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right lo (show (0:ℚ)≤z by positivity)]
    have hpos : 0<25000*(z:ℚ) := by linarith
    calc
      _ ≤ 1/(25000*(z:ℚ)) := by
        rw [Nat.cast_pow, ←one_div]
        exact one_div_le_one_div_of_le hpos (sq.trans pow)
      _ = _ := by ring
  calc
    _ ≤ ∑z∈S,(5/(z:ℚ))/125000 := sum_le_sum per
    _ = (∑z∈S,5/(z:ℚ))/125000 := by rw [Finset.sum_div]
    _ ≤ _ := by linarith

set_option maxHeartbeats 1800000 in
/-- The exact preassigned abundance leaves a positive harmonic requirement on the simple tail. -/
theorem tail_mass {a : ℕ} {Q S : Finset ℕ} {e : ℕ → ℕ}
    (ha : 48≤a) (large : ∀z∈S, 25000≤z) (many : ∀z∈S, 2≤e z)
    (thin : ∏z∈S,(1+5/(z:ℚ)) ≤ 5001/5000)
    (balance : (1+((2:ℚ)^a)⁻¹)*((281474976710656/140740892133313:ℚ)*
      (∏q∈Q,(1+(q:ℚ)⁻¹))*(∏z∈S,(1+(((z^e z:ℕ):ℚ))⁻¹)))=2) :
    (1:ℚ)/41400 < ∑q∈Q,(q:ℚ)⁻¹ := by
  by_contra! small
  have cost := repeated_weight S e large many thin
  have capQ := product_upper Q (fun q => (q:ℚ)⁻¹) (fun _ _ => by positivity)
  have capS := product_upper S (fun z => (((z^e z:ℕ):ℚ))⁻¹) (fun _ _ => by positivity)
  have nonQ : 0 ≤ ∏q∈Q,(1+(q:ℚ)⁻¹) := prod_nonneg fun _ _ => by positivity
  have nonS : 0 ≤ ∏z∈S,(1+(((z^e z:ℕ):ℚ))⁻¹) := prod_nonneg fun _ _ => by positivity
  have ubQ : (∏q∈Q,(1+(q:ℚ)⁻¹)) ≤ 41400/41399 := by
    nlinarith only [capQ,mul_le_mul_of_nonneg_left small nonQ]
  have ubS : (∏z∈S,(1+(((z^e z:ℕ):ℚ))⁻¹)) ≤ 625000000/624999999 := by
    nlinarith only [capS,mul_le_mul_of_nonneg_left cost nonS]
  have binary : 1+((2:ℚ)^a)⁻¹ ≤ 1+((2:ℚ)^48)⁻¹ := by
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
    have hinv := (inv_le_inv₀ (by positivity : 0<(2:ℚ)^a) (by positivity : 0<(2:ℚ)^48)).mpr hpow
    linarith only [hinv]
  have cap : (1+((2:ℚ)^a)⁻¹)*((281474976710656/140740892133313:ℚ)*
      (∏q∈Q,(1+(q:ℚ)⁻¹))*(∏z∈S,(1+(((z^e z:ℕ):ℚ))⁻¹))) ≤
      (1+((2:ℚ)^48)⁻¹)*(281474976710656/140740892133313*(41400/41399)*
        (625000000/624999999)) :=
    mul_le_mul binary (mul_le_mul (mul_le_mul_of_nonneg_left ubQ (by positivity)) ubS nonS
      (by positivity)) (by positivity) (by positivity)
  rw [balance] at cap
  norm_num at cap

/-- If every terminal lies beyond a chosen cutoff, the number of terminals must grow
at least linearly with the cutoff. -/
theorem count_beyond {T : Finset ℕ} {N : ℕ} (hN : 0<N) (large : ∀q∈T,N<q)
    (mass : (1:ℚ)/82800 < ∑q∈T,1/((q:ℚ)-1)) : N < 82800*T.card := by
  have pos : (0:ℚ)<N := by exact_mod_cast hN
  have each (q : ℕ) (hq : q∈T) : (1:ℚ)/((q:ℚ)-1) ≤ 1/(N:ℚ) := by
    apply one_div_le_one_div_of_le pos
    have lower : N+1 ≤ q := large q hq
    have rat : (N:ℚ)+1≤q := by exact_mod_cast lower
    linarith only [rat]
  have total : (∑q∈T,1/((q:ℚ)-1)) ≤ (T.card:ℚ)/N := by
    calc
      _ ≤ ∑_q∈T,(1:ℚ)/N := sum_le_sum each
      _ = _ := by simp [div_eq_mul_inv]
  have cross := (div_lt_div_iff₀ (by norm_num : (0:ℚ)<82800) pos).mp (mass.trans_le total)
  exact_mod_cast (show (N:ℚ)<82800*T.card by linarith only [cross])

end OMA.ThinTailPressure

/- A mandatory positive terminal weight in the thin 19423 branch of Erdős 1052. -/

namespace OMA.ThinTailPressure

open Finset

/-- The ten forced simple primes, binary factor and repeated core leave more than
1/82800 of reciprocal weight on terminal simple primes. -/
theorem terminal_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ p ∈ S, 25000 ≤ p) (ha : 48≤padicValNat 2 n)
    (thin : ∏z∈S,(1+5/(z:ℚ)) ≤ 5001/5000)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n) (h8191 : 8191 ∣ n)
    (h19423 : 19423 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q^2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨
      q = 3967 ∨ q = 8191 ∨ q = 19423) :
    let P := (n.primeFactors.erase 2).filter (fun p=>¬p^2∣n)
    let Q := P.filter (fun q=>19423<q)
    let terminals := Q.filter (fun q=>∀ r ∈ Q, ¬r∣q+1)
    (1:ℚ)/82800 < ∑q∈terminals, 1/((q:ℚ)-1) := by
  classical
  intro P Q terminals
  have h2 : 2 ∣ n := by
    by_contra h
    have z := Nat.factorization_eq_zero_of_not_dvd h
    rw [Nat.factorization_def _ Nat.prime_two] at z
    exact (by decide : ¬48≤0) (z ▸ ha)
  have many (z : ℕ) (hz : z∈S) : 2 ≤ n.factorization z := by
    obtain ⟨pr,_,dv⟩ := (hS z).mp hz
    exact (pr.pow_dvd_iff_le_factorization hn.2.ne').mp dv
  have balance := ThinTailFixedProduct.balance hn h2 S hS hmin h3 h5 h7 h19 h31
    h223 h607 h3967 h8191 h19423 hsmall
  have tail := tail_mass (Q:=Q) ha hmin many thin balance
  have compare : (∑q∈Q,(q:ℚ)⁻¹) ≤ ∑q∈Q,1/((q:ℚ)-1) := by
    apply sum_le_sum
    intro q hq
    have lo : 19423 < q := (mem_filter.mp hq).2
    have low : (1:ℚ) < q := by exact_mod_cast (lt_trans (by decide : 1<19423) lo)
    rw [←one_div]
    exact one_div_le_one_div_of_le (sub_pos.mpr low) (by linarith)
  have forest := ThinTailForest.terminal_weight hn
  change (∑q∈Q,1/((q:ℚ)-1)) ≤ 2*∑q∈terminals,1/((q:ℚ)-1) at forest
  linarith only [tail,compare,forest]

end OMA.ThinTailPressure

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1_H1_R2

/-- A fixed repeated prime dividing the shift of a bounded non-Mersenne terminal. -/
def H1 : Prop := ∀ z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    (∀ q, extra q → 126943 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    (∃ q∈terminals, q < 18000000) → z∈S → z≤500000000 →
    (∃ w∈terminals, w < 1000000000 ∧ (¬∃ i : ℕ, w+1=2^i) ∧ z∣w+1) → terminals.card ≤ B

/-- One of fifteen explicit terminal primes with squarefree odd part in its shift. -/
def H2 : Prop := ∀ w : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    (∀ q, extra q → 126943 ≤ q) →
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p^2 ∣ n)
    let Q := P.filter (fun q => 19423 < q)
    let terminals := Q.filter (fun q => ∀ r ∈ Q, ¬ r ∣ q+1)
    (∃ q∈terminals, q < 18000000) → w∈terminals →
    w∈([126943,155383,262111,1048447,1769281,2031103,7077127,8662657,116916223,233803903,452936191,519962623,554410111,616408327,636452863] : List ℕ) →
    (∃ i d : ℕ, 1 ≤ i ∧ i ≤ 29 ∧ Odd i ∧ 1 < d ∧ Squarefree d ∧ d∣223*3967*8191*19423 ∧
      w+1=2^i*d) → terminals.card ≤ B

private theorem finite_bound (F : ℕ→ℕ) (k : ℕ) : ∃ B : ℕ, ∀ z≤k, F z≤B := by
  refine ⟨(Finset.range (k+1)).sup F,?_⟩
  intro z hz
  exact Finset.le_sup (f:=F) (Finset.mem_range.mpr (by omega))

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1.H1 := by
  classical
  intro one fixed
  let F (z : ℕ) := Classical.choose (one z)
  have fbound (z : ℕ) := Classical.choose_spec (one z)
  let G (w : ℕ) := Classical.choose (fixed w)
  have gbound (w : ℕ) := Classical.choose_spec (fixed w)
  obtain ⟨BF,flim⟩ := finite_bound F 500000000
  obtain ⟨BG,glim⟩ := finite_bound G 1000000000
  refine ⟨max BF BG,?_⟩
  intro n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48
    hthin hmin h8191 h7933 h16381 h19423 hsmall extra hfloor P Q T
  have hm2 : 2∣n := by
    by_contra hn2
    have z := Nat.factorization_eq_zero_of_not_dvd hn2
    rw [Nat.factorization_def _ Nat.prime_two] at z
    exact (by decide : ¬48≤0) (z ▸ h48)
  have hcore (p : ℕ) (hp : p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) : p∣n := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨X,_,xc,data⟩ := OMA.ThinTerminalClassify.classify hn hS hm2 hmin hcore hsmall hfloor
  have pressure := OMA.ThinTailPressure.terminal_mass hn S hS hmin h48 hthin h3 h5 h7 h19 h31 h223 h607 h3967 h8191 h19423 hsmall
  have pressure' : (1/85000:ℚ) < ∑ q∈T,(1:ℚ)/((q:ℚ)-1) :=
    lt_trans (by norm_num : (1/85000:ℚ)<1/82800) pressure
  obtain ⟨small,⟨w,hw,wb,nonmersenne⟩⟩ := OMA.ThinCutoffWitness.witnesses
    (fun z hz => ((hS z).mp hz).1) hadm hprod hthin pressure' xc data
  obtain smallPrime | ⟨candidate,form⟩ := OMA.ThinTerminalClassify.bounded_terminal
    hn hS hm2 hmin hcore hsmall hfloor w hw wb.le nonmersenne
  · obtain ⟨z,hz,zlim,dz⟩ := smallPrime
    have localB := fbound z n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 hthin hmin h8191 h7933 h16381 h19423 hsmall hfloor small hz zlim ⟨w,hw,wb,nonmersenne,dz⟩
    exact (localB.trans (flim z zlim)).trans (le_max_left _ _)
  · have localB := gbound w n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 hthin hmin h8191 h7933 h16381 h19423 hsmall hfloor small hw candidate form
    exact (localB.trans (glim w wb.le)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H1_R1_H1_R2
