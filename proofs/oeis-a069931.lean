import OMAStatements.S_oeis_a069931

/-!
The Bonferroni sieve, Chinese remainder counts, and prime reciprocal estimates
below are adapted from Jared Whalen (@CodeWhale44), in the Open Math Agents
proof of Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.H2.R1.H1, Apache-2.0.
Use the sieve with a growing set of omitted small primes, then count distinct
prime divisors of sigma(n) supplied by primes dividing n exactly once.
-/


/- Finite weighted inclusion-exclusion with an explicit next-term error. -/
namespace ShiftedPrimeBonferroni
open Finset
noncomputable section
variable {α : Type*} [DecidableEq α]

def coeff (S : Finset α) (w : α → ℝ) (k : ℕ) : ℝ :=
  ∑ T ∈ S.powersetCard k, ∏ q ∈ T, w q

def trunc (S : Finset α) (w : α → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range (m+1), (-1:ℝ)^k * coeff S w k

omit [DecidableEq α] in
@[simp] theorem coeff_zero (S : Finset α) (w : α → ℝ) : coeff S w 0 = 1 := by
  simp [coeff,powersetCard_zero]

omit [DecidableEq α] in
@[simp] theorem coeff_empty_succ (w : α → ℝ) (k : ℕ) : coeff ∅ w (k+1)=0 := by
  simp [coeff,powersetCard_eq_empty.mpr (show (∅:Finset α).card < k+1 by simp)]

theorem coeff_succ_insert {a : α} {S : Finset α} (ha : a ∉ S) (w : α → ℝ) (k : ℕ) :
    coeff (insert a S) w (k+1) = coeff S w (k+1) + w a * coeff S w k := by
  classical
  unfold coeff
  rw [powersetCard_succ_insert ha, sum_union, Finset.mul_sum]
  · congr 1
    rw [sum_image]
    · apply sum_congr rfl
      intro T hT
      exact prod_insert (fun ht => ha ((mem_powersetCard.mp hT).1 ht))
    · intro T hT U hU eq
      have nt : a ∉ T := fun ht => ha ((mem_powersetCard.mp hT).1 ht)
      have nu : a ∉ U := fun hu => ha ((mem_powersetCard.mp hU).1 hu)
      simpa [nt,nu] using congrArg (fun V : Finset α => V.erase a) eq
  · apply disjoint_left.mpr
    intro T hT hin
    obtain ⟨U,_,rfl⟩:= mem_image.mp hin
    exact ha ((mem_powersetCard.mp hT).1 (mem_insert_self ..))

omit [DecidableEq α] in
@[simp] theorem trunc_zero (S : Finset α) (w : α → ℝ) : trunc S w 0 = 1 := by
  simp [trunc]

omit [DecidableEq α] in
theorem trunc_succ (S : Finset α) (w : α → ℝ) (m : ℕ) :
    trunc S w (m+1) = trunc S w m + (-1:ℝ)^(m+1) * coeff S w (m+1) := by
  exact sum_range_succ _ _

omit [DecidableEq α] in
@[simp] theorem trunc_empty (w : α → ℝ) (m : ℕ) : trunc ∅ w m = 1 := by
  induction m with
  | zero => simp
  | succ m ih => simp [trunc_succ, ih]

theorem trunc_insert {a : α} {S : Finset α} (ha : a ∉ S) (w : α → ℝ) (m : ℕ) :
    trunc (insert a S) w (m+1) = trunc S w (m+1) - w a * trunc S w m := by
  induction m with
  | zero => simp [trunc_succ,coeff_succ_insert ha]; ring
  | succ m ih =>
    rw [trunc_succ (insert a S), ih, coeff_succ_insert ha, trunc_succ S w (m+1),trunc_succ S w m]
    rw [pow_succ _ (m+1)]
    ring

theorem remainder_bound (S : Finset α) (w : α → ℝ) (hw : ∀ q ∈ S, 0 ≤ w q ∧ w q ≤ 1) (m : ℕ) :
    let rem := (-1:ℝ)^m * (trunc S w m - ∏ q∈S, (1 - w q))
    0 ≤ rem ∧ rem ≤ coeff S w (m+1) := by
  classical
  induction S using Finset.induction_on generalizing m with
  | empty => simp
  | @insert a S ha ih =>
    have hS : ∀ q ∈ S, 0 ≤ w q ∧ w q ≤ 1 := fun q hq => hw q (mem_insert_of_mem hq)
    obtain ⟨a0,a1⟩ := hw a (mem_insert_self ..)
    cases m with
    | zero =>
      have bound:=ih hS 0
      simp only [pow_zero,one_mul,trunc_zero] at bound ⊢
      rw [prod_insert ha,coeff_succ_insert ha,coeff_zero,mul_one]
      constructor
      · nlinarith only [mul_nonneg (sub_nonneg.mpr a1) bound.1, a0]
      · nlinarith only [mul_nonneg a0 bound.1, bound.2]
    | succ m =>
      obtain ⟨lo,hi⟩:=ih hS (m+1)
      obtain ⟨lo',hi'⟩:=ih hS m
      dsimp only
      rw [trunc_insert ha, prod_insert ha, coeff_succ_insert ha]
      have eq : (-1:ℝ)^(m+1) *
          (trunc S w (m+1) - w a * trunc S w m - (1-w a) * ∏q∈S,(1-w q)) =
          (-1:ℝ)^(m+1)*(trunc S w (m+1)-∏q∈S,(1-w q)) +
          w a*((-1:ℝ)^m*(trunc S w m-∏q∈S,(1-w q))) := by rw [pow_succ]; ring
      rw [eq]
      exact ⟨add_nonneg lo (mul_nonneg a0 lo'),add_le_add hi (mul_le_mul_of_nonneg_left hi' a0)⟩

/-- The next omitted elementary coefficient is bounded by a scalar exponential-series term. -/
theorem coeff_factorial (S : Finset α) (w : α → ℝ) (hw : ∀ q ∈ S, 0 ≤ w q) (k : ℕ) :
    coeff S w k * (k.factorial : ℝ) ≤ (∑q ∈ S, w q)^k := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp
  | @insert a S ha ih =>
    have hS : ∀ q ∈ S, 0 ≤ w q := fun q hq => hw q (mem_insert_of_mem hq)
    have a0 := hw a (mem_insert_self ..)
    cases k with
    | zero => simp
    | succ k =>
      let s := ∑ q ∈ S, w q
      have hs : 0 ≤ s := sum_nonneg hS
      have prev := ih hS k
      have next := ih hS (k+1)
      change coeff S w k * (k.factorial:ℝ) ≤ s^k at prev
      change coeff S w (k+1) * ((k+1).factorial:ℝ) ≤ s^(k+1) at next
      have tangent := (Commute.all s (w a)).pow_add_mul_le_add_pow_of_sq_nonneg hs
        (sq_nonneg (w a)) (sq_nonneg (s+w a)) (by linarith) (k+1)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at tangent
      rw [coeff_succ_insert ha, Finset.sum_insert ha]
      change _ ≤ (w a + s) ^ (k+1)
      calc
        _ = (coeff S w (k+1))*((k+1).factorial:ℝ) +
              (((k:ℝ)+1)*w a)*(coeff S w k*(k.factorial:ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; ring
        _ ≤ s^(k+1) + (((k:ℝ)+1)*w a)*s^k :=
          add_le_add next (mul_le_mul_of_nonneg_left prev (by positivity))
        _ ≤ _ := by nlinarith only [tangent,show (w a+s)^(k+1)=(s+w a)^(k+1) by rw [add_comm]]

/-- Comparison of two finite sieve expansions with per-degree discrepancy bounds. -/
theorem finite_sieve {β : Type*} (I : Finset β) (S : Finset α)
    (v : β → α → ℝ) (w : α → ℝ) (e : ℕ → ℝ) (m : ℕ)
    (hm : Even m)
    (hv : ∀ n ∈ I, ∀q∈S, 0 ≤ v n q ∧ v n q ≤ 1)
    (hw : ∀q∈S, 0 ≤ w q ∧ w q ≤ 1)
    (he : ∀ k ≤ m, |(∑n∈I, coeff S (v n) k) - (I.card:ℝ)*coeff S w k| ≤ e k) :
    (∑n∈I, ∏q∈S, (1 - v n q)) ≤
      (I.card:ℝ)*((∏q∈S, (1-w q)) + (∑q∈S,w q)^(m+1)/(m+1).factorial) +
      ∑ k∈range (m+1), e k := by
  classical
  have evenPow : (-1:ℝ)^m = 1 := hm.neg_one_pow
  have shifted (k : ℕ) (hk : k ∈ range (m+1)) :
      (-1:ℝ)^k * (∑n∈I, coeff S (v n) k) ≤
      (I.card:ℝ) * ((-1:ℝ)^k*coeff S w k) + e k := by
    have eq : |(-1:ℝ)^k| = 1 := by simp
    have del := he k (by simpa using Finset.mem_range.mp hk)
    have bound := le_abs_self ((-1:ℝ)^k*((∑n∈I, coeff S (v n) k) - (I.card:ℝ)*coeff S w k))
    rw [abs_mul,eq,one_mul] at bound
    linarith only [bound,del]
  have ind := (remainder_bound S w hw m).2
  simp only [evenPow,one_mul] at ind
  have cf := coeff_factorial S w (fun q hq=>(hw q hq).1) (m+1)
  have pos : 0 < ((m+1).factorial:ℝ) := by positivity
  have ef := (le_div_iff₀ pos).mpr cf
  have approx : trunc S w m ≤ (∏q∈S, (1-w q)) + (∑q∈S,w q)^(m+1)/(m+1).factorial := by
    linarith only [ind,ef]
  calc
    _ ≤ ∑n∈I, trunc S (v n) m := by
      apply sum_le_sum
      intro n hn
      have lo := (remainder_bound S (v n) (hv n hn) m).1
      simpa [evenPow] using lo
    _ = ∑ k∈range (m+1), (-1:ℝ)^k*(∑n∈I, coeff S (v n) k) := by
      unfold trunc
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ k∈range (m+1), ((I.card:ℝ)*((-1:ℝ)^k*coeff S w k)+e k) := sum_le_sum shifted
    _ = (I.card:ℝ)*trunc S w m + ∑ k∈range (m+1),e k := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    _ ≤ _ := by gcongr

end
end ShiftedPrimeBonferroni

/- Discrepancy of finite intervals for periodic bounded weights, and exact CRT densities. -/
namespace ShiftedPrimeCRT
open Finset
noncomputable section

theorem cycle_sum {M : ℕ} [NeZero M] (A : ℕ) (f : ZMod M → ℝ) :
    ∑ i ∈ range M, f (((A+i:ℕ):ZMod M)) = ∑ r, f r := by
  classical
  let equiv : Fin M ≃ ZMod M :=
    {toFun := fun i => (i.val:ZMod M)
     invFun := fun r => ⟨r.val, r.val_lt⟩
     left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
     right_inv := ZMod.natCast_zmod_val}
  calc
    _ = ∑ i : Fin M, f ((A:ZMod M)+equiv i) := by
      change _ = ∑ i : Fin M, (fun n : ℕ => f ((A:ZMod M)+(n:ZMod M))) i.val
      simpa [Nat.cast_add] using
        (Fin.sum_univ_eq_sum_range (fun n : ℕ => f ((A:ZMod M)+(n:ZMod M))) M).symm
    _ = ∑ r : ZMod M, f ((A:ZMod M)+r) := Equiv.sum_comp equiv (fun z => f ((A:ZMod M)+z))
    _ = _ := Equiv.sum_comp (Equiv.addLeft (A:ZMod M)) f

theorem complete_blocks {M : ℕ} [NeZero M] (A t : ℕ) (f : ZMod M → ℝ) :
    ∑ i ∈ range (t*M), f (((A+i:ℕ):ZMod M)) = t * ∑ r, f r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ,add_mul,one_mul]
    congr 1
    simpa [Nat.add_assoc] using cycle_sum (A+t*M) f

theorem periodic_discrepancy {M : ℕ} [NeZero M] (A L : ℕ) (f : ZMod M → ℝ)
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    |(∑ i ∈ range L, f (((A+i:ℕ):ZMod M))) -
      (L:ℝ) * ((∑r,f r)/(M:ℝ))| ≤ M := by
  classical
  let t := L/M
  let r := L%M
  have mp : 0<M := NeZero.pos M
  have divId : t*M+r=L := by simpa [t,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div L M
  have rle : r ≤ M := (Nat.mod_lt L mp).le
  let F := ∑ x,f x
  have F0 : 0≤F := sum_nonneg (fun q _ => (hf q).1)
  have FM : F≤M := by
    calc
      _ ≤ ∑ _ : ZMod M, (1:ℝ) := sum_le_sum (fun q _ => (hf q).2)
      _ = _ := by simp [ZMod.card M]
  let Q := ∑ i∈range r, f (((A+(t*M+i):ℕ):ZMod M))
  have Q0 : 0 ≤ Q := sum_nonneg (fun i _ => (hf _).1)
  have Qr : Q ≤ r := by
    calc
      _ ≤ ∑ _ ∈ range r,(1:ℝ) := sum_le_sum (fun i _ => (hf _).2)
      _ = _ := by simp
  have eqBlock : (∑ i∈range L, f (((A+i:ℕ):ZMod M))) = t*F+Q := by
    rw [←divId,sum_range_add,complete_blocks]
  change |(∑i∈range L,_) - (L:ℝ)*(F/(M:ℝ))|≤M
  rw [eqBlock]
  have mpR : 0<(M:ℝ) := by exact_mod_cast mp
  have mu0 : 0 ≤ F/(M:ℝ) := by positivity
  have mu1 : F/(M:ℝ) ≤ 1 := (div_le_one mpR).mpr FM
  have Lcalc : (L:ℝ) = t*M+r := by exact_mod_cast divId.symm
  have period : (M:ℝ)*(F/(M:ℝ))=F := by field_simp
  have eq : (t:ℝ)*F+Q-L*(F/(M:ℝ))=Q-r*(F/(M:ℝ)) := by
    rw [Lcalc,add_mul,mul_assoc,period];ring
  rw [eq,abs_le]
  have rR : (r:ℝ) ≤ M := by exact_mod_cast rle
  have r0 : (0:ℝ) ≤ r := by positivity
  have h0 := mul_nonneg r0 mu0
  have h1 := mul_le_mul_of_nonneg_left mu1 r0
  constructor <;> linarith only [rR,Q0,Qr,h0,h1]

/-- Products of bounded local weights in coprime moduli have the product of their densities. -/
theorem joint_discrepancy {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    [∀ i, NeZero (d i)] [NeZero (∏i,d i)] (cop : Pairwise (fun i j => Nat.Coprime (d i) (d j)))
    (g : ∀ i, ZMod (d i) → ℝ) (hg : ∀ i r, 0 ≤ g i r ∧ g i r ≤ 1) (A L : ℕ) :
    |(∑ n∈range L, ∏ i, g i (((A+n:ℕ):ZMod (d i)))) -
      (L:ℝ) * (∏ i, (∑ r, g i r) / (d i:ℝ))| ≤ (∏ i,d i:ℕ) := by
  classical
  let e := ZMod.prodEquivPi d cop
  let f (z : ZMod (∏i,d i)) := ∏i, g i ((e z) i)
  have hf (z : ZMod (∏i,d i)) : 0≤f z ∧ f z≤1 := by
    refine ⟨prod_nonneg (fun i _ => (hg _ _).1),?_⟩
    exact (prod_le_prod (fun i _ => (hg i _).1) (fun i _ => (hg i _).2)).trans_eq (by simp)
  have hnat (n : ℕ) : f (n:ZMod (∏i,d i)) = ∏ i, g i (n:ZMod (d i)) := by
    simp only [f,e,ZMod.prodEquivPi_apply,map_natCast]
  have hsum : (∑ z, f z) = ∏ i, ∑ r, g i r := by
    calc
      _ = ∑ z : (∀ i, ZMod (d i)), ∏i, g i (z i) :=
        Equiv.sum_comp e.toEquiv (fun z => ∏i, g i (z i))
      _ = _ := (Fintype.prod_sum g).symm
  have h := periodic_discrepancy A L f hf
  simpa only [hnat,hsum,Finset.prod_div_distrib,Nat.cast_prod] using h

end
end ShiftedPrimeCRT

/- Counts the two marked local residue families of the shifted-prime sieve. -/
namespace ShiftedPrimeResidue
open Finset
def residues (q : ℕ) : Finset ℕ :=
  (range q).image (q * ·) ∪ (Ico 1 q).image (fun k => q*k-1)

theorem mem_residues {q n : ℕ} (hq : 1<q) (hn : n<q^2) :
    n∈residues q ↔ q ∣ n ∨ (q ∣ n+1 ∧ ¬ q^2 ∣ n+1) := by
  have qp : 0<q := by omega
  have q2 : 0<q^2 := pow_pos qp _
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨k,_,rfl⟩:=mem_image.mp h
      exact Or.inl ⟨k,rfl⟩
    · obtain ⟨k,hk,rfl⟩:=mem_image.mp h
      obtain ⟨k1,kq⟩:=mem_Ico.mp hk
      have qk:=Nat.mul_pos qp (show 0<k by omega)
      have eq : q*k-1+1=q*k := by omega
      rw [eq]
      refine Or.inr ⟨⟨k,rfl⟩,fun hd => ?_⟩
      have lower:=Nat.le_of_dvd qk hd
      have upper : q*k<q^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left kq qp
      omega
  · rintro (⟨k,rfl⟩|⟨⟨k,hk⟩,nh⟩)
    · apply mem_union_left
      apply mem_image.mpr
      refine ⟨k,mem_range.mpr ?_,rfl⟩
      rw [pow_two] at hn
      exact Nat.lt_of_mul_lt_mul_left hn
    · have kpos : 0<k := by by_contra! h; simp [show k=0 by omega] at hk
      have n1 : n+1<q^2 := by
        have ne : n+1≠q^2 := fun he=>nh (he ▸ dvd_rfl)
        omega
      have lt : q*k<q*q := by simpa [pow_two,←hk] using n1
      have kq := Nat.lt_of_mul_lt_mul_left lt
      apply mem_union_right
      exact mem_image.mpr ⟨k,mem_Ico.mpr ⟨kpos,kq⟩,by omega⟩

theorem residue_card {q : ℕ} (hq : 1<q) : (residues q).card=2*q-1 := by
  have qp : 0<q := by omega
  let A := (range q).image (q*·)
  let B := (Ico 1 q).image (fun k=>q*k-1)
  have d : Disjoint A B := by
    apply disjoint_left.mpr
    intro n hn hn'
    obtain ⟨i,_,hi⟩:=mem_image.mp hn
    obtain ⟨k,hk,he⟩:=mem_image.mp hn'
    have kpos := (mem_Ico.mp hk).1
    have qk:=Nat.mul_pos qp (show 0<k by omega)
    have dn : q∣n := ⟨i,hi.symm⟩
    have dn' : q∣n+1 := ⟨k,by omega⟩
    have one : q ∣ 1 := (Nat.dvd_add_iff_right dn).mpr dn'
    exact (by have:=Nat.dvd_one.mp one; omega)
  have ac : A.card=q := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left qp h)]
    simp
  have bc : B.card=q-1 := by
    rw [Finset.card_image_iff.mpr]
    · simp
    · intro k hk i hi eq
      have kpos := (mem_Ico.mp hk).1
      have ipos := (mem_Ico.mp hi).1
      have hk' := Nat.mul_pos qp (show 0<k by omega)
      have hi' := Nat.mul_pos qp (show 0 < i by omega)
      change q*k-1=q*i-1 at eq
      apply Nat.eq_of_mul_eq_mul_left qp
      omega
  change (A∪B).card=2*q-1
  rw [card_union_of_disjoint d,ac,bc];omega

theorem mod_mark {q : ℕ} (hq : 1<q) (n : ℕ) :
    n%(q^2)∈residues q ↔ q∣n ∨ (q∣n+1 ∧ ¬q^2∣n+1) := by
  have p2 : 0<q^2 := by positivity
  have d : q ∣ q^2 := by exact dvd_pow_self _ (by decide)
  have eq := Nat.mod_modEq n (q^2)
  rw [mem_residues hq (Nat.mod_lt _ p2),eq.dvd_iff d,(eq.add_right 1).dvd_iff d,
      (eq.add_right 1).dvd_iff (dvd_refl _)]

theorem prime_mark {q : ℕ} (hp : q.Prime) (neq : q≠2) (n : ℕ) :
    n%(q^2)∈residues q ↔ q ∣ n ∨
      q ∈ ((n+1).primeFactors.erase 2).filter (fun q => (n+1).factorization q=1) := by
  rw [mod_mark hp.one_lt]
  have n1 : n+1≠0 := by omega
  have p1:=hp.pow_dvd_iff_le_factorization (k:=1) n1
  have p2:=hp.pow_dvd_iff_le_factorization (k:=2) n1
  rw [pow_one] at p1
  apply or_congr_right
  simp only [mem_filter,mem_erase]
  constructor
  · rintro ⟨hd,nh⟩
    exact ⟨⟨neq,hp.mem_primeFactors hd n1⟩,by have:=p1.mp hd; have:=mt p2.mpr nh;omega⟩
  · rintro ⟨_,eq⟩
    exact ⟨p1.mpr (by omega),fun hd=>by have:=p2.mp hd;omega⟩

end ShiftedPrimeResidue

/- The CRT mean of the concrete shifted-prime mark is 3/4 times (2/q - 1/q²). -/
namespace ShiftedPrimeLocal
open Finset ShiftedPrimeCRT ShiftedPrimeResidue
noncomputable section
def localWeight (q : ℕ) (r : ZMod (q^2)) : ℝ :=
  if r.val ∈ residues q then 3/4 else 0

def mean (q : ℕ) : ℝ := (3/4)*(2/q-1/(q:ℝ)^2)

theorem residue_subset (q : ℕ) (hq : 1<q) : residues q ⊆ range (q^2) := by
  intro n hn
  have qp : 0<q := by omega
  rcases mem_union.mp hn with h|h
  · obtain ⟨k,hk,rfl⟩:=mem_image.mp h
    exact mem_range.mpr (by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left (mem_range.mp hk) qp)
  · obtain ⟨k,hk,rfl⟩:=mem_image.mp h
    have lt:= Nat.mul_lt_mul_of_pos_left (Finset.mem_Ico.mp hk).2 qp
    apply mem_range.mpr
    rw [pow_two];omega

theorem local_mean {q : ℕ} [NeZero (q^2)] (hq : 1<q) :
    (∑r : ZMod (q^2),localWeight q r)/((q^2:ℕ):ℝ)=mean q := by
  have qpos : 0<q := by omega
  have fsum := (cycle_sum (M:=q^2) 0 (localWeight q)).symm
  simp only [Nat.zero_add] at fsum
  have point (n : ℕ) (hn : n∈range (q^2)) :
      localWeight q (n:ZMod (q^2)) = if n∈residues q then (3/4:ℝ) else 0 := by
    simp [localWeight,ZMod.val_natCast_of_lt (mem_range.mp hn)]
  rw [fsum,Finset.sum_congr rfl point,←Finset.sum_filter]
  have eq : (range (q^2)).filter (fun x=>x∈residues q)=residues q := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun h=>⟨residue_subset q hq h,h⟩⟩
  rw [eq,Finset.sum_const,residue_card hq]
  have nn : 1 ≤ 2*q := by omega
  have nz : (q:ℝ) ≠ 0 := by positivity
  rw [nsmul_eq_mul,Nat.cast_sub nn]
  push_cast
  unfold mean
  field_simp

theorem nat_weight {q n : ℕ} (hp : q.Prime) (hq : q≠2) :
    localWeight q (n:ZMod (q^2)) =
      if q ∣ n ∨ q ∈ ((n+1).primeFactors.erase 2).filter (fun q => (n+1).factorization q=1)
      then (3/4:ℝ) else 0 := by
  simp only [localWeight,ZMod.val_natCast,prime_mark hp hq]

theorem product_discrepancy (T : Finset ℕ) (hT : ∀q∈T,q.Prime ∧ q≠2) (A L : ℕ) :
    |(∑n∈range L,∏q∈T,localWeight q (((A+n:ℕ):ZMod (q^2)))) -
      (L:ℝ)*(∏q∈T,mean q)| ≤ (∏ q∈T,q^2:ℕ) := by
  classical
  let d (i : T) := (i.val)^2
  have dp (i : T) : 0 < d i := pow_pos (hT _ i.property).1.pos _
  let inst : ∀i,NeZero (d i) := fun i => ⟨(dp i).ne'⟩
  let instProd : NeZero (∏i,d i) := ⟨(prod_pos (fun i _=>dp i)).ne'⟩
  have cop : Pairwise (fun i j=>Nat.Coprime (d i) (d j)) := by
    intro i j hn
    exact (((Nat.coprime_primes (hT _ i.property).1 (hT _ j.property).1).mpr
      (fun eq=> hn (Subtype.ext eq))).pow_left 2).pow_right 2
  have j := joint_discrepancy d cop (fun i=>localWeight i.val)
    (fun i r=>by dsimp [localWeight];split <;> norm_num) A L
  have eq (i : T) : (∑r : ZMod (d i), localWeight i.val r)/(d i:ℝ) = mean i.val :=
    local_mean (hT _ i.property).1.one_lt
  have wp (n : ℕ) : (∏ i : T, localWeight i.val (((A+n:ℕ):ZMod (d i)))) =
      ∏ q∈T,localWeight q (((A+n:ℕ):ZMod (q^2))) :=
    Finset.prod_coe_sort T (fun q => localWeight q (((A+n:ℕ):ZMod (q^2))))
  have period : (∏ i : T, d i)=∏q∈T,q^2 := Finset.prod_coe_sort T (fun q => q^2)
  simpa only [eq,wp,period,Finset.prod_coe_sort] using j

end
end ShiftedPrimeLocal

/- Finite weighted sieve for shifted primes, with an explicit total discrepancy. -/
namespace ShiftedPrimeEstimate
open Finset ShiftedPrimeBonferroni ShiftedPrimeLocal
noncomputable section

theorem bounded_mean {q : ℕ} (hq : 1<q) : 0 ≤ mean q ∧ mean q ≤ 1 := by
  have hr : (2:ℝ) ≤ q := by exact_mod_cast hq
  have p : 0<(q:ℝ) := by linarith
  have h2 : 0<(q:ℝ)^2 := sq_pos_of_pos p
  have hdiv : 1/(q:ℝ)^2 ≤ 2/q := (div_le_div_iff₀ h2 p).mpr (by nlinarith only [hr, sq_nonneg ((q:ℝ)-1)])
  have hle : (2:ℝ)/q ≤ 1 := (div_le_one p).mpr hr
  have hn : (0:ℝ) ≤ 1/(q:ℝ)^2 := by positivity
  unfold mean
  constructor <;> linarith only [hdiv,hle,hn]

theorem degree_discrepancy {y : ℕ} (S : Finset ℕ) (hS : ∀q∈S, q.Prime ∧ q≠2 ∧ q≤y)
    (A L k : ℕ) :
    |(∑n∈range L, coeff S (fun q=>localWeight q (((A+n:ℕ):ZMod (q^2)))) k) -
      (L:ℝ)*coeff S mean k| ≤ (y:ℝ)^(3*k) := by
  classical
  have cardS : S.card ≤ y := by
    have sub : S⊆Icc 1 y := fun q hq=> mem_Icc.mpr ⟨(hS q hq).1.one_le,(hS q hq).2.2⟩
    simpa using card_le_card sub
  have cc : (S.powersetCard k).card ≤ y^k := by
    rw [card_powersetCard]
    calc
      _ ≤ k.factorial * S.card.choose k := Nat.le_mul_of_pos_left _ k.factorial_pos
      _ = S.card.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose ..).symm
      _ ≤ S.card^k := S.card.descFactorial_le_pow k
      _ ≤ y^k := Nat.pow_le_pow_left cardS _
  let delta (T : Finset ℕ) :=
    (∑n∈range L,∏q∈T, localWeight q (((A+n:ℕ):ZMod (q^2)))) - (L:ℝ)*∏q∈T,mean q
  have each (T : Finset ℕ) (hT : T∈S.powersetCard k) : |delta T|≤(y:ℝ)^(2*k) := by
    obtain ⟨sub,card⟩:=mem_powersetCard.mp hT
    have per := product_discrepancy T (fun q hq=>⟨(hS q (sub hq)).1,(hS q (sub hq)).2.1⟩) A L
    have cap : (∏q∈T,q^2) ≤ (y^2)^T.card :=
      prod_le_pow_card T (fun q=>q^2) (y^2) (fun q hq => Nat.pow_le_pow_left (hS q (sub hq)).2.2 _)
    rw [card,←pow_mul] at cap
    exact per.trans (by exact_mod_cast cap)
  calc
    _ = |∑T∈S.powersetCard k,delta T| := by
      unfold coeff delta
      rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_sub_distrib]
    _ ≤ ∑T∈S.powersetCard k,|delta T| := abs_sum_le_sum_abs _ _
    _ ≤ ∑_∈S.powersetCard k,(y:ℝ)^(2*k) := sum_le_sum each
    _ ≤ (y:ℝ)^k * y^(2*k) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cc) (by positivity)
    _ = _ := by rw [←pow_add]; congr 1;omega

theorem estimate {y : ℕ} (hy : 1≤y) (S : Finset ℕ) (hS : ∀q∈S, q.Prime ∧ q≠2 ∧ q≤y)
    (A L m : ℕ) (hm : Even m) :
    let marks (n : ℕ) := S.filter (fun q=>q ∣ n ∨
      q ∈ ((n+1).primeFactors.erase 2).filter (fun q=>(n+1).factorization q=1))
    (∑n∈Ico A (A+L), 1 / (4:ℝ)^(marks n).card) ≤
      (L:ℝ)*((∏q∈S,(1-mean q))+(∑q∈S,mean q)^(m+1)/(m+1).factorial) +
      (m+1:ℕ)*(y:ℝ)^(3*m) := by
  classical
  intro marks
  let v (n q : ℕ) := localWeight q (((A+n:ℕ):ZMod (q^2)))
  have vv (n q : ℕ) : 0 ≤ v n q ∧ v n q ≤ 1 := by dsimp [v,localWeight]; split <;> norm_num
  have yd : (1:ℝ)≤y := by exact_mod_cast hy
  have errors (k : ℕ) (hk : k ≤ m) :
      |(∑n∈range L, coeff S (v n) k) - ((range L).card:ℝ)*coeff S mean k| ≤ (y:ℝ)^(3*m) := by
    have bd := (degree_discrepancy S hS A L k).trans
      (pow_le_pow_right₀ yd (show 3*k ≤ 3*m by omega))
    simpa only [v,card_range] using bd
  have h := finite_sieve (range L) S v mean (fun _=>(y:ℝ)^(3*m)) m hm
    (fun n _ q _=>vv n q) (fun q hq=>bounded_mean (hS q hq).1.one_lt)
    errors
  have eq (n : ℕ) : (∏q∈S,(1-v n q))=1/(4:ℝ)^(marks (A+n)).card := by
    let P (q : ℕ) := q ∣ A+n ∨
      q ∈ ((A+n+1).primeFactors.erase 2).filter (fun q=>(A+n+1).factorization q=1)
    have localEq (q : ℕ) (hq : q∈S) : 1-v n q =
        if P q then (4:ℝ)⁻¹ else 1 := by
      dsimp only [v,P]
      rw [nat_weight (hS q hq).1 (hS q hq).2.1]
      split <;> norm_num
    rw [prod_congr rfl localEq,←Finset.prod_filter]
    simp [marks,P,one_div]
  simp only [eq,card_range,sum_const,nsmul_eq_mul] at h
  simpa [Finset.sum_Ico_eq_sum_range,Nat.add_comm] using h

end
end ShiftedPrimeEstimate

/- Euler's finite product bounds the harmonic sum without using a prime number theorem. -/
namespace ShiftedPrimeMertens
open Finset
noncomputable section

theorem harmonic_euler (y : ℕ) :
    (harmonic y:ℝ) ≤ ∏ q ∈ (y+1).primesBelow, (1-(q:ℝ)⁻¹)⁻¹ := by
  classical
  let f (n : ℕ) : ℝ := (n:ℝ)⁻¹
  let P := (y+1).primesBelow
  have one : f 1 = 1 := by simp [f]
  have mul {m n : ℕ} (_ : m.Coprime n) : f (m*n) = f m * f n := by simp [f,mul_comm]
  have geom {p : ℕ} (hp : p.Prime) : Summable (fun n : ℕ => ‖f (p^n)‖) := by
    have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have hlt : (p:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ hp1
    have hge : 0≤(p:ℝ)⁻¹ := by positivity
    simpa [f,inv_pow,Real.norm_eq_abs,abs_of_nonneg, hge] using
      summable_geometric_of_lt_one hge hlt
  obtain ⟨_,total⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum one
    (fun h=>mul h) (fun h=>geom h) P
  let t := (Icc 1 y).attach.map ⟨fun (n : ↥(Icc 1 y)) => (⟨n.val,by
    apply Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
    refine ⟨by have:=(mem_Icc.mp n.property).1;omega,?_⟩
    intro p hp
    have hle := (Nat.le_of_dvd (mem_Icc.mp n.property).1 (Nat.dvd_of_mem_primeFactors hp)).trans
      (mem_Icc.mp n.property).2
    exact Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_of_mem_primeFactors hp⟩⟩ : Nat.factoredNumbers P),
    fun a b h=>Subtype.ext (congrArg (fun z : Nat.factoredNumbers P => z.val) h)⟩
  have bound := total.summable.sum_le_tsum t (fun i _=>show 0≤(i.val:ℝ)⁻¹ by positivity)
  change (∑n∈t,f n.val) ≤ _ at bound
  rw [total.tsum_eq] at bound
  have hleft : (∑n∈t, f n.val)=(harmonic y:ℝ) := by
    simp [t,f,harmonic_eq_sum_Icc]
    exact Finset.sum_attach (Icc 1 y) (fun n : ℕ => (n:ℝ)⁻¹)
  have hfilter : P.filter Nat.Prime=P := filter_true_of_mem (fun _ h=>Nat.prime_of_mem_primesBelow h)
  simp only [hleft,hfilter] at bound
  refine bound.trans_eq (prod_congr rfl (fun p hp=>?_))
  have prime := Nat.prime_of_mem_primesBelow hp
  have hp1 : (1:ℝ)<p := by exact_mod_cast prime.one_lt
  have hlt := inv_lt_one_of_one_lt₀ hp1
  have hge : 0≤(p:ℝ)⁻¹ := by positivity
  simpa [f,inv_pow] using tsum_geometric_of_lt_one hge hlt

theorem prime_reciprocal_lower : ∃ B : ℝ, ∀ y : ℕ, 2 ≤ y →
    Real.log (Real.log (y+1:ℕ)) ≤ (∑p∈(y+1).primesBelow,(p:ℝ)⁻¹) + B := by
  let f (n : ℕ) := ((n:ℝ)^2)⁻¹
  have summ : Summable f := Real.summable_nat_pow_inv.mpr (by decide)
  refine ⟨2*∑' n, f n,?_⟩
  intro y hy
  let P := (y+1).primesBelow
  have hp (p : ℕ) (h : p∈P) : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow h).two_le
  have hsmall (p : ℕ) (h : p∈P) : (p:ℝ)⁻¹ ≤ 1/2 :=
    by simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (hp p h)
  have factorPos (p : ℕ) (h : p∈P) : 0 < (1-(p:ℝ)⁻¹)⁻¹ := by
    apply inv_pos.mpr; linarith only [hsmall p h]
  have localBound (p : ℕ) (h : p∈P) :
      Real.log (1-(p:ℝ)⁻¹)⁻¹ ≤ (p:ℝ)⁻¹ + 2*f p := by
    let t := (p:ℝ)⁻¹
    have small : t ≤ 1/2 := hsmall p h
    have tpos : 0≤t := by dsimp [t];positivity
    have zpos : 0<1-t := by linarith only [small]
    have loc := Real.log_le_sub_one_of_pos (inv_pos.mpr zpos)
    have sq : f p=t^2 := by simp [f,t,inv_pow]
    rw [sq]
    change Real.log (1-t)⁻¹ ≤ t+2*t^2
    refine loc.trans ?_
    rw [sub_le_iff_le_add,←one_div,div_le_iff₀ zpos]
    nlinarith only [mul_nonneg (sq_nonneg t) (show 0≤1-2*t by linarith)]
  have y1 : (1:ℝ)<(y+1:ℕ) := by exact_mod_cast (show 1<y+1 by omega)
  have lelog := Real.log_le_log (Real.log_pos y1) ((log_add_one_le_harmonic y).trans (harmonic_euler y))
  change _ ≤ Real.log (∏p∈P,(1-(p:ℝ)⁻¹)⁻¹) at lelog
  rw [Real.log_prod (fun p h => (factorPos p h).ne')] at lelog
  have cmp := sum_le_sum localBound
  rw [sum_add_distrib,←mul_sum] at cmp
  have total := summ.sum_le_tsum P (fun n _=>show 0≤((n:ℝ)^2)⁻¹ by positivity)
  exact (lelog.trans cmp).trans (by linarith only [total])

end
end ShiftedPrimeMertens

/- Quantitative independent Euler-product estimate for all exceptional prime sets. -/
namespace ShiftedPrimeProduct
open Finset ShiftedPrimeMertens ShiftedPrimeLocal
noncomputable section

theorem uniform_product : ∃ B : ℝ, ∀ H : ℝ, ∀ y : ℕ, 2 ≤ y → ∀ E : Finset ℕ,
    (∑ q∈E,(q:ℝ)⁻¹) ≤ H →
    let S := ((y+1).primesBelow.erase 2)\E
    (∏q∈S,(1-mean q)) ≤ Real.exp (B + (3/2)*H) * (Real.log (y+1:ℕ))^(-(3/2:ℝ)) := by
  classical
  let t (q : ℕ) := (q:ℝ)⁻¹
  let f (q : ℕ) := ((q:ℝ)^2)⁻¹
  have summ : Summable f := Real.summable_nat_pow_inv.mpr (by decide)
  obtain ⟨C,lower⟩ := prime_reciprocal_lower
  refine ⟨(3/2)*(C+1/2)+(3/4)*∑' n,f n,?_⟩
  intro H y hy E he S
  let P := (y+1).primesBelow
  have sub : S ⊆ P := fun _ h => (mem_erase.mp (mem_sdiff.mp h).1).2
  have rem : P\S ⊆ insert 2 E := by
    intro p hp
    by_cases h2 : p=2
    · simp [h2]
    by_cases inE : p∈E
    · exact mem_insert_of_mem inE
    exact False.elim ((mem_sdiff.mp hp).2 (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h2,(mem_sdiff.mp hp).1⟩,inE⟩))
  have exc : (∑q∈insert 2 E,t q) ≤ H+1/2 := by
    by_cases h : 2∈E
    · rw [insert_eq_of_mem h];change (∑q∈E,(q:ℝ)⁻¹)≤_; linarith only [he]
    · rw [sum_insert h];change (2:ℝ)⁻¹+(∑q∈E,(q:ℝ)⁻¹)≤_;linarith only [he]
  have d := (sum_le_sum_of_subset_of_nonneg rem (fun q _ _ => show 0 ≤ t q by dsimp [t]; positivity)).trans exc
  have split := sum_sdiff sub (f:=t)
  have low := lower y hy
  change Real.log (Real.log (y+1:ℕ)) ≤ (∑p∈P,t p)+C at low
  have squares := summ.sum_le_tsum S (fun n _ => show 0 ≤ f n by dsimp [f];positivity)
  have mass : (∑q∈S,mean q)=(3/2)*(∑q∈S,t q)-(3/4)*(∑q∈S,f q) := by
    simp only [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    dsimp [mean,t,f]
    ring
  have bounded : -(∑q∈S,mean q) ≤
      ((3/2)*(C+1/2)+(3/4)*∑' n,f n)+(3/2)*H + Real.log (Real.log (y+1:ℕ))*(-(3/2)) := by
    linarith only [low,d,split,mass,squares]
  have y1 : (1:ℝ)<(y+1:ℕ) := by exact_mod_cast (show 1<y+1 by omega)
  calc
    _ ≤ ∏q∈S, Real.exp (-mean q) := by
      apply prod_le_prod
      · intro q hq
        have prime := Nat.prime_of_mem_primesBelow (sub hq)
        exact sub_nonneg.mpr (ShiftedPrimeEstimate.bounded_mean prime.one_lt).2
      · intro q _
        linarith only [Real.add_one_le_exp (-mean q)]
    _ = Real.exp (-(∑q∈S,mean q)) := by rw [←Real.exp_sum,Finset.sum_neg_distrib]
    _ ≤ _ := (Real.exp_le_exp.mpr bounded).trans_eq (by
      rw [Real.exp_add,Real.rpow_def_of_pos (Real.log_pos y1)])

end
end ShiftedPrimeProduct

/- The cutoff scale and conversion of the Euler product to a dyadic power. -/
namespace ShiftedPrimeScale
open Finset ShiftedPrimeLocal ShiftedPrimeProduct
noncomputable section

def y (j : ℕ) : ℕ := ⌊Real.exp ((j * Real.log 2) ^ (4/5:ℝ))⌋₊
def m (j : ℕ) : ℕ := 2*⌈1000*Real.log (j+2:ℕ)⌉₊
def P (j : ℕ) (E : Finset ℕ) : Finset ℕ := (((y j+1).primesBelow.erase 2)\E)
def exponent (j : ℕ) : ℝ := ((j:ℝ)*Real.log 2)^(4/5:ℝ)

theorem cutoff_bounds {j : ℕ} (hj : 2 ≤ j) :
    2 ≤ y j ∧ y j ≤ 2^j ∧ exponent j ≤ Real.log (y j+1:ℕ) := by
  have j2 : (2:ℝ) ≤ j := by exact_mod_cast hj
  have l2 : 1/2 ≤ Real.log 2 := by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢;linarith
  have base : 1 ≤ (j:ℝ)*Real.log 2 := by nlinarith only [l2,j2,mul_nonneg (sub_nonneg.mpr j2) (sub_nonneg.mpr l2)]
  have ex1 : 1 ≤ exponent j := Real.one_le_rpow base (by norm_num)
  have exbase : exponent j ≤ (j:ℝ)*Real.log 2 := by
    simpa [exponent] using Real.rpow_le_rpow_of_exponent_le base (by norm_num : (4/5:ℝ) ≤ 1)
  have ea : (2:ℝ) ≤ Real.exp (exponent j) := by linarith only [Real.add_one_le_exp (exponent j),ex1]
  have eb : Real.exp (exponent j) ≤ (2:ℝ)^j := by
    calc
      _ ≤ Real.exp ((j:ℝ)*Real.log 2) := Real.exp_le_exp.mpr exbase
      _ = _ := by rw [←Real.log_pow,Real.exp_log (by positivity)]
  have ec : Real.exp (exponent j) < (y j:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨(Nat.le_floor_iff' (by decide)).mpr (by exact_mod_cast ea),?_,?_⟩
  · apply Nat.floor_le_of_le
    exact_mod_cast eb
  · have := Real.log_le_log (Real.exp_pos _) ec.le
    simpa only [Real.log_exp,Nat.cast_add,Nat.cast_one] using this


end
end ShiftedPrimeScale

/- A numerical upper bound of harmonic order for the mass of dyadic primes. -/
namespace ShiftedPrimeUpper
open Finset Filter
noncomputable section

def mass (k : ℕ) := ∑ p ∈ Nat.primesLE (2^k), (p:ℝ)⁻¹

theorem mass_mono : Monotone mass := by
  intro a b hab
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le.trans (Nat.pow_le_pow_right (by decide) hab),pr⟩
  · intros;positivity

theorem mass_increment : ∃ K : ℕ, ∀ k ≥ K,
    mass (k+1) ≤ mass k + 16 / ((k:ℝ)+1) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt X (by norm_num : (1:ℝ)<2)
  refine ⟨K,?_⟩
  intro k hk
  have kp : 0 < (k:ℝ)+1 := by positivity
  have two : 0<(2:ℝ)^k := by positivity
  have log2pos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have xle : X ≤ ((2^(k+1):ℕ):ℝ) := by
    push_cast
    exact hK.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have b := hX _ xle
  rw [Nat.floor_natCast] at b
  simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one] at b
  let A := Nat.primesLE (2^k)
  let B := Nat.primesLE (2^(k+1))
  have inc : A ⊆ B := by
    intro p hp
    obtain ⟨lo,pr⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨lo.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)),pr⟩
  have weight (p : ℕ) (hp : p∈B\A) : (p:ℝ)⁻¹ ≤ ((2:ℝ)^k)⁻¹ := by
    obtain ⟨inn,out⟩:=mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primesLE inn
    have lt : 2^k<p := by
      by_contra! le;exact out (Nat.mem_primesLE.mpr ⟨le,pr⟩)
    apply inv_anti₀ two
    exact_mod_cast lt.le
  have sm : (∑p∈B\A,(p:ℝ)⁻¹) ≤ (Nat.primeCounting (2^(k+1)):ℝ)/(2:ℝ)^k := by
    calc
      _ ≤ ∑_∈B\A, ((2:ℝ)^k)⁻¹ := sum_le_sum weight
      _ = ((B\A).card:ℝ)*((2:ℝ)^k)⁻¹ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (B.card:ℝ)*((2:ℝ)^k)⁻¹ := by
        have nc : (B\A).card ≤ B.card := card_le_card sdiff_subset
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast nc) (by positivity)
      _ = _ := by simp [B,Nat.primesLE_card_eq_primeCounting,div_eq_mul_inv]
  have split := sum_sdiff inc (f:=fun p : ℕ=>(p:ℝ)⁻¹)
  change (∑p∈B\A,(p:ℝ)⁻¹)+mass k=mass (k+1) at split
  have log2low : (1:ℝ)/2≤Real.log 2 := by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢; linarith
  have log4high : Real.log 4≤3 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have c : 2*(Real.log 4+1)/Real.log 2 ≤ 16 := (div_le_iff₀ log2pos).mpr (by linarith)
  have mm : (Nat.primeCounting (2^(k+1)):ℝ)/(2:ℝ)^k ≤ 16 / ((k:ℝ)+1) := by
    calc
      _ ≤ ((Real.log 4 + 1)*2^(k+1)/(((k:ℝ)+1)*Real.log 2)) / (2:ℝ)^k :=
        div_le_div_of_nonneg_right b two.le
      _ = (2*(Real.log 4+1)/Real.log 2)/((k:ℝ)+1) := by rw [pow_succ];field_simp
      _ ≤ _ := div_le_div_of_nonneg_right c kp.le
  linarith only [split,sm,mm]

theorem dyadic_harmonic_upper : ∃ C : ℝ, ∀ k : ℕ,
    mass k ≤ C + 16*Real.log (k+2:ℕ) := by
  obtain ⟨K,hK⟩ := mass_increment
  have nonneg (n : ℕ) : 0 ≤ (harmonic n:ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    exact sum_nonneg (fun x _=>by positivity)
  have step (n : ℕ) (hn : K ≤ n) : mass n ≤ mass K + 16*(harmonic n:ℝ) := by
    induction n,hn using Nat.le_induction with
    | base =>
      have nn := nonneg K
      linarith
    | succ n hn ih =>
      have inc := hK n hn
      rw [div_eq_mul_inv] at inc
      rw [harmonic_succ]
      push_cast
      linarith only [inc,ih]
  have all (n : ℕ) : mass n ≤ mass K + 16*(harmonic n:ℝ) := by
    by_cases hn : K ≤ n
    · exact step n hn
    have mono := mass_mono (show n ≤ K by omega)
    have nn := nonneg n
    linarith
  refine ⟨mass K+16,fun k=>?_⟩
  have inc := mass_mono (show k ≤ k+2 by omega)
  have hh := harmonic_le_one_add_log (k+2)
  linarith only [inc,all (k+2),hh]

end
end ShiftedPrimeUpper

/- The first omitted symmetric term is uniformly small at the chosen truncation degree. -/
namespace ShiftedPrimeFactorial
open Finset ShiftedPrimeLocal ShiftedPrimeScale ShiftedPrimeUpper

noncomputable section
theorem mass_upper : ∃ C : ℝ, ∀ j ≥ 2, ∀ E : Finset ℕ,
    (∑q∈P j E, mean q) ≤ C + 24*Real.log (j+2:ℕ) := by
  obtain ⟨C,hC⟩:=dyadic_harmonic_upper
  refine ⟨(3/2)*C,?_⟩
  intro j hj E
  obtain ⟨_,yj,_⟩:=cutoff_bounds hj
  have sub : P j E ⊆ Nat.primesLE (2^j) := by
    intro q hq
    have inc:= (mem_erase.mp (mem_sdiff.mp hq).1).2
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow inc)).trans yj,
      Nat.prime_of_mem_primesBelow inc⟩
  have recip := sum_le_sum_of_subset_of_nonneg sub
    (fun q _ _ => show 0≤(q:ℝ)⁻¹ by positivity)
  change (∑ q ∈ P j E,(q:ℝ)⁻¹) ≤ mass j at recip
  have cmp : (∑q∈P j E, mean q) ≤ (3/2)*(∑q∈P j E,(q:ℝ)⁻¹) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    dsimp [mean]
    rw [div_eq_mul_inv 2 (q:ℝ)]
    have nn : 0 ≤ 1/(q:ℝ)^2 := by positivity
    linarith only [nn]
  linarith only [cmp,recip,hC j]

theorem factorial_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≥ 2, ∀ E : Finset ℕ,
    (∑q∈P j E,mean q)^(m j+1) / (m j+1).factorial ≤ C*(j:ℝ)^(-(6/5:ℝ)) := by
  obtain ⟨B,hB⟩:=mass_upper
  refine ⟨Real.exp (2*B), (Real.exp_pos _).le,?_⟩
  intro j hj E
  let M := ∑q∈P j E,mean q
  let n := m j+1
  let ℓ := Real.log (j+2:ℕ)
  have jpos : 0<(j:ℝ) := by exact_mod_cast (show 0<j by omega)
  have plog : 0≤ℓ := Real.log_nonneg (by exact_mod_cast (show 1≤j+2 by omega))
  have nu : (2000:ℝ)*ℓ ≤ n := by
    have ceil := Nat.le_ceil (1000*ℓ)
    change (2000:ℝ)*ℓ ≤ ((2*⌈1000*ℓ⌉₊+1:ℕ):ℝ)
    push_cast
    linarith
  have ln2 : (1:ℝ)/2≤Real.log 2 := by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢;linarith
  have mpos : 0 ≤ M := by
    apply sum_nonneg
    intro q hq
    have inc := (mem_erase.mp (mem_sdiff.mp hq).1).2
    exact (ShiftedPrimeEstimate.bounded_mean (Nat.prime_of_mem_primesBelow inc).one_lt).1
  have size : M ≤ B + 24*ℓ := hB j hj E
  have rbound : 2*M-(n:ℝ)*Real.log 2 ≤ 2*B + ℓ*(-(6/5:ℝ)) := by
    have lo := mul_le_mul_of_nonneg_left ln2 (by positivity : 0 ≤ (n:ℝ))
    linarith only [lo,nu,size,plog]
  have tay := Real.pow_div_factorial_le_exp (2*M) (mul_nonneg (by norm_num : (0:ℝ)≤2) mpos) n
  have x : 0 < (2:ℝ)^n := by positivity
  calc
    _ ≤ Real.exp (2*M)/(2:ℝ)^n := by
      apply (le_div_iff₀ x).mpr
      rw [mul_pow] at tay
      change M^n/(n.factorial:ℝ)*(2:ℝ)^n ≤ Real.exp (2*M)
      calc
        _ = (2:ℝ)^n * M^n/(n.factorial:ℝ) := by ring
        _ ≤ _ := tay
    _ = Real.exp (2*M-(n:ℝ)*Real.log 2) := by
      rw [Real.exp_sub,←Real.log_pow,Real.exp_log x]
    _ ≤ Real.exp (2*B+ℓ*(-(6/5:ℝ))) := Real.exp_le_exp.mpr rbound
    _ = Real.exp (2*B)*((j+2:ℕ):ℝ)^(-(6/5:ℝ)) := by
      rw [Real.exp_add,Real.rpow_def_of_pos (by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Real.rpow_le_rpow_of_nonpos jpos (by exact_mod_cast (show j≤j+2 by omega)) (by norm_num)

end
end ShiftedPrimeFactorial

/- The CRT interval error is eventually smaller than the required dyadic majorant. -/
namespace CodeWhale44.CRTScale
open Real Filter
open scoped Topology

theorem crt_error_eventually :
    ∀ᶠ j : ℕ in atTop,
      let y := ⌊Real.exp (((j:ℝ)*Real.log 2)^(4/5:ℝ))⌋₊
      let m := 2*⌈1000*Real.log (j+2:ℕ)⌉₊
      ((m+1:ℕ):ℝ)*(y:ℝ)^(3*m) ≤ (2:ℝ)^j*(j:ℝ)^(-(6/5:ℝ)) := by
  have hg : Tendsto (fun j : ℕ => (j:ℝ)^(1/10:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlog2 : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hg.eventually_ge_atTop (150000 / Real.log 2),eventually_ge_atTop 2] with j hscale hj
  let x : ℝ := j
  let U := x^(1/10:ℝ)
  let V := x^(4/5:ℝ)
  let W := x^(9/10:ℝ)
  let m := 2*⌈1000*Real.log (j+2:ℕ)⌉₊
  let y := ⌊Real.exp ((x*Real.log 2)^(4/5:ℝ))⌋₊
  change ((m+1:ℕ):ℝ)*(y:ℝ)^(3*m) ≤ (2:ℝ)^j*x^(-(6/5:ℝ))
  have hx2 : 2≤x := by dsimp [x]; exact_mod_cast hj
  have hx : 0<x := by linarith
  have hx1 : 1≤x := by linarith
  have hu : 1≤U := Real.one_le_rpow hx1 (by norm_num)
  have huv : U*V=W := by dsimp [U,V,W]; rw [← Real.rpow_add hx]; norm_num
  have hwu : W*U=x := by dsimp [W,U]; rw [←Real.rpow_add hx]; norm_num
  have huw : U≤W := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hu0 : 0<U := by linarith
  have hv0 : 0<V := Real.rpow_pos_of_pos hx _
  have hw0 : 0<W := Real.rpow_pos_of_pos hx _
  have hlog : Real.log x ≤ 10*U := by
    have h := Real.log_le_sub_one_of_pos hu0
    change Real.log (x^(1/10:ℝ)) ≤ U-1 at h
    rw [Real.log_rpow hx] at h
    linarith
  have hlog2le : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlshift : Real.log (j+2:ℕ) ≤ 11*U := by
    push_cast
    change Real.log (x+2) ≤ _
    calc
      _ ≤ Real.log (2*x) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2+Real.log x := Real.log_mul (by norm_num) hx.ne'
      _ ≤ _ := by linarith
  have hnon : 0 ≤ 1000*Real.log (j+2:ℕ) := by
    apply mul_nonneg (by norm_num)
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ j+2)
  have hm : (m:ℝ) ≤ 22002*U := by
    have hceil := Nat.ceil_lt_add_one hnon
    dsimp [m]
    push_cast at hceil hlshift ⊢
    linarith only [hceil,hlshift,hu]
  have hy : (y:ℝ) ≤ Real.exp V := by
    apply (Nat.floor_le (Real.exp_pos _).le).trans
    apply Real.exp_le_exp.mpr
    exact Real.rpow_le_rpow (mul_nonneg hx.le hlog2.le) (by nlinarith) (by norm_num)
  have hpoly : ((m+1:ℕ):ℝ)*(y:ℝ)^(3*m) ≤
      Real.exp ((m:ℝ)+1 + ((3*m:ℕ):ℝ)*V) := by
    rw [Real.exp_add,Real.exp_nat_mul]
    apply mul_le_mul _ (pow_le_pow_left₀ (Nat.cast_nonneg y) hy _) (by positivity) (Real.exp_pos _).le
    push_cast
    exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (by linarith))
  have hter : ((3*m:ℕ):ℝ)*V ≤ 66006*W := by
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hm hv0.le,huv]
  have hs : 150000 ≤ U * Real.log 2 := (div_le_iff₀ hlog2).mp hscale
  have hall : 150000*W ≤ (j:ℝ)*Real.log 2 := by
    change 150000*W ≤ x*Real.log 2
    nlinarith only [mul_le_mul_of_nonneg_left hs hw0.le,hwu,
      show W*(U*Real.log 2) = x*Real.log 2 by rw [←mul_assoc,hwu]]
  calc
    _ ≤ Real.exp ((m:ℝ)+1 + ((3*m:ℕ):ℝ)*V) := hpoly
    _ ≤ Real.exp ((j:ℝ)*Real.log 2 + Real.log x * (-(6/5:ℝ))) := by
      apply Real.exp_le_exp.mpr
      linarith only [hm,hu,huw,hlog,hter,hall]
    _ = _ := by rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),Real.rpow_def_of_pos hx]

end CodeWhale44.CRTScale

namespace DivisorGrowth

open Finset Filter
open scoped Topology
noncomputable section

private def excluded (k : ℕ) : Finset ℕ := Nat.primesLE (2 ^ k)
private def lowIndex (k : ℕ) : ℕ := k ^ 1000
private def highIndex (k : ℕ) : ℕ := (lowIndex k) ^ 128

private def markers (k p : ℕ) : Finset ℕ := (p + 1).primeFactors \ excluded k

private theorem log_two_bounds : (1 : ℝ) / 2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  · linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

open ShiftedPrimeScale ShiftedPrimeLocal in
set_option maxHeartbeats 4000000 in
private theorem small_omissions_sieve_product :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ 2, ∀ j ≥ lowIndex k,
      (∏ q ∈ P j (excluded k), (1 - mean q)) ≤ C * (j : ℝ) ^ (-(11 / 10 : ℝ)) := by
  obtain ⟨B, hB⟩ := ShiftedPrimeProduct.uniform_product
  obtain ⟨D, hD⟩ := ShiftedPrimeUpper.dyadic_harmonic_upper
  let L := Real.log 2
  let A := B + (3 / 2 : ℝ) * (D + 16 * L)
  have hL : 0 < L := by dsimp [L]; linarith [log_two_bounds.1]
  refine ⟨Real.exp A * L ^ (-(6 / 5 : ℝ)), by positivity, ?_⟩
  intro k hk j hj
  have hkj : k ≤ lowIndex k := by
    exact le_self_pow₀ (by omega) (by decide)
  have hj2 : 2 ≤ j := hk.trans (hkj.trans hj)
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hjr : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  have hkpos : (0 : ℝ) < k := by linarith
  have hjpos : (0 : ℝ) < j := by linarith
  have hlog₁ : Real.log (k + 2 : ℕ) ≤ L + Real.log k := by
    push_cast
    calc
      _ ≤ Real.log (2 * (k : ℝ)) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := Real.log_mul (by norm_num) hkpos.ne'
  have hlog₂ : 1000 * Real.log k ≤ Real.log j := by
    have hkj' : (k : ℝ) ^ (1000 : ℕ) ≤ j := by exact_mod_cast hj
    have h := Real.log_le_log (pow_pos hkpos _) hkj'
    rw [Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  have hm : (∑ q ∈ excluded k, (q : ℝ)⁻¹) ≤ D + 16 * L + (16 / 1000) * Real.log j := by
    have h := hD k
    change (∑ q ∈ excluded k, (q : ℝ)⁻¹) ≤ _ at h
    linarith only [h, hlog₁, hlog₂]
  obtain ⟨hy, _, hlogy⟩ := cutoff_bounds hj2
  have he : 0 < exponent j := Real.rpow_pos_of_pos (mul_pos hjpos hL) _
  have hpow := Real.rpow_le_rpow_of_nonpos he hlogy (by norm_num : -(3/2:ℝ) ≤ 0)
  have heq : (exponent j) ^ (-(3 / 2 : ℝ)) = L ^ (-(6 / 5 : ℝ)) * (j : ℝ) ^ (-(6 / 5 : ℝ)) := by
    change (((j : ℝ) * L) ^ (4 / 5 : ℝ)) ^ (-(3 / 2 : ℝ)) = _
    rw [← Real.rpow_mul (mul_pos hjpos hL).le]
    norm_num
    rw [Real.mul_rpow hjpos.le hL.le, mul_comm]
  rw [heq] at hpow
  have hprod := hB _ _ hy _ hm
  change (∏ q ∈ P j (excluded k), (1 - mean q)) ≤ _ at hprod
  refine hprod.trans ?_
  have hexp : B + (3/2) * (D + 16 * L + (16/1000) * Real.log j) =
      A + Real.log j * (3 / 125) := by dsimp [A]; ring
  rw [hexp, Real.exp_add, ← Real.rpow_def_of_pos hjpos]
  calc
    _ ≤ (Real.exp A * (j : ℝ) ^ (3 / 125 : ℝ)) *
          (L ^ (-(6 / 5 : ℝ)) * (j : ℝ) ^ (-(6 / 5 : ℝ))) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = Real.exp A * L ^ (-(6 / 5 : ℝ)) * (j : ℝ) ^ (-(147 / 125 : ℝ)) := by
      rw [mul_mul_mul_comm, ← Real.rpow_add hjpos]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)

open ShiftedPrimeScale ShiftedPrimeLocal in
set_option maxHeartbeats 4000000 in
private theorem dyadic_weight_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ j ≥ lowIndex k,
      let S := P j (excluded k)
      let marked (p : ℕ) := S.filter (fun q => q ∣ p ∨
        q ∈ ((p + 1).primeFactors.erase 2).filter (fun q => (p + 1).factorization q = 1))
      (∑ p ∈ Ico (2 ^ j) (2 ^ (j + 1)), (1 : ℝ) / 4 ^ (marked p).card) ≤
        (2 : ℝ) ^ j * (C * (j : ℝ) ^ (-(11 / 10 : ℝ))) := by
  obtain ⟨C₁, hC₁, hprod⟩ := small_omissions_sieve_product
  obtain ⟨C₂, hC₂, hfact⟩ := ShiftedPrimeFactorial.factorial_bound
  obtain ⟨J, hJ⟩ := eventually_atTop.mp CodeWhale44.CRTScale.crt_error_eventually
  refine ⟨C₁ + C₂ + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 J)] with k hk
  intro j hj
  have hk2 : 2 ≤ k := (le_max_left 2 J).trans hk
  have hkj : k ≤ j := (le_self_pow₀ (by omega : 1 ≤ k) (by decide : 1000 ≠ 0)).trans hj
  have hj2 := hk2.trans hkj
  have hy := (cutoff_bounds hj2).1
  have hm : Even (m j) := ⟨_, two_mul _⟩
  let S := P j (excluded k)
  have hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≤ y j := by
    intro q hq
    obtain ⟨hneq, hmem⟩ := mem_erase.mp (mem_sdiff.mp hq).1
    exact ⟨Nat.prime_of_mem_primesBelow hmem, hneq,
      Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow hmem)⟩
  have hs := ShiftedPrimeEstimate.estimate (by omega : 1 ≤ y j) S hS (2 ^ j) (2 ^ j) (m j) hm
  dsimp only at hs
  rw [show (2 : ℕ)^j + 2^j = 2^(j+1) by rw [pow_succ, Nat.mul_two]] at hs
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hs
  have hp := hprod k hk2 j hj
  have hf := hfact j hj2 (excluded k)
  have hcrt := hJ j ((le_max_right 2 J).trans (hk.trans hkj))
  change ((m j+1:ℕ):ℝ)*(y j:ℝ)^(3*m j) ≤ (2:ℝ)^j*(j:ℝ)^(-(6/5:ℝ)) at hcrt
  have hr : (j : ℝ) ^ (-(6 / 5 : ℝ)) ≤ (j : ℝ) ^ (-(11 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ j by omega)) (by norm_num)
  have nn : (0 : ℝ) ≤ 2 ^ j := by positivity
  refine hs.trans ?_
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add hp (hf.trans (mul_le_mul_of_nonneg_left hr hC₂))) nn
  have hd := hcrt.trans (mul_le_mul_of_nonneg_left hr nn)
  dsimp only [S] at hh ⊢
  linarith only [hh, hd]

open ShiftedPrimeScale in
set_option maxHeartbeats 4000000 in
private theorem bounded_exceptional_mass :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ W : Finset ℕ,
      (∀ p ∈ W, p.Prime ∧ 2 ^ lowIndex k ≤ p ∧ (markers k p).card < 128) →
      ∑ p ∈ W, (p : ℝ)⁻¹ ≤ C := by
  classical
  obtain ⟨C, hC, hbound⟩ := dyadic_weight_bound
  let f (j : ℕ) := (j : ℝ) ^ (-(11 / 10 : ℝ))
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨(4 : ℝ)^128 * C * ∑' j, f j, ?_⟩
  filter_upwards [hbound] with k hk
  intro W hW
  let T := W.image (Nat.log 2)
  let V (j : ℕ) := W.filter (fun p => Nat.log 2 p = j)
  have heq : (∑ j ∈ T, ∑ p ∈ V j, (p : ℝ)⁻¹) = ∑ p ∈ W, (p : ℝ)⁻¹ :=
    Finset.sum_fiberwise_of_maps_to (fun _ hp => mem_image_of_mem _ hp) _
  rw [← heq]
  have each (j : ℕ) (hj : j ∈ T) :
      (∑ p ∈ V j, (p : ℝ)⁻¹) ≤ (4 : ℝ)^128 * C * f j := by
    obtain ⟨p, hpW, rfl⟩ := mem_image.mp hj
    -- Work on a single dyadic interval, counting only its exceptional primes.
    let j' := Nat.log 2 p
    have hj' : lowIndex k ≤ j' := Nat.le_log_of_pow_le (by decide) (hW p hpW).2.1
    let I := Ico (2 ^ j') (2 ^ (j' + 1))
    let S := P j' (excluded k)
    let marked (r : ℕ) := S.filter (fun q => q ∣ r ∨
        q ∈ ((r + 1).primeFactors.erase 2).filter (fun q => (r + 1).factorization q = 1))
    let w (r : ℕ) := (1 : ℝ) / 4 ^ (marked r).card
    have sub : V j' ⊆ I := by
      intro r hr
      obtain ⟨hrW, hrj⟩ := mem_filter.mp hr
      have hrp := (hW r hrW).1
      have lo := Nat.pow_log_le_self 2 hrp.ne_zero
      have hi := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) r
      rw [hrj] at lo hi
      exact mem_Ico.mpr ⟨lo, hi⟩
    have hbase : 0 < (2 : ℝ)^j' := by positivity
    have point (r : ℕ) (hr : r ∈ V j') :
        (r : ℝ)⁻¹ ≤ (4 : ℝ)^128 / (2 : ℝ)^j' * w r := by
      have hrI := (mem_Ico.mp (sub hr)).1
      have hrW := (mem_filter.mp hr).1
      have hrp := (hW r hrW).1
      have hsub : marked r ⊆ insert r (markers k r) := by
        intro q hq
        obtain ⟨hqs, hmark⟩ := mem_filter.mp hq
        rcases hmark with hd | hmem
        · have hqp := Nat.prime_of_mem_primesBelow (mem_erase.mp (mem_sdiff.mp hqs).1).2
          exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp hrp).mp hd))
        · exact mem_insert.mpr (Or.inr (mem_sdiff.mpr
            ⟨(mem_erase.mp (mem_filter.mp hmem).1).2, (mem_sdiff.mp hqs).2⟩))
      have hcard : (marked r).card ≤ 128 := by
        have h₁ := card_le_card hsub
        have h₂ := card_insert_le r (markers k r)
        have h₃ := (hW r hrW).2.2
        omega
      have hrInv := inv_anti₀ hbase (by exact_mod_cast hrI : (2 : ℝ)^j' ≤ r)
      have hw : (1 : ℝ) ≤ (4 : ℝ)^128 * w r := by
        dsimp only [w]
        rw [mul_one_div]
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ (marked r).card)).mpr
        simpa only [one_mul] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hcard)
      calc
        _ ≤ ((2 : ℝ)^j')⁻¹ := hrInv
        _ ≤ ((2 : ℝ)^j')⁻¹ * ((4 : ℝ)^128 * w r) := by
          exact le_mul_of_one_le_right (by positivity) hw
        _ = _ := by ring
    calc
      _ ≤ ∑ r ∈ V j', (4 : ℝ)^128 / (2 : ℝ)^j' * w r := sum_le_sum point
      _ ≤ ∑ r ∈ I, (4 : ℝ)^128 / (2 : ℝ)^j' * w r :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold w; positivity)
      _ = (4 : ℝ)^128 / (2 : ℝ)^j' * ∑ r ∈ I, w r := (mul_sum ..).symm
      _ ≤ (4 : ℝ)^128 / (2 : ℝ)^j' * ((2 : ℝ)^j' * (C * f j')) :=
        mul_le_mul_of_nonneg_left (hk j' hj') (by positivity)
      _ = _ := by field_simp [hbase.ne']; ring
  calc
    _ ≤ ∑ j ∈ T, (4 : ℝ)^128 * C * f j := sum_le_sum each
    _ = (4 : ℝ)^128 * C * ∑ j ∈ T, f j := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hf.sum_le_tsum T (fun j _ => by unfold f; positivity)) (by positivity)

end
end DivisorGrowth
namespace DivisorGrowth

open Finset Filter
open scoped Topology Classical
noncomputable section

private def exactPrimeDivisor (p n : ℕ) : Prop := p ∣ n ∧ ¬ p ^ 2 ∣ n

private theorem card_multiples_Icc (N p : ℕ) :
    ((Icc 1 N).filter (fun n => p ∣ n)).card = N / p := by
  rw [← Nat.card_multiples' N p]
  congr 1
  ext n
  simp only [mem_filter, mem_Icc, mem_range]
  omega

private theorem card_exact_multiples (N p : ℕ) :
    (((Icc 1 N).filter (exactPrimeDivisor p)).card : ℝ) =
      ((N / p : ℕ) : ℝ) - ((N / p ^ 2 : ℕ) : ℝ) := by
  let singles := (Icc 1 N).filter (fun n => p ∣ n)
  let multiples := (Icc 1 N).filter (fun n => p ^ 2 ∣ n)
  have hsub : multiples ⊆ singles := by
    intro n hn
    obtain ⟨hI, hd⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hI, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd⟩
  have heq : (Icc 1 N).filter (exactPrimeDivisor p) = singles \ multiples := by
    ext n
    constructor
    · intro hn
      obtain ⟨hi, hd, hnd⟩ := mem_filter.mp hn
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi, hd⟩, fun h => hnd (mem_filter.mp h).2⟩
    · intro hn
      obtain ⟨hs, hns⟩ := mem_sdiff.mp hn
      obtain ⟨hi, hd⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hi, hd, fun h => hns (mem_filter.mpr ⟨hi, h⟩)⟩
  rw [heq, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  simp only [singles, multiples, card_multiples_Icc]

private theorem exact_multiples_lower {N p : ℕ} (hp : p.Prime) (hNp : 4 * p ≤ N) :
    (N : ℝ) / 4 * (p : ℝ)⁻¹ ≤
      ∑ n ∈ Icc 1 N, if exactPrimeDivisor p n then (1 : ℝ) else 0 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpN : 4 ≤ (N : ℝ) / p := (le_div_iff₀ hp0).mpr (by exact_mod_cast hNp)
  have hd := Nat.sub_one_lt_floor ((N : ℝ) / p)
  rw [Nat.floor_div_eq_div] at hd
  have hsquare : (p : ℝ) * 2 ≤ p ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hp2 hp0.le
  have hhalf : (N : ℝ) / ((p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / p / 2 := by
    rw [Nat.cast_pow, div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsquare
  have hfloor := (Nat.cast_div_le (m := N) (n := p ^ 2) (α := ℝ)).trans hhalf
  have he : (N : ℝ) / 4 * (p : ℝ)⁻¹ = (N : ℝ) / p / 4 := by ring
  rw [he, sum_boole, card_exact_multiples]
  linarith

private theorem pair_multiples_upper {N p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) :
    (∑ n ∈ Icc 1 N,
      if exactPrimeDivisor p n ∧ exactPrimeDivisor r n then (1 : ℝ) else 0) ≤
      (N : ℝ) * (p : ℝ)⁻¹ * (r : ℝ)⁻¹ := by
  rw [sum_boole]
  have sub : (Icc 1 N).filter (fun n => exactPrimeDivisor p n ∧ exactPrimeDivisor r n) ⊆
      (Icc 1 N).filter (fun n => p * r ∣ n) := by
    intro n hn
    obtain ⟨hN, hpd, hrd⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hN, ((Nat.coprime_primes hp hr).mpr hne).mul_dvd_of_dvd_of_dvd hpd.1 hrd.1⟩
  calc
    _ ≤ (((Icc 1 N).filter (fun n => p * r ∣ n)).card : ℝ) := by exact_mod_cast card_le_card sub
    _ ≤ (N : ℝ) / ((p * r : ℕ) : ℝ) := by rw [card_multiples_Icc]; exact Nat.cast_div_le
    _ = _ := by rw [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]; ring

private theorem count_occurrences (P : Finset ℕ) (n : ℕ) :
    (∑ p ∈ P, if exactPrimeDivisor p n then (1 : ℝ) else 0) ≤
      (if ∃ p ∈ P, exactPrimeDivisor p n then (1 : ℝ) else 0) +
        ∑ p ∈ P, ∑ r ∈ P.erase p,
          if exactPrimeDivisor p n ∧ exactPrimeDivisor r n then (1 : ℝ) else 0 := by
  classical
  by_cases h : ∃ p ∈ P, exactPrimeDivisor p n
  · obtain ⟨p, hp, hp'⟩ := h
    rw [if_pos (show ∃ r ∈ P, exactPrimeDivisor r n from ⟨p, hp, hp'⟩), sum_boole]
    let S := P.filter (fun p => exactPrimeDivisor p n)
    have hpS : p ∈ S := mem_filter.mpr ⟨hp, hp'⟩
    have he : (S.erase p).card + 1 = S.card := by
      rw [card_erase_of_mem hpS]
      have := card_pos.mpr ⟨p, hpS⟩
      omega
    have hrow : (∑ r ∈ P.erase p,
        if exactPrimeDivisor p n ∧ exactPrimeDivisor r n then (1 : ℝ) else 0) =
        ((S.erase p).card : ℝ) := by
      have hsets : (P.erase p).filter (fun r => exactPrimeDivisor r n) = S.erase p := by
        ext r
        constructor
        · intro hr
          obtain ⟨hrp, he⟩ := mem_filter.mp hr
          obtain ⟨hne, hrP⟩ := mem_erase.mp hrp
          exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hrP, he⟩⟩
        · intro hr
          obtain ⟨hne, hrs⟩ := mem_erase.mp hr
          obtain ⟨hrP, he⟩ := mem_filter.mp hrs
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hrP⟩, he⟩
      simp only [hp', true_and, sum_boole, hsets]
    have hs := single_le_sum (f := fun p => ∑ r ∈ P.erase p,
        if exactPrimeDivisor p n ∧ exactPrimeDivisor r n then (1 : ℝ) else 0)
        (fun p _ => sum_nonneg fun r _ => by split <;> norm_num) hp
    rw [hrow] at hs
    have hcast : ((S.erase p).card : ℝ) + 1 = S.card := by exact_mod_cast he
    change (S.card : ℝ) ≤ _
    linarith
  · rw [if_neg h, sum_eq_zero]
    · exact add_nonneg le_rfl (sum_nonneg fun p _ => sum_nonneg fun r _ => by split <;> norm_num)
    · intro p hp
      exact if_neg (fun hd => h ⟨p, hp, hd⟩)

set_option maxHeartbeats 4000000 in
private theorem occupancy_lower (N : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 4 * p ≤ N)
    (hmass : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 1 / 8) :
    (N : ℝ) / 8 * (∑ p ∈ P, (p : ℝ)⁻¹) ≤
      ∑ n ∈ Icc 1 N, if ∃ p ∈ P, exactPrimeDivisor p n then (1 : ℝ) else 0 := by
  classical
  let mass := ∑ p ∈ P, (p : ℝ)⁻¹
  have hm : 0 ≤ mass := sum_nonneg fun _ _ => by positivity
  have hsingle : (N : ℝ) / 4 * mass ≤
      ∑ n ∈ Icc 1 N, ∑ p ∈ P, if exactPrimeDivisor p n then (1 : ℝ) else 0 := by
    dsimp only [mass]
    rw [mul_sum, sum_comm]
    exact sum_le_sum fun p hp => exact_multiples_lower (hP p hp).1 (hP p hp).2
  have hpair : (∑ n ∈ Icc 1 N, ∑ p ∈ P, ∑ r ∈ P.erase p,
      if exactPrimeDivisor p n ∧ exactPrimeDivisor r n then (1 : ℝ) else 0) ≤
      (N : ℝ) * mass * mass := by
    rw [sum_comm]
    calc
      _ = ∑ p ∈ P, ∑ r ∈ P.erase p, ∑ n ∈ Icc 1 N,
          if exactPrimeDivisor p n ∧ exactPrimeDivisor r n then (1 : ℝ) else 0 :=
        sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ p ∈ P, ∑ r ∈ P.erase p, (N : ℝ) * (p : ℝ)⁻¹ * (r : ℝ)⁻¹ := by
        refine sum_le_sum fun p hp => sum_le_sum fun r hr => ?_
        obtain ⟨hne, hr'⟩ := mem_erase.mp hr
        exact pair_multiples_upper (hP p hp).1 (hP r hr').1 hne.symm
      _ ≤ ∑ p ∈ P, ∑ r ∈ P, (N : ℝ) * (p : ℝ)⁻¹ * (r : ℝ)⁻¹ :=
        sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
      _ = _ := by simp only [mass, ← mul_sum, ← sum_mul]
  have hcount := sum_le_sum (s := Icc 1 N) fun n _ => count_occurrences P n
  rw [sum_add_distrib] at hcount
  have hpair' := hpair.trans (mul_le_mul_of_nonneg_left hmass (mul_nonneg (by positivity) hm))
  change _ ≤ (N : ℝ) * mass * (1 / 8) at hpair'
  change (N : ℝ) / 8 * mass ≤ _
  linarith only [hsingle, hcount, hpair']

private theorem progression_reciprocal_upper {q Y : ℕ} (hq : 0 < q) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p ∧ p ≤ Y ∧ q ∣ p + 1) :
    (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 2 / (q : ℝ) * (1 + Real.log (Y + 1 : ℕ)) := by
  let f (p : ℕ) := (p + 1) / q
  have hmul (p : ℕ) (hp : p ∈ P) : q * f p = p + 1 :=
    Nat.mul_div_cancel' (hP p hp).2.2
  have hinj : Set.InjOn f P := by
    intro p hp r hr h
    have := hmul p hp
    rw [h, hmul r hr] at this
    omega
  have hsub : P.image f ⊆ Icc 1 (Y + 1) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    have hpos : f p ≠ 0 := by
      intro ho
      simpa [ho] using hmul p hp
    exact mem_Icc.mpr ⟨by omega, (Nat.div_le_self ..).trans (Nat.succ_le_succ (hP p hp).2.1)⟩
  calc
    _ ≤ ∑ p ∈ P, (2 / (q : ℝ)) * (f p : ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      have hpos : (0 : ℝ) < p := by
        exact_mod_cast (zero_lt_one.trans_le (hP p hp).1)
      have h := congrArg (fun n : ℕ => (n : ℝ)) (hmul p hp)
      push_cast at h
      calc
        (p : ℝ)⁻¹ = 1 / (p : ℝ) := (one_div _).symm
        _ ≤ 2 / ((p : ℝ) + 1) := (div_le_div_iff₀ hpos (by positivity)).mpr (by
          have h₁ : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1
          linarith)
        _ = _ := by simp only [← h, div_eq_mul_inv, mul_inv_rev]; ring
    _ = ∑ z ∈ P.image f, (2 / (q : ℝ)) * (z : ℝ)⁻¹ :=
      (sum_image (f := fun z : ℕ => (2 / (q : ℝ)) * (z : ℝ)⁻¹) hinj).symm
    _ ≤ ∑ z ∈ Icc 1 (Y + 1), (2 / (q : ℝ)) * (z : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log (Y + 1)

private def outputPrimes (k : ℕ) (F : Finset ℕ) := F.biUnion (markers k)
private def inputPrimes (k : ℕ) (F : Finset ℕ) (q : ℕ) :=
  F.filter (fun p => q ∈ markers k p)
private def represented (k : ℕ) (F : Finset ℕ) (n : ℕ) :=
  (outputPrimes k F).filter (fun q => ∃ p ∈ inputPrimes k F q, exactPrimeDivisor p n)

set_option maxHeartbeats 4000000 in
private theorem represented_average (k N : ℕ) (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ 4 * p ≤ N ∧ 128 ≤ (markers k p).card)
    (hm : ∀ q ∈ outputPrimes k F, (∑ p ∈ inputPrimes k F q, (p : ℝ)⁻¹) ≤ 1 / 8) :
    (N : ℝ) * 16 * (∑ p ∈ F, (p : ℝ)⁻¹) ≤
      ∑ n ∈ Icc 1 N, ((represented k F n).card : ℝ) := by
  let Q := outputPrimes k F
  have hswap : (∑ q ∈ Q, ∑ p ∈ inputPrimes k F q, (p : ℝ)⁻¹) =
      ∑ p ∈ F, ((markers k p).card : ℝ) * (p : ℝ)⁻¹ := by
    simp only [inputPrimes, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h : Q.filter (fun q => q ∈ markers k p) = markers k p := by
      ext q
      exact ⟨fun h => (mem_filter.mp h).2, fun h =>
        mem_filter.mpr ⟨mem_biUnion.mpr ⟨p, hp, h⟩, h⟩⟩
    rw [h]
  calc
    _ = (N : ℝ) / 8 * (∑ p ∈ F, (128 : ℝ) * (p : ℝ)⁻¹) := by rw [← mul_sum]; ring
    _ ≤ (N : ℝ) / 8 * (∑ p ∈ F, (↑((markers k p).card) : ℝ) * (p : ℝ)⁻¹) := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (by exact_mod_cast (hF p hp).2.2) (by positivity))
        (by positivity)
    _ = ∑ q ∈ Q, (N : ℝ) / 8 * (∑ p ∈ inputPrimes k F q, (p : ℝ)⁻¹) := by rw [← hswap, mul_sum]
    _ ≤ ∑ q ∈ Q, ∑ n ∈ Icc 1 N,
        if ∃ p ∈ inputPrimes k F q, exactPrimeDivisor p n then (1 : ℝ) else 0 := by
      refine sum_le_sum fun q hq => occupancy_lower N _ (fun p hp => ?_) (hm q hq)
      obtain ⟨hprime, hsize, _⟩ := hF p (mem_filter.mp hp).1
      exact ⟨hprime, hsize⟩
    _ = _ := by rw [sum_comm]; simp only [sum_boole, represented, Q]

set_option maxHeartbeats 4000000 in
private theorem represented_divisor_bound (k n : ℕ) (F : Finset ℕ)
    (hn : n ≠ 0) (hF : ∀ p ∈ F, p.Prime) :
    2 ^ (represented k F n).card ≤ (n.divisors.sum id).divisors.card := by
  let s := n.divisors.sum id
  have hs : s ≠ 0 := by
    simpa only [s, ArithmeticFunction.sigma_one_apply, id_eq] using
      (ArithmeticFunction.sigma_pos 1 n hn).ne'
  let W := represented k F n
  have hsub : W ⊆ s.primeFactors := by
    intro q hq
    obtain ⟨_, p, hp, hclean⟩ := mem_filter.mp hq
    have hpF := hF p (mem_filter.mp hp).1
    have hqmem : q ∈ (p + 1).primeFactors := (mem_sdiff.mp (mem_filter.mp hp).2).1
    have hpdiv : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpF, hclean.1, hn⟩
    have hpf : n.factorization p = 1 := by
      have hlo := (hpF.dvd_iff_one_le_factorization hn).mp hclean.1
      have hhi := mt (hpF.pow_dvd_iff_le_factorization hn).mpr hclean.2
      omega
    have hps : p + 1 ∣ s := by
      change p + 1 ∣ ∑ d ∈ n.divisors, d
      rw [Nat.sum_divisors hn]
      have h := dvd_prod_of_mem (fun p : ℕ => ∑ j ∈ range (n.factorization p+1), p^j) hpdiv
      simpa [hpf, sum_range_succ, add_comm 1 p] using h
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hqmem, (Nat.dvd_of_mem_primeFactors hqmem).trans hps, hs⟩
  change (2 : ℕ) ^ W.card ≤ s.divisors.card
  rw [Nat.card_divisors hs, ← prod_const]
  calc
    _ ≤ ∏ q ∈ W, (s.factorization q + 1) := by
      refine Finset.prod_le_prod' fun q hq => ?_
      have := (Nat.prime_of_mem_primeFactors (hsub hq)).factorization_pos_of_dvd hs
        (Nat.dvd_of_mem_primeFactors (hsub hq))
      omega
    _ ≤ _ := prod_le_prod_of_subset_of_one_le' hsub fun _ _ _ => by omega

end
end DivisorGrowth
open Finset Filter OMA.S_oeis_a069931

private theorem sum_divisors_le_mul_self (n : ℕ) : n.divisors.sum id ≤ n * n := by
  have contained : n.divisors ⊆ Icc 1 n := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
        (Nat.mem_divisors.mp hd).1⟩
  calc
    n.divisors.sum id ≤ n.divisors.sum (fun _ => n) :=
      sum_le_sum fun d hd => (mem_Icc.mp (contained hd)).2
    _ = n.divisors.card * n := by simp
    _ ≤ (Icc 1 n).card * n := Nat.mul_le_mul_right n (card_le_card contained)
    _ = n * n := by simp [Nat.card_Icc]

private theorem count_small_divisors (n : ℕ) :
    (n.divisors.sum id).divisors.card ≤ 2 * a n := by
  let s := n.divisors.sum id
  have hs : s ≤ n * n := sum_divisors_le_mul_self n
  let small := (Icc 1 n).filter (fun k => k ∣ s)
  have part : s.divisors.filter (fun k => k ≤ n) ⊆ small := by
    intro d hd
    obtain ⟨hd, hn⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hn⟩,
      (Nat.mem_divisors.mp hd).1⟩
  have large : (s.divisors.filter (fun k => ¬ k ≤ n)).card ≤ small.card := by
    apply card_le_card_of_injOn (fun d => s / d)
    · intro d hd
      obtain ⟨hd, hdn⟩ := mem_filter.mp hd
      obtain ⟨hdvd, hs0⟩ := Nat.mem_divisors.mp hd
      have hprod := Nat.mul_div_cancel' hdvd
      have hq : 0 < s / d := by
        by_contra! hq
        have hz := Nat.eq_zero_of_le_zero hq
        exact hs0 (by simpa only [hz, mul_zero] using hprod.symm)
      have hle : s / d ≤ n := by
        by_contra! hgt
        have hmul := Nat.mul_lt_mul_of_lt_of_le hgt
          (le_of_not_ge hdn) (Nat.pos_of_mem_divisors hd)
        rw [mul_comm (s / d) d, hprod] at hmul
        exact (not_lt_of_ge hs) hmul
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hq, hle⟩,
        ⟨d, by simpa [Nat.mul_comm] using hprod.symm⟩⟩
    · intro d hd e he h
      have hdvd := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      have hedvd := (Nat.mem_divisors.mp (mem_filter.mp he).1).1
      have hp := Nat.mul_div_cancel' hdvd
      have hq := Nat.mul_div_cancel' hedvd
      change s / d = s / e at h
      rw [h] at hp
      have hpos : 0 < s / e := by
        by_contra! hpos
        have he0 := Nat.eq_zero_of_le_zero hpos
        have hz := (Nat.mem_divisors.mp (mem_filter.mp he).1).2
        exact hz (by simpa only [he0, mul_zero] using hq.symm)
      exact Nat.eq_of_mul_eq_mul_right hpos (hp.trans hq.symm)
  change s.divisors.card ≤ 2 * small.card
  have hsum := card_filter_add_card_filter_not (s := s.divisors) (p := fun k => k ≤ n)
  have hpart := card_le_card part
  omega


namespace DivisorGrowth

open Finset Filter
open scoped Topology Classical
open OMA.S_oeis_a069931
noncomputable section

private def sourceCutoff (k : ℕ) : ℕ := 2 ^ highIndex k
private def sampleSize (k : ℕ) : ℕ := 2 ^ (4 * highIndex k)

private def goodPrimes (k : ℕ) : Finset ℕ :=
  (Nat.primesLE (sourceCutoff k)).filter
    (fun p => 2 ^ lowIndex k ≤ p ∧ 128 ≤ (markers k p).card)

private theorem lowIndex_tendsto : Tendsto lowIndex atTop atTop := by
  exact tendsto_pow_atTop (by decide : 1000 ≠ 0)

private theorem lowIndex_log_tendsto :
    Tendsto (fun k : ℕ => Real.log (lowIndex k : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp lowIndex_tendsto)

set_option maxHeartbeats 4000000 in
private theorem good_prime_mass :
    ∀ᶠ k : ℕ in atTop,
      64 * Real.log (lowIndex k) ≤ ∑ p ∈ goodPrimes k, (p : ℝ)⁻¹ := by
  obtain ⟨B, hB⟩ := ShiftedPrimeMertens.prime_reciprocal_lower
  obtain ⟨D, hD⟩ := ShiftedPrimeUpper.dyadic_harmonic_upper
  obtain ⟨C, hC⟩ := bounded_exceptional_mass
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  filter_upwards [hC, lowIndex_tendsto.eventually_ge_atTop 2,
    lowIndex_log_tendsto.eventually_ge_atTop ((B + D + 16 * L + C - Real.log L) / 48)]
    with k hk hj hlarge
  let J := lowIndex k
  let Y := sourceCutoff k
  let A := Nat.primesLE Y
  let W := A.filter (fun p => 2 ^ J ≤ p)
  let E := W.filter (fun p => (markers k p).card < 128)
  have hW : W ⊆ A := filter_subset _ _
  have hE : E ⊆ W := filter_subset _ _
  have hEbound := hk E (by
    intro p hp
    obtain ⟨hw, hb⟩ := mem_filter.mp hp
    obtain ⟨ha, hjp⟩ := mem_filter.mp hw
    exact ⟨Nat.prime_of_mem_primesLE ha, hjp, hb⟩)
  have hsmall : A \ W ⊆ Nat.primesLE (2 ^ J) := by
    intro p hp
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hp
    have hlt : p < 2 ^ J := by
      by_contra! hle
      exact hn (mem_filter.mpr ⟨ha, hle⟩)
    exact Nat.mem_primesLE.mpr ⟨hlt.le, Nat.prime_of_mem_primesLE ha⟩
  have hsplit := sum_sdiff hW (f := fun p : ℕ => (p : ℝ)⁻¹)
  have hsplit' := sum_sdiff hE (f := fun p : ℕ => (p : ℝ)⁻¹)
  have hgood : W \ E = goodPrimes k := by
    ext p
    constructor
    · intro hp
      obtain ⟨hw, hb⟩ := mem_sdiff.mp hp
      obtain ⟨ha, hlarge⟩ := mem_filter.mp hw
      refine mem_filter.mpr ⟨ha, hlarge, le_of_not_gt ?_⟩
      exact fun ht => hb (mem_filter.mpr ⟨hw, ht⟩)
    · intro hp
      obtain ⟨ha, hlarge, hcard⟩ := mem_filter.mp hp
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha, hlarge⟩,
        fun hb => (not_lt_of_ge hcard) (mem_filter.mp hb).2⟩
  rw [hgood] at hsplit'
  have hsmall' := sum_le_sum_of_subset_of_nonneg hsmall (fun p _ _ => show 0 ≤ (p : ℝ)⁻¹ by positivity)
  change (∑ p ∈ A \ W, (p : ℝ)⁻¹) ≤ ShiftedPrimeUpper.mass J at hsmall'
  have hjr : (2 : ℝ) ≤ J := by exact_mod_cast hj
  have hjp : (0 : ℝ) < J := by linarith
  have hsmalllog : Real.log (J + 2 : ℕ) ≤ Real.log J + L := by
    push_cast
    calc
      _ ≤ Real.log ((J : ℝ) * 2) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := Real.log_mul hjp.ne' (by norm_num)
  have hY : 2 ≤ Y := by
    change 2 ≤ (2 : ℕ) ^ J ^ 128
    have hp : 1 ≤ J ^ 128 := one_le_pow₀ (show 1 ≤ J by omega)
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hp
  have hlogY : ((J : ℝ) ^ 128) * L ≤ Real.log (Y + 1 : ℕ) := by
    calc
      _ = Real.log (Y : ℝ) := by simp only [Y, sourceCutoff, highIndex, J, Nat.cast_pow,
        Nat.cast_ofNat, Real.log_pow, L]
      _ ≤ _ := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) (by push_cast; linarith)
  have hloglog := Real.log_le_log (mul_pos (pow_pos hjp _) hL) hlogY
  rw [Real.log_mul (pow_pos hjp _).ne' hL.ne', Real.log_pow] at hloglog
  norm_num at hloglog
  have htotal := hB Y hY
  change Real.log (Real.log (Y + 1 : ℕ)) ≤ (∑ p ∈ A, (p : ℝ)⁻¹) + B at htotal
  push_cast at htotal
  change 64 * Real.log J ≤ _
  have hjlarge : (B + D + 16 * L + C - Real.log L) / 48 ≤ Real.log J := hlarge
  linarith only [hD J, hsmall', hsmalllog, hsplit, hsplit', hEbound, hloglog, htotal, hjlarge]

private theorem room_for_four (k : ℕ) (hk : 1 ≤ lowIndex k) :
    4 * sourceCutoff k ≤ sampleSize k := by
  have ht : 1 ≤ highIndex k := one_le_pow₀ hk
  change 4 * 2 ^ highIndex k ≤ 2 ^ (4 * highIndex k)
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

set_option maxHeartbeats 4000000 in
private theorem progression_mass_small :
    ∀ᶠ k : ℕ in atTop, ∀ q ∈ outputPrimes k (goodPrimes k),
      (∑ p ∈ inputPrimes k (goodPrimes k) q, (p : ℝ)⁻¹) ≤ 1 / 8 := by
  have hpow : Tendsto (fun k : ℕ => ((highIndex k : ℕ) : ℝ) / (2 : ℝ) ^ k) atTop (nhds 0) := by
    simp only [highIndex, lowIndex, Nat.cast_pow, ← pow_mul]
    exact tendsto_pow_const_div_const_pow_of_one_lt (1000 * 128) (by norm_num)
  filter_upwards [lowIndex_tendsto.eventually_ge_atTop 1,
    hpow.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 48)] with k hk hscale
  intro q hq
  obtain ⟨p, _, hqp⟩ := mem_biUnion.mp hq
  have hqm := mem_sdiff.mp hqp
  have hqprime := Nat.prime_of_mem_primeFactors hqm.1
  have hqlarge : 2 ^ k < q := by
    by_contra! hle
    exact hqm.2 (Nat.mem_primesLE.mpr ⟨hle, hqprime⟩)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqprime.pos
  have hmass := progression_reciprocal_upper hqprime.pos (inputPrimes k (goodPrimes k) q) (by
    intro r hr
    obtain ⟨hF, hrq⟩ := mem_filter.mp hr
    obtain ⟨hpr, _⟩ := mem_filter.mp hF
    exact ⟨(Nat.prime_of_mem_primesLE hpr).one_le, (Nat.mem_primesLE.mp hpr).1,
      Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hrq).1⟩)
  refine hmass.trans ?_
  let H := highIndex k
  have hH : 1 ≤ H := one_le_pow₀ hk
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hx : (sourceCutoff k + 1 : ℕ) ≤ 2 ^ (H + 1) := by
    change 2 ^ H + 1 ≤ 2 ^ (H + 1)
    rw [pow_succ, Nat.mul_two]
    have hp : 0 < (2 : ℕ) ^ H := by positivity
    omega
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (sourceCutoff k + 1 : ℕ))
    (by exact_mod_cast hx : ((sourceCutoff k + 1 : ℕ) : ℝ) ≤ ((2 ^ (H + 1) : ℕ) : ℝ))
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have hcoeff : (H + 1 : ℝ) * Real.log 2 ≤ H + 1 :=
    mul_le_of_le_one_right (by positivity) log_two_bounds.2
  have hN : (48 : ℝ) * H < (2 : ℝ) ^ k := by
    have hs := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hscale
    linarith
  have hqscale : (2 : ℝ) ^ k ≤ q := by exact_mod_cast hqlarge.le
  rw [div_mul_eq_mul_div]
  refine (div_le_iff₀ hq0).mpr ?_
  push_cast
  linarith only [hlog, hcoeff, hHr, hN, hqscale]

set_option maxHeartbeats 4000000 in
private theorem jensen_divisor_average (k N : ℕ) (F : Finset ℕ)
    (hn : 0 < N) (hF : ∀ p ∈ F, p.Prime) (x : ℝ)
    (hmean : (N : ℝ) * x ≤ ∑ n ∈ Icc 1 N, ((represented k F n).card : ℝ)) :
    (N : ℝ) * Real.exp (x * Real.log 2) ≤ 2 * ∑ n ∈ Icc 1 N, (a n : ℝ) := by
  have hnR : (0 : ℝ) < N := by exact_mod_cast hn
  let t := Icc 1 N
  let w (_ : ℕ) : ℝ := (N : ℝ)⁻¹
  let z (n : ℕ) : ℝ := ((represented k F n).card : ℝ) * Real.log 2
  have hw : ∑ n ∈ t, w n = 1 := by
    simp [t, w, sum_const, nsmul_eq_mul, Nat.card_Icc, hnR.ne']
  have h := convexOn_exp.map_sum_le (t := t) (w := w) (p := z)
    (fun _ _ => inv_nonneg.mpr hnR.le) hw (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, w] at h
  rw [← mul_sum, ← mul_sum] at h
  have hl : 0 ≤ Real.log 2 := by linarith [log_two_bounds.1]
  have hz : x * Real.log 2 ≤ (N : ℝ)⁻¹ * ∑ n ∈ t, z n := by
    dsimp only [z, t]
    rw [← sum_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hl
    have hv : x ≤ (∑ n ∈ Icc 1 N, ((represented k F n).card : ℝ)) / (N : ℝ) :=
      (le_div_iff₀ hnR).2 (by simpa only [mul_comm x] using hmean)
    simpa only [div_eq_inv_mul] using hv
  have hex := (Real.exp_le_exp.mpr hz).trans h
  have hsum := mul_le_mul_of_nonneg_left hex hnR.le
  rw [← mul_assoc, mul_inv_cancel₀ hnR.ne', one_mul] at hsum
  refine hsum.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun n hn' => ?_
  have hpos : n ≠ 0 := by have := (mem_Icc.mp hn').1; omega
  dsimp only [z]
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast (represented_divisor_bound k n F hpos hF).trans (count_small_divisors n)

set_option maxHeartbeats 4000000 in
private theorem large_divisor_average :
    ∀ᶠ k : ℕ in atTop, ∑ n ∈ Icc 1 (sampleSize k), (a n : ℝ) ≥
      (sampleSize k : ℝ) * (lowIndex k : ℝ) ^ 512 / 2 := by
  filter_upwards [good_prime_mass, progression_mass_small, lowIndex_tendsto.eventually_ge_atTop 1]
    with k hmass hprog hk
  let F := goodPrimes k
  let N := sampleSize k
  let J := lowIndex k
  have hjp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hn : 0 < N := by dsimp [N, sampleSize]; positivity
  have hF (p : ℕ) (hp : p ∈ F) : p.Prime ∧ 4 * p ≤ N ∧ 128 ≤ (markers k p).card := by
    obtain ⟨hpr, _, hsize⟩ := mem_filter.mp hp
    have hpY := (Nat.mem_primesLE.mp hpr).1
    exact ⟨Nat.prime_of_mem_primesLE hpr, (Nat.mul_le_mul_left 4 hpY).trans (room_for_four k hk), hsize⟩
  have hb := represented_average k N F hF hprog
  have ha : (N : ℝ) * (1024 * Real.log J) ≤ ∑ n ∈ Icc 1 N, ((represented k F n).card : ℝ) := by
    refine le_trans ?_ hb
    calc
      _ = (N : ℝ) * 16 * (64 * Real.log J) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)
  have hJensen := jensen_divisor_average k N F hn (fun p hp => (hF p hp).1) _ ha
  have hlogJ := Real.log_nonneg (by exact_mod_cast hk : (1 : ℝ) ≤ J)
  have hreal : (J : ℝ) ^ 512 ≤ Real.exp ((1024 * Real.log J) * Real.log 2) := by
    rw [← Real.exp_log (pow_pos hjp 512), Real.log_pow]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left log_two_bounds.1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024) hlogJ)
    norm_num
    linarith only [h]
  have hlast := (mul_le_mul_of_nonneg_left hreal (by positivity : (0 : ℝ) ≤ N)).trans hJensen
  linarith only [hlast]

set_option maxHeartbeats 4000000 in
private theorem normalized_lower :
    ∀ᶠ k : ℕ in atTop, (lowIndex k : ℝ) ^ 256 / 32 ≤
      (∑ n ∈ Icc 1 (sampleSize k), (a n : ℝ)) /
        ((sampleSize k : ℝ) * Real.log (sampleSize k : ℝ) ^ 2) := by
  filter_upwards [large_divisor_average, lowIndex_tendsto.eventually_ge_atTop 1] with k h hk
  let N := sampleSize k
  let J := lowIndex k
  have hl : Real.log (N : ℝ) = 4 * (J : ℝ)^128 * Real.log 2 := by
    simp only [N, sampleSize, highIndex, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, J]
  have hn : (0 : ℝ) < N := by dsimp [N, sampleSize]; positivity
  have hj : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hlpos : 0 < Real.log (N : ℝ) := by rw [hl]; exact mul_pos (by positivity) (Real.log_pos (by norm_num))
  have hlle : Real.log (N : ℝ) ≤ 4 * (J : ℝ)^128 := by
    rw [hl]
    exact mul_le_of_le_one_right (by positivity) log_two_bounds.2
  apply (le_div_iff₀ (mul_pos hn (pow_pos hlpos _))).mpr
  calc
    _ ≤ (J : ℝ)^256 / 32 * ((N : ℝ) * (4 * (J : ℝ)^128)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlpos.le hlle _) hn.le) (by positivity)
    _ = (N : ℝ) * (J : ℝ)^512 / 2 := by ring
    _ ≤ _ := h

private theorem sampleSize_tendsto : Tendsto sampleSize atTop atTop := by
  have ht : Tendsto (fun k : ℕ => 4 * highIndex k) atTop atTop := by
    apply tendsto_atTop_mono' _ _ lowIndex_tendsto
    filter_upwards [lowIndex_tendsto.eventually_ge_atTop 1] with k hk
    have h : lowIndex k ≤ highIndex k := le_self_pow₀ hk (by decide)
    omega
  apply tendsto_atTop_mono _ ht
  intro k
  exact Nat.lt_two_pow_self.le

end
end DivisorGrowth

open Finset Filter OMA.S_oeis_a069931
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a069931.main) := by
  rintro ⟨C, hC, hlim⟩
  have hb := DivisorGrowth.sampleSize_tendsto.eventually
    (hlim.eventually_lt_const (show C < C + 1 by linarith))
  have hl : ∀ᶠ k : ℕ in atTop, C + 1 ≤ (DivisorGrowth.lowIndex k : ℝ)^256 / 32 := by
    have ht : Tendsto (fun k : ℕ => (DivisorGrowth.lowIndex k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp DivisorGrowth.lowIndex_tendsto
    filter_upwards [ht.eventually_ge_atTop (max 1 (32 * (C + 1)))] with k hk
    have hp := le_self_pow₀ ((le_max_left _ _).trans hk) (by decide : 256 ≠ 0)
    apply (le_div_iff₀ (by norm_num)).mpr
    rw [mul_comm (C + 1)]
    exact (le_max_right 1 (32 * (C + 1))).trans (hk.trans hp)
  obtain ⟨k, h₁, h₂, h₃⟩ := (hb.and (DivisorGrowth.normalized_lower.and hl)).exists
  exact (not_lt_of_ge (h₃.trans h₂)) h₁
