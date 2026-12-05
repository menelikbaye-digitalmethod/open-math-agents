import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Factors

/-! Eliminate the first residual unitary balance in Erdős 1052. The odd
factor inventory starts with four copies of 3, together with 23 and 47.
Taking the least remaining prime consumes its successor's odd part and
adds the prime to the available factors. If every remaining prime exceeds
K, the inverse Euler product loses at most (2m+4)/K with m available factors.
Combining this with the exact balance forces a next prime or a contradiction.
A proper-divisor certificate eliminates all 13,219 search states.

The terminal-product inequality is from RobVanProd's PR 64540. The
Mersenne geometric sum, dyadic enumerator and block replay follow
@epowell40's PR 60061. -/
namespace ResidualSieve

def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | s::ss =>
    let tail := splits ss
    tail.map (fun a => (a.1, s :: a.2)) ++ tail.map (fun a => (s*a.1, a.2))


structure State where
  cut : ℕ
  factors : List ℕ
  num : ℕ
  den : ℕ
  deriving DecidableEq, Repr


def highNum : ℕ := 2^18*(2^200+1)
def highDen : ℕ := 262683*2^200

def above (s : State) : Bool := decide (262683*s.num≤2^18*s.den)
def allowance (s : State) : ℕ := 2*s.factors.length+4
def threshold (s : State) : ℕ := max s.cut
  (allowance s*s.num*highDen/(s.num*highDen-s.den*highNum)+1)
def adequate (s : State) (k : ℕ) : Bool :=
  decide (allowance s<k ∧ s.den*highNum*k<s.num*highDen*(k-allowance s))


def extend (s : State) (q : ℕ) (L : List ℕ) : State :=
  ⟨q,q::L,s.num*q,s.den*(q+1)⟩


def doubles (cap : ℕ) : ℕ → ℕ → List ℕ
  | _,0 => []
  | u,t+1 => if cap<u then [] else u :: doubles cap (2*u) t


def properFactor (q d : ℕ) : Bool := decide (1<d ∧ d<q ∧ d∣q)

def keep (factor : ℕ → ℕ) (cut q : ℕ) : Bool :=
  decide (cut<q ∧ q%2=1) && !properFactor q (factor q)


def choices : List ℕ → List (ℕ × List ℕ)
  | [] => [(1,[])]
  | s::ss =>
    let tail := choices ss
    let out := tail.map (fun a => (a.1,s::a.2)) ++ tail.map (fun a => (s*a.1,a.2))
    if ss.contains s then out.eraseDups else out


def shiftStart (cut d : ℕ) : ℕ := ((cut+1)/d).log2

def branches (factor : ℕ → ℕ) (s : State) (k : ℕ) : List State :=
  (choices s.factors).flatMap fun (d,L) =>
    ((doubles (k+1) (2^(shiftStart s.cut d)*d) ((k+1).log2+1)).filter (fun y => keep factor s.cut (y-1))).map
      (fun y => extend s (y-1) L)


def walk (factor : ℕ → ℕ) (stop : State → Bool) : ℕ → State → Bool
  | 0,s => stop s || above s
  | j+1,s => stop s || above s || (let k := threshold s;
                                    adequate s k && (branches factor s k).all (walk factor stop j))


inductive Closed (factor : ℕ → ℕ) : State → Prop where
  | high (s : State) : above s=true → Closed factor s
  | branch (s : State) (k : ℕ) : adequate s k=true →
      (∀t∈branches factor s k, Closed factor t) → Closed factor s

theorem runClosed (factor : ℕ → ℕ) (stop : State → Bool)
    (saved : ∀s, stop s=true → Closed factor s) (j : ℕ) (s : State) :
    walk factor stop j s=true → Closed factor s := by
  induction j generalizing s with
  | zero =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with hs|ha
    · exact saved s hs
    · exact Closed.high s ha
  | succ j ih =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with hs|ha
      · exact saved s hs
      · exact Closed.high s ha
    · obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp h
      exact Closed.branch s _ ok (fun t ht => ih t (List.all_eq_true.mp all t ht))
open Finset
open scoped BigOperators
theorem splits_complete (F : List ℕ) (pr : ∀ s∈F, Nat.Prime s) {d e : ℕ}
    (h : F.prod = d*e) : ∃ L, (d,L) ∈ splits F ∧ L.prod=e ∧ ∀ s∈L, s∈F := by
  induction F generalizing d e with
  | nil =>
    have h' : d*e=1 := h.symm
    have de : d=1 ∧ e=1 := by simpa using h'
    obtain ⟨rfl,rfl⟩ := de
    exact ⟨[],by simp [splits],rfl,by simp⟩
  | cons s ss ih =>
    have prime := pr s (by simp)
    have tail : ∀ t∈ss, Nat.Prime t := fun t ht => pr _ (by simp [ht])
    change s*ss.prod=d*e at h
    have dvd : s∣d*e := ⟨_,h.symm⟩
    rcases prime.dvd_mul.mp dvd with hd|he
    · obtain ⟨a,rfl⟩ := hd
      rw [mul_assoc] at h
      obtain ⟨l,hl,eq,sub⟩ := ih tail (Nat.eq_of_mul_eq_mul_left prime.pos h)
      exact ⟨l,List.mem_append_right _ (List.mem_map.mpr ⟨(a,l),hl,rfl⟩),eq,
        fun t ht => List.mem_cons_of_mem _ (sub t ht)⟩
    · obtain ⟨a,rfl⟩ := he
      rw [mul_left_comm] at h
      obtain ⟨l,hl,eq,sub⟩ := ih tail (Nat.eq_of_mul_eq_mul_left prime.pos h)
      refine ⟨s::l,List.mem_append_left _ (List.mem_map.mpr ⟨(d,l),hl,rfl⟩),by simp [eq],?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · simp
      · exact List.mem_cons_of_mem _ (sub _ ht)

structure Inventory (T : Finset ℕ) (F : List ℕ) (x : ℕ) : Prop where
  primes : ∀ r∈T, Nat.Prime r ∧ 3<r ∧ x<r
  factors : ∀ s∈F, Nat.Prime s ∧ s≤x
  supply : ∃ k, (∏ r∈T,(r+1)) ∣ 2^k*F.prod*(∏ r∈T,r)

theorem take_least {T F x} (I : Inventory T F x) (ne : T.Nonempty) :
    let r := T.min' ne
    ∃ j d L, r+1=2^j*d ∧ (d,L)∈splits F ∧ Inventory (T.erase r) (r::L) r := by
  classical
  let r := T.min' ne
  have hr : r∈T := Finset.min'_mem _ _
  obtain ⟨rp,r3,rx⟩ := I.primes r hr
  obtain ⟨j,d,odd,hd⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
  obtain ⟨k,supply⟩ := I.supply
  have dpos : 0<d := odd.pos
  change r+1=2^j*d at hd
  have dl : d∣r+1 := by rw [hd]; exact dvd_mul_left _ _
  have oddr := rp.odd_of_ne_two (by omega)
  have small : d<r := by
    have even : Even (r+1) := by obtain ⟨a,ha⟩ := oddr; exact ⟨a+1,by omega⟩
    have jne : j≠0 := by
      rintro rfl
      simp at hd
      obtain ⟨a,ha⟩ := odd
      obtain ⟨b,hb⟩ := even
      omega
    have two := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤j by omega)
    change 2≤2^j at two
    nlinarith
  have cop : d.Coprime (∏ t∈T,t) := by
    apply Nat.Coprime.prod_right
    intro t ht
    have tl : r≤t := Finset.min'_le _ _ ht
    exact ((I.primes t ht).1.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd dpos h; omega)).symm
  have dF : d∣F.prod := by
    have h := (dl.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hr)).trans supply
    exact (Nat.coprime_two_left.mpr odd).symm.pow_right k |>.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right h)
  obtain ⟨e,he⟩ := dF
  obtain ⟨L,mem,eq,sub⟩ := splits_complete _ (fun s hs => (I.factors s hs).1) he
  refine ⟨j,d,L,hd,mem,?_,?_,?_⟩
  · intro t ht
    obtain ⟨diff,orig⟩ := Finset.mem_erase.mp ht
    have := Finset.min'_le T t orig
    exact ⟨(I.primes t orig).1,(I.primes t orig).2.1,lt_of_le_of_ne this diff.symm⟩
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨rp,le_rfl⟩
    · obtain ⟨pr,tx⟩ := I.factors _ (sub _ ht)
      exact ⟨pr,by omega⟩
  · refine ⟨k,?_⟩
    rw [← Finset.prod_erase_mul T (fun t : ℕ => t+1) hr,
        ← Finset.prod_erase_mul T (fun t : ℕ => t) hr, he] at supply
    have mid := (Nat.mul_dvd_mul_left (∏ t∈T.erase r,(t+1)) dl).trans supply
    have cancel : d*(∏ t∈T.erase r,(t+1)) ∣ d*(2^k*(r*e)*(∏ t∈T.erase r,t)) := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using mid
    simpa [eq] using Nat.dvd_of_mul_dvd_mul_left dpos cancel

theorem mixed_card {T F x} (I : Inventory T F x) (M : Finset ℕ) (sub : M⊆T)
    (term : ∀ t∈M, ∀ r∈T, ¬r∣t+1)
    (mixed : ∀ t∈M, ¬∃ j : ℕ, t+1=2^j) : M.card≤F.length := by
  classical
  have existsFactor (t : ℕ) (ht : t∈M) := ((t+1).eq_two_pow_or_exists_odd_prime_and_dvd).resolve_left (mixed t ht)
  choose! g gp gd go using existsFactor
  let W := ∏ t∈M,g t
  have wdiv : W∣∏ t∈T,(t+1) := (Finset.prod_dvd_prod_of_dvd _ _ gd).trans
    (Finset.prod_dvd_prod_of_subset M T (fun t => t+1) sub)
  obtain ⟨k,supply⟩ := I.supply
  have copR : W.Coprime (∏ r∈T,r) := by
    apply Nat.Coprime.prod_left
    intro t ht
    apply Nat.Coprime.prod_right
    intro r hr
    exact (Nat.coprime_primes (gp t ht) (I.primes r hr).1).mpr
      (fun e => term t ht r hr (e ▸ gd t ht))
  have cop2 : W.Coprime 2 := Nat.Coprime.prod_left (fun t ht => (Nat.coprime_two_left.mpr (go t ht)).symm)
  have dF := (cop2.pow_right k).dvd_of_dvd_mul_left (copR.dvd_of_dvd_mul_right (wdiv.trans supply))
  have fnz : F.prod≠0 := by
    intro h
    exact (I.factors 0 (List.prod_eq_zero_iff.mp h)).1.ne_zero rfl
  have card := (Nat.primeFactorsList_sublist_of_dvd dF fnz).length_le
  have left : (M.toList.map g).Perm W.primeFactorsList := by
    apply Nat.primeFactorsList_unique
    · simp [W,Finset.prod_map_toList]
    · intro q hq
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
      exact gp _ (Finset.mem_toList.mp ht)
  have right := (Nat.primeFactorsList_unique (show F.prod=F.prod from rfl) (fun s hs => (I.factors s hs).1)).length_eq
  have len := left.length_eq
  simpa using (show (M.toList.map g).length≤F.length by omega)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1 (leaf_product successor_growth)
-- The Mersenne geometric sum is from @epowell40's PR 60061.
def pathWeight (p : ℕ) : ℚ := 1/((p:ℚ)-1)
theorem mersenne_sum (R : Finset ℕ) :
    ∀ K : ℕ, 0<K → (∀ r ∈ R, K<r ∧ ∃ j : ℕ, r+1=2^j) →
    (∑ r ∈ R, 2*pathWeight r) ≤ 4/(K:ℚ) := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
    intro K hk prop
    by_cases hn : R.Nonempty
    · let r := R.min' hn
      have hr : r∈R := Finset.min'_mem _ _
      obtain ⟨hkr,j,hj⟩ := prop r hr
      have rest : ∀ s ∈ R.erase r, 2*K<s ∧ ∃ e : ℕ, s+1=2^e := by
        intro s hs
        obtain ⟨hne,hsR⟩ := Finset.mem_erase.mp hs
        obtain ⟨_,e,he⟩ := prop s hsR
        have hlt : r<s := lt_of_le_of_ne (Finset.min'_le R s hsR) hne.symm
        have powLt : (2:ℕ)^j < 2^e := by omega
        have je : j<e := by
          by_contra! h
          exact (not_le_of_gt powLt) (Nat.pow_le_pow_right (by decide) h)
        have le := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤e by omega)
        rw [pow_succ,← hj,← he] at le
        exact ⟨by omega,e,he⟩
      have tail := ih _ (Finset.erase_ssubset hr) (2*K) (by omega) rest
      have kr : (K:ℚ)+1 ≤ r := by exact_mod_cast (show K+1≤r by omega)
      have kpos : 0<(K:ℚ) := by exact_mod_cast hk
      have root : 2*pathWeight r ≤ 2/(K:ℚ) := by
        unfold pathWeight
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by linarith) kpos).2
        linarith
      rw [← Finset.sum_erase_add _ _ hr]
      push_cast at tail
      have half : 4/(2*(K:ℚ)) = 2/K := by field_simp; ring
      rw [half] at tail
      refine (add_le_add tail root).trans_eq ?_
      simp only [div_eq_mul_inv]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
      positivity

def charge (r : ℕ) : ℚ := 2/((r:ℚ)+1)

theorem charge_product (E : Finset ℕ) (gt : ∀ r∈E, 1<r) :
    1-(∑ r∈E, charge r) ≤ ∏ r∈E,(1-charge r) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert t E ht ih =>
    rw [Finset.sum_insert ht, Finset.prod_insert ht]
    have pos := gt t (Finset.mem_insert_self _ _)
    have tt : (1:ℚ)<t := by exact_mod_cast pos
    have lim : charge t≤1 := by unfold charge; rw [div_le_iff₀ (by positivity)]; linarith
    have nonneg (r : ℕ) : 0≤charge r := by unfold charge; positivity
    have sum := Finset.sum_nonneg (s:=E) (fun r _ => nonneg r)
    have tail := ih (fun r hr => gt _ (Finset.mem_insert_of_mem hr))
    have h := mul_le_mul_of_nonneg_left tail (sub_nonneg.mpr lim)
    nlinarith [mul_nonneg (nonneg t) sum]

theorem tail_price {T F x} (I : Inventory T F x) {K : ℕ} (hk : 0<K)
    (cut : ∀r∈T, K<r)
    (unique : ∀ r∈T, ∀ i∈T, ∀ j∈T, r∣i+1 → r∣j+1 → i=j) :
    1 - (2*(F.length:ℚ)+4)/K ≤ ∏ r∈T,((r:ℚ)/(r+1)) := by
  classical
  let E := T.filter (fun t => ∀r∈T, ¬r∣t+1)
  let P := E.filter (fun t => ∃j : ℕ, t+1=2^j)
  let M := E \ P
  have eT : E⊆T := Finset.filter_subset _ _
  have pE : P⊆E := Finset.filter_subset _ _
  have mE : M⊆E := Finset.sdiff_subset
  have tr (r : ℕ) (hr : r∈T) := (I.primes r hr).2.1
  have kpos : 0<(K:ℚ) := by exact_mod_cast hk
  have leaf := leaf_product T E eT (fun r hr => by have := tr r hr; omega)
    (by
      intro i hi
      obtain ⟨it,ne⟩ := Finset.mem_sdiff.mp hi
      by_contra! no
      exact ne (Finset.mem_filter.mpr ⟨it,no⟩)) unique
    (fun r hr i hi => successor_growth (I.primes r hr).1 (I.primes i hi).1 (tr r hr) (tr i hi))
  have charges := charge_product E (fun r hr => by have := tr r (eT hr); omega)
  have pureBound := mersenne_sum P K hk (fun r hr =>
    ⟨cut r (eT (pE hr)),(Finset.mem_filter.mp hr).2⟩)
  have pureTotal : ∑r∈P,charge r ≤ 4/(K:ℚ) := by
    refine le_trans (Finset.sum_le_sum (g:=fun r => 2*pathWeight r) ?_) pureBound
    intro r hr
    have gt : (3:ℚ)<r := by exact_mod_cast tr r (eT (pE hr))
    unfold charge pathWeight
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
  have count := mixed_card I M (mE.trans eT) (fun t ht => (Finset.mem_filter.mp (mE ht)).2)
    (fun t ht h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨mE ht,h⟩))
  have mixedTotal : ∑r∈M,charge r ≤ (F.length:ℚ)*(2/K) := by
    have h := Finset.sum_le_sum (s:=M) (g:=fun _ => 2/(K:ℚ)) (f:=charge) (fun r hr => by
      have bound : (K:ℚ)<r := by exact_mod_cast cut r (eT (mE hr))
      unfold charge
      rw [div_le_div_iff₀ (by positivity) kpos]; linarith)
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity))
  have union : (∑r∈M,charge r)+(∑r∈P,charge r)=∑r∈E,charge r := Finset.sum_sdiff pE
  have total : (∑r∈E,charge r) ≤ (2*(F.length:ℚ)+4)/K := by
    rw [← union]
    calc _ ≤ (F.length:ℚ)*(2/K)+4/K := add_le_add mixedTotal pureTotal
         _ = _ := by ring
  have pTpos : 0 < ∏r∈T,(((r:ℚ)+1)/r) := by
    apply Finset.prod_pos
    intro r hr
    have h : (0:ℚ)<r := by exact_mod_cast (I.primes r hr).1.pos
    positivity
  have rev := one_div_le_one_div_of_le pTpos leaf
  rw [one_div,one_div,← Finset.prod_inv_distrib,← Finset.prod_inv_distrib] at rev
  have act : (∏r∈E,(1-charge r)) = ∏r∈E,((((r:ℚ)+1)/(r-1))⁻¹) := by
    apply Finset.prod_congr rfl
    intro r _
    rw [inv_div,charge]
    field_simp
    ring
  rw [act] at charges
  simp only [inv_div] at rev charges
  exact (sub_le_sub_left total 1).trans (charges.trans rev)

def lower : ℚ := 2^18/262683
def upper : ℚ := (highNum:ℚ)/highDen
def price (r : ℕ) : ℚ := (r:ℚ)/(r+1)
def Fits (s : State) (T : Finset ℕ) : Prop :=
  Inventory T s.factors s.cut ∧
  (∀r∈T, ∀i∈T, ∀j∈T, r∣i+1 → r∣j+1 → i=j) ∧
  0<s.den ∧
  lower < ((s.num:ℚ)/s.den)*(∏r∈T,price r) ∧
  ((s.num:ℚ)/s.den)*(∏r∈T,price r) ≤ upper
def impossible (s : State) : Prop := ∀ T, ¬Fits s T
theorem when_above {s : State} (h : above s=true) : impossible s := by
  intro T fit
  obtain ⟨I,_,den,lo,_⟩ := fit
  have cmp : 262683*s.num≤2^18*s.den := of_decide_eq_true h
  have d : (0:ℚ)<s.den := by exact_mod_cast den
  have pre : (s.num:ℚ)/s.den≤lower := by
    rw [lower,div_le_div_iff₀ d (by norm_num)]
    exact_mod_cast (by simpa only [Nat.mul_comm] using cmp : s.num*262683≤2^18*s.den)
  have tail : (∏r∈T,price r) ≤ 1 := Finset.prod_le_one
    (fun r _ => by unfold price; positivity) (fun r _ => by
      unfold price; rw [div_le_iff₀ (by positivity)]; linarith)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left tail (by positivity : 0≤(s.num:ℚ)/s.den)).trans
    (by simpa using pre))) lo

theorem has_least {s : State} {T : Finset ℕ} (fit : Fits s T) {k : ℕ} (ok : adequate s k=true) :
    ∃ hn : T.Nonempty, T.min' hn≤k := by
  obtain ⟨I,unique,den,_,hi⟩ := fit
  have ok' : allowance s<k ∧ s.den*highNum*k<s.num*highDen*(k-allowance s) := of_decide_eq_true ok
  have kp : 0<k := by omega
  have small : ∃ r∈T, r≤k := by
    by_contra! no
    have h := tail_price I kp no unique
    have qk : (0:ℚ)<k := by exact_mod_cast kp
    have qd : (0:ℚ)<s.den := by exact_mod_cast den
    have hd : (0:ℚ)<highDen := by norm_num [highDen]
    have cross : (s.den:ℚ)*highNum*k < (s.num:ℚ)*highDen*((k:ℚ)-allowance s) := by
      rw [←Nat.cast_sub ok'.1.le]
      exact_mod_cast ok'.2
    have a : 1-(2*(s.factors.length:ℚ)+4)/k = ((k:ℚ)-allowance s)/k := by
      simp only [allowance,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      field_simp
    have strict : upper < ((s.num:ℚ)/s.den)*(((k:ℚ)-allowance s)/k) := by
      rw [upper,div_mul_div_comm,div_lt_div_iff₀ hd (mul_pos qd qk)]
      linarith
    rw [a] at h
    exact (not_lt_of_ge hi) (strict.trans_le (mul_le_mul_of_nonneg_left h (by positivity)))
  obtain ⟨r,hr,lim⟩ := small
  exact ⟨⟨r,hr⟩,(Finset.min'_le _ _ hr).trans lim⟩

theorem extend_fits {s : State} {T : Finset ℕ} (fit : Fits s T) {q : ℕ}
    (hq : q∈T) {L : List ℕ} (inv : Inventory (T.erase q) (q::L) q) :
    Fits (extend s q L) (T.erase q) := by
  obtain ⟨_,unique,den,lo,hi⟩ := fit
  have ratio : (((s.num*q:ℕ):ℚ)/((s.den*(q+1):ℕ):ℚ))*(∏r∈T.erase q,price r) =
      ((s.num:ℚ)/s.den)*(∏r∈T,price r) := by
    rw [←Finset.prod_erase_mul T price hq]
    push_cast
    unfold price
    have d : (s.den:ℚ)≠0 := by exact_mod_cast den.ne'
    field_simp
  refine ⟨inv,fun r hr i hi j hj => unique r (Finset.mem_erase.mp hr).2 i
    (Finset.mem_erase.mp hi).2 j (Finset.mem_erase.mp hj).2, Nat.mul_pos den (by omega),?_,?_⟩
  · exact ratio ▸ lo
  · exact ratio ▸ hi

-- The dyadic enumerator and block replay pattern follow @epowell40's PR 60061.
theorem doubles_complete {cap u e t : ℕ} (he : e<t) (hc : 2^e*u≤cap) :
    2^e*u ∈ doubles cap u t := by
  induction t generalizing u e with
  | zero => omega
  | succ t ih =>
    have hu : u≤cap := (Nat.le_mul_of_pos_left u (by positivity : 0<2^e)).trans hc
    rw [doubles,if_neg (by omega : ¬cap<u)]
    cases e with
    | zero => simp
    | succ e =>
      apply List.mem_cons_of_mem
      have eq : 2^(e+1)*u = 2^e*(2*u) := by rw [pow_succ]; ring
      rw [eq] at hc ⊢
      exact ih (by omega) hc

theorem keep_prime (factor : ℕ → ℕ) {cut q : ℕ} (pr : q.Prime) (gt : 3<q) (cutLt : cut<q) :
    keep factor cut q = true := by
  have odd := pr.odd_of_ne_two (by omega)
  obtain ⟨a,eq⟩ := odd
  have no : ¬(1<factor q ∧ factor q<q ∧ factor q∣q) := by
    rintro ⟨l,h,d⟩
    rcases (Nat.dvd_prime pr).mp d with e|e <;> omega
  simp [keep,properFactor,cutLt,show q%2=1 by omega,no]

theorem choices_mem {F : List ℕ} {a : ℕ × List ℕ} :
    a∈choices F ↔ a∈splits F := by
  induction F generalizing a with
  | nil => rfl
  | cons s ss ih =>
    by_cases h : ss.contains s = true <;>
      simp only [choices,splits,h,Bool.false_eq_true,ite_true,ite_false,List.mem_eraseDups,List.mem_append,List.mem_map,ih]

theorem branch_sound (factor : ℕ → ℕ) (s : State) (k : ℕ) (ok : adequate s k=true)
    (next : ∀t∈branches factor s k, impossible t) : impossible s := by
  intro T fit
  obtain ⟨ne,lim⟩ := has_least fit ok
  let r := T.min' ne
  have hr : r∈T := Finset.min'_mem _ _
  obtain ⟨pr,gt,cut⟩ := fit.1.primes r hr
  obtain ⟨j,d,L,hd,mem,inv⟩ := take_least fit.1 ne
  change r+1=2^j*d at hd
  have dp : 0<d := by
    by_contra! h
    have dz : d=0 := by omega
    simp [dz] at hd
  have hc : 2^j*d≤k+1 := by rw [← hd]; change r≤k at lim; omega
  have ej : j ≤ (k+1).log2 := (Nat.le_log2 (by omega)).mpr
    ((Nat.le_mul_of_pos_right _ dp).trans hc)
  apply next (extend s r L) _ (T.erase r) (extend_fits fit hr inv)
  apply List.mem_flatMap.mpr
  refine ⟨(d,L),choices_mem.mpr mem,?_⟩
  apply List.mem_map.mpr
  refine ⟨r+1,List.mem_filter.mpr ⟨?_,by simpa using keep_prime factor pr gt cut⟩,by simp⟩
  rw [hd]
  let b := shiftStart s.cut d
  have step : (s.cut+1)/d ≤ 2^j := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    change s.cut+1 < (2^j+1)*d
    rw [Nat.add_mul,one_mul,←hd]
    omega
  have bj : b≤j := by
    by_cases zero : (s.cut+1)/d=0
    · simp [b,shiftStart,zero]
    · have le := (Nat.le_log2 (by positivity : (2:ℕ)^j≠0)).mpr ((Nat.log2_self_le zero).trans step)
      simpa [b,shiftStart] using le
  have eq : 2^(j-b)*(2^b*d)=2^j*d := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel bj]
  rw [←eq] at hc ⊢
  exact doubles_complete (by omega) hc


theorem closed_impossible {w : ℕ → ℕ} {s : State} (h : Closed w s) : impossible s := by
  induction h with
  | high s ok => exact when_above ok
  | branch s k ok next ih => exact branch_sound w s k ok ih

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1 (seed_three unique_parent)

theorem first_state (p : ℕ) (pp : p.Prime) (big : 200≤p) (R : Finset ℕ)
    (pr : ∀r∈R, r.Prime ∧ 563≤r)
    (bal : (2^p+1)*(∏r∈R,(r+1))=2^(p-18)*262683*(∏r∈R,r)) :
    Fits ⟨562,[3,3,3,3,23,47],1,1⟩ R := by
  classical
  have seed := seed_three p (pp.odd_of_ne_two (by omega))
  have ndiv : 3*(∏r∈R,(r+1)) ∣ 2^(p-18)*262683*(∏r∈R,r) :=
    bal ▸ Nat.mul_dvd_mul seed (dvd_refl (∏r∈R,(r+1)))
  have can : 3*(∏r∈R,(r+1)) ∣ 3*(2^(p-18)*87561*(∏r∈R,r)) := by
    convert ndiv using 1 <;> ring
  have inv : Inventory R [3,3,3,3,23,47] 562 := by
    refine ⟨fun r hr => ⟨(pr r hr).1,by have := (pr r hr).2; omega,by have := (pr r hr).2; omega⟩,
      by decide, p-18,?_⟩
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) can
  have co (r : ℕ) (hr : r∈R) : ¬r∣262683 := by
    have rp := (pr r hr).1
    have gt := (pr r hr).2
    have eq : 262683=3^5*23*47 := by decide
    rw [eq]
    intro h
    rcases rp.dvd_mul.mp h with h|h
    · rcases rp.dvd_mul.mp h with h|h
      · have := Nat.le_of_dvd (by decide : 0<3) (rp.dvd_of_dvd_pow h); omega
      · have := Nat.le_of_dvd (by decide : 0<23) h; omega
    · have := Nat.le_of_dvd (by decide : 0<47) h; omega
  have uniq := unique_parent (R:=R) (c:=262683) (D:=2^p+1) (k:=p-18)
    (fun r hr => ⟨(pr r hr).1,by have := (pr r hr).2; omega, co r hr⟩)
    (by decide) (by positivity) bal
  have eq : (∏r∈R,price r)=lower*(1+1/(2:ℚ)^p) := by
    have mass := congrArg (fun n : ℕ => (n:ℚ)) bal
    push_cast at mass
    have power : (2:ℚ)^(p-18)*2^18=2^p := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
    let S := ∏ r∈R,((r:ℚ)+1)
    let N := ∏ r∈R,(r:ℚ)
    have sp : 0<S := Finset.prod_pos (fun r _ => by positivity)
    change ((2:ℚ)^p+1)*S=(2:ℚ)^(p-18)*262683*N at mass
    simp only [price,Finset.prod_div_distrib]
    change N/S = lower * (1+1/(2:ℚ)^p)
    calc N/S = ((2:ℚ)^p+1)/(2^(p-18)*262683) := by
           apply (div_eq_div_iff sp.ne' (by positivity)).mpr
           linarith only [mass]
         _ = _ := by
           rw [←power,lower]
           field_simp
           <;> ring
  have powpos : (0:ℚ)<2^p := by positivity
  have lp : 0<lower := by norm_num [lower]
  have ub : upper=lower*(1+1/(2:ℚ)^200) := by norm_num [upper,lower,highNum,highDen]
  refine ⟨inv,uniq,by decide,?_,?_⟩
  · change lower < (1/1:ℚ)*(∏r∈R,price r)
    rw [eq]
    have zz : (0:ℚ)<1/(2:ℚ)^p := by positivity
    have := mul_pos lp zz
    simp only [div_one,one_mul]
    linarith
  · change (1/1:ℚ)*(∏r∈R,price r) ≤ upper
    rw [eq,ub]
    simp only [div_one,one_mul]
    apply mul_le_mul_of_nonneg_left _ lp.le
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) big)

private def factorGroup0 (n : ℕ) : ℕ :=
  (if n < 17287 then (if n < 10363 then (if n < 5183 then (if n < 3071 then 43 else 37) else (if n < 6623 then 71 else (if n < 6767 then 37 else 67))) else (if n < 12031 then (if n < 12013 then 43 else 41) else (if n < 13231 then 53 else (if n < 13511 then 101 else 59)))) else (if n < 26483 then (if n < 19847 then (if n < 18023 then 59 else 67) else (if n < 20711 then 89 else (if n < 26471 then 139 else 103))) else (if n < 27613 then (if n < 27023 then 71 else 61) else (if n < 29807 then 53 else (if n < 32761 then 41 else 181)))))

private def factorGroup1 (n : ℕ) : ℕ :=
  (if n < 55247 then (if n < 41407 then (if n < 36863 then (if n < 36031 then 43 else 137) else (if n < 38897 then 191 else (if n < 40553 then 97 else 107))) else (if n < 47071 then (if n < 41471 then 47 else 113) else (if n < 49141 then 103 else (if n < 54071 then 157 else 139)))) else (if n < 81061 then (if n < 70591 then (if n < 60803 then 101 else 41) else (if n < 72187 then 73 else (if n < 79487 then 37 else 101))) else (if n < 98291 then (if n < 96127 then 103 else 97) else (if n < 98303 then 227 else (if n < 110471 then 197 else 61)))))

private def factorGroup2 (n : ℕ) : ℕ :=
  (if n < 221147 then (if n < 158903 then (if n < 144127 then (if n < 141247 then 37 else 137) else (if n < 147431 then 101 else (if n < 147437 then 379 else 61))) else (if n < 196607 then (if n < 158957 then 131 else 41) else (if n < 216191 then 421 else (if n < 220943 then 37 else 109)))) else (if n < 282613 then (if n < 243323 then (if n < 233081 then 281 else 61) else (if n < 276547 then 53 else (if n < 282367 then 97 else 41))) else (if n < 294857 then (if n < 294851 then 41 else 43) else (if n < 294863 then 89 else (if n < 294907 then 71 else 79)))))

private def factorGroup3 (n : ℕ) : ℕ :=
  (if n < 441823 then (if n < 414727 then (if n < 324287 then (if n < 324283 then 199 else 479) else (if n < 324487 then 139 else (if n < 331763 then 131 else 103))) else (if n < 423733 then (if n < 423641 then 641 else 67) else (if n < 423743 then 491 else (if n < 423923 then 157 else 223)))) else (if n < 564853 then (if n < 442303 then (if n < 441871 then 61 else 197) else (if n < 442361 then 401 else (if n < 486371 then 173 else 151))) else (if n < 576767 then (if n < 565153 then 107 else 353) else (if n < 577441 then 83 else (if n < 577501 then 97 else 271)))))

private def factorGroup4 (n : ℕ) : ℕ :=
  (if n < 847487 then (if n < 648511 then (if n < 635773 then (if n < 635597 then 241 else 397) else (if n < 635897 then 223 else (if n < 648503 then 67 else 271))) else (if n < 828727 then (if n < 786287 then 79 else 37) else (if n < 847463 then 109 else (if n < 847471 then 193 else 127)))) else (if n < 1106191 then (if n < 847751 then (if n < 847733 then 43 else 239) else (if n < 864767 then 67 else (if n < 884567 then 499 else 293))) else (if n < 1129727 then (if n < 1106431 then 59 else 241) else (if n < 1179407 then 1831 else (if n < 1179631 then 859 else 163)))))

private def factorGroup5 (n : ℕ) : ℕ :=
  (if n < 1539907 then (if n < 1296991 then (if n < 1271623 then (if n < 1271177 then 577 else 383) else (if n < 1271761 then 1033 else (if n < 1271771 then 2441 else 137))) else (if n < 1297577 then (if n < 1297007 then 73 else 1877) else (if n < 1297951 then 233 else (if n < 1325551 then 71 else 157)))) else (if n < 1730011 then (if n < 1572541 then (if n < 1540093 then 167 else 271) else (if n < 1572863 then 89 else (if n < 1657471 then 71 else 199))) else (if n < 1767547 then (if n < 1730297 then 383 else 103) else (if n < 1769407 then 211 else (if n < 1769447 then 43 else 73)))))

private def factorGroup6 (n : ℕ) : ℕ :=
  (if n < 2310127 then (if n < 2306047 then (if n < 2260963 then (if n < 2096767 then 811 else 233) else (if n < 2260987 then 887 else (if n < 2260991 then 109 else 1061))) else (if n < 2306687 then (if n < 2306683 then 43 else 1621) else (if n < 2309767 then 311 else (if n < 2309861 then 839 else 97)))) else (if n < 2543543 then (if n < 2359003 then (if n < 2358847 then 71 else 263) else (if n < 2542271 then 67 else (if n < 2542411 then 101 else 331))) else (if n < 2595161 then (if n < 2594287 then 401 else 409) else (if n < 3014623 then 83 else (if n < 3145151 then 641 else 41)))))

private def factorGroup7 (n : ℕ) : ℕ :=
  (if n < 4193767 then (if n < 3390923 then (if n < 3389123 then (if n < 3145343 then 761 else 61) else (if n < 3389843 then 47 else (if n < 3389887 then 347 else 113))) else (if n < 3460007 then (if n < 3391391 then 73 else 79) else (if n < 3460031 then 277 else (if n < 3460607 then 41 else 179)))) else (if n < 4519783 then (if n < 4518911 then (if n < 4518847 then 41 else 37) else (if n < 4519693 then 2543 else (if n < 4519741 then 839 else 787))) else (if n < 4521463 then (if n < 4521247 then 383 else 821) else (if n < 4611583 then 1231 else (if n < 4614143 then 53 else 1697)))))

private def factorGroup8 (n : ℕ) : ℕ :=
  (if n < 5192177 then (if n < 5085823 then (if n < 4620247 then (if n < 4619723 then 41 else 89) else (if n < 4717991 then 1201 else (if n < 4718591 then 269 else 79))) else (if n < 5188031 then (if n < 5187967 then 47 else 6397) else (if n < 5188607 then 149 else (if n < 5190323 then 307 else 37)))) else (if n < 6629143 then (if n < 6159631 then (if n < 6029311 then 59 else 103) else (if n < 6290287 then 1607 else (if n < 6291407 then 1019 else 1873))) else (if n < 6637151 then (if n < 6629827 then 239 else 107) else (if n < 6779263 then 71 else (if n < 6779543 then 587 else 79)))))

private def factorGroup9 (n : ℕ) : ℕ :=
  (if n < 6929303 then (if n < 6920051 then (if n < 6782207 then (if n < 6781871 then 83 else 109) else (if n < 6917017 then 1487 else (if n < 6918143 then 307 else 53))) else (if n < 6920063 then (if n < 6920057 then 53 else 401) else (if n < 6920413 then 1277 else (if n < 6921191 then 197 else 547)))) else (if n < 9037823 then (if n < 8387551 then (if n < 7626791 then 317 else 139) else (if n < 8388607 then 137 else (if n < 8851327 then 47 else 313))) else (if n < 9042463 then (if n < 9039871 then 757 else 17351) else (if n < 9226751 then 107 else (if n < 9227263 then 193 else 701)))))

private def factorGroup10 (n : ℕ) : ℕ :=
  (if n < 10169567 then (if n < 9435983 then (if n < 9240563 then (if n < 9240487 then 1097 else 1609) else (if n < 9435367 then 1709 else (if n < 9435431 then 107 else 53))) else (if n < 10169087 then (if n < 9437111 then 199 else 109) else (if n < 10169513 then 103 else (if n < 10169531 then 1933 else 47)))) else (if n < 12057151 then (if n < 10376063 then (if n < 10169647 then 211 else 137) else (if n < 10382863 then 2089 else (if n < 10603741 then 73 else 769))) else (if n < 12581311 then (if n < 12302881 then 769 else 541) else (if n < 12582887 then 61 else (if n < 13258303 then 47 else 59)))))

private def factorGroup11 (n : ℕ) : ℕ :=
  (if n < 13842383 then (if n < 13834747 then (if n < 13559423 then (if n < 13559087 then 73 else 3797) else (if n < 13565567 then 2969 else (if n < 13565927 then 107 else 3607))) else (if n < 13840031 then (if n < 13836287 then 1823 else 1093) else (if n < 13840103 then 719 else (if n < 13840831 then 331 else 83)))) else (if n < 15253631 then (if n < 15253327 then (if n < 13845823 then 2027 else 41) else (if n < 15253583 then 487 else (if n < 15253613 then 37 else 167))) else (if n < 16775167 then (if n < 16775071 then 337 else 1447) else (if n < 16777087 then 1531 else (if n < 17702647 then 71 else 1553)))))

private def factorGroup12 (n : ℕ) : ℕ :=
  (if n < 18870911 then (if n < 18453373 then (if n < 18078847 then (if n < 18075647 then 107 else 37) else (if n < 18078967 then 1021 else (if n < 18079213 then 4729 else 67))) else (if n < 18481087 then (if n < 18453571 then 79 else 97) else (if n < 18481123 then 71 else (if n < 18870751 then 3533 else 67)))) else (if n < 18874223 then (if n < 18871961 then (if n < 18871283 then 1499 else 79) else (if n < 18871987 then 37 else (if n < 18871991 then 241 else 131))) else (if n < 20311567 then (if n < 19887431 then 73 else 257) else (if n < 20338147 then 47 else (if n < 20339117 then 193 else 2063)))))

private def factorGroup13 (n : ℕ) : ℕ :=
  (if n < 25162723 then (if n < 20768731 then (if n < 20751053 then (if n < 20348203 then 719 else 991) else (if n < 20754301 then 73 else (if n < 20761241 then 157 else 379))) else (if n < 24638527 then (if n < 24608767 then 61 else 89) else (if n < 25160671 then 43 else (if n < 25161151 then 2531 else 2027)))) else (if n < 26548231 then (if n < 25162751 then (if n < 25162727 then 227 else 113) else (if n < 25165631 then 787 else (if n < 26519551 then 233 else 193))) else (if n < 27118703 then (if n < 26548607 then 211 else 41) else (if n < 27118823 then 131 else (if n < 27118843 then 197 else 73)))))

private def factorGroup14 (n : ℕ) : ℕ :=
  (if n < 33550207 then (if n < 28280767 then (if n < 27669503 then (if n < 27668071 then 89 else 41) else (if n < 27684743 then 419 else (if n < 28279807 then 5527 else 3677))) else (if n < 28310143 then (if n < 28280827 then 67 else 1733) else (if n < 30507227 then 37 else (if n < 31127143 then 1153 else 149)))) else (if n < 36905641 then (if n < 36157567 then (if n < 36150781 then 761 else 577) else (if n < 36174847 then 61 else (if n < 36175807 then 59 else 73))) else (if n < 36907007 then (if n < 36906943 then 1229 else 43) else (if n < 36913147 then 71 else (if n < 36956287 then 733 else 479)))))

private def factorGroup15 (n : ℕ) : ℕ :=
  (if n < 40678103 then (if n < 37748621 then (if n < 37741727 then (if n < 37741051 then 359 else 97) else (if n < 37742591 then 1087 else (if n < 37743911 then 41 else 137))) else (if n < 40675567 then (if n < 40620193 then 37 else 73) else (if n < 40676287 then 41 else (if n < 40676303 then 271 else 67)))) else (if n < 41508847 then (if n < 40689631 then (if n < 40678457 then 971 else 101) else (if n < 40691087 then 3541 else (if n < 41508343 then 61 else 2087))) else (if n < 48195841 then (if n < 48192901 then 179 else 137) else (if n < 49276867 then 73 else (if n < 49283071 then 607 else 13469)))))

private def factorGroup16 (n : ℕ) : ℕ :=
  (if n < 53038591 then (if n < 50331251 then (if n < 50323453 then (if n < 50323423 then 22739 else 4099) else (if n < 50325427 then 197 else (if n < 50325503 then 61 else 1201))) else (if n < 50331503 then (if n < 50331263 then 2707 else 97) else (if n < 50331583 then 53 else (if n < 50331647 then 1289 else 7669)))) else (if n < 54257647 then (if n < 54237503 then (if n < 54236327 then 137 else 241) else (if n < 54237943 then 2791 else (if n < 54256127 then 239 else 311))) else (if n < 54263623 then (if n < 54261887 then 163 else 59) else (if n < 55338991 then 41 else (if n < 55339007 then 59 else 317)))))

private def factorGroup17 (n : ℕ) : ℕ :=
  (if n < 73784527 then (if n < 72301303 then (if n < 61014431 then (if n < 56614903 then 59 else 71) else (if n < 67096573 then 1493 else (if n < 70796287 then 397 else 53))) else (if n < 72315871 then (if n < 72302591 then 251 else 47) else (if n < 72316927 then 37 else (if n < 72318943 then 43 else 131)))) else (if n < 73912567 then (if n < 73813471 then (if n < 73793527 then 647 else 359) else (if n < 73826047 then 53 else (if n < 73826303 then 2251 else 571))) else (if n < 75482111 then (if n < 73924607 then 2879 else 641) else (if n < 75483007 then 4289 else (if n < 75485183 then 59 else 107)))))

private def factorGroup18 (n : ℕ) : ℕ :=
  (if n < 81352591 then (if n < 75497243 then (if n < 75488141 then (if n < 75487847 then 491 else 41) else (if n < 75488183 then 1499 else (if n < 75496877 then 661 else 139))) else (if n < 81350911 then (if n < 75497371 then 463 else 941) else (if n < 81351163 then 59 else (if n < 81351167 then 827 else 449)))) else (if n < 83044967 then (if n < 81384187 then (if n < 81379327 then 281 else 53) else (if n < 83016601 then 59 else (if n < 83017723 then 683 else 1487))) else (if n < 83045231 then (if n < 83045173 then 41 else 127) else (if n < 83074843 then 1663 else (if n < 96468991 then 919 else 83)))))

private def factorGroup19 (n : ℕ) : ℕ :=
  (if n < 108468223 then (if n < 100650911 then (if n < 98553547 then (if n < 98423053 then 2731 else 73) else (if n < 98565391 then 167 else (if n < 100650463 then 487 else 22613))) else (if n < 100662503 then (if n < 100651007 then 17291 else 6761) else (if n < 106192927 then 41 else (if n < 106194301 then 2687 else 887)))) else (if n < 108509567 then (if n < 108475007 then (if n < 108470143 then 1069 else 59) else (if n < 108475391 then 71 else (if n < 108509563 then 97 else 1373))) else (if n < 110726653 then (if n < 108512231 then 37 else 37) else (if n < 110726911 then 1399 else (if n < 110726971 then 53 else 47)))))

private def factorGroup20 (n : ℕ) : ℕ :=
  (if n < 144605183 then (if n < 122028911 then (if n < 113119231 then (if n < 110766463 then 1549 else 89) else (if n < 113123041 then 79 else (if n < 113123323 then 53 else 13183))) else (if n < 134200831 then (if n < 134193151 then 389 else 1381) else (if n < 134216671 then 41 else (if n < 141592543 then 229 else 293)))) else (if n < 144703231 then (if n < 144633343 then (if n < 144631807 then 1181 else 199) else (if n < 144637951 then 53 else (if n < 144699391 then 7817 else 971))) else (if n < 147625571 then (if n < 147622567 then 89 else 1801) else (if n < 147651967 then 173 else (if n < 147652607 then 5197 else 37)))))

private def factorGroup21 (n : ℕ) : ℕ :=
  (if n < 150994933 then (if n < 150992887 then (if n < 150970271 then (if n < 150966911 then 5477 else 8641) else (if n < 150970361 then 337 else (if n < 150975631 then 127 else 59))) else (if n < 150994607 then (if n < 150994511 then 359 else 59) else (if n < 150994651 then 787 else (if n < 150994751 then 2633 else 67)))) else (if n < 166035391 then (if n < 162702247 then (if n < 162504311 then 53 else 769) else (if n < 162764351 then 2207 else (if n < 166017023 then 97 else 43))) else (if n < 166125823 then (if n < 166090367 then 37 else 811) else (if n < 169657373 then 12613 else (if n < 196868641 then 503 else 5351)))))

private def factorGroup22 (n : ℕ) : ℕ :=
  (if n < 221352457 then (if n < 212154367 then (if n < 201300863 then (if n < 201285631 then 83 else 47) else (if n < 201301823 then 3089 else (if n < 201326591 then 1319 else 1223))) else (if n < 216940543 then (if n < 212388863 then 6247 else 5653) else (if n < 216952831 then 1049 else (if n < 217024463 then 3767 else 1049)))) else (if n < 221533183 then (if n < 221380603 then (if n < 221380583 then 4783 else 37) else (if n < 221453311 then 73 else (if n < 221475907 then 43 else 2731))) else (if n < 226246651 then (if n < 226186273 then 131 else 8753) else (if n < 226484221 then 41 else (if n < 244057727 then 1987 else 751)))))

private def factorGroup23 (n : ℕ) : ℕ :=
  (if n < 295698043 then (if n < 289267423 then (if n < 289210331 then (if n < 289206271 then 127 else 673) else (if n < 289210367 then 2213 else (if n < 289263607 then 337 else 59))) else (if n < 295253887 then (if n < 295138111 then 41 else 43) else (if n < 295661207 then 1433 else (if n < 295662053 then 127 else 2237)))) else (if n < 301934587 then (if n < 301625383 then (if n < 295698047 then 37 else 131) else (if n < 301928063 then 401 else (if n < 301931647 then 67 else 13291))) else (if n < 301951487 then (if n < 301940543 then 53 else 11987) else (if n < 301952687 then 37 else (if n < 301953023 then 2377 else 353)))))

private def factorGroup24 (n : ℕ) : ℕ :=
  (if n < 332299381 then (if n < 325424443 then (if n < 301989871 then (if n < 301989487 then 463 else 263) else (if n < 318189583 then 127 else (if n < 325410367 then 659 else 977))) else (if n < 325536751 then (if n < 325424783 then 9689 else 1019) else (if n < 325571303 then 8443 else (if n < 332066407 then 47 else 173)))) else (if n < 394263823 then (if n < 385566751 then (if n < 339265603 then 83 else 2707) else (if n < 394216441 then 37 else (if n < 394216447 then 1543 else 311))) else (if n < 402602491 then (if n < 394264063 then 37 else 367) else (if n < 402603583 then 1321 else (if n < 402604031 then 71 else 103)))))

private def factorGroup25 (n : ℕ) : ℕ :=
  (if n < 442908671 then (if n < 434095097 then (if n < 402652391 then (if n < 402652387 then 967 else 43) else (if n < 402653183 then 2551 else (if n < 433905631 then 47 else 8737))) else (if n < 442761203 then (if n < 442712063 then 89 else 181) else (if n < 442907743 then 37 else (if n < 442907767 then 47 else 2971)))) else (if n < 536803327 then (if n < 452492167 then (if n < 452419663 then 229 else 89) else (if n < 452493311 then 193 else (if n < 488115391 then 157 else 5981))) else (if n < 578420683 then (if n < 536870911 then 5197 else 233) else (if n < 578464801 then 73 else (if n < 578534911 then 67 else 127)))))

private def factorGroup26 (n : ℕ) : ℕ :=
  (if n < 603856111 then (if n < 590502287 then (if n < 578793463 then (if n < 578731903 then 71 else 109) else (if n < 578797567 then 15541 else (if n < 590348281 then 19973 else 149))) else (if n < 591362047 then (if n < 591300607 then 613 else 13417) else (if n < 591391231 then 7433 else (if n < 591396863 then 29663 else 37)))) else (if n < 603902941 then (if n < 603881087 then (if n < 603869183 then 907 else 89) else (if n < 603902527 then 41 else (if n < 603902591 then 383 else 5563))) else (if n < 603977951 then (if n < 603975023 then 617 else 33857) else (if n < 603978047 then 1013 else (if n < 603978607 then 37 else 947)))))

private def factorGroup27 (n : ℕ) : ℕ :=
  (if n < 771227647 then (if n < 650855423 then (if n < 603979007 then (if n < 603978943 then 47 else 17497) else (if n < 650854783 then 23087 else (if n < 650855417 then 59 else 8623))) else (if n < 664141823 then (if n < 651142607 then 53 else 41) else (if n < 771133471 then 37 else (if n < 771227551 then 109 else 21841)))) else (if n < 788529151 then (if n < 787349503 then (if n < 771743743 then 109 else 37) else (if n < 787480423 then 53 else (if n < 788432143 then 103 else 103))) else (if n < 805175263 then (if n < 805158911 then 1171 else 109) else (if n < 805204991 then 5059 else (if n < 805206911 then 53 else 7681)))))

private def factorGroup28 (n : ℕ) : ℕ :=
  (if n < 868190143 then (if n < 849417181 then (if n < 805304783 then (if n < 805304063 then 3037 else 47) else (if n < 805305343 then 113 else (if n < 805306367 then 211 else 51349))) else (if n < 867799423 then (if n < 867798527 then 983 else 181) else (if n < 867802267 then 487 else (if n < 867807103 then 59 else 2861)))) else (if n < 885522431 then (if n < 885316043 then (if n < 868190207 then 49103 else 419) else (if n < 885409831 then 1669 else (if n < 885423871 then 71 else 1223))) else (if n < 885815773 then (if n < 885815551 then 109 else 101) else (if n < 885815807 then 1301 else (if n < 885911743 then 277 else 107)))))

private def factorGroup29 (n : ℕ) : ℕ :=
  (if n < 1157586943 then (if n < 1073733631 then (if n < 905936893 then (if n < 904986623 then 97 else 97) else (if n < 1073545183 then 9127 else (if n < 1073604607 then 1483 else 43))) else (if n < 1156653181 then (if n < 1132740607 then 8941 else 37) else (if n < 1157041663 then 14717 else (if n < 1157054461 then 79 else 79)))) else (if n < 1182792703 then (if n < 1181216767 then (if n < 1180696567 then 8707 else 239) else (if n < 1181220863 then 67 else (if n < 1182792223 then 349 else 223))) else (if n < 1207738351 then (if n < 1182793727 then 2381 else 1697) else (if n < 1207762931 then 4957 else (if n < 1207805023 then 2003 else 37)))))

private def factorGroup30 (n : ℕ) : ℕ :=
  (if n < 1328283623 then (if n < 1207959551 then (if n < 1207956823 then (if n < 1207943167 then 79 else 59) else (if n < 1207956857 then 47 else (if n < 1207957951 then 109 else 47))) else (if n < 1301641723 then (if n < 1301618431 then 137 else 41) else (if n < 1301704511 then 241 else (if n < 1302069247 then 37 else 47)))) else (if n < 1574960887 then (if n < 1328723687 then (if n < 1328723323 then 101 else 47) else (if n < 1542267007 then 37 else (if n < 1574672767 then 643 else 1453))) else (if n < 1576865767 then (if n < 1576856767 then 7607 else 103) else (if n < 1610317823 then 71 else (if n < 1610350591 then 1663 else 839)))))

private def factorGroup31 (n : ℕ) : ℕ :=
  (if n < 1735604503 then (if n < 1610608127 then (if n < 1610600423 then (if n < 1610414591 then 163 else 3929) else (if n < 1610600447 then 71 else (if n < 1610607871 then 1823 else 43))) else (if n < 1735522303 then (if n < 1610609551 then 349 else 197) else (if n < 1735600123 then 6863 else (if n < 1735600127 then 211 else 149)))) else (if n < 1809968893 then (if n < 1771044851 then (if n < 1736195711 then 101 else 30631) else (if n < 1771634687 then 1151 else (if n < 1809711103 then 1013 else 1229))) else (if n < 2147090431 then (if n < 1952462587 then 263 else 1399) else (if n < 2147213311 then 7247 else (if n < 2265478273 then 71 else 677)))))

private def factorGroup32 (n : ℕ) : ℕ :=
  (if n < 2657447371 then (if n < 2415621503 then (if n < 2313306367 then (if n < 2265938911 then 89 else 8779) else (if n < 2313650047 then 281 else (if n < 2365202431 then 661 else 1193))) else (if n < 2603235967 then (if n < 2415913663 then 191 else 71) else (if n < 2603421671 then 127 else (if n < 2657446643 then 17341 else 10271)))) else (if n < 3220701151 then (if n < 3149921791 then (if n < 3084910207 then 61 else 7247) else (if n < 3149922301 then 1123 else (if n < 3220635647 then 43 else 2141))) else (if n < 3220819967 then (if n < 3220819933 then 79 else 73) else (if n < 3221200841 then 79 else (if n < 3221200847 then 691 else 73)))))

private def factorGroup33 (n : ℕ) : ℕ :=
  (if n < 3619394593 then (if n < 3541696511 then (if n < 3398173507 then (if n < 3221225471 then 227 else 431) else (if n < 3471209023 then 397 else (if n < 3472760831 then 28069 else 77713))) else (if n < 3543262207 then (if n < 3543261823 then 113 else 3181) else (if n < 3543263167 then 3907 else (if n < 3543614527 then 43 else 197)))) else (if n < 4294443007 then (if n < 3623747551 then (if n < 3619937791 then 313 else 47) else (if n < 4294418431 then 37 else (if n < 4294436863 then 37 else 21407))) else (if n < 4294967293 then (if n < 4294959103 then 33601 else 59) else (if n < 4530962431 then 9241 else (if n < 4628215807 then 64279 else 48809)))))

private def factorGroup34 (n : ℕ) : ℕ :=
  (if n < 5314894751 then (if n < 4831220671 then (if n < 4722786253 then (if n < 4722182767 then 281 else 25243) else (if n < 4723782463 then 5749 else (if n < 4724867071 then 53 else 9433))) else (if n < 5206818047 then (if n < 4831821823 then 53 else 37) else (if n < 5207323327 then 163 else (if n < 5208276991 then 4999 else 37)))) else (if n < 6308225023 then (if n < 6298795903 then (if n < 5429023681 then 379 else 9719) else (if n < 6299843551 then 607 else (if n < 6307454143 then 89 else 149))) else (if n < 6441664511 then (if n < 6441658367 then 577 else 47) else (if n < 6442400023 then 30431 else (if n < 6442400057 then 193 else 13789)))))

private def factorGroup35 (n : ℕ) : ℕ :=
  (if n < 8589868927 then (if n < 6944673821 then (if n < 6788655487 then (if n < 6442450943 then 59 else 101) else (if n < 6942388223 then 43 else (if n < 6942424063 then 59 else 27211))) else (if n < 7239874687 then (if n < 7086526207 then 5531 else 67211) else (if n < 8588869633 then 149 else (if n < 8589867007 then 1447 else 43)))) else (if n < 9663544831 then (if n < 9445571581 then (if n < 9256435711 then 761 else 38351) else (if n < 9445572511 then 269 else (if n < 9662441407 then 43 else 727))) else (if n < 9663654863 then (if n < 9663647207 then 3467 else 337) else (if n < 9663657823 then 431 else (if n < 10629789487 then 1447 else 1451)))))

private def factorGroup36 (n : ℕ) : ℕ :=
  (if n < 14173048831 then (if n < 12884800127 then (if n < 12882804223 then (if n < 12882280447 then 281 else 8039) else (if n < 12883329013 then 229 else (if n < 12884800111 then 101 else 293))) else (if n < 12884862943 then (if n < 12884800507 then 97 else 41) else (if n < 12884901881 then 37 else (if n < 13884776447 then 109 else 53813)))) else (if n < 17179737823 then (if n < 14494990303 then (if n < 14173052671 then 977 else 401) else (if n < 17177640967 then 47 else (if n < 17177673727 then 67 else 73))) else (if n < 18889048063 then (if n < 17179738111 then 59 else 61) else (if n < 18891145183 then 59 else (if n < 18895021723 then 173 else 101)))))

private def factorGroup37 (n : ℕ) : ℕ :=
  (if n < 25769754613 then (if n < 25199378431 then (if n < 19327089631 then (if n < 19324882783 then 571 else 3631) else (if n < 20363994943 then 47 else (if n < 20827272181 then 149 else 43))) else (if n < 25766559487 then (if n < 25765609213 then 59 else 41) else (if n < 25766633471 then 7019 else (if n < 25769601007 then 181 else 139)))) else (if n < 31239378943 then (if n < 28346155003 then (if n < 27769831423 then 10667 else 181) else (if n < 28959499903 then 60133 else (if n < 30546136591 then 257 else 53299))) else (if n < 34355412991 then (if n < 34355281951 then 37 else 53) else (if n < 34359670783 then 131 else (if n < 37021747327 then 33773 else 41)))))

private def factorGroup38 (n : ℕ) : ℕ :=
  (if n < 51533242363 then (if n < 42519157951 then (if n < 38654618623 then (if n < 38612762623 then 73 else 37) else (if n < 40727773621 then 113 else (if n < 41654746751 then 199 else 103))) else (if n < 51529056223 then (if n < 49358563327 then 601 else 223) else (if n < 51533118943 then 223 else (if n < 51533119487 then 67 else 151)))) else (if n < 56667143327 then (if n < 51539200511 then (if n < 51533266943 then 149 else 93893) else (if n < 51539492863 then 41 else (if n < 51539607527 then 1487 else 2879))) else (if n < 68719345663 then (if n < 57919015051 then 41 else 613) else (if n < 74051344453 then 20897 else (if n < 74051477503 then 2467 else 5569)))))

private def factorGroup39 (n : ℕ) : ℕ :=
  (if n < 103079215103 then (if n < 77309262847 then (if n < 77215987831 then (if n < 75564580093 then 61 else 17387) else (if n < 77299530751 then 101 else (if n < 77308362751 then 2789 else 4049))) else (if n < 100797513727 then (if n < 77309304823 then 71 else 167) else (if n < 103066533887 then 79559 else (if n < 103079011327 then 233 else 109)))) else (if n < 137438953471 then (if n < 113334286651 then (if n < 108618487807 then 53 else 227) else (if n < 113384390653 then 53 else (if n < 137421651967 then 421 else 28627))) else (if n < 151129160191 then (if n < 148102971391 then 223 else 241) else (if n < 201594642943 then 71 else (if n < 201594993661 then 641 else 191)))))

private def factorGroup40 (n : ℕ) : ℕ :=
  (if n < 412316860223 then (if n < 302358986623 then (if n < 226768838143 then (if n < 226668573311 then 53 else 61) else (if n < 274875736063 then 8741 else (if n < 274877120383 then 79 else 1511))) else (if n < 403186972807 then (if n < 309237051391 then 166457 else 53) else (if n < 412266135551 then 37 else (if n < 412316049407 then 211 else 37)))) else (if n < 453337146623 then (if n < 444217954321 then (if n < 434473951231 then 1627 else 104789) else (if n < 444317302783 then 727 else (if n < 453337146607 then 419 else 97))) else (if n < 592411885567 then (if n < 549751611391 then 67 else 18583) else (if n < 824463327553 then 353 else (if n < 907165319167 then 71 else 1499)))))

private def factorGroup41 (n : ℕ) : ℕ :=
  (if n < 3225514287103 then (if n < 1737895804927 then (if n < 1648929800173 then (if n < 1612747891231 then 53 else 9613) else (if n < 1648929800191 then 131 else (if n < 1649264181247 then 137 else 53))) else (if n < 2198746431487 then (if n < 1813348586431 then 470251 else 4639) else (if n < 2199006478303 then 61 else (if n < 2199023255551 then 26627 else 13367)))) else (if n < 4397509640191 then (if n < 3553743634591 then (if n < 3297859600351 then 167 else 83) else (if n < 3556106829823 then 155333 else (if n < 3628661276671 then 6367 else 53))) else (if n < 4739242655743 then (if n < 4398012891133 then 503 else 4421) else (if n < 4739337027583 then 131 else (if n < 4837290156031 then 2254327 else 113)))))

private def factorGroup42 (n : ℕ) : ℕ :=
  (if n < 9895470432247 then (if n < 7107487269151 then (if n < 6451040878591 then (if n < 4947725779063 then 389 else 13789) else (if n < 6595719200767 then 16061 else (if n < 6597056724991 then 89 else 43))) else (if n < 8796075720703 then (if n < 7109076844543 then 2270791 else 947711) else (if n < 8796093022207 then 47 else (if n < 9895451558143 then 431 else 947)))) else (if n < 18957180338167 then (if n < 17590038560767 then (if n < 14513205936127 then 67 else 546671) else (if n < 17592152489983 then 587 else (if n < 18957144180223 then 67 else 109))) else (if n < 26388226899967 then (if n < 19790940864511 then 127 else 103) else (if n < 35180043567103 then 101 else (if n < 37914070847767 then 149 else 2267)))))

private def factorGroup43 (n : ℕ) : ℕ :=
  (if n < 303314885410687 then (if n < 70359531457297 then (if n < 51607932519421 then (if n < 38698321247743 then 89 else 283) else (if n < 56897709277183 then 2023639 else 47)) else (if n < 70368188432383 then (if n < 70368072041473 then 1326551 else 47) else (if n < 140737488355327 then 73523 else (if n < 303312566782111 then 2351 else 5645243)))) else (if n < 2426500534256893 then (if n < 316655053832191 then (if n < 309586569981823 then 41 else 2239) else (if n < 562949953421311 then 8438123 else 127)) else (if n < 10132961722621951 then (if n < 9007199254740991 then 157 else 6361) else (if n < 39627080957673463 then 227 else (if n < 40531846890487807 then 15149 else 71)))))

def witness (n : ℕ) : ℕ :=
  if n%3==0 then 3 else if n%5==0 then 5 else if n%7==0 then 7 else if n%11==0 then 11 else if n%13==0 then 13 else if n%17==0 then 17 else if n%19==0 then 19 else if n%23==0 then 23 else if n%29==0 then 29 else if n%31==0 then 31 else (if n < 197131723 then (if n < 13259647 then (if n < 1271131 then (if n < 119177 then (if n < 35303 then factorGroup0 n else factorGroup1 n) else (if n < 317803 then factorGroup2 n else (if n < 589727 then factorGroup3 n else factorGroup4 n))) else (if n < 4619347 then (if n < 1906661 then factorGroup5 n else (if n < 3145213 then factorGroup6 n else factorGroup7 n)) else (if n < 6781847 then factorGroup8 n else (if n < 9240031 then factorGroup9 n else factorGroup10 n)))) else (if n < 50321407 then (if n < 20345543 then (if n < 18071551 then factorGroup11 n else factorGroup12 n) else (if n < 27119101 then factorGroup13 n else (if n < 36960127 then factorGroup14 n else factorGroup15 n))) else (if n < 98417047 then (if n < 56559583 then factorGroup16 n else (if n < 75487813 then factorGroup17 n else factorGroup18 n)) else (if n < 110727167 then factorGroup19 n else (if n < 150831103 then factorGroup20 n else factorGroup21 n))))) else (if n < 3221218303 then (if n < 603978623 then (if n < 301987583 then (if n < 289175063 then factorGroup22 n else factorGroup23 n) else (if n < 402652031 then factorGroup24 n else (if n < 578551807 then factorGroup25 n else factorGroup26 n))) else (if n < 1207943101 then (if n < 805300031 then factorGroup27 n else (if n < 885915647 then factorGroup28 n else factorGroup29 n)) else (if n < 1610406911 then factorGroup30 n else (if n < 2265481027 then factorGroup31 n else factorGroup32 n)))) else (if n < 37794873343 then (if n < 6442438271 then (if n < 4628278783 then factorGroup33 n else factorGroup34 n) else (if n < 12599686783 then factorGroup35 n else (if n < 18924683263 then factorGroup36 n else factorGroup37 n))) else (if n < 1332908663551 then (if n < 74052460543 then factorGroup38 n else (if n < 206158024703 then factorGroup39 n else factorGroup40 n)) else (if n < 4837743785983 then factorGroup41 n else (if n < 37914360676327 then factorGroup42 n else factorGroup43 n))))))

def savedStates : List State → Prop
  | [] => True
  | s::ss => Closed witness s ∧ savedStates ss

theorem saved_mem (front : List State) (saved : savedStates front) (t : State) (hm : t∈front) :
    Closed witness t := by
  induction front with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with eq|hr
    · subst t; exact @saved.1
    · exact @ih saved.2 hr



theorem replay (front : List State) (saved : savedStates front) (s : State)
    (completed : walk witness (fun t => front.contains t) 26 s = true) : Closed witness s :=
  runClosed witness _ (fun t ht => saved_mem front saved t (List.contains_iff_mem.mp ht)) 26 s completed




private def state0 : State := ⟨131071,[131071,27617,18047,16381,1471],68311597029427734215216732870417,68451615647674664667458360573952⟩
private def state1 : State := ⟨770047,[770047,524287,8191,6143,4603,1471,3],158318889532082813263987096891,158644298826379301414819069952⟩
private def state2 : State := ⟨1572607,[1572607,1048447,524287,4603,1471,3,47],338986331905917877962237185529031237,339683184668615317702586977921007616⟩
private def state3 : State := ⟨2096893,[2096893,524287,6143,4603,1471,3,47],451999810804095274200019088478893263,452928912883891884054162523960639488⟩
private def state4 : State := ⟨1048447,[1048447,524287,6143,4603,1471,3,47],215556926750242036288937532091,215999908857525408558640791552⟩
private def state5 : State := ⟨865363,[865363,524287,8191,6143,1471,3],177915515808972412767744911839,178281178588335919045999067136⟩
private def state6 : State := ⟨1048573,[1048573,8191,6143,4603,1471,3,47],215582831896396806626944513969,216025867215513642788167090176⟩
private def state7 : State := ⟨524287,[524287,8191,6143,4603,1471,3,47],205596398053732841325253,206018714192335154970624⟩
private def state8 : State := ⟨770047,[770047,8191,6143,4603,1471,3],301969893459274811818693,302589986469992258863104⟩
private def state9 : State := ⟨7070191,[7070191,770047,8191,6143,1471],943422038483972089571431525612964981,945361621954367931113752677354307584⟩
private def state10 : State := ⟨1048447,[1048447,441887,6143,1471,47],181678744067436733486830188891,182052169275730491136857341952⟩
private def state11 : State := ⟨8191,[8191,6143,4603,1471,3,47],392144756695727419,392949512848539648⟩
private def state12 : State := ⟨4603,[4603,1471,3,3,47],7793435963,7807205376⟩
private def state13 : State := ⟨1151,[1151,3,3,23,47],1151,1152⟩
private def state14 : State := ⟨144383,[144383,131071,13807,8191,1471],2716954675083034601636593,2722521198855985953767424⟩
private def state15 : State := ⟨262111,[262111,131071,13807,1471,3,47],4932323797404744897041681,4942413816451547195768832⟩
private def state16 : State := ⟨131071,[131071,13807,8191,1471,3,47],18817690968348313871,18856114242963111936⟩
private def state17 : State := ⟨70607,[70607,13807,8191,47],10136954064607498207,10157718768822779904⟩
private def state18 : State := ⟨13807,[13807,8191,1471,3,47],143568683906801,143860734885888⟩
private def state19 : State := ⟨8191,[8191,1471,863,3,47],10398253343,10418651136⟩
private def state20 : State := ⟨6143,[6143,1471,863,47],7798372639,7813988352⟩
private def state21 : State := ⟨131071,[131071,69151,24571,13807,8191],288542797690032336922226693772283,289132252262406297791515922006016⟩
private def state22 : State := ⟨13807,[13807,8191,6143,2161],1295633977527201313,1298199271610253312⟩
private def state23 : State := ⟨863,[863,3,23,47],863,864⟩
private def state24 : State := ⟨6143,[6143,751,3,3,3,23],4613393,4620288⟩
private def state25 : State := ⟨282427,[282427,131071,73727,751,3],212882399787200387613339973,213319074432315646537629696⟩
private def state26 : State := ⟨70607,[70607,751,3,3,3],78001035647,78159101952⟩
private def state27 : State := ⟨1471,[1471,751,3,3,3,3],1104721,1106944⟩
private def state28 : State := ⟨1048447,[1048447,131071,35311,9011,3,3],593629256848447593872658504499,594849600181990895081496772608⟩
private def state29 : State := ⟨131071,[131071,35311,9011,8191,3,3],566198631736699703344717,567362043880088373559296⟩
private def state30 : State := ⟨786431,[786431,576703,524287,35311,8191,3],1027174257882436217213805763231164557,1029282076254763699305626438102679552⟩
private def state31 : State := ⟨524287,[524287,35311,9011,8191,3,3],2264807486303904581238349,2269448175520353494237184⟩
private def state32 : State := ⟨1129951,[1129951,576703,524287,262111,3,3],386837315423624929719603227307701191599667,387632456017487490153396311850932150206464⟩
private def state33 : State := ⟨524287,[524287,262111,35311,9011,3,3],593630955042602733692964894739,594849600181990895081496772608⟩
private def state34 : State := ⟨524287,[524287,524221,35311,9011,3,3],311193812883388247659259750084973319,311833247106603631001412401130110976⟩
private def state35 : State := ⟨262111,[262111,35311,9011,3,3],1132263350116639805474797,1134585571636182584918016⟩
private def state36 : State := ⟨524287,[524287,196583,35311,9011,3],445222650080080474293578361467,446137200136493171311122579456⟩
private def state37 : State := ⟨1048447,[1048447,524287,216263,35311,3],513523114303697811610516025170970789,514578215735032315735619272125186048⟩
private def state38 : State := ⟨216263,[216263,35311,8191,3],934209815254891531646501,936126594983546692042752⟩
private def state39 : State := ⟨1048447,[1048447,576703,524287,282487,3,3],386837395264206030715826781370954922435083,387632456017487490153396311850932150206464⟩
private def state40 : State := ⟨564973,[564973,524287,9011,8191,3,3],361457675872540712454233896596757999,362200241667831027868176721178001408⟩
private def state41 : State := ⟨524287,[524287,282487,9011,8191,3,3],639778672383531093440277493963,641091876206393617880073633792⟩
private def state42 : State := ⟨282487,[282487,9011,8191,3,3],1220283303579015107069749,1222785713589465366134784⟩
private def state43 : State := ⟨35311,[35311,9011,8191,3,3],4319785701922619827,4328628874817568768⟩
private def state44 : State := ⟨576703,[576703,524287,524221,131071,52967,3],35284594928217982330052460478252329271741618559,35357094236527016099126680757470400407752671232⟩
private def state45 : State := ⟨262111,[262111,131071,52967,9011,3],222612435770460636284256618539,223068600068246585655561289728⟩
private def state46 : State := ⟨216263,[216263,131071,52967,8191],183673455890928379902950235187,184049977586525148029141385216⟩
private def state47 : State := ⟨1048573,[1048573,1048447,576703,211867,131071,3],59812773825736145232205349252385125585414535147272453,59935725438867201406248462402265800990798334465671168⟩
private def state48 : State := ⟨1048447,[1048447,576703,524287,211867,131071,3],57042069389290154555005087154051387538506651561,57159271008881777925304711353004939079929823232⟩
private def state49 : State := ⟨524287,[524287,211867,131071,9011,8191,3],94340153952706862106446156518956521,94533736081223762729443727712976896⟩
private def state50 : State := ⟨33554167,[33554167,16777183,262111,211867,9011,3],58385340726239878559003139899725312052837539701420256152687761,58505387439154306921238632668893118193106134832523909191958528⟩
private def state51 : State := ⟨262111,[262111,211867,131071,9011,3],47164228929380183627636597000002313,47261098159259267609672459332091904⟩
private def state52 : State := ⟨211867,[211867,131071,9011,8191,3],179939906869151556507115676183,180308792269179845293891387392⟩
private def state53 : State := ⟨131071,[131071,52967,9011,8191,3],849305964917384757924149,851043065820132560338944⟩
private def state54 : State := ⟨108131,[108131,52967,8191],700660735727061907356289,702094946237660019032064⟩
private def state55 : State := ⟨211867,[211867,9011,8191,3],1372843015382133015748073,1375646913674772989607936⟩
private def state56 : State := ⟨52967,[52967,9011,8191,3],6479739720589487819,6492943312226353152⟩
private def state57 : State := ⟨9011,[9011,8191,2207,3,3],122335411116157,122582376382464⟩
private def state58 : State := ⟨4194271,[4194271,786431,524287,16381,13241,751,3],667472236901395364669274813585812468255579,668844207434538655641589099537964929646592⟩
private def state59 : State := ⟨67108351,[67108351,1048573,847423,16381,751,3,3],12066785126251002557042943298361644839280972710991,12091595788075454401768075298495555608075195908096⟩
private def state60 : State := ⟨4194271,[4194271,3145721,847423,16381,751,3],2262523143931750580112263981987927069071333098947,2267174210264147700331514118467916676514099232768⟩
private def state61 : State := ⟨847423,[847423,524287,131071,16381,751,3,3],171481131768893351550199895108357317,171833549749219179470075678007754752⟩
private def state62 : State := ⟨6152191,[6152191,4194271,635567,524287,16381,3],3318667417144970254636130436172812846055787915573,3325490389565592740426030615751813709360672014336⟩
private def state63 : State := ⟨6152191,[6152191,3813401,524287,131071,16381],3017308525655124982148190815860930464426830715763,3023511995061410058176032933049930453462103883776⟩
private def state64 : State := ⟨635567,[635567,524287,131071,16381,751,3],128610798237669075260768113131615893,128875162311914384602556758505816064⟩
private def state65 : State := ⟨524287,[524287,131071,16381,13241,751,3,3],202356003753607527232798608379,202771634682542835074385051648⟩
private def state66 : State := ⟨131071,[131071,16381,13241,751,3,3],385964183269101708096517,386756200184903783940096⟩
private def state67 : State := ⟨16381,[16381,13241,751,3,3],2944695495335365627,2950715638617735168⟩
private def state68 : State := ⟨131071,[131071,110587,35311,16381,751],3146939005135598677571021833825423,3153390403538397240732106981638144⟩
private def state69 : State := ⟨131071,[131071,70621,27647,16381,751],2009639283836989105489281135455209,2013769460327419701368890469646336⟩
private def state70 : State := ⟨70621,[70621,16381,751,3,3,3],554579084138805262612457,555694506214564514758656⟩
private def state71 : State := ⟨16381,[16381,2207,751,3,3,3],222392228331347,222830058799104⟩
private def state72 : State := ⟨8191,[8191,2207,751,3,3,3],13576230287,13602127872⟩
private def state73 : State := ⟨35311,[35311,6143,751,3,3],359528069132161,360238754562048⟩
private def state74 : State := ⟨288383,[288383,141241,131071,24571,3],3330631224510948012088880071596918649463,3337458682801669183407362661663702515712⟩
private def state75 : State := ⟨786431,[786431,524287,282481,131071,24571,751,3],1345165900309012448759044864952958096003141118243577,1347927737415944074838482248072250609698806867951616⟩
private def state76 : State := ⟨9437171,[9437171,6152191,2259847,1048573,786271,131071],145511544164453295816331726991325202296553396824557751339667643475711682528085200297,145810730419930790610919174053795329842790950342511515335845429821584891383692394496⟩
private def state77 : State := ⟨2259847,[2259847,1048573,786431,786271,131071,751,3],2506258223400984618526951514308284953530212833286348816002639547998477,2511410666076067904008130863586466186646381095086604626772560764207104⟩
private def state78 : State := ⟨786431,[786431,786271,524287,282481,131071,751,3],1057664937601867527098222965011427315102485770182495531367,1059837837953509179611403114156264631389100273678053015552⟩
private def state79 : State := ⟨524287,[524287,282481,131071,24571,751,3,3],1710469068880820375543493154457235404000021767,1713978751393564955188092865082105776085925888⟩
private def state80 : State := ⟨288383,[288383,282481,131071,24571,3],940840038931077105402878931504769177018957703,942772003635181114267278619392086014043357184⟩
private def state81 : State := ⟨141241,[141241,131071,24571,751,3,3],11549332743299528793614325641930761,11572967580731487126218384728915968⟩
private def state82 : State := ⟨103058112511,[103058112511,67108351,524287,73727,70621,751],17187898141612860622165959154272603466020771355385439936662777999,17223238554044152367424350900768140502699297873164844462682144768⟩
private def state83 : State := ⟨67108351,[67108351,786271,524287,73727,70621,751],166778701092340449279528714560901623400592102809751409,167121618417363241990444876398088524917650083821912064⟩
private def state84 : State := ⟨1048573,[1048573,131071,73727,70621,24571,751],3314289436435835320490654035978460748522258317,3321102913142460597206657014247012523829100544⟩
private def state85 : State := ⟨131071,[131071,73727,70621,24571,751],6028686112143388671609542460069167,6041062529503767171534168797478912⟩
private def state86 : State := ⟨141241,[141241,24571,751,3,3],88115088336089057027216742391,88294735570766350755450322944⟩
private def state87 : State := ⟨70621,[70621,24571,751,3,3],623863384825150324815151,625130878710060398149632⟩
private def state88 : State := ⟨24571,[24571,2207,751,3,3],250175984442421,250673614553088⟩
private def state89 : State := ⟨524287,[524287,131071,52963,6143,751,3],490672648901698669589053295141,491679748778821208500781187072⟩
private def state90 : State := ⟨524287,[524287,317777,131071,6143,751],155924482350035098126000588970021557,156245007207436245994961244065366016⟩
private def state91 : State := ⟨13241,[13241,6143,751,3],134816662325591,135089532960768⟩
private def state92 : State := ⟨8191,[8191,6911,2207,751],93825327513457,94017907851264⟩
private def state93 : State := ⟨35311,[35311,27647,6007],9719813490391048183,9739414968339529728⟩
private def state94 : State := ⟨131071,[131071,52963,6007,3,3],915166001260814158598707,917045998903350848913408⟩
private def state95 : State := ⟨52963,[52963,6007,3,3],6982215755283885517,6996505728937918464⟩
private def state96 : State := ⟨13241,[13241,6007,3,3],131831953538959,132099269861376⟩
private def state97 : State := ⟨2207,[2207,751,3,3,3],1657457,1660416⟩
private def state98 : State := ⟨524287,[524287,131071,16381,6143,6007,4967],1269186028544775049135163047254739,1271795452932460707568821938946048⟩
private def state99 : State := ⟨8191,[8191,6143,6007,4967],1127480839555954447,1129719180740788224⟩
private def state100 : State := ⟨131071,[131071,35323,24571,16381,6007,3,3],3735530884473163870828248530733442093,3743132548626975976777498772386086912⟩
private def state101 : State := ⟨16381,[16381,8831,6143,6007,3,3],32837138542572445941451,32901439322481053663232⟩
private def state102 : State := ⟨6143,[6143,6007,3,3,3,23],27712651751,27758690304⟩
private def state103 : State := ⟨751,[751,3,3,3,3,23],751,752⟩
private def state104 : State := ⟨1103,[1103,3,3,3,47],1103,1104⟩
private def state105 : State := ⟨524287,[524287,131071,35323,8191,563,3,3],98852689335601864683925633,99055325174084045660749824⟩
private def state106 : State := ⟨1048573,[1048573,786431,262111,131071,35323,563,3],21366482504321503216796818804718063786442269,21410410489308480132819302058910459870838784⟩
private def state107 : State := ⟨524287,[524287,262111,131071,35323,563,3,3],25910377254443940354168431591263,25963589392029517376230457868288⟩
private def state108 : State := ⟨4521343,[4521343,524287,524221,131071,563,3,3],61412334365536117584697581381913318951108189,61538587867688722275022674610991859429801984⟩
private def state109 : State := ⟨147587071,[147587071,33554167,4521343,524287,524221,3,3],1275577555593791535746101473532010293432384814696923055683387238683,1278200281499963634035948717766915983157368117677445248247773790208⟩
private def state110 : State := ⟨55345151,[55345151,33554167,4521343,524287,524221,3],478341577945870930715806967359299467522935297357505155395207178523,479325105562486362763480769162593493684013044129041968092915171328⟩
private def state111 : State := ⟨33554167,[33554167,4521343,524287,524221,563,3,3],8642881432302369736344327028022734413046145584777700857573,8660652075948519623967800633424829941455631816297874980864⟩
private def state112 : State := ⟨4194271,[4194271,524287,524221,35323,563,3,3],56969792619509631858960293293452621973246333,57086913982432328209024551877935863370350592⟩
private def state113 : State := ⟨524221,[524221,131071,35323,563,3,3],25907115520128969164603603326429,25960320965325351062779012841472⟩
private def state114 : State := ⟨3145327,[3145327,524287,131071,35323,563,3],61122379137933099216615087649299491753,61248003521440063372458145189459918848⟩
private def state115 : State := ⟨6291437,[6291437,196583,131071,35323,563],128198507848759207617036494253519843373318639,128462095401796308164467243296535020665044992⟩
private def state116 : State := ⟨524287,[524287,196583,131071,35323,563,3],19432758227660621365160152712039,19472692044022138032172843401216⟩
private def state117 : State := ⟨131071,[131071,35323,8191,563,3,3],188546901478773772159,188933039043586818048⟩
private def state118 : State := ⟨35323,[35323,8191,563,3,3],1438509673984129,1441444694851584⟩
private def state119 : State := ⟨8831,[8831,8191,563,3,3],40724447923,40806383616⟩
private def state120 : State := ⟨94207,[94207,73727,9007,8191,3],288492960263497879459,289079744486122192896⟩
private def state121 : State := ⟨131071,[131071,94207,9007,8191,3,3,3],512879417237876633507,513919545753106120704⟩
private def state122 : State := ⟨27647,[27647,9007,8191,23],1148347941028957,1150697437396992⟩
private def state123 : State := ⟨262111,[262111,131071,35327,9007,3,3],50410859487977997451225597,50514179991164306816237568⟩
private def state124 : State := ⟨16777183,[16777183,786431,141307,131071,9007,8191,3],187997159043536182288743569885040987406759439,188383696586679376403212620793459599608905728⟩
private def state125 : State := ⟨13565471,[13565471,4194271,1048447,524287,9007,3],849981486720486806786206444385735888035884051207761,851729062643245482632279517756561074516925603643392⟩
private def state126 : State := ⟨16777183,[16777183,4194271,1048447,141307,9007,3,3],1051220038679208190157041166741561246435566984286353,1053381349510968421835271032871771240573728062439424⟩
private def state127 : State := ⟨4194271,[4194271,1048447,524287,141307,9007,3,3],62657720231054771838457097758399681665006991,62786540906445826774938573295242589016948736⟩
private def state128 : State := ⟨1048447,[1048447,524287,141307,131071,9007,3,3],14938882163564245571747056343855626321,14969592078540883084105793161540927488⟩
private def state129 : State := ⟨4194271,[4194271,1048573,141307,9007,8191,3,3],62665250294805359995275368585935607047873069,62794086444378287110762230987598529002733568⟩
private def state130 : State := ⟨524287,[524287,141307,131071,9007,8191,3,3],14248581152470506922855477047343,14277858395019002453250703097856⟩
private def state131 : State := ⟨141307,[141307,131071,9007,8191,3,3],27177063616817710381633489,27232853689229969889165312⟩
private def state132 : State := ⟨131071,[131071,35327,9007,8191,3,3],192326378854676062627,192719829657414795264⟩
private def state133 : State := ⟨141307,[141307,9007,8191,3,3],207346122458955149359,207770185006942519296⟩
private def state134 : State := ⟨35327,[35327,9007,8191,3,3],1467345018003037,1470335614451712⟩
private def state135 : State := ⟨9007,[9007,8191,3,3,3,23],41536077731,41619554304⟩
private def state136 : State := ⟨40531,[40531,8191,3,23],1893959476085059,1897789246930944⟩
private def state137 : State := ⟨16381,[16381,563,3,3,3,23],75541522073,75689558016⟩
private def state138 : State := ⟨8191,[8191,563,3,3,3,23],4611533,4620288⟩
private def state139 : State := ⟨524287,[524287,8831,6143,563,3],16012822301680973,16045722939949056⟩
private def state140 : State := ⟨524287,[524287,9007,6143,3,3,23],16331954531903581,16365474665201664⟩
private def state141 : State := ⟨9007,[9007,6143,3,3,23],31150790563,31214665728⟩
private def state142 : State := ⟨6143,[6143,563,3,3,23],3458509,3465216⟩
private def state143 : State := ⟨131071,[131071,8191,6911,563,23],4177272689376973,4185840766943232⟩
private def state144 : State := ⟨8191,[8191,6911,563,23],31870304563,31935430656⟩
private def state145 : State := ⟨563,[563,3,3,3,23],563,564⟩
private def state146 : State := ⟨562,[3,3,3,3,23,47],1,1⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 60000000 in
theorem finiteRoot : Closed witness ⟨562,[3,3,3,3,23,47],1,1⟩ := by
  have block0 : Closed witness state0 := replay [] True.intro state0 (by decide +kernel)
  have block1 : Closed witness state1 := replay [] True.intro state1 (by decide +kernel)
  have block2 : Closed witness state2 := replay [] True.intro state2 (by decide +kernel)
  have block3 : Closed witness state3 := replay [] True.intro state3 (by decide +kernel)
  have block4 : Closed witness state4 := replay [state2,state3] ⟨block2,block3,True.intro⟩ state4 (by decide +kernel)
  have block5 : Closed witness state5 := replay [] True.intro state5 (by decide +kernel)
  have block6 : Closed witness state6 := replay [] True.intro state6 (by decide +kernel)
  have block7 : Closed witness state7 := replay [state1,state4,state5,state6] ⟨block1,block4,block5,block6,True.intro⟩ state7 (by decide +kernel)
  have block8 : Closed witness state8 := replay [] True.intro state8 (by decide +kernel)
  have block9 : Closed witness state9 := replay [] True.intro state9 (by decide +kernel)
  have block10 : Closed witness state10 := replay [] True.intro state10 (by decide +kernel)
  have block11 : Closed witness state11 := replay [state7,state8,state9,state10] ⟨block7,block8,block9,block10,True.intro⟩ state11 (by decide +kernel)
  have block12 : Closed witness state12 := replay [state0,state11] ⟨block0,block11,True.intro⟩ state12 (by decide +kernel)
  have block13 : Closed witness state13 := replay [state12] ⟨block12,True.intro⟩ state13 (by decide +kernel)
  have block14 : Closed witness state14 := replay [] True.intro state14 (by decide +kernel)
  have block15 : Closed witness state15 := replay [] True.intro state15 (by decide +kernel)
  have block16 : Closed witness state16 := replay [state14,state15] ⟨block14,block15,True.intro⟩ state16 (by decide +kernel)
  have block17 : Closed witness state17 := replay [] True.intro state17 (by decide +kernel)
  have block18 : Closed witness state18 := replay [state16,state17] ⟨block16,block17,True.intro⟩ state18 (by decide +kernel)
  have block19 : Closed witness state19 := replay [state18] ⟨block18,True.intro⟩ state19 (by decide +kernel)
  have block20 : Closed witness state20 := replay [] True.intro state20 (by decide +kernel)
  have block21 : Closed witness state21 := replay [] True.intro state21 (by decide +kernel)
  have block22 : Closed witness state22 := replay [state21] ⟨block21,True.intro⟩ state22 (by decide +kernel)
  have block23 : Closed witness state23 := replay [state19,state20,state22] ⟨block19,block20,block22,True.intro⟩ state23 (by decide +kernel)
  have block24 : Closed witness state24 := replay [] True.intro state24 (by decide +kernel)
  have block25 : Closed witness state25 := replay [] True.intro state25 (by decide +kernel)
  have block26 : Closed witness state26 := replay [state25] ⟨block25,True.intro⟩ state26 (by decide +kernel)
  have block27 : Closed witness state27 := replay [state26] ⟨block26,True.intro⟩ state27 (by decide +kernel)
  have block28 : Closed witness state28 := replay [] True.intro state28 (by decide +kernel)
  have block29 : Closed witness state29 := replay [state28] ⟨block28,True.intro⟩ state29 (by decide +kernel)
  have block30 : Closed witness state30 := replay [] True.intro state30 (by decide +kernel)
  have block31 : Closed witness state31 := replay [state30] ⟨block30,True.intro⟩ state31 (by decide +kernel)
  have block32 : Closed witness state32 := replay [] True.intro state32 (by decide +kernel)
  have block33 : Closed witness state33 := replay [state32] ⟨block32,True.intro⟩ state33 (by decide +kernel)
  have block34 : Closed witness state34 := replay [] True.intro state34 (by decide +kernel)
  have block35 : Closed witness state35 := replay [state33,state34] ⟨block33,block34,True.intro⟩ state35 (by decide +kernel)
  have block36 : Closed witness state36 := replay [] True.intro state36 (by decide +kernel)
  have block37 : Closed witness state37 := replay [] True.intro state37 (by decide +kernel)
  have block38 : Closed witness state38 := replay [state37] ⟨block37,True.intro⟩ state38 (by decide +kernel)
  have block39 : Closed witness state39 := replay [] True.intro state39 (by decide +kernel)
  have block40 : Closed witness state40 := replay [] True.intro state40 (by decide +kernel)
  have block41 : Closed witness state41 := replay [state39,state40] ⟨block39,block40,True.intro⟩ state41 (by decide +kernel)
  have block42 : Closed witness state42 := replay [state41] ⟨block41,True.intro⟩ state42 (by decide +kernel)
  have block43 : Closed witness state43 := replay [state29,state31,state35,state36,state38,state42] ⟨block29,block31,block35,block36,block38,block42,True.intro⟩ state43 (by decide +kernel)
  have block44 : Closed witness state44 := replay [] True.intro state44 (by decide +kernel)
  have block45 : Closed witness state45 := replay [state44] ⟨block44,True.intro⟩ state45 (by decide +kernel)
  have block46 : Closed witness state46 := replay [] True.intro state46 (by decide +kernel)
  have block47 : Closed witness state47 := replay [] True.intro state47 (by decide +kernel)
  have block48 : Closed witness state48 := replay [state47] ⟨block47,True.intro⟩ state48 (by decide +kernel)
  have block49 : Closed witness state49 := replay [state48] ⟨block48,True.intro⟩ state49 (by decide +kernel)
  have block50 : Closed witness state50 := replay [] True.intro state50 (by decide +kernel)
  have block51 : Closed witness state51 := replay [state50] ⟨block50,True.intro⟩ state51 (by decide +kernel)
  have block52 : Closed witness state52 := replay [state49,state51] ⟨block49,block51,True.intro⟩ state52 (by decide +kernel)
  have block53 : Closed witness state53 := replay [state45,state46,state52] ⟨block45,block46,block52,True.intro⟩ state53 (by decide +kernel)
  have block54 : Closed witness state54 := replay [] True.intro state54 (by decide +kernel)
  have block55 : Closed witness state55 := replay [] True.intro state55 (by decide +kernel)
  have block56 : Closed witness state56 := replay [state53,state54,state55] ⟨block53,block54,block55,True.intro⟩ state56 (by decide +kernel)
  have block57 : Closed witness state57 := replay [state43,state56] ⟨block43,block56,True.intro⟩ state57 (by decide +kernel)
  have block58 : Closed witness state58 := replay [] True.intro state58 (by decide +kernel)
  have block59 : Closed witness state59 := replay [] True.intro state59 (by decide +kernel)
  have block60 : Closed witness state60 := replay [] True.intro state60 (by decide +kernel)
  have block61 : Closed witness state61 := replay [state59,state60] ⟨block59,block60,True.intro⟩ state61 (by decide +kernel)
  have block62 : Closed witness state62 := replay [] True.intro state62 (by decide +kernel)
  have block63 : Closed witness state63 := replay [] True.intro state63 (by decide +kernel)
  have block64 : Closed witness state64 := replay [state62,state63] ⟨block62,block63,True.intro⟩ state64 (by decide +kernel)
  have block65 : Closed witness state65 := replay [state58,state61,state64] ⟨block58,block61,block64,True.intro⟩ state65 (by decide +kernel)
  have block66 : Closed witness state66 := replay [state65] ⟨block65,True.intro⟩ state66 (by decide +kernel)
  have block67 : Closed witness state67 := replay [state66] ⟨block66,True.intro⟩ state67 (by decide +kernel)
  have block68 : Closed witness state68 := replay [] True.intro state68 (by decide +kernel)
  have block69 : Closed witness state69 := replay [] True.intro state69 (by decide +kernel)
  have block70 : Closed witness state70 := replay [] True.intro state70 (by decide +kernel)
  have block71 : Closed witness state71 := replay [state68,state69,state70] ⟨block68,block69,block70,True.intro⟩ state71 (by decide +kernel)
  have block72 : Closed witness state72 := replay [state57,state67,state71] ⟨block57,block67,block71,True.intro⟩ state72 (by decide +kernel)
  have block73 : Closed witness state73 := replay [] True.intro state73 (by decide +kernel)
  have block74 : Closed witness state74 := replay [] True.intro state74 (by decide +kernel)
  have block75 : Closed witness state75 := replay [] True.intro state75 (by decide +kernel)
  have block76 : Closed witness state76 := replay [] True.intro state76 (by decide +kernel)
  have block77 : Closed witness state77 := replay [state76] ⟨block76,True.intro⟩ state77 (by decide +kernel)
  have block78 : Closed witness state78 := replay [state77] ⟨block77,True.intro⟩ state78 (by decide +kernel)
  have block79 : Closed witness state79 := replay [state75,state78] ⟨block75,block78,True.intro⟩ state79 (by decide +kernel)
  have block80 : Closed witness state80 := replay [] True.intro state80 (by decide +kernel)
  have block81 : Closed witness state81 := replay [state74,state79,state80] ⟨block74,block79,block80,True.intro⟩ state81 (by decide +kernel)
  have block82 : Closed witness state82 := replay [] True.intro state82 (by decide +kernel)
  have block83 : Closed witness state83 := replay [state82] ⟨block82,True.intro⟩ state83 (by decide +kernel)
  have block84 : Closed witness state84 := replay [] True.intro state84 (by decide +kernel)
  have block85 : Closed witness state85 := replay [state83,state84] ⟨block83,block84,True.intro⟩ state85 (by decide +kernel)
  have block86 : Closed witness state86 := replay [] True.intro state86 (by decide +kernel)
  have block87 : Closed witness state87 := replay [state81,state85,state86] ⟨block81,block85,block86,True.intro⟩ state87 (by decide +kernel)
  have block88 : Closed witness state88 := replay [state87] ⟨block87,True.intro⟩ state88 (by decide +kernel)
  have block89 : Closed witness state89 := replay [] True.intro state89 (by decide +kernel)
  have block90 : Closed witness state90 := replay [] True.intro state90 (by decide +kernel)
  have block91 : Closed witness state91 := replay [state89,state90] ⟨block89,block90,True.intro⟩ state91 (by decide +kernel)
  have block92 : Closed witness state92 := replay [] True.intro state92 (by decide +kernel)
  have block93 : Closed witness state93 := replay [] True.intro state93 (by decide +kernel)
  have block94 : Closed witness state94 := replay [] True.intro state94 (by decide +kernel)
  have block95 : Closed witness state95 := replay [state94] ⟨block94,True.intro⟩ state95 (by decide +kernel)
  have block96 : Closed witness state96 := replay [state95] ⟨block95,True.intro⟩ state96 (by decide +kernel)
  have block97 : Closed witness state97 := replay [state72,state73,state88,state91,state92,state93,state96] ⟨block72,block73,block88,block91,block92,block93,block96,True.intro⟩ state97 (by decide +kernel)
  have block98 : Closed witness state98 := replay [] True.intro state98 (by decide +kernel)
  have block99 : Closed witness state99 := replay [state98] ⟨block98,True.intro⟩ state99 (by decide +kernel)
  have block100 : Closed witness state100 := replay [] True.intro state100 (by decide +kernel)
  have block101 : Closed witness state101 := replay [state100] ⟨block100,True.intro⟩ state101 (by decide +kernel)
  have block102 : Closed witness state102 := replay [state101] ⟨block101,True.intro⟩ state102 (by decide +kernel)
  have block103 : Closed witness state103 := replay [state24,state27,state97,state99,state102] ⟨block24,block27,block97,block99,block102,True.intro⟩ state103 (by decide +kernel)
  have block104 : Closed witness state104 := replay [] True.intro state104 (by decide +kernel)
  have block105 : Closed witness state105 := replay [] True.intro state105 (by decide +kernel)
  have block106 : Closed witness state106 := replay [] True.intro state106 (by decide +kernel)
  have block107 : Closed witness state107 := replay [state106] ⟨block106,True.intro⟩ state107 (by decide +kernel)
  have block108 : Closed witness state108 := replay [] True.intro state108 (by decide +kernel)
  have block109 : Closed witness state109 := replay [] True.intro state109 (by decide +kernel)
  have block110 : Closed witness state110 := replay [] True.intro state110 (by decide +kernel)
  have block111 : Closed witness state111 := replay [state109,state110] ⟨block109,block110,True.intro⟩ state111 (by decide +kernel)
  have block112 : Closed witness state112 := replay [state111] ⟨block111,True.intro⟩ state112 (by decide +kernel)
  have block113 : Closed witness state113 := replay [state108,state112] ⟨block108,block112,True.intro⟩ state113 (by decide +kernel)
  have block114 : Closed witness state114 := replay [] True.intro state114 (by decide +kernel)
  have block115 : Closed witness state115 := replay [] True.intro state115 (by decide +kernel)
  have block116 : Closed witness state116 := replay [state114,state115] ⟨block114,block115,True.intro⟩ state116 (by decide +kernel)
  have block117 : Closed witness state117 := replay [state105,state107,state113,state116] ⟨block105,block107,block113,block116,True.intro⟩ state117 (by decide +kernel)
  have block118 : Closed witness state118 := replay [state117] ⟨block117,True.intro⟩ state118 (by decide +kernel)
  have block119 : Closed witness state119 := replay [state118] ⟨block118,True.intro⟩ state119 (by decide +kernel)
  have block120 : Closed witness state120 := replay [] True.intro state120 (by decide +kernel)
  have block121 : Closed witness state121 := replay [] True.intro state121 (by decide +kernel)
  have block122 : Closed witness state122 := replay [] True.intro state122 (by decide +kernel)
  have block123 : Closed witness state123 := replay [] True.intro state123 (by decide +kernel)
  have block124 : Closed witness state124 := replay [] True.intro state124 (by decide +kernel)
  have block125 : Closed witness state125 := replay [] True.intro state125 (by decide +kernel)
  have block126 : Closed witness state126 := replay [] True.intro state126 (by decide +kernel)
  have block127 : Closed witness state127 := replay [state125,state126] ⟨block125,block126,True.intro⟩ state127 (by decide +kernel)
  have block128 : Closed witness state128 := replay [state127] ⟨block127,True.intro⟩ state128 (by decide +kernel)
  have block129 : Closed witness state129 := replay [] True.intro state129 (by decide +kernel)
  have block130 : Closed witness state130 := replay [state124,state128,state129] ⟨block124,block128,block129,True.intro⟩ state130 (by decide +kernel)
  have block131 : Closed witness state131 := replay [state130] ⟨block130,True.intro⟩ state131 (by decide +kernel)
  have block132 : Closed witness state132 := replay [state123,state131] ⟨block123,block131,True.intro⟩ state132 (by decide +kernel)
  have block133 : Closed witness state133 := replay [] True.intro state133 (by decide +kernel)
  have block134 : Closed witness state134 := replay [state132,state133] ⟨block132,block133,True.intro⟩ state134 (by decide +kernel)
  have block135 : Closed witness state135 := replay [state120,state121,state122,state134] ⟨block120,block121,block122,block134,True.intro⟩ state135 (by decide +kernel)
  have block136 : Closed witness state136 := replay [] True.intro state136 (by decide +kernel)
  have block137 : Closed witness state137 := replay [] True.intro state137 (by decide +kernel)
  have block138 : Closed witness state138 := replay [state119,state135,state136,state137] ⟨block119,block135,block136,block137,True.intro⟩ state138 (by decide +kernel)
  have block139 : Closed witness state139 := replay [] True.intro state139 (by decide +kernel)
  have block140 : Closed witness state140 := replay [] True.intro state140 (by decide +kernel)
  have block141 : Closed witness state141 := replay [state140] ⟨block140,True.intro⟩ state141 (by decide +kernel)
  have block142 : Closed witness state142 := replay [state139,state141] ⟨block139,block141,True.intro⟩ state142 (by decide +kernel)
  have block143 : Closed witness state143 := replay [] True.intro state143 (by decide +kernel)
  have block144 : Closed witness state144 := replay [state143] ⟨block143,True.intro⟩ state144 (by decide +kernel)
  have block145 : Closed witness state145 := replay [state138,state142,state144] ⟨block138,block142,block144,True.intro⟩ state145 (by decide +kernel)
  have block146 : Closed witness state146 := replay [state13,state23,state103,state104,state145] ⟨block13,block23,block103,block104,block145,True.intro⟩ state146 (by decide +kernel)
  exact block146

open Finset
theorem first_balance_false (p : ℕ) (pp : p.Prime) (big : 200≤p)
    (R : Finset ℕ) (pr : ∀r∈R, r.Prime ∧ 563≤r)
    (bal : (2^p+1)*(∏r∈R,(r+1))=2^(p-18)*262683*(∏r∈R,r)) : False :=
  (closed_impossible finiteRoot) R (first_state p pp big R pr bal)

end ResidualSieve

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p pp big R pr bal
  exact ResidualSieve.first_balance_false p pp (by omega) R pr bal
