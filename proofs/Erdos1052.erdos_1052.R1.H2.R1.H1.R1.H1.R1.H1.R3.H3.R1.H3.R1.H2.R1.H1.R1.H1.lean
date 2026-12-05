import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R1

/-!
The six small primes are forced by checking the product bound when each
one is omitted. Routing the unit-valuation prime through the resulting
prefix leaves either the distinguished prime 11 or a support containing
37 or 43. In the latter case all other primes outside the indicated head
are at least 47.

This continues the component search of NonEstSpes in PR 44930, the
component partition by drdedge, and the odd-prime seed reduction by
MacChan1203 in PR 56537. The parent strips the forced prime factors
from the product interval and divisibility of PR 69061.
-/

section

/- The merged Search243 prefix language with its two-special-root pruning leaf disabled. -/

open Finset

namespace Search243
def products (B : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | q :: qs =>
    let ds := products B qs
    ds ++ ((ds.map (q * ·)).filter (· ≤ B))

def firstDouble (N : ℕ) : ℕ → ℕ → ℕ
  | 0,b => b
  | f+1,b => if N ≤ b then b else firstDouble N f (2*b)

def raw (N k : ℕ) (O : List ℕ) : List ℕ :=
  (products N O).flatMap fun z => ((List.range (k+1)).map fun j =>
    firstDouble (N+1) (2*N).log2 (2*(3^j*z)) - 1)
def avail (X : List ℕ) := X.filter fun q => X.all fun p => (p+1)%q != 0
def cost (n : ℕ) : ℕ := if n%27=0 then 3 else if n%9=0 then 2 else if n%3=0 then 1 else 0
def budget (X : List ℕ) : ℕ := 3 - (X.map fun p => cost (p+1)).sum
def score (X : List ℕ) : ℕ := budget X + ((avail X).filter fun q =>
  q%3==2 || (q%3==1 && q%8==3 && decide (44≤q))).length
def num (X : List ℕ) : ℕ := (X.map (·+1)).prod
def goodUpper (X : List ℕ) (N : ℕ) : Prop :=
  128*(2^64+1)*num X*(N+1)^((avail X).length+budget X+1) <
  243*2^64*X.prod*(N-1)^((avail X).length+budget X)*(N-3)

instance (X : List ℕ) (N : ℕ) : Decidable (goodUpper X N) := by unfold goodUpper; infer_instance

inductive Cert where
  | cap | over | under
  | jump (M : ℕ) (factors : List ℕ) (next : Cert)
  | split (yes no : Cert)

def screen (N M : ℕ) (fs : List ℕ) (p : ℕ) : Bool :=
  decide (p<N ∨ M≤p ∨ p=23 ∨ p=137 ∨ p=547) ||
  fs.any fun d => decide (1<d ∧ d<p ∧ p%d=0)

def check (X : List ℕ) (N : ℕ) : Cert → Bool
  | .cap => false
  | .over => decide (243*X.prod ≤ 128*num X)
  | .under => decide (goodUpper X N)
  | .jump M fs t => decide (N≤M ∧ M≤2*N-1) &&
      (raw N (budget X) (avail X)).all (screen N M fs) && check X M t
  | .split a b => check (N::X) (N+1) a && check X (N+1) b

end Search243

namespace Search243
open Finset

/-- Products of subsets of a list, restricted as they are generated. -/

theorem mem_products {B : ℕ} (O : List ℕ) (F : Finset ℕ)
    (sub : ∀ p ∈ F, p ∈ O) (pos : ∀ p ∈ F, 0<p)
    (cap : ∏ p ∈ F,p ≤ B) : (∏ p ∈ F,p) ∈ products B O := by
  induction O generalizing F with
  | nil =>
    have nil : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by simpa using sub p hp
    simp [nil,products]
  | cons q qs ih =>
    by_cases hq : q ∈ F
    · have ss : ∀ p ∈ F.erase q, p ∈ qs := by
        intro p hp
        exact (List.mem_cons.mp (sub p (mem_of_mem_erase hp))).resolve_left (ne_of_mem_erase hp)
      have eq := Finset.mul_prod_erase F (fun p : ℕ => p) hq
      have hle : ∏ p ∈ F.erase q,p ≤ ∏ p ∈ F,p := by
        rw [← eq]
        exact Nat.le_mul_of_pos_left _ (pos q hq)
      have hm := ih (F.erase q) ss (fun p hp => pos p (mem_of_mem_erase hp)) (hle.trans cap)
      apply List.mem_append_right _ (List.mem_filter.mpr ⟨?_,by simpa using cap⟩)
      exact List.mem_map.mpr ⟨_,hm,eq⟩
    · apply List.mem_append_left
      apply ih F _ pos cap
      intro p hp
      exact (List.mem_cons.mp (sub p hp)).resolve_left (fun eq => hq (eq ▸ hp))

/-- All doubles of b, in increasing order until the first one reaching N.
Only the first can occur in [N,2N). -/

theorem firstDouble_eq {b N i f : ℕ} (hf : i ≤ f)
    (lo : N ≤ 2^i*b) (hi : 2^i*b < 2*N) : firstDouble N f b = 2^i*b := by
  induction i generalizing f b with
  | zero =>
    simp only [pow_zero,one_mul] at *
    cases f <;> simp [firstDouble,lo]
  | succ i ih =>
    cases f with
    | zero => omega
    | succ f =>
      have hb : b < N := by
        have hp : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ] at hi
        nlinarith
      rw [firstDouble,if_neg (by omega : ¬ N ≤ b)]
      rw [show 2^(i+1)*b = 2^i*(2*b) from by ring] at *
      exact ih (by omega) lo hi


theorem mem_raw {N k j i z p : ℕ} {O : List ℕ}
    (hN : N ≤ p) (hhi : p < 2*N-1) (hj : j ≤ k) (hi : 0 < i)
    (hz : z ∈ products N O) (eq : p+1=2^i*(3^j*z)) : p ∈ raw N k O := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have pos : 0 < 3^j*z := by by_contra! h; rw [show 3^j*z=0 from by omega, mul_zero] at eq; omega
  have e : 2^i*(2*(3^j*z)) = p+1 := by rw [eq,pow_succ]; ring
  have hpow : 2^i ≤ 2*N := (Nat.le_mul_of_pos_right _ (by positivity : 0<2*(3^j*z))).trans (by omega)
  have hf : i ≤ (2*N).log2 := (Nat.le_log2 (by omega)).mpr hpow
  have hh := firstDouble_eq (b:=2*(3^j*z)) hf (by omega : N+1≤2^i*(2*(3^j*z)))
    (by omega : 2^i*(2*(3^j*z))<2*(N+1))
  apply List.mem_flatMap.mpr
  refine ⟨z,hz,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩⟩
  omega

end Search243

namespace Search243
open Finset
theorem shape {O : List ℕ} {k N p : ℕ} (hp : p.Prime) (hl : N ≤ p) (hN : 4≤N)
    (hu : p<2*N-1) (hk : (p+1).factorization 3 ≤ k)
    (small : ∀ c, c.Prime → 5≤c → c ∣ p+1 → c∈O ∧ (p+1).factorization c=1) :
    p ∈ raw N k O := by
  classical
  let n := p+1
  let F := n.primeFactors.filter fun q => q≠2 ∧ q≠3
  have hn : n ≠ 0 := by dsimp [n]; omega
  have primeF {c} (hc : c ∈ F) : c.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hc).1
  have hF {c} (hc : c ∈ F) : c ∈ O ∧ n.factorization c=1 := by
    obtain ⟨hpc,h2,h3⟩ := mem_filter.mp hc
    exact small c (primeF hc) (by have := (primeF hc).two_le; have := (primeF hc).eq_two_or_odd; omega)
      (Nat.dvd_of_mem_primeFactors hpc)
  have n2 : 2 ∉ F := by simp [F]
  have n3 : 3 ∉ F := by simp [F]
  have df := Nat.prod_primeFactors_pow_factorization hn
  have en : n.primeFactors ⊆ insert 2 (insert 3 F) := by
    intro c hc
    by_cases h2 : c=2
    · simp [h2]
    by_cases h3 : c=3
    · simp [h3]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,h2,h3⟩))
  have pe := Finset.prod_subset (f:=fun c => c^n.factorization c) en (by
    intro c _ hn'
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using hn'
    simp [z])
  have split : n = 2^n.factorization 2*(3^n.factorization 3*(∏ c ∈ F,c)) := by
    calc
      n = _ := df.trans pe
      _ = _ := by
        rw [prod_insert (by simp [n2]),prod_insert n3]
        congr 2
        exact prod_congr rfl fun c hc => by simp [(hF hc).2]
  have even : 2 ∣ n := by
    obtain ⟨a,h⟩ := hp.odd_of_ne_two (by omega)
    dsimp [n]
    exact ⟨a+1,by omega⟩
  have pos := Nat.prime_two.factorization_pos_of_dvd hn even
  have wz : (2:ℕ) ≤ 2^n.factorization 2 :=
    (show 2^1 ≤ 2^n.factorization 2 from Nat.pow_le_pow_right (by decide) pos)
  have w3 : 1 ≤ 3^n.factorization 3 := Nat.one_le_pow _ _ (by decide)
  have bound : (∏ c ∈ F,c) ≤ N := by
    change p+1 = _ at split
    have le := Nat.mul_le_mul wz (Nat.mul_le_mul_right (∏ c ∈ F,c) w3)
    rw [one_mul, ← split] at le
    omega
  exact mem_raw hl hu hk pos (mem_products O F (fun c hc => (hF hc).1)
    (fun c hc => (primeF hc).pos) bound) split
end Search243

namespace Search243
open Finset
def Prefix (Q : Finset ℕ) (X : List ℕ) (N : ℕ) : Prop :=
  X.Nodup ∧ ∀ q, q ∈ X ↔ q ∈ Q ∧ q < N

structure Rules (Q : Finset ℕ) : Prop where
  start : Prefix Q [] 5
  prime : ∀ q ∈ Q, q.Prime
  clean : ∀ q ∈ Q, q ≠ 23 ∧ q ≠ 137 ∧ q ≠ 547

  excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod
  deficit : ∀ X N, 4 ≤ N → Prefix Q X N → ¬ goodUpper X N
  scan : ∀ X N, 4≤N → Prefix Q X N → ∀ q∈Q, N≤q → q<2*N-1 → q ∈ raw N (budget X) (avail X)

theorem sound {Q : Finset ℕ} (R : Rules Q) (t : Cert) (X : List ℕ) (N : ℕ)
    (hN : 4≤N) (h : Prefix Q X N) (valid : check X N t = true) : False := by
  induction t generalizing X N with
  | cap => simp [check] at valid
  | «over» => exact (Nat.not_le.mpr (R.excess X N h)) (of_decide_eq_true valid)
  | «under» => exact R.deficit X N hN h (of_decide_eq_true valid)
  | jump M fs t ih =>
    obtain ⟨⟨hm,table⟩,go⟩ := (show (_ ∧ _) ∧ _ by simpa only [check,Bool.and_eq_true] using valid)
    obtain ⟨hl,hu⟩ := of_decide_eq_true hm
    apply ih X M (hN.trans hl) ⟨h.1,?_⟩ go
    intro p
    rw [h.2]
    constructor
    · exact fun ⟨hq,hp⟩ => ⟨hq,hp.trans_le hl⟩
    rintro ⟨hq,hp⟩
    refine ⟨hq,?_⟩
    by_contra! hn
    have hr := R.scan X N hN h p hq hn (hp.trans_le hu)
    have ht := List.all_eq_true.mp table p hr
    simp only [screen,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at ht
    obtain ⟨h23,h137,h547⟩ := R.clean p hq
    rcases ht with hbad | ⟨d,_,hd,hp',hm⟩
    · omega
    have hdvd := Nat.dvd_of_mod_eq_zero hm
    rcases (Nat.dvd_prime (R.prime p hq)).mp hdvd with rfl|rfl <;> omega
  | split a b ia ib =>
    obtain ⟨ha,hb⟩ := (show _ ∧ _ by simpa only [check,Bool.and_eq_true] using valid)
    by_cases hn : N ∈ Q
    · apply ia (N::X) (N+1) (by omega) ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl N) ((h.2 N).mp hx).2,h.1⟩,?_⟩ ha
      intro q
      simp only [List.mem_cons,h.2]
      constructor
      · rintro (rfl | ⟨hq,lt⟩)
        · exact ⟨hn,by omega⟩
        · exact ⟨hq,by omega⟩
      · rintro ⟨hq,lt⟩
        by_cases he : q=N
        · exact Or.inl he
        · exact Or.inr ⟨hq,by omega⟩
    · apply ib X (N+1) (by omega) ⟨h.1,?_⟩ hb
      intro q
      rw [h.2]
      constructor
      · rintro ⟨hq,lt⟩; exact ⟨hq,by omega⟩
      · rintro ⟨hq,lt⟩
        have : q≠N := fun e => hn (e ▸ hq)
        exact ⟨hq,by omega⟩
end Search243


namespace Search243
open Finset
theorem avail_nodup {X : List ℕ} (hn : X.Nodup) : (avail X).Nodup :=
  hn.filter _


end Search243

end

section

/- A uniform upper bound for the unseen factors, adapted from the merged Search243 proof of the seven-three component step. -/

open Finset

namespace OMA.ShiftTreeTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem bound (Q O : Finset ℕ) (N k : ℕ) (hN : 4 ≤ N)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (hv : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤
      (((N:ℚ)+1)/((N:ℚ)-1))^(O.card+k) * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  let B := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have props (q : ℕ) (h : g q ≠ 1) : (g q).Prime ∧ 5 ≤ g q := by
    obtain ⟨hp,h2,h3⟩ := (hg q).2.2.1 h
    have odd := hp.eq_two_or_odd.resolve_left h2
    have hz : g q ≠ 3 := fun hz => h3 (Finset.mem_singleton.mpr hz)
    have := hp.two_le
    exact ⟨hp,by omega⟩
  have memChild {q} (hq : q ∈ Q) (h : g q ≠ 1) :=
    child _ (props q h).1 (props q h).2 q hq (hg q).1
  have nontriv {q} (hm : g q ∈ Q) : g q ≠ 1 := (hQ _ hm).ne_one
  have small {q} (hq : q ∈ Q) (hm : g q ∈ Q) : 2*g q ≤ q+1 := by
    have hqr := hge q hq
    have hgr := hge _ hm
    exact two_mul_le (hQ _ hm) (by omega) (hQ q hq) (by omega) (hg q).1
  let L := Q.filter (fun q => g q ∉ Q)
  have lQ : L ⊆ Q := Finset.filter_subset _ _
  have hpath : (∏ q ∈ Q,(1+1/(q:ℚ))) ≤ ∏ q ∈ L,B q :=
    path_bound g B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun q hq hm => by have := small hq hm; have := (hQ _ hm).two_le; omega)
      (fun q hq r hr hm he => ((memChild hq (nontriv hm)).2 r hr (he ▸ (hg r).1)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq hm => B_step (hQ _ hm).two_le (small hq hm))
  let A := L.filter (fun q => g q ≠ 1)
  let C := L.filter (fun q => ¬g q ≠ 1)
  let D := C.filter (fun q => 3 ∣ q+1)
  let M := C.filter (fun q => ¬3 ∣ q+1)
  have aL : A ⊆ L := Finset.filter_subset _ _
  have cL : C ⊆ L := Finset.filter_subset _ _
  have dQ : D ⊆ Q := (Finset.filter_subset _ _).trans (cL.trans lQ)
  have mC : M ⊆ C := Finset.filter_subset _ _
  have haCard : A.card ≤ O.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q hq
      have h := (memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).1
      exact h.resolve_left (Finset.mem_filter.mp (aL hq)).2
    · intro q hq r hr he
      exact ((memChild (lQ (aL hq)) (Finset.mem_filter.mp hq).2).2 r (lQ (aL hr))
        (he ▸ (hg r).1)).symm
  have hdCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (Finset.mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg dQ (by simp)
    _ ≤ k := hv
  have pow2 (q : ℕ) (hq : q ∈ M) : q+1 = 2^(q+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q)
    intro c hc hd
    by_contra h2
    have hg1 := not_not.mp (Finset.mem_filter.mp (mC hq)).2
    have e := Finset.mem_singleton.mp ((hg q).2.1 hg1 c hc h2 hd)
    exact (Finset.mem_filter.mp hq).2 (e ▸ hd)
  have hM : (∏ q ∈ M, B q) ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ _ rfl hN (fun q hq => hge q (lQ (cL (mC hq))))
    intro q hq r hr hlt
    have eq := pow2 q hq
    have er := pow2 r hr
    have hlt' : (q+1).primeFactorsList.length < (r+1).primeFactorsList.length := by
      by_contra! hle
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hlt')
    rw [pow_succ] at h
    omega
  have ratN : (4:ℚ) ≤ N := by exact_mod_cast hN
  have b1 : 1 ≤ B N := by dsimp [B]; rw [le_div_iff₀ (by linarith)]; linarith
  have major (T : Finset ℕ) (hT : T ⊆ Q) (j : ℕ) (hj : T.card ≤ j) :
      (∏ q ∈ T, B q) ≤ B N ^ j := by
    refine le_trans ?_ (pow_le_pow_right₀ b1 hj)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (hT hq)).pos)
      (fun q hq => B_anti (by omega) (hge q (hT hq)))
  have hm0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (lQ (cL (mC hq)))).pos
  have hd0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (dQ hq)).pos
  apply hpath.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => g q ≠ 1) B]
  change (∏ q ∈ A,B q) * (∏ q ∈ C,B q) ≤ B N ^ (O.card+k) * _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  rw [pow_add,mul_assoc]
  exact mul_le_mul (major A (aL.trans lQ) _ haCard)
    (mul_le_mul (major D dQ _ hdCard) hM hm0 (pow_nonneg (by linarith : 0 ≤ B N) _))
    (mul_nonneg hd0 hm0) (pow_nonneg (by linarith : 0 ≤ B N) _)

end OMA.ShiftTreeTail

namespace OMA.ShiftTreeTail

/-- A unit-cost ordinary label in the global ledger can appear in at most one
successor; if it appears, it belongs to the finite support. -/
theorem ordinary_label {Q : Finset ℕ} {r : ℕ} (pr : r.Prime)
    (ledger : (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0) :
    (∀ p ∈ Q, r ∣ p+1 → r ∈ Q) ∧
    ∀ p ∈ Q, ∀ q ∈ Q, r ∣ p+1 → r ∣ q+1 → p=q := by
  classical
  have positive {p : ℕ} (dv : r ∣ p+1) : 1 ≤ (p+1).factorization r :=
    pr.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
  constructor
  · intro p hp dv
    by_contra miss
    rw [if_neg miss] at ledger
    have lower := Finset.single_le_sum (f := fun s : ℕ => (s+1).factorization r)
      (fun _ _ => Nat.zero_le _) hp
    have := positive dv
    omega
  · intro p hp q hq dp dq
    by_contra ne
    have sub : ({p,q} : Finset ℕ) ⊆ Q :=
      Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    have pair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s : ℕ => (s+1).factorization r)
      sub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at pair
    have lp := positive dp
    have lq := positive dq
    split at ledger <;> omega

/-- Bound the full abundance from a processed set X. The open ordinary labels O
may overapproximate the labels of X not used by any successor in X.
The global ternary cost is bounded by K and the processed cost is deducted. -/
theorem prefix_bound {Q X O : Finset ℕ} {N K : ℕ} (hN : 4 ≤ N)
    (pr : ∀ p ∈ Q, p.Prime) (sub : X ⊆ Q) (floor : ∀ p ∈ Q \ X, N ≤ p)
    (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ K)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (unused : ∀ r ∈ X, (∀ p ∈ X, ¬r ∣ p+1) → r ∈ O) :
    (∏ p ∈ Q, (1 + 1/(p:ℚ))) ≤ (∏ p ∈ X, (1 + 1/(p:ℚ))) *
      ((((N:ℚ)+1)/((N:ℚ)-1))^(O.card + (K - ∑ p ∈ X, (p+1).factorization 3)) *
        (((N:ℚ)+1)/((N:ℚ)-3))) := by
  classical
  have budget : (∑ p ∈ Q \ X, (p+1).factorization 3) ≤ K - ∑ p ∈ X, (p+1).factorization 3 := by
    have split := Finset.sum_sdiff (f := fun p : ℕ => (p+1).factorization 3) sub
    omega
  have cap := bound (Q \ X) O N _ hN (fun p hp => pr p (Finset.mem_sdiff.mp hp).1) floor budget
  have tail := cap (by
    intro c pc lo p hp dp
    obtain ⟨pq,px⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨inside,unique⟩ := ordinary_label pc (ledger c pc lo)
    constructor
    · by_cases inX : c ∈ X
      · right
        apply unused c inX
        intro s sx ds
        exact px ((unique s (sub sx) p pq ds dp) ▸ sx)
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨inside p pq dp, inX⟩)
    · intro s hs ds
      exact unique s (Finset.mem_sdiff.mp hs).1 p pq ds dp)
  rw [← Finset.prod_sdiff (f := fun p : ℕ => 1 + 1/(p:ℚ)) sub, mul_comm (∏ _ ∈ Q \ X, _)]
  exact mul_le_mul_of_nonneg_left tail (Finset.prod_nonneg fun _ _ => by positivity)

end OMA.ShiftTreeTail

end

section

/- Search semantics for the residual ordinary-prime and ternary budgets. -/
namespace Search243
open Finset

/-- The clipped cost in the search equals the true ternary valuation on a
prefix because the entire residual support has at most three factors of 3. -/
theorem prefix_cost_sum {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 3) :
    (X.map (fun q => cost (q+1))).sum = ∑ q ∈ X.toFinset, (q+1).factorization 3 := by
  rw [← List.sum_toFinset _ hn]
  apply Finset.sum_congr rfl
  intro q hq
  have hv : (q+1).factorization 3 ≤ 3 :=
    (Finset.single_le_sum (f := fun p : ℕ => (p+1).factorization 3)
      (fun _ _ => Nat.zero_le _) (hX hq)).trans ternary
  have d (i : ℕ) : (q+1) % (3^i) = 0 ↔ i ≤ (q+1).factorization 3 := by
    rw [← Nat.dvd_iff_mod_eq_zero,Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)]
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  norm_num at d1 d2 d3
  unfold cost
  split_ifs <;> omega

theorem prefix_budget_le {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 3) :
    ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 ≤ budget X := by
  have total := Finset.sum_sdiff hX (f := fun q : ℕ => (q+1).factorization 3)
  rw [budget, prefix_cost_sum hn hX ternary]
  omega

theorem ledger_avail {X : List ℕ} {c : ℕ} (cx : c ∈ X.toFinset)
    (unused : ∀ r ∈ X.toFinset, ¬ c ∣ r+1) : c ∈ (avail X).toFinset := by
  apply List.mem_toFinset.mpr
  apply List.mem_filter.mpr
  refine ⟨List.mem_toFinset.mp cx, List.all_eq_true.mpr ?_⟩
  intro r hr
  exact bne_iff_ne.mpr fun h => unused r (List.mem_toFinset.mpr hr) (Nat.dvd_iff_mod_eq_zero.mpr h)

theorem ledger_frontier_child {Q : Finset ℕ} {X : List ℕ} (hX : X.toFinset ⊆ Q)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ p ∈ Q, (p+1).factorization c) ≤ if c ∈ Q then 1 else 0)
    {c p : ℕ} (hc : c.Prime) (hc5 : 5 ≤ c) (hp : p ∈ Q \ X.toFinset) (hd : c ∣ p+1) :
    (c ∈ Q \ X.toFinset ∨ c ∈ (avail X).toFinset) ∧
      ∀ r ∈ Q \ X.toFinset, c ∣ r+1 → r=p := by
  have ⟨hpQ,hpX⟩ := mem_sdiff.mp hp
  obtain ⟨closed, one⟩ := OMA.ShiftTreeTail.ordinary_label hc (ledger c hc hc5)
  have cq := closed p hpQ hd
  have unique (r : ℕ) (hr : r ∈ Q) (dv : c ∣ r+1) : r = p := one r hr p hpQ dv hd
  refine ⟨?_,fun r hr dv => unique r (mem_sdiff.mp hr).1 dv⟩
  by_cases cx : c ∈ X.toFinset
  · exact Or.inr (ledger_avail cx fun r hr dv => hpX (unique r (hX hr) dv ▸ hr))
  · exact Or.inl (mem_sdiff.mpr ⟨cq,cx⟩)

theorem ledger_shape_factors {N p : ℕ} {Q : Finset ℕ} {X : List ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (hpref : ∀ q, q ∈ X ↔ q ∈ Q ∧ q<N)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ q ∈ Q, (q+1).factorization c) ≤ if c ∈ Q then 1 else 0)
    (hp : p ∈ Q) (hl : N≤p) (hu : p<2*N-1) (hN : 4≤N)
    (c : ℕ) (hc : c.Prime) (hc5 : 5≤c) (hd : c ∣ p+1) :
    c ∈ avail X ∧ (p+1).factorization c=1 := by
  have hX : X.toFinset ⊆ Q := fun q h => ((hpref q).mp (List.mem_toFinset.mp h)).1
  have pn : p ∈ Q \ X.toFinset :=
    mem_sdiff.mpr ⟨hp,fun h => hl.not_gt ((hpref p).mp (List.mem_toFinset.mp h)).2⟩
  have ⟨wherec,_⟩ := ledger_frontier_child hX ledger hc hc5 pn hd
  have nc : c < N := by
    have hodd := (pr p hp).eq_two_or_odd.resolve_left (by omega)
    have codd := hc.eq_two_or_odd.resolve_left (by omega)
    obtain ⟨t,ht⟩ := hd
    have ht2 : 2 ≤ t := by
      by_contra! lt
      interval_cases t <;> simp only [Nat.mul_zero,Nat.mul_one] at ht <;> omega
    have := Nat.mul_le_mul_left c ht2
    omega
  have ch : c ∈ avail X := by
    rcases wherec with outside | inside
    · obtain ⟨cq,miss⟩ := mem_sdiff.mp outside
      exact False.elim (miss (List.mem_toFinset.mpr ((hpref c).mpr ⟨cq,nc⟩)))
    · exact List.mem_toFinset.mp inside
  have hbal := ledger c hc hc5
  have hv := hc.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd
  have hs : (p+1).factorization c ≤ ∑ q ∈ Q, (q+1).factorization c :=
    Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  have cap : (∑ q ∈ Q, (q+1).factorization c) ≤ 1 := by split at hbal <;> omega
  exact ⟨ch, le_antisymm (hs.trans cap) hv⟩

theorem ledger_scan {Q : Finset ℕ} (pr : ∀ q ∈ Q, q.Prime)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 3)
    (ledger : ∀ c : ℕ, c.Prime → 5 ≤ c →
      (∑ q ∈ Q, (q+1).factorization c) ≤ if c ∈ Q then 1 else 0) :
    ∀ X N, 4≤N → Prefix Q X N → ∀ p∈Q, N≤p → p<2*N-1 → p ∈ raw N (budget X) (avail X) := by
  intro X N hN pref p hp hl hu
  have sub : X.toFinset ⊆ Q := fun q hq => ((pref.2 q).mp (List.mem_toFinset.mp hq)).1
  apply shape (pr p hp) hl hN hu
  · apply le_trans _ (prefix_budget_le pref.1 sub ternary)
    apply Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3) (fun _ _ => Nat.zero_le _)
    exact mem_sdiff.mpr ⟨hp,fun hh => hl.not_gt ((pref.2 p).mp (List.mem_toFinset.mp hh)).2⟩
  · exact ledger_shape_factors pr pref.2 ledger hp hl hu hN

end Search243

end

section

/- Factor a suffix root without an upper bound on its size. -/

namespace Search243
open Finset

/-- When the largest ordinary factor is in the processed prefix, every ordinary
factor is an available label. Each is used exactly once in this successor. -/
theorem suffix_root_shape {Q : Finset ℕ} {X : List ℕ} {N p : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (hp : p ∈ Q \ X.toFinset)
    (ternary : (∑ q ∈ Q, (q+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (top : let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
      ∀ h : F.Nonempty, F.max' h ∈ (avail X).toFinset) :
    let n := p+1
    let F := n.primeFactors.filter (fun r => 5 ≤ r)
    F ⊆ (avail X).toFinset ∧ (∀ r ∈ F, n.factorization r = 1) ∧
    0 < n.factorization 2 ∧ n.factorization 3 ≤ budget X ∧
    n = 2^n.factorization 2 * (3^n.factorization 3 * (∏ r ∈ F, r)) := by
  classical
  let n := p+1
  let F := n.primeFactors.filter (fun r => 5 ≤ r)
  have sub : X.toFinset ⊆ Q := fun r hr => ((pref.2 r).mp (List.mem_toFinset.mp hr)).1
  obtain ⟨pq,px⟩ := mem_sdiff.mp hp
  have members {r : ℕ} (hr : r ∈ F) :
      r ∈ (avail X).toFinset ∧ n.factorization r = 1 := by
    obtain ⟨rf,r5⟩ := mem_filter.mp hr
    have prime := Nat.prime_of_mem_primeFactors rf
    have divides := Nat.dvd_of_mem_primeFactors rf
    have ne : F.Nonempty := ⟨r,hr⟩
    have max_in := (List.mem_filter.mp (List.mem_toFinset.mp (top ne))).1
    have rlt : r < N := (le_max' F r hr).trans_lt (((pref.2 _).mp max_in).2)
    have front := (ledger_frontier_child sub ledger prime r5 hp divides).1
    have available : r ∈ (avail X).toFinset := by
      rcases front with suffix | done
      · obtain ⟨rq,rx⟩ := mem_sdiff.mp suffix
        exact (rx (List.mem_toFinset.mpr ((pref.2 r).mpr ⟨rq,rlt⟩))).elim
      · exact done
    have htotal : (∑ q ∈ Q, (q+1).factorization r) ≤ 1 :=
      (ledger r prime r5).trans (by split <;> omega)
    have upper : n.factorization r ≤ 1 :=
      (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r)
        (fun _ _ => Nat.zero_le _) pq).trans htotal
    exact ⟨available, le_antisymm upper (prime.factorization_pos_of_dvd (Nat.succ_ne_zero p) divides)⟩
  have pN : N ≤ p := by
    by_contra! lo
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lo⟩))
  have even : 2 ∣ n := by
    obtain ⟨k,hk⟩ := (pr p pq).odd_of_ne_two (by omega)
    exact ⟨k+1,by dsimp [n]; omega⟩
  have positive := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) even
  have budget_bound : n.factorization 3 ≤ budget X :=
    (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
      (fun _ _ => Nat.zero_le _) hp).trans (prefix_budget_le pref.1 sub ternary)
  refine ⟨fun _ hr => (members hr).1, fun _ hr => (members hr).2, positive, budget_bound, ?_⟩
  have cover : n.primeFactors ⊆ insert 2 (insert 3 F) := by
    intro c hc
    by_cases h2 : c = 2
    · simp [h2]
    by_cases h3 : c = 3
    · simp [h3]
    have pc := Nat.prime_of_mem_primeFactors hc
    have four : c ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ pc)
    have c5 : 5 ≤ c := by have := pc.two_le; omega
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,c5⟩))
  have expand := Finset.prod_subset (f := fun c => c^n.factorization c) cover (by
    intro c _ outside
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using outside
    simp [z])
  calc
    n = _ := (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)).trans expand
    _ = _ := by
      rw [Finset.prod_insert (by simp [F]), Finset.prod_insert (by simp [F])]
      congr 2
      exact Finset.prod_congr rfl fun r hr => by simp [(members hr).2]

end Search243

end

section

/- Lower bounds for the least suffix root having each ordinary, ternary, or Mersenne label. -/

namespace Search243.RootFloor

open Finset

/-- Keep the largest selected factor with each truncated subset product. -/
def tagged (cap : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(1, 0)]
  | r :: rs =>
    let ps := tagged cap rs
    ps ++ ((ps.map fun s => (r * s.1, max r s.2)).filter fun s => s.1 ≤ cap)

theorem tagged_mem {cap : ℕ} (O : List ℕ) (F : Finset ℕ)
    (sub : ∀ r ∈ F, r ∈ O) (pos : ∀ r ∈ F, 0 < r) (size : ∏ r ∈ F,r ≤ cap) :
    ((∏ r ∈ F,r), F.sup id) ∈ tagged cap O := by
  classical
  induction O generalizing F with
  | nil =>
    have h : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun r hr => by simpa using sub r hr
    simp [h, tagged]
  | cons r rs ih =>
    by_cases hr : r ∈ F
    · let G := F.erase r
      have hprod := Finset.mul_prod_erase F (fun t : ℕ => t) hr
      have hsup : max r (G.sup id) = F.sup id := by
        rw [← Finset.insert_erase hr]; simp [G]
      have ss : ∀ t ∈ G, t ∈ rs := fun t ht =>
        (List.mem_cons.mp (sub _ (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
      have sg : ∏ t ∈ G,t ≤ cap := (Nat.le_mul_of_pos_left _ (pos r hr)).trans
        (show r * (∏ t ∈ G,t) ≤ cap from hprod ▸ size)
      have mem := ih G ss (fun t ht => pos t (mem_of_mem_erase ht)) sg
      apply List.mem_append_right
      apply List.mem_filter.mpr ⟨?_, by simpa using size⟩
      exact List.mem_map.mpr ⟨_,mem,Prod.ext hprod hsup⟩
    · apply List.mem_append_left
      apply ih F _ pos size
      intro t ht
      exact (List.mem_cons.mp (sub t ht)).resolve_left (fun e => hr (e ▸ ht))

/-- Examine at most `fuel` successive powers of two in one shape. -/
def series (reject : ℕ → Bool) (N cap : ℕ) : ℕ → ℕ → ℕ
  | 0, s => min cap (max N (s-1))
  | f+1, s =>
    if cap ≤ s-1 then cap else
    if N ≤ s-1 ∧ reject (s-1) = false then s-1 else series reject N cap f (2*s)

theorem series_lo (reject : ℕ → Bool) {N cap : ℕ} (h : N ≤ cap) (fuel s : ℕ) :
    N ≤ series reject N cap fuel s := by
  induction fuel generalizing s with
  | zero => simp [series,h]
  | succ f ih =>
    simp only [series]
    split
    · exact h
    · split
      · rename_i a; exact a.1
      · exact ih _

theorem series_sound {reject : ℕ → Bool} {N cap p : ℕ} (hp : N ≤ p) (ok : reject p = false)
    (fuel s d : ℕ) (he : p+1 = 2^d*s) : series reject N cap fuel s ≤ p := by
  have hs : s-1 ≤ p := by
    have t := Nat.le_mul_of_pos_left s (by positivity : 0 < 2^d)
    omega
  induction fuel generalizing s d with
  | zero => exact (min_le_right _ _).trans (max_le hp hs)
  | succ f ih =>
    simp only [series]
    split
    · omega
    split
    · exact hs
    · rename_i hn
      cases d with
      | zero => simp only [pow_zero, one_mul] at he; exact (hn (by simpa [←he] using And.intro hp ok)).elim
      | succ d =>
        have e : p+1 = 2^d*(2*s) := by rw [he,pow_succ]; ring
        have big := Nat.le_mul_of_pos_left (2*s) (by positivity : 0 < 2^d)
        exact ih (2*s) d e (by omega)

def baseFloor (reject : ℕ → Bool) (N cap fuel u : ℕ) : ℕ :=
  let v := 2*u
  let l := ((N+1)/v).log2
  series reject N cap fuel (2^l*v)

theorem baseFloor_sound {reject : ℕ → Bool} {N cap p a u : ℕ} (fuel : ℕ)
    (hp : N ≤ p) (ok : reject p = false) (ha : 0 < a) (he : p+1 = 2^a*u) :
    baseFloor reject N cap fuel u ≤ p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hu : 0 < 2*u := by
    by_contra! h
    have hu : u=0 := by omega
    simp [hu] at he
  have eq : p+1 = 2^d*(2*u) := by rw [he,pow_succ]; ring
  let l := ((N+1)/(2*u)).log2
  have divle : (N+1)/(2*u) ≤ 2^d := by
    have := Nat.div_le_div_right (c:=2*u) (show N+1 ≤ p+1 by omega)
    simpa [eq,Nat.mul_div_cancel _ hu] using this
  have hh : l ≤ d := by
    by_cases h : (N+1)/(2*u) = 0
    · simp [l,h]
    have hl := (Nat.log2_lt h).mpr (show (N+1)/(2*u) < 2^(d+1) by
      rw [pow_succ]
      have p2 : 0<2^d := by positivity
      omega)
    change ((N+1)/(2*u)).log2 ≤ d
    omega
  apply series_sound hp ok fuel _ (d-l)
  change p+1 = 2^(d-l)*(2^l*(2*u))
  calc p+1 = 2^d*(2*u) := eq
       _ = 2^(d-l)*(2^l*(2*u)) := by
         have e : (2:ℕ)^d = 2^(d-l)*2^l := by rw [← pow_add, Nat.sub_add_cancel hh]
         exact (congrArg (· * (2*u)) e).trans (mul_assoc ..)

def label (t j : ℕ) : ℕ := if t=0 ∧ j≠0 then 3 else t

/-- Each row gives a valid lower bound for its own shape, classified by its largest ordinary label. -/
def table (reject : ℕ → Bool) (N cap fuel : ℕ) (O : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (tagged cap O).flatMap fun zu => (List.range (k+1)).map fun j =>
    (label zu.2 j, baseFloor reject N cap fuel (3^j*zu.1))

def lookup (cap tag : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => cap
  | s :: ss => if s.1 = tag then min s.2 (lookup cap tag ss) else lookup cap tag ss

theorem lookup_le_cap (cap tag : ℕ) (rows : List (ℕ × ℕ)) : lookup cap tag rows ≤ cap := by
  induction rows with
  | nil => rfl
  | cons s ss ih => simp only [lookup]; split <;> [exact (min_le_right _ _).trans ih; exact ih]

theorem lookup_le_of_mem {cap tag b : ℕ} {rows : List (ℕ × ℕ)} (h : (tag,b) ∈ rows) : lookup cap tag rows ≤ b := by
  induction rows with
  | nil => simp at h
  | cons s ss ih =>
    rcases List.mem_cons.mp h with h|h
    · subst s; simp [lookup]
    · simp only [lookup]; split <;> [exact (min_le_right _ _).trans (ih h); exact ih h]

theorem root_floor {reject : ℕ → Bool} {N cap fuel p a j k : ℕ} {O : List ℕ} (F : Finset ℕ)
    (hp : N ≤ p) (ok : reject p = false) (sub : ∀ r ∈ F, r ∈ O) (pos : ∀ r ∈ F, 0 < r)
    (ha : 0 < a) (hj : j ≤ k) (he : p+1 = 2^a*(3^j*(∏ r ∈ F,r))) :
    lookup cap (label (F.sup id) j) (table reject N cap fuel O k) ≤ p := by
  by_cases hcap : cap ≤ p
  · exact (lookup_le_cap ..).trans hcap
  have size : ∏ r ∈ F,r ≤ cap := by
    have h : (∏ r ∈ F,r) ≤ 2^a*(3^j*(∏ r ∈ F,r)) :=
      (Nat.le_mul_of_pos_left _ (by positivity : 0<3^j)).trans
        (Nat.le_mul_of_pos_left _ (by positivity : 0<2^a))
    omega
  have hm : (label (F.sup id) j, baseFloor reject N cap fuel (3^j*(∏ r ∈ F,r))) ∈
      table reject N cap fuel O k := by
    unfold table
    apply List.mem_flatMap.mpr
    refine ⟨_,tagged_mem O F sub pos size, ?_⟩
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (show j < k+1 by omega), rfl⟩
  exact (lookup_le_of_mem hm).trans (baseFloor_sound fuel hp ok ha he)

theorem floor_lo {reject : ℕ → Bool} {N cap fuel k tag : ℕ} (O : List ℕ) (hc : N ≤ cap) :
    N ≤ lookup cap tag (table reject N cap fuel O k) := by
  have all : ∀ r ∈ table reject N cap fuel O k, N ≤ r.2 := by
    intro r hr
    obtain ⟨zu,_,hm⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact series_lo _ hc _ _
  generalize table reject N cap fuel O k = rows at *
  induction rows with
  | nil => exact hc
  | cons r rs ih =>
    have it := ih (fun s hs => all s (List.mem_cons_of_mem _ hs))
    simp only [lookup]; split <;> [exact le_min (all r List.mem_cons_self) it; exact it]

theorem label_eq {F : Finset ℕ} (pos : ∀ r ∈ F, 0 < r) (j : ℕ) :
    label (F.sup id) j = if h : F.Nonempty then F.max' h else if j=0 then 0 else 3 := by
  classical
  by_cases h : F.Nonempty
  · have he : F.sup id = F.max' h := (Finset.sup'_eq_sup h id).symm
    have hn : F.max' h ≠ 0 := (pos _ (F.max'_mem h)).ne'
    simp [h,he,hn,label]
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    by_cases hj : j=0 <;> simp [he,hj,label]

/-- The complete certificate interface for a suffix root whose largest ordinary factor is available. -/
theorem suffix_floor {Q : Finset ℕ} {X : List ℕ} {N cap fuel p : ℕ} {reject : ℕ → Bool}
    (pr : ∀ q ∈ Q, q.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (hp : p ∈ Q \ X.toFinset) (ok : reject p = false)
    (ternary : (∑ q ∈ Q, (q+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (top : let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
      ∀ h : F.Nonempty, F.max' h ∈ (avail X).toFinset) :
    let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
    let t := if h : F.Nonempty then F.max' h else if (p+1).factorization 3=0 then 0 else 3
    lookup cap t (table reject N cap fuel (avail X) (budget X)) ≤ p := by
  classical
  let F := (p+1).primeFactors.filter (fun r => 5 ≤ r)
  have pos : ∀ r ∈ F, 0 < r := fun r hr => Nat.lt_of_lt_of_le (by decide : 0 < 5) (mem_filter.mp hr).2
  have hpN : N ≤ p := by
    by_contra! lt
    obtain ⟨pq,px⟩ := mem_sdiff.mp hp
    exact px (List.mem_toFinset.mpr ((pref.2 _).mpr ⟨pq,lt⟩))
  obtain ⟨sub,_,ha,hj,he⟩ := suffix_root_shape pr n4 pref hp ternary ledger top
  change lookup cap (if h : F.Nonempty then F.max' h else if (p+1).factorization 3=0 then 0 else 3)
    (table reject N cap fuel (avail X) (budget X)) ≤ p
  rw [←label_eq pos]
  exact root_floor F hpN ok (fun r hr => List.mem_toFinset.mp (sub hr)) pos ha hj he

end Search243.RootFloor

end

section

namespace OMA.TailGap

/-- A necessary integer inequality for the priorWeight numerator A and denominator B. -/
theorem integer_tail {A B H N c : ℕ} {total : ℚ}
    (hB : 0 < B) (hH : 1 < H) (hN : 4 ≤ N)
    (lower : (243 / 128 : ℚ) * (1 - 1 / (H : ℚ)) ≤ total)
    (upper : total ≤ (A : ℚ) / B * (((N : ℚ) + 1) / (N - 1)) ^ c *
      (((N : ℚ) + 1) / (N - 3))) :
    243 * (H-1) * B * (N-1)^c * (N-3) ≤ 128 * H * A * (N+1)^(c+1) := by
  have Hpos : 0 < (H : ℚ) := by exact_mod_cast (show 0 < H by omega)
  have Bpos : 0 < (B : ℚ) := by exact_mod_cast hB
  have Ng : (4 : ℚ) ≤ N := by exact_mod_cast hN
  have N1pos : 0 < (N : ℚ) - 1 := by linarith
  have N3pos : 0 < (N : ℚ) - 3 := by linarith
  have low :
      (243 / 128 : ℚ) * (1 - 1 / (H : ℚ)) = 243 * (H - 1 : ℚ) / (128 * H) := by
    field_simp
  have high :
      (A : ℚ) / B * (((N : ℚ) + 1) / (N - 1)) ^ c * (((N : ℚ) + 1) / (N - 3)) =
      ((A : ℚ) * (N + 1 : ℚ) ^ (c+1)) / ((B : ℚ) * (N - 1 : ℚ)^c * (N - 3 : ℚ)) := by
    simp only [div_pow, div_mul_div_comm, pow_succ, mul_assoc]
  have bound := lower.trans upper
  rw [low, high] at bound
  have cross := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  have Q : 243 * (H - 1 : ℚ) * B * (N - 1 : ℚ)^c * (N - 3 : ℚ) ≤
      128 * H * (A : ℚ) * (N+1 : ℚ)^(c+1) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using cross
  have H1 : 1 ≤ H := by omega
  have N1 : 1 ≤ N := by omega
  have N3 : 3 ≤ N := by omega
  exact_mod_cast Q

/-- A priorWeight of weight A/B cannot already reach the strict upper bound. -/
theorem integer_prefix {A B : ℕ} {total : ℚ} (hB : 0 < B)
    (weight_le : (A : ℚ) / B ≤ total) (upper : total < 243 / 128) :
    128 * A < 243 * B := by
  have pos : 0 < (B : ℚ) := by exact_mod_cast hB
  have cross := (div_lt_div_iff₀ pos (by norm_num : (0 : ℚ) < 128)).mp (weight_le.trans_lt upper)
  exact_mod_cast (show 128 * (A : ℚ) < 243 * B by linarith)

end OMA.TailGap

end

section

/- Soundness hypotheses for the residual 243/128 search after erasing one large terminal. -/

namespace Search243
open Finset

private theorem weight_form (X : Finset ℕ) (pos : ∀ p ∈ X, 0 < p) :
    (∏ p ∈ X, (1 + 1/(p:ℚ))) = ∏ p ∈ X, (((p:ℚ)+1)/p) := by
  apply prod_congr rfl
  intro p hp
  have hp' : (0:ℚ) < p := by exact_mod_cast pos p hp
  field_simp

private theorem prefix_value {X : List ℕ} (nodup : X.Nodup)
    (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  rw [weight_form _ pos, Finset.prod_div_distrib]
  have numerator : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ nodup
  have denominator : (∏ p ∈ X.toFinset, p) = X.prod := by
    simpa using List.prod_toFinset (fun p : ℕ => p) nodup
  have numQ := congrArg (Nat.cast : ℕ → ℚ) numerator
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one] at numQ
  have denQ := congrArg (Nat.cast : ℕ → ℚ) denominator
  simp only [Nat.cast_prod] at denQ
  rw [numQ, denQ]

/-- The checker requires only an ordinary-label ledger, at most three ternary
charges, the allowed-prime restrictions and a two-sided abundance interval. -/
theorem residual_rules {Q : Finset ℕ}
    (allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (lower : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (upper : (∏ p ∈ Q, (((p:ℚ)+1)/p)) < 243/128) : Rules Q := by
  classical
  have prime (p) (hp : p ∈ Q) := (allowed p hp).1
  have locus {X N} (pref : Prefix Q X N) : X.toFinset ⊆ Q :=
    fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have full := weight_form Q (fun p hp => (prime p hp).pos)
  have dpos {X N} (pref : Prefix Q X N) : 0 < X.prod := by
    apply List.prod_pos
    intro p hp
    exact (prime _ ((pref.2 p).mp hp).1).pos
  refine ⟨?_,prime,?_,?_,?_,ledger_scan prime ternary ledger⟩
  · refine ⟨List.nodup_nil,?_⟩
    intro p
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hp
    have lo := (allowed p hp).2.1
    have ne : p ≠ 4 := fun e => by subst p; exact (by decide : ¬Nat.Prime 4) (prime _ hp)
    omega
  · intro p hp
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using (allowed p hp).2.2
  · intro X N pref
    apply OMA.TailGap.integer_prefix (dpos pref) _ upper
    rw [← full, ← prefix_value pref.1 (fun p hp => (prime p (locus pref hp)).pos)]
    exact Finset.prod_le_prod_of_subset_of_one_le (locus pref)
      (fun _ _ => by positivity) (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  · intro X N n4 pref
    have lo : ∀ p ∈ Q \ X.toFinset, N ≤ p := by
      intro p hp
      obtain ⟨pq,px⟩ := mem_sdiff.mp hp
      by_contra! lt
      exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lt⟩))
    have cap := OMA.ShiftTreeTail.prefix_bound (O := (avail X).toFinset)
      n4 prime (locus pref) lo ternary ledger (fun _ cx free => ledger_avail cx free)
    rw [full, prefix_value pref.1 (fun p hp => (prime p (locus pref hp)).pos),
      List.toFinset_card_of_nodup (avail_nodup pref.1), ← prefix_cost_sum pref.1 (locus pref) ternary] at cap
    have lo' : (243/128 : ℚ) * (1-1/((2^64+1 : ℕ):ℚ)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p) := by
      norm_num at lower ⊢
      exact lower
    have cross := OMA.TailGap.integer_tail (A := num X) (B := X.prod) (H := 2^64+1)
      (c := (avail X).length+budget X) (dpos pref) (by decide) n4 lo'
      (by simpa only [budget, mul_assoc] using cap)
    exact fun h => (Nat.not_lt_of_ge (by simpa using cross)) h

end Search243

end

section

/- Integer comparison for a product of separately bounded height-one chain tails. -/

namespace Search243
open Finset

def tailNumer (v : List ℕ) (u m k : ℕ) : ℕ :=
  (v.map (·+1)).prod * (u+1)^k * (m+1)

def tailDenom (v : List ℕ) (u m k : ℕ) : ℕ :=
  (v.map (·-1)).prod * (u-1)^k * (m-3)

def floorDeficit (X : List ℕ) (lo : ℕ → ℕ) : Bool :=
  let v := (avail X).map lo
  let u := lo 3
  let m := lo 0
  decide (128*(2^64+1)*num X*tailNumer v u m (budget X) <
    243*2^64*X.prod*tailDenom v u m (budget X))

private theorem tailFraction (O : List ℕ) (lo : ℕ → ℕ) (k : ℕ)
    (hn : O.Nodup) (lc : ∀ t, 4 ≤ lo t) :
    ((∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^k * (((lo 0:ℕ):ℚ)+1)) /
      (((lo 0:ℕ):ℚ)-3) =
    (tailNumer (O.map lo) (lo 3) (lo 0) k : ℚ) /
      (tailDenom (O.map lo) (lo 3) (lo 0) k : ℚ) := by
  have one t : 1 ≤ lo t := by have := lc t; omega
  have three : 3 ≤ lo 0 := by have := lc 0; omega
  have pn : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)) = (((O.map lo).map (·+1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r + 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,List.map_map,Function.comp_def] using h
  have pd : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)-1)) = (((O.map lo).map (·-1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r - 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_sub (one _),Nat.cast_one,List.map_map,Function.comp_def] using h
  rw [Finset.prod_div_distrib,pn,pd]
  simp only [tailNumer,tailDenom,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (one _), Nat.cast_sub three,Nat.cast_ofNat,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

private theorem prefixWeight {X : List ℕ} (hn : X.Nodup) (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  have eq : (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = ∏ p ∈ X.toFinset, (((p:ℚ)+1)/p) := by
    apply prod_congr rfl
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast pos p hp
    field_simp
  rw [eq,Finset.prod_div_distrib]
  have pn : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ hn
  have pd : (∏ p ∈ X.toFinset, p) = X.prod := by simpa using List.prod_toFinset id hn
  have cn := congrArg (Nat.cast : ℕ → ℚ) pn
  have cd := congrArg (Nat.cast : ℕ → ℚ) pd
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at cn cd
  rw [cn,cd]

theorem floorDeficit_false {Q : Finset ℕ} {X : List ℕ} {N : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (pref : Prefix Q X N) (lo : ℕ → ℕ) (lc : ∀ t, 4 ≤ lo t)
    (lower : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (tail : (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) ≤
      (∏ r ∈ (avail X).toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^(budget X) * (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3)) :
    floorDeficit X lo = false := by
  classical
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have prodPos : 0 < X.prod := List.prod_pos fun p hp => (pr p ((pref.2 p).mp hp).1).pos
  have crossQ : (∏ q ∈ Q, (((q:ℚ)+1)/q)) = ∏ q ∈ Q, (1+1/(q:ℚ)) := by
    apply prod_congr rfl
    intro q hq
    have qp : (0:ℚ)<q := by exact_mod_cast (pr q hq).pos
    field_simp
  rw [crossQ, ← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub,
    prefixWeight pref.1 (fun p hp => (pr p (sub hp)).pos)] at lower
  rw [tailFraction (avail X) lo _ (avail_nodup pref.1) lc] at tail
  let v := (avail X).map lo
  let A := tailNumer v (lo 3) (lo 0) (budget X)
  let D := tailDenom v (lo 3) (lo 0) (budget X)
  have denPos : 0 < D := by
    have p : 0 < (v.map (·-1)).prod := by
      apply List.prod_pos
      intro i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
      have := lc t
      omega
    have h3 := lc 3; have h0 := lc 0
    exact Nat.mul_pos (Nat.mul_pos p (pow_pos (by omega : 0 < lo 3-1) _)) (by omega)
  have bound : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ((A:ℚ)/D)*((num X:ℚ)/X.prod) :=
    lower.trans (mul_le_mul_of_nonneg_right tail (by positivity))
  have lc' : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) = (243*2^64)/(128*(2^64+1)) := by norm_num
  rw [lc',div_mul_div_comm] at bound
  have dp : (0:ℚ) < D := by exact_mod_cast denPos
  have xp : (0:ℚ) < X.prod := by exact_mod_cast prodPos
  have c := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  have c' : 243*2^64*X.prod*D ≤ 128*(2^64+1)*num X*A := by
    exact_mod_cast (show 243*2^64*(X.prod:ℚ)*D ≤ 128*(2^64+1)*(num X:ℚ)*A by
      simpa only [mul_assoc,mul_comm,mul_left_comm] using c)
  simpa [floorDeficit,A,D,v] using not_lt.mpr c'

end Search243

end

section

/- A necessary lower bound on every prime beyond a processed Search243 prefix. -/

open Finset

namespace Search243

/-- Any next prime must leave the new prefix below the strict abundance threshold. -/
def metricFloor (X : List ℕ) (N : ℕ) : ℕ :=
  max N (128*num X/(243*X.prod-128*num X)+1)

theorem prefix_metric {Q : Finset ℕ} (R : Rules Q) {X : List ℕ} {N : ℕ}
    (h : Prefix Q X N) : Prefix Q X (metricFloor X N) := by
  classical
  refine ⟨h.1, fun p => ?_⟩
  rw [h.2 p]
  constructor
  · exact fun ⟨hp,lt⟩ => ⟨hp,lt.trans_le (Nat.le_max_left ..)⟩
  rintro ⟨hp,lt⟩
  refine ⟨hp,?_⟩
  by_contra! hn
  let S := Q.filter (N ≤ ·)
  have pm : p ∈ S := mem_filter.mpr ⟨hp,hn⟩
  let m := S.min' ⟨p,pm⟩
  have hm : m ∈ S := S.min'_mem _
  have mq := (mem_filter.mp hm).1
  have nm := (mem_filter.mp hm).2
  have mp : m ≤ p := S.min'_le p pm
  have hmin {q} (hq : q ∈ Q) (nq : N ≤ q) : m ≤ q :=
    S.min'_le q (mem_filter.mpr ⟨hq,nq⟩)
  have add : Prefix Q (m::X) (m+1) := by
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (not_lt_of_ge nm) ((h.2 m).mp hx).2,h.1⟩,?_⟩
    intro q
    simp only [List.mem_cons,h.2]
    constructor
    · rintro (rfl|⟨hq,qn⟩)
      · exact ⟨mq,by omega⟩
      · exact ⟨hq,by omega⟩
    · rintro ⟨hq,qm⟩
      by_cases qn : q<N
      · exact Or.inr ⟨hq,qn⟩
      · exact Or.inl (by have := hmin hq (by omega); omega)
  have hit := R.excess _ _ add
  simp only [num,List.map_cons,List.prod_cons] at hit
  have gap := R.excess _ _ h
  have le := Nat.sub_add_cancel gap.le
  have ub : 128*num X < (243*X.prod - 128*num X)*m := by
    change 128*((m+1)*num X) < 243*(m*X.prod) at hit
    nlinarith only [hit,congrArg (fun t : ℕ => t*m) le]
  have div : 128*num X/(243*X.prod - 128*num X) < m :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt gap)).mpr (by simpa [Nat.mul_comm] using ub)
  change p < max N _ at lt
  omega

end Search243

end

section

/- The checker skips a gap only after inspecting every candidate supplied by the scan rule.
Fuel exhaustion leaves the branch unverified. -/

namespace Search243

def firstAllowed (reject : ℕ → Bool) (N : ℕ) : ℕ → List ℕ → ℕ
  | stop, [] => stop
  | stop, p :: ps =>
    if N ≤ p ∧ p < stop ∧ reject p = false then firstAllowed reject N p ps
    else firstAllowed reject N stop ps

theorem firstAllowed_le_stop (reject : ℕ → Bool) (N stop : ℕ) (ps : List ℕ) :
    firstAllowed reject N stop ps ≤ stop := by
  induction ps generalizing stop with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [firstAllowed]
    split
    · rename_i hp
      exact (ih p).trans hp.2.1.le
    · exact ih stop

theorem firstAllowed_bounds (reject : ℕ → Bool) {N stop : ℕ} (h : N ≤ stop)
    (ps : List ℕ) : N ≤ firstAllowed reject N stop ps ∧ firstAllowed reject N stop ps ≤ stop := by
  induction ps generalizing stop with
  | nil => exact ⟨h, le_rfl⟩
  | cons p ps ih =>
    simp only [firstAllowed]
    split
    · rename_i hp
      have b := ih hp.1
      exact ⟨b.1, b.2.trans hp.2.1.le⟩
    · exact ih h

theorem firstAllowed_le {reject : ℕ → Bool} {N stop p : ℕ} {ps : List ℕ}
    (hp : p ∈ ps) (hn : N ≤ p) (hr : reject p = false) : firstAllowed reject N stop ps ≤ p := by
  induction ps generalizing stop with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hq
    · simp only [firstAllowed]
      by_cases lt : p < stop
      · rw [if_pos ⟨hn, lt, hr⟩]
        exact (firstAllowed_bounds reject hn qs).2
      · rw [if_neg (fun e => lt e.2.1)]
        exact (firstAllowed_le_stop reject N stop qs).trans (by omega)
    · simp only [firstAllowed]
      split <;> exact ih hq

def nextAllowed (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : ℕ :=
  firstAllowed reject N (2*N-1) (raw N (budget X) (avail X))

theorem prefix_jump {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) {N : ℕ} {X : List ℕ}
    (hN : 4 ≤ N) (h : Prefix Q X N) : Prefix Q X (nextAllowed reject X N) := by
  have b := firstAllowed_bounds reject (N := N) (stop := 2*N-1) (by omega)
    (raw N (budget X) (avail X))
  change N ≤ nextAllowed reject X N ∧ nextAllowed reject X N ≤ 2*N-1 at b
  refine ⟨h.1, fun p => ?_⟩
  rw [h.2]
  constructor
  · exact fun ⟨hq, hp⟩ => ⟨hq, hp.trans_le b.1⟩
  rintro ⟨hq, hp⟩
  refine ⟨hq, ?_⟩
  by_contra! hn
  have hm := R.scan X N hN h p hq hn (hp.trans_le b.2)
  exact (not_le_of_gt hp) (firstAllowed_le hm hn (hr p hq))

theorem prefix_include {Q : Finset ℕ} {N : ℕ} {X : List ℕ}
    (h : Prefix Q X N) (hn : N ∈ Q) : Prefix Q (N::X) (N+1) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl N) ((h.2 N).mp hx).2, h.1⟩, ?_⟩
  intro q
  simp only [List.mem_cons, h.2]
  constructor
  · rintro (rfl | ⟨hq, lt⟩)
    · exact ⟨hn, by omega⟩
    · exact ⟨hq, by omega⟩
  · rintro ⟨hq, lt⟩
    by_cases he : q=N
    · exact Or.inl he
    · exact Or.inr ⟨hq, by omega⟩

theorem prefix_exclude {Q : Finset ℕ} {N : ℕ} {X : List ℕ}
    (h : Prefix Q X N) (hn : N ∉ Q) : Prefix Q X (N+1) := by
  refine ⟨h.1, ?_⟩
  intro q
  rw [h.2]
  constructor
  · rintro ⟨hq, lt⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq, lt⟩
    have : q ≠ N := fun e => hn (e ▸ hq)
    exact ⟨hq, by omega⟩

def autoCheck (reject : ℕ → Bool) : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, X, N =>
    if 243*X.prod ≤ 128*num X then true else
    if goodUpper X N then true else
    let M := nextAllowed reject X N
    if M=N then autoCheck reject f (N::X) (N+1) && autoCheck reject f X (N+1)
    else autoCheck reject f X M

theorem autoSound {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) (fuel : ℕ) (X : List ℕ) (N : ℕ)
    (hN : 4 ≤ N) (h : Prefix Q X N) (v : autoCheck reject fuel X N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [autoCheck] at v
  | succ f ih =>
    simp only [autoCheck] at v
    split at v
    · rename_i hh
      exact (Nat.not_le.mpr (R.excess X N h)) hh
    split at v
    · rename_i hh
      exact R.deficit X N hN h hh
    split at v
    · obtain ⟨ha, hb⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using v)
      by_cases hn : N ∈ Q
      · exact ih (N::X) (N+1) (by omega) (prefix_include h hn) ha
      · exact ih X (N+1) (by omega) (prefix_exclude h hn) hb
    · have b := firstAllowed_bounds reject (N := N) (stop := 2*N-1) (by omega)
          (raw N (budget X) (avail X))
      exact ih X _ (hN.trans b.1) (prefix_jump R hr hN h) v

def NoPrefix (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) → Prefix Q X N → False

theorem closeAuto {reject : ℕ → Bool} {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (checked : autoCheck reject fuel X N = true) : NoPrefix reject X N :=
  fun _ R hr h => autoSound R hr fuel X N hN h checked

theorem closeJump {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (step : nextAllowed reject X N = M) (child : NoPrefix reject X M) : NoPrefix reject X N := by
  intro Q R hr h
  apply child Q R hr
  rw [← step]
  exact prefix_jump R hr hN h

theorem closeSplit {reject : ℕ → Bool} {N : ℕ} {X : List ℕ}
    (yes : NoPrefix reject (N::X) (N+1)) (no : NoPrefix reject X (N+1)) : NoPrefix reject X N := by
  intro Q R hr h
  by_cases hn : N ∈ Q
  · exact yes Q R hr (prefix_include h hn)
  · exact no Q R hr (prefix_exclude h hn)

end Search243

end

section

/- A finite search checker for successor products with a marked set of unavailable labels. -/

namespace Search243.LockCheck
open Finset

def valCost (p : ℕ) : ℕ :=
  if (p+1)%81=0 then 4 else if (p+1)%27=0 then 3 else
  if (p+1)%9=0 then 2 else if (p+1)%3=0 then 1 else 0

def rem (X : List ℕ) : ℕ := 4 - (X.map valCost).sum
def free (X Z : List ℕ) : List ℕ := (avail X).filter fun r => !Z.contains r

def upper (reject : ℕ → Bool) (H want : ℕ) (X Z : List ℕ) (N : ℕ) : Bool :=
  let m := want - Z.length
  let k := rem X - m
  let F := free X Z
  let cap := 16*N
  let rows := RootFloor.table reject N cap 7 F k
  let lo r := RootFloor.lookup cap r rows
  let v := F.map lo
  decide (128*(H+1)*num X*tailNumer v (lo 3) (lo 0) k*(N+1)^m <
    243*H*X.prod*tailDenom v (lo 3) (lo 0) k*N^m)

def jumpOK (reject : ℕ → Bool) (X Z : List ℕ) (N M : ℕ) : Bool :=
  decide (N ≤ M ∧ M ≤ 2*N-1) &&
    (raw N (rem X) (free X Z)).all (fun q => decide (q<N ∨ M≤q) || reject q)

inductive Tree where
  | budget | excess | under
  | jump (M : ℕ) (after : Tree)
  | split (yes no : Tree)
  | mark (marked ordinary absent : Tree)

def check (reject : ℕ → Bool) (H want : ℕ) (X Z : List ℕ) (N : ℕ) : Tree → Bool
  | .budget => decide (rem X < want-Z.length)
  | .excess => decide (243*X.prod ≤ 128*num X)
  | .under => upper reject H want X Z (metricFloor X N)
  | .jump M t => jumpOK reject X Z (metricFloor X N) M && check reject H want X Z M t
  | .split y n =>
    let L := metricFloor X N
    decide (want ≤ Z.length ∨ L%3 ≠ 2) &&
      (check reject H want (L::X) Z (L+1) y && check reject H want X Z (L+1) n)
  | .mark m y n =>
    let L := metricFloor X N
    check reject H want (L::X) (L::Z) (L+1) m &&
      (check reject H want (L::X) Z (L+1) y && check reject H want X Z (L+1) n)

structure Model (Q D : Finset ℕ) (reject : ℕ → Bool) (H want : ℕ) : Prop where
  sub : D ⊆ Q
  count : D.card = want
  charge : ∀ d ∈ D, d % 3 = 2
  accepted : ∀ p ∈ Q, reject p = false
  excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod
  budget : ∀ X Z N, Prefix Q X N → Prefix D Z N → want - Z.length ≤ rem X
  metric : ∀ X N, Prefix Q X N → Prefix Q X (metricFloor X N)
  scan : ∀ X Z N, 4 ≤ N → Prefix Q X N → Prefix D Z N →
    ∀ p ∈ Q, N ≤ p → p < 2*N-1 → p ∈ raw N (rem X) (free X Z)
  upper_false : ∀ X Z N, 4 ≤ N → Prefix Q X N → Prefix D Z N →
    upper reject H want X Z N = false

theorem advance_sub {Q D : Finset ℕ} {X Z : List ℕ} {N L : ℕ} (sub : D ⊆ Q)
    (hl : N ≤ L) (px : Prefix Q X N) (pz : Prefix D Z N) (qx : Prefix Q X L) :
    Prefix D Z L := by
  refine ⟨pz.1,?_⟩
  intro r
  rw [pz.2]
  constructor
  · exact fun ⟨d,h⟩ => ⟨d,h.trans_le hl⟩
  · exact fun ⟨d,h⟩ => ⟨d,((px.2 r).mp ((qx.2 r).mpr ⟨sub d,h⟩)).2⟩

theorem no_mark {D : Finset ℕ} {Z : List ℕ} {N want : ℕ} (count : D.card = want)
    (c : ∀ d ∈ D, d%3=2) (pref : Prefix D Z N)
    (guard : want ≤ Z.length ∨ N%3 ≠ 2) : N ∉ D := by
  intro mem
  rcases guard with full | bad
  · have sub : Z.toFinset ⊆ D := fun q h => ((pref.2 q).mp (List.mem_toFinset.mp h)).1
    have nz : N ∉ Z.toFinset := fun h => (Nat.lt_irrefl N) ((pref.2 N).mp (List.mem_toFinset.mp h)).2
    have ss : Z.toFinset ⊂ D := Finset.ssubset_iff_of_subset sub |>.mpr ⟨N,mem,nz⟩
    have lt := Finset.card_lt_card ss
    rw [List.toFinset_card_of_nodup pref.1,count] at lt
    omega
  · exact bad (c N mem)

theorem jump_prefix {Q D : Finset ℕ} {reject H w X Z N M}
    (model : Model Q D reject H w) (n4 : 4 ≤ N)
    (px : Prefix Q X N) (pz : Prefix D Z N)
    (ok : jumpOK reject X Z N M = true) : N ≤ M ∧ Prefix Q X M := by
  obtain ⟨⟨hNM,hM⟩,tab⟩ := (show (_ ∧ _) ∧ _ by simpa only [jumpOK,Bool.and_eq_true,decide_eq_true_eq] using ok)
  refine ⟨hNM,px.1,?_⟩
  intro p
  rw [px.2]
  constructor
  · exact fun ⟨pq,lt⟩ => ⟨pq,lt.trans_le hNM⟩
  rintro ⟨pq,lt⟩
  refine ⟨pq,?_⟩
  by_contra! above
  have hit := model.scan _ _ _ n4 px pz p pq above (lt.trans_le hM)
  have h := List.all_eq_true.mp tab p hit
  simp [not_lt_of_ge above,not_le_of_gt lt,model.accepted p pq] at h

theorem sound {Q D : Finset ℕ} {reject H w} (model : Model Q D reject H w)
    (t : Tree) (X Z : List ℕ) (N : ℕ) (n4 : 4 ≤ N)
    (px : Prefix Q X N) (pz : Prefix D Z N)
    (yes : check reject H w X Z N t = true) : False := by
  induction t generalizing X Z N
  all_goals
    have nL : N ≤ metricFloor X N := Nat.le_max_left ..
    have l4 := n4.trans nL
    have qL := model.metric X N px
    have dL := advance_sub model.sub nL px pz qL
  case budget => exact (Nat.not_lt_of_ge (model.budget X Z N px pz)) (of_decide_eq_true yes)
  case excess => exact (Nat.not_le.mpr (model.excess X N px)) (of_decide_eq_true yes)
  case under =>
    change upper reject H w X Z (metricFloor X N) = true at yes
    rw [model.upper_false _ _ _ l4 qL dL] at yes
    contradiction
  case jump M t ih =>
    obtain ⟨pass,ok⟩ := (show _ ∧ _ by simpa only [check,Bool.and_eq_true] using yes)
    obtain ⟨hM,qM⟩ := jump_prefix model l4 qL dL pass
    exact ih _ _ _ (l4.trans hM) qM (advance_sub model.sub hM qL dL qM) ok
  case split y n hy hn =>
    obtain ⟨guard,py,pn⟩ := (show _ ∧ _ ∧ _ by simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using yes)
    let L := metricFloor X N
    have absent := no_mark model.count model.charge dL guard
    by_cases mem : L ∈ Q
    · exact hy _ _ _ (by omega) (prefix_include qL mem) (prefix_exclude dL absent) py
    · exact hn _ _ _ (by omega) (prefix_exclude qL mem) (prefix_exclude dL absent) pn
  case mark m y n hm hy hn =>
    obtain ⟨pm,py,pn⟩ := (show _ ∧ _ ∧ _ by simpa only [check,Bool.and_eq_true] using yes)
    let L := metricFloor X N
    by_cases md : L ∈ D
    · exact hm _ _ _ (by omega) (prefix_include qL (model.sub md)) (prefix_include dL md) pm
    by_cases mq : L ∈ Q
    · exact hy _ _ _ (by omega) (prefix_include qL mq) (prefix_exclude dL md) py
    · exact hn _ _ _ (by omega) (prefix_exclude qL mq) (prefix_exclude dL md) pn

end Search243.LockCheck

end

section

/- Distinct open labels supply separate lower bounds on the first prime in each chain. -/

open Finset

namespace OMA.HeteroTail
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def ordinary (p : ℕ) := (p+1).primeFactors.filter (fun t => 5 ≤ t)

def top (p : ℕ) : ℕ := if h : (ordinary p).Nonempty then (ordinary p).max' h else 0

theorem top_mem {p : ℕ} (ht : top p ≠ 0) : top p ∈ ordinary p := by
  by_cases h : (ordinary p).Nonempty
  · simpa [top,h] using (Finset.max'_mem (ordinary p) h)
  · simp [top,h] at ht

theorem le_top {p q : ℕ} (hq : q ∈ ordinary p) : q ≤ top p := by
  rw [top, dif_pos ⟨q,hq⟩]
  exact Finset.le_max' _ q hq

def B (n : ℕ) : ℚ := ((n:ℚ)+1)/((n:ℚ)-1)

private theorem one_le_B {n : ℕ} (hn : 2 ≤ n) : 1 ≤ B n := by
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  dsimp [B]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The largest ordinary divisor defines one chosen edge per prime. Every external edge
has its own certified lower bound on its incident prime. A separate common lower bound
is permitted for the pure ternary and pure Mersenne heads. -/
theorem bound (Q O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4 ≤ N)
    (hlo : ∀ r ∈ O, 2 ≤ lo r) (h3 : 2 ≤ lo 3) (h0 : 4 ≤ lo 0)
    (hQ : ∀ p ∈ Q, p.Prime) (hge : ∀ p ∈ Q, N ≤ p)
    (budget : (∑ p ∈ Q, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ Q, c ∣ p+1 →
      (c ∈ Q ∨ c ∈ O) ∧ ∀ r ∈ Q, c ∣ r+1 → r=p)
    (heads : ∀ p ∈ Q, top p ∉ Q → lo (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p) ≤ p) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ (∏ r ∈ O, B (lo r)) * B (lo 3)^k *
      (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3) := by
  classical
  have props {p : ℕ} (ht : top p ≠ 0) : (top p).Prime ∧ 5 ≤ top p ∧ top p ∣ p+1 := by
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp (top_mem ht)
    exact ⟨Nat.prime_of_mem_primeFactors hm,hle,Nat.dvd_of_mem_primeFactors hm⟩
  have edge {q : ℕ} (hq : q ∈ Q) (ht : top q ≠ 0) :=
    child _ (props ht).1 (props ht).2.1 q hq (props ht).2.2
  have nz {p : ℕ} (h : top p ∈ Q) : top p ≠ 0 := (hQ _ h).ne_zero
  have twice {p : ℕ} (hp : p ∈ Q) (ht : top p ∈ Q) : 2*top p ≤ p+1 := by
    have hg := hge p hp
    have hg' := hge _ ht
    exact two_mul_le (hQ _ ht) (by omega) (hQ _ hp) (by omega) (props (nz ht)).2.2
  let L := Q.filter (fun q => top q ∉ Q)
  have LQ : L ⊆ Q := Finset.filter_subset _ _
  have path : (∏ p ∈ Q, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, B p :=
    path_bound top B Q.card Q rfl (fun q hq => (hQ q hq).pos)
      (fun p hp ht => by have := twice hp ht; have := (hQ _ ht).two_le; omega)
      (fun p hp q hq ht he => ((edge hp (nz ht)).2 q hq (he ▸ (props (nz (he ▸ ht))).2.2)).symm)
      (fun q hq => one_add_le_B (hQ q hq).two_le)
      (fun q hq ht => B_step (hQ _ ht).two_le (twice hq ht))
  let A := L.filter (fun p => top p ≠ 0)
  let C := L.filter (fun p => ¬top p ≠ 0)
  let D := C.filter (fun p => 3 ∣ p+1)
  let M := C.filter (fun p => ¬3 ∣ p+1)
  have AL : A ⊆ L := Finset.filter_subset _ _
  have CL : C ⊆ L := Finset.filter_subset _ _
  have DC : D ⊆ C := Finset.filter_subset _ _
  have MC : M ⊆ C := Finset.filter_subset _ _
  have outside {q} (hq : q ∈ A) : top q ∈ O :=
    ((edge (LQ (AL hq)) (mem_filter.mp hq).2).1).resolve_left (mem_filter.mp (AL hq)).2
  have headL {q} (hq : q ∈ L) := heads q (LQ hq) (mem_filter.mp hq).2
  have aBound : (∏ q ∈ A, B q) ≤ ∏ r ∈ O, B (lo r) := by
    calc
      _ ≤ ∏ q ∈ A, B (lo (top q)) := Finset.prod_le_prod
        (fun q hq => B_nonneg (hQ q (LQ (AL hq))).pos) (fun q hq => by
          apply B_anti (hlo _ (outside hq))
          simpa [(mem_filter.mp hq).2] using headL (AL hq))
      _ = ∏ r ∈ A.image top, B (lo r) := by
        symm
        apply Finset.prod_image
        intro x hx y hy he
        exact ((edge (LQ (AL hx)) (mem_filter.mp hx).2).2 y (LQ (AL hy))
          (he ▸ (props (mem_filter.mp hy).2).2.2)).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le (by
        intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr; exact outside hq)
        (by intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
            exact (by norm_num : (0:ℚ) ≤ 1).trans (one_le_B (hlo _ (outside hq))))
        (fun r hr _ => one_le_B (hlo r hr))
  have dCard : D.card ≤ k := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ ∑ q ∈ D, (q+1).factorization 3 := Finset.sum_le_sum fun q hq =>
      Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (mem_filter.mp hq).2
    _ ≤ ∑ q ∈ Q, (q+1).factorization 3 := Finset.sum_le_sum_of_subset_of_nonneg
      (DC.trans (CL.trans LQ)) (by simp)
    _ ≤ k := budget
  have dBound : (∏ q ∈ D, B q) ≤ B (lo 3)^k := by
    refine le_trans ?_ (pow_le_pow_right₀ (one_le_B h3) dCard)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun q hq => B_nonneg (hQ q (LQ (CL (DC hq)))).pos)
    intro q hq
    apply B_anti h3
    simpa [not_not.mp (mem_filter.mp (DC hq)).2, (mem_filter.mp hq).2]
      using headL (CL (DC hq))
  have mBound : (∏ q ∈ M, B q) ≤ (((lo 0:ℕ):ℚ)+1)/(((lo 0:ℕ):ℚ)-3) := by
    have pure {p : ℕ} (hp : p ∈ M) : p+1 = 2^(p+1).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p)
      intro t ht hd
      by_contra hn
      have ht3 : t ≠ 3 := fun he => (mem_filter.mp hp).2 (he ▸ hd)
      have ht5 : 5 ≤ t := by have := ht.two_le; have := ht.eq_two_or_odd; omega
      have mem : t ∈ ordinary p := mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨ht,hd,Nat.succ_ne_zero p⟩,ht5⟩
      have := le_top mem
      rw [not_not.mp (mem_filter.mp (MC hp)).2] at this
      omega
    apply tail_bound _ _ _ rfl h0 (fun q hq => by
      simpa [not_not.mp (mem_filter.mp (MC hq)).2,(mem_filter.mp hq).2] using headL (CL (MC hq)))
    intro p hp q hq hpq
    have ep := pure hp
    have eq := pure hq
    have ex : (p+1).primeFactorsList.length < (q+1).primeFactorsList.length := by
      by_contra! hle
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
      omega
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt ex)
    rw [pow_succ] at e
    omega
  apply path.trans
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => top q ≠ 0) B]
  change (∏ p ∈ A, B p) * (∏ p ∈ C, B p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not C (fun q => 3 ∣ q+1) B]
  have ad0 : 0 ≤ ∏ q ∈ D, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (LQ (CL (DC hq)))).pos
  have am0 : 0 ≤ ∏ q ∈ M, B q := Finset.prod_nonneg fun q hq => B_nonneg (hQ q (LQ (CL (MC hq)))).pos
  have a0 : 0 ≤ ∏ r ∈ O, B (lo r) := Finset.prod_nonneg fun r hr => by linarith [one_le_B (hlo r hr)]
  have pos := pow_nonneg (le_trans (by norm_num : (0:ℚ) ≤ 1) (one_le_B h3)) k
  rw [← mul_assoc, mul_div_assoc]
  exact mul_le_mul (mul_le_mul aBound dBound ad0 a0) mBound am0 (mul_nonneg a0 pos)

end OMA.HeteroTail

end

section

/- Candidate screening and successor floors for a prime support with reserved labels. -/

namespace Search243.MarkedShape
open Finset OMA.HeteroTail

theorem scan {Q D : Finset ℕ} {X F : List ℕ} {N k : ℕ}
    (pr : ∀ p ∈ Q, p.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (reserved : ∀ r ∈ D, ∀ p ∈ Q, ¬r ∣ p+1)
    (free : ∀ r ∈ avail X, r ∉ D → r ∈ F)
    (ternary : (∑ q ∈ Q \ X.toFinset, (q+1).factorization 3) ≤ k)
    {p : ℕ} (hp : p ∈ Q) (lo : N ≤ p) (hi : p < 2*N-1) : p ∈ raw N k F := by
  have ps : p ∈ Q \ X.toFinset := mem_sdiff.mpr
    ⟨hp,fun hx => lo.not_gt ((pref.2 p).mp (List.mem_toFinset.mp hx)).2⟩
  apply shape (pr p hp) lo n4 hi
  · exact (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
      (fun _ _ => Nat.zero_le _) ps).trans ternary
  · intro r rp r5 dv
    obtain ⟨hr,one⟩ := ledger_shape_factors pr pref.2 ledger hp lo hi n4 r rp r5 dv
    exact ⟨free r hr (fun rd => reserved r rd p hp dv),one⟩

private theorem successor_form {p : ℕ}
    (simple : ∀ r ∈ ordinary p, (p+1).factorization r = 1) :
    p+1 = 2^(p+1).factorization 2 *
      (3^(p+1).factorization 3 * (∏ r ∈ ordinary p, r)) := by
  let n := p+1
  let S := ordinary p
  have cover : n.primeFactors ⊆ insert 2 (insert 3 S) := by
    intro c hc
    by_cases two : c = 2
    · simp [two]
    by_cases three : c = 3
    · simp [three]
    have pc := Nat.prime_of_mem_primeFactors hc
    have four : c ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ pc)
    have five : 5 ≤ c := by have := pc.two_le; omega
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hc,five⟩))
  have expand := Finset.prod_subset (f := fun c => c^n.factorization c) cover (by
    intro c _ outside
    have z : n.factorization c = 0 := by simpa [← Finsupp.notMem_support_iff] using outside
    simp [z])
  calc
    n = _ := (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)).trans expand
    _ = _ := by
      rw [Finset.prod_insert (by simp [S,ordinary]), Finset.prod_insert (by simp [S,ordinary])]
      congr 2
      exact Finset.prod_congr rfl fun r hr => by simp [show n.factorization r = 1 from simple r hr]

theorem floor {Q D : Finset ℕ} {X F : List ℕ} {N k cap fuel p : ℕ} {reject : ℕ → Bool}
    (pr : ∀ r ∈ Q, r.Prime) (n4 : 4 ≤ N) (pref : Prefix Q X N)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (reserved : ∀ r ∈ D, ∀ q ∈ Q, ¬r ∣ q+1)
    (free : ∀ r ∈ avail X, r ∉ D → r ∈ F)
    (ternary : (∑ q ∈ (Q \ X.toFinset) \ D, (q+1).factorization 3) ≤ k)
    (hp : p ∈ (Q \ X.toFinset) \ D) (ok : reject p = false)
    (head : top p ∉ (Q \ X.toFinset) \ D) :
    RootFloor.lookup cap (if top p = 0 ∧ 3 ∣ p+1 then 3 else top p)
      (RootFloor.table reject N cap fuel F k) ≤ p := by
  classical
  have ps := (mem_sdiff.mp hp).1
  obtain ⟨pq,px⟩ := mem_sdiff.mp ps
  have ge : N ≤ p := by
    by_contra! lt
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,lt⟩))
  have sub : X.toFinset ⊆ Q := fun r hr => ((pref.2 r).mp (List.mem_toFinset.mp hr)).1
  have front {r : ℕ} (hr : r ∈ ordinary p) :
      (r ∈ Q \ X.toFinset ∨ r ∈ (avail X).toFinset) ∧ r ∉ D ∧ (p+1).factorization r = 1 := by
    obtain ⟨rf,r5⟩ := mem_filter.mp hr
    have rp := Nat.prime_of_mem_primeFactors rf
    have div := Nat.dvd_of_mem_primeFactors rf
    have one : (∑ q ∈ Q, (q+1).factorization r) ≤ 1 :=
      (ledger r rp r5).trans (by split <;> omega)
    have low := rp.factorization_pos_of_dvd (Nat.succ_ne_zero p) div
    have high := (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r)
      (fun _ _ => Nat.zero_le _) pq).trans one
    exact ⟨(ledger_frontier_child sub ledger rp r5 ps div).1,fun rd => reserved r rd p pq div,le_antisymm high low⟩
  have ordinary_free {r : ℕ} (hr : r ∈ ordinary p) : r ∈ F := by
    have nz : top p ≠ 0 := by
      have lower := le_top hr
      have five := (Finset.mem_filter.mp hr).2
      omega
    obtain ⟨whereTop,unmarked,_⟩ := front (top_mem nz)
    have a : top p ∈ (avail X).toFinset := whereTop.resolve_left (fun h => head (mem_sdiff.mpr ⟨h,unmarked⟩))
    have lt := (le_top hr).trans_lt ((pref.2 _).mp (List.mem_filter.mp (List.mem_toFinset.mp a)).1).2
    obtain ⟨w,rm,_⟩ := front hr
    apply free r _ rm
    apply List.mem_toFinset.mp
    apply w.resolve_left
    intro rs
    obtain ⟨rq,rx⟩ := mem_sdiff.mp rs
    exact rx (List.mem_toFinset.mpr ((pref.2 _).mpr ⟨rq,lt⟩))
  have even : 2 ∣ p+1 := by
    obtain ⟨i,hi⟩ := (pr p pq).odd_of_ne_two (by omega)
    exact ⟨i+1,by omega⟩
  have ha := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) even
  have hj := (Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization 3)
    (fun _ _ => Nat.zero_le _) hp).trans ternary
  have pos (r) (hr : r ∈ ordinary p) : 0 < r := Nat.lt_of_lt_of_le (by decide : 0 < 5) (mem_filter.mp hr).2
  have bound := RootFloor.root_floor (cap:=cap) (fuel:=fuel) (ordinary p) ge ok
    (fun _ hr => ordinary_free hr) pos ha hj (successor_form fun _ hr => (front hr).2.2)
  rw [RootFloor.label_eq pos] at bound
  by_cases ne : (ordinary p).Nonempty
  · have ht : top p = (ordinary p).max' ne := by simp [top,ne]
    have nz := (pos _ ((ordinary p).max'_mem ne)).ne'
    simpa [ne,ht,nz] using bound
  · have ht : top p = 0 := by simp [top,ne]
    by_cases dv : 3 ∣ p+1
    · have hv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
      simpa [ne,ht,dv,hv.ne'] using bound
    · have z := Nat.factorization_eq_zero_of_not_dvd dv
      simpa [ne,ht,dv,z] using bound

end Search243.MarkedShape

end

section

/- Remaining ternary valuation and the number of charged reserved primes outside a prefix. -/

namespace Search243.MarkedWeights
open Finset

/-- The amount a prefix prime spends from a total ternary budget of four. -/
def valCost4 (p : ℕ) : ℕ :=
  if (p+1)%81=0 then 4 else if (p+1)%27=0 then 3 else
    if (p+1)%9=0 then 2 else if (p+1)%3=0 then 1 else 0

def remaining (X : List ℕ) : ℕ := 4 - (X.map valCost4).sum

theorem prefix_sum {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 4) :
    (X.map valCost4).sum = ∑ q ∈ X.toFinset, (q+1).factorization 3 := by
  rw [← List.sum_toFinset _ hn]
  apply Finset.sum_congr rfl
  intro q hq
  have hv : (q+1).factorization 3 ≤ 4 :=
    (Finset.single_le_sum (f := fun p : ℕ => (p+1).factorization 3)
      (fun _ _ => Nat.zero_le _) (hX hq)).trans ternary
  have d (i : ℕ) : (q+1) % (3^i) = 0 ↔ i ≤ (q+1).factorization 3 := by
    rw [← Nat.dvd_iff_mod_eq_zero,Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)]
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  have d4 := d 4
  norm_num at d1 d2 d3 d4
  unfold valCost4
  split_ifs <;> omega

theorem suffix_le {Q : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 4) :
    ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 ≤ remaining X := by
  have total := Finset.sum_sdiff hX (f := fun q : ℕ => (q+1).factorization 3)
  rw [remaining, prefix_sum hn hX ternary]
  omega

theorem pending_le {Q D : Finset ℕ} {X : List ℕ} (hn : X.Nodup) (hX : X.toFinset ⊆ Q)
    (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 4) (sub : D ⊆ Q)
    (charged : ∀ p ∈ D, 3 ∣ p+1) : (D \ X.toFinset).card ≤ remaining X := by
  have incl : D \ X.toFinset ⊆ Q \ X.toFinset := fun p hp =>
    mem_sdiff.mpr ⟨sub (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
  calc
    _ = ∑ _ ∈ D \ X.toFinset, 1 := by simp
    _ ≤ ∑ q ∈ D \ X.toFinset, (q+1).factorization 3 :=
      sum_le_sum fun q hq => Nat.prime_three.factorization_pos_of_dvd
        (Nat.succ_ne_zero q) (charged _ (mem_sdiff.mp hq).1)
    _ ≤ ∑ q ∈ Q \ X.toFinset, (q+1).factorization 3 :=
      sum_le_sum_of_subset_of_nonneg incl (by simp)
    _ ≤ _ := suffix_le hn hX ternary

theorem pending_eq {D : Finset ℕ} {Z X : List ℕ} (hn : Z.Nodup)
    (marks : Z.toFinset = D ∩ X.toFinset) :
    (D \ X.toFinset).card = D.card - Z.length := by
  have dif : D \ X.toFinset = D \ Z.toFinset := by
    ext x
    simp only [marks, mem_sdiff, mem_inter]
    tauto
  rw [dif, card_sdiff_of_subset (marks ▸ inter_subset_left), List.toFinset_card_of_nodup hn]

/-- Every pending mark pays a ternary unit before ordinary suffix roots are considered. -/
theorem unmarked_suffix_le {Q D : Finset ℕ} {X : List ℕ} (hn : X.Nodup)
    (hX : X.toFinset ⊆ Q) (ternary : ∑ q ∈ Q, (q+1).factorization 3 ≤ 4)
    (sub : D ⊆ Q) (charged : ∀ p ∈ D, 3 ∣ p+1) :
    (∑ q ∈ (Q \ X.toFinset) \ (D \ X.toFinset), (q+1).factorization 3) ≤
      remaining X - (D \ X.toFinset).card := by
  have incl : D \ X.toFinset ⊆ Q \ X.toFinset := fun p hp =>
    mem_sdiff.mpr ⟨sub (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
  have spent : (D \ X.toFinset).card ≤ ∑ p ∈ D \ X.toFinset, (p+1).factorization 3 := calc
    _ = ∑ _ ∈ D \ X.toFinset, 1 := by simp
    _ ≤ _ := sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd
      (Nat.succ_ne_zero p) (charged _ (mem_sdiff.mp hp).1)
  have total := Finset.sum_sdiff incl (f := fun p : ℕ => (p+1).factorization 3)
  have available := suffix_le hn hX ternary
  omega

end Search243.MarkedWeights

end

section

/- An upper weight bound for suffixes containing reserved ternary-charged primes. -/

namespace OMA.MarkedTail
open Finset OMA.HeteroTail

/-- Reserved primes consume one ternary unit each and cannot serve as a
successor label. Their individual weights are bounded directly at the suffix
threshold. The ordinary chain analysis then uses the remaining ternary units. -/
theorem bound (V D O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4≤N)
    (hlo : ∀ r∈O, 2≤lo r) (h3 : 2≤lo 3) (h0 : 4≤lo 0)
    (prime : ∀ p∈V, p.Prime) (ge : ∀ p∈V, N≤p)
    (budget : (∑ p∈V, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5≤c → ∀ p∈V, c∣p+1 →
      (c∈V ∨ c∈O) ∧ ∀ r∈V, c∣r+1 → r=p)
    (sub : D⊆V) (charge : ∀ r∈D, 3∣r+1)
    (unused : ∀ r∈D, ∀ p∈V, ¬r∣p+1)
    (heads : ∀ p∈V\D, top p∉V → lo (if top p=0 ∧ 3∣p+1 then 3 else top p) ≤ p) :
    (∏p∈V,(1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^D.card *
      ((∏r∈O, B (lo r)) * B (lo 3)^(k-D.card) * (((lo 0):ℚ)+1)/(((lo 0):ℚ)-3)) := by
  classical
  have spent : D.card ≤ ∑ r∈D, (r+1).factorization 3 := calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ _ := sum_le_sum fun r hr => Nat.prime_three.factorization_pos_of_dvd
      (Nat.succ_ne_zero r) (charge r hr)
  have total : (∑p∈V\D,(p+1).factorization 3)+(∑p∈D,(p+1).factorization 3) =
      ∑p∈V,(p+1).factorization 3 := sum_sdiff sub
  have rest := OMA.HeteroTail.bound (V\D) O N (k-D.card) lo hN hlo h3 h0
    (fun p hp => prime p (mem_sdiff.mp hp).1) (fun p hp => ge p (mem_sdiff.mp hp).1)
    (by omega) (fun c pc lc p hp dv => by
      have pV := (mem_sdiff.mp hp).1
      obtain ⟨edge,unique⟩ := child c pc lc p pV dv
      refine ⟨edge.imp_left (fun cV => mem_sdiff.mpr ⟨cV,fun cD => unused c cD p pV dv⟩), ?_⟩
      exact fun r hr => unique r (mem_sdiff.mp hr).1) (fun p hp outside => by
        apply heads p hp
        intro tV
        have nz := (prime _ tV).ne_zero
        have dv := Nat.dvd_of_mem_primeFactors (mem_filter.mp (top_mem nz)).1
        exact outside (mem_sdiff.mpr ⟨tV,fun tD => unused _ tD p (mem_sdiff.mp hp).1 dv⟩))
  have npos : (0:ℚ)<N := by exact_mod_cast (by omega : 0<N)
  have marks : (∏p∈D,(1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^D.card := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    have inv := one_div_le_one_div_of_le npos (by exact_mod_cast ge p (sub hp) : (N:ℚ)≤p)
    calc 1 + 1/(p:ℚ) ≤ 1 + 1/(N:ℚ) := by linarith
      _ = ((N:ℚ)+1)/N := by field_simp
  rw [← prod_sdiff sub (f:=fun p : ℕ => 1+1/(p:ℚ)), mul_comm _ (∏p∈D,(1+1/(p:ℚ)))]
  exact mul_le_mul marks rest (prod_nonneg fun _ _ => by positivity) (by positivity)

end OMA.MarkedTail

end

section

/- Exact integer inequalities for the product bounds of ordinary and reserved suffix primes. -/

namespace Search243.MarkedArithmetic
open Finset OMA.HeteroTail

private theorem tailFraction (O : List ℕ) (lo : ℕ → ℕ) (k : ℕ)
    (hn : O.Nodup) (lc : ∀ t, 4 ≤ lo t) :
    ((∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)/(((lo r:ℕ):ℚ)-1)) *
      ((((lo 3:ℕ):ℚ)+1)/(((lo 3:ℕ):ℚ)-1))^k * (((lo 0:ℕ):ℚ)+1)) /
      (((lo 0:ℕ):ℚ)-3) =
    (tailNumer (O.map lo) (lo 3) (lo 0) k : ℚ) /
      (tailDenom (O.map lo) (lo 3) (lo 0) k : ℚ) := by
  have one t : 1 ≤ lo t := by have := lc t; omega
  have three : 3 ≤ lo 0 := by have := lc 0; omega
  have pn : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)+1)) = (((O.map lo).map (·+1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r + 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,List.map_map,Function.comp_def] using h
  have pd : (∏ r ∈ O.toFinset, (((lo r:ℕ):ℚ)-1)) = (((O.map lo).map (·-1)).prod : ℕ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (List.prod_toFinset (fun r => lo r - 1) hn)
    simpa only [Nat.cast_prod,Nat.cast_sub (one _),Nat.cast_one,List.map_map,Function.comp_def] using h
  rw [Finset.prod_div_distrib,pn,pd]
  simp only [tailNumer,tailDenom,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (one _), Nat.cast_sub three,Nat.cast_ofNat,div_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

private theorem prefixWeight {X : List ℕ} (hn : X.Nodup) (pos : ∀ p ∈ X.toFinset, 0 < p) :
    (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = (num X:ℚ)/X.prod := by
  have eq : (∏ p ∈ X.toFinset, (1+1/(p:ℚ))) = ∏ p ∈ X.toFinset, (((p:ℚ)+1)/p) := by
    apply prod_congr rfl
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast pos p hp
    field_simp
  rw [eq,Finset.prod_div_distrib]
  have pn : (∏ p ∈ X.toFinset, (p+1)) = num X := List.prod_toFinset _ hn
  have pd : (∏ p ∈ X.toFinset, p) = X.prod := by simpa using List.prod_toFinset id hn
  have cn := congrArg (Nat.cast : ℕ → ℚ) pn
  have cd := congrArg (Nat.cast : ℕ → ℚ) pd
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at cn cd
  rw [cn,cd]

/-- Clears all denominators in the locked suffix weight estimate. -/
theorem deficit_false {Q : Finset ℕ} {X : List ℕ} {H N k m : ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (pref : Prefix Q X N)
    (F : List ℕ) (hnF : F.Nodup) (lo : ℕ → ℕ) (lc : ∀ r, 4 ≤ lo r)
    (hN : 4 ≤ N)
    (lower : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (tail : (∏ p ∈ Q \ X.toFinset, (1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^m *
      ((∏ r ∈ F.toFinset, B (lo r)) * B (lo 3)^k * (((lo 0):ℚ)+1)/(((lo 0):ℚ)-3))) :
    ¬ 128*(H+1)*num X*tailNumer (F.map lo) (lo 3) (lo 0) k*(N+1)^m <
      243*H*X.prod*tailDenom (F.map lo) (lo 3) (lo 0) k*N^m := by
  classical
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have prodPos : 0 < X.prod := List.prod_pos fun p hp => (pr p ((pref.2 p).mp hp).1).pos
  have crossQ : (∏ q ∈ Q, (((q:ℚ)+1)/q)) = ∏ q ∈ Q, (1+1/(q:ℚ)) := by
    apply prod_congr rfl
    intro q hq
    have qp : (0:ℚ)<q := by exact_mod_cast (pr q hq).pos
    field_simp
  rw [crossQ, ← Finset.prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) sub,
    prefixWeight pref.1 (fun p hp => (pr p (sub hp)).pos)] at lower
  simp only [B] at tail
  rw [tailFraction F lo k hnF lc] at tail
  let v := F.map lo
  let A := tailNumer v (lo 3) (lo 0) k
  let D := tailDenom v (lo 3) (lo 0) k
  have denPos : 0 < D := by
    have p : 0 < (v.map (·-1)).prod := by
      apply List.prod_pos
      intro i hi
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
      have := lc t
      omega
    have h3 := lc 3
    have h0 := lc 0
    exact Nat.mul_pos (Nat.mul_pos p (pow_pos (by omega : 0 < lo 3-1) _)) (by omega)
  have bound : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤
      ((((N:ℚ)+1)/N)^m * ((A:ℚ)/D))*((num X:ℚ)/X.prod) :=
    lower.trans (mul_le_mul_of_nonneg_right tail (by positivity))
  rw [div_pow,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm] at bound
  have dp : (0:ℚ) < D := by exact_mod_cast denPos
  have xp : (0:ℚ) < X.prod := by exact_mod_cast prodPos
  have np : (0:ℚ) < N := by exact_mod_cast (show 0<N by omega)
  have cross := (div_le_div_iff₀ (by positivity) (by positivity)).mp bound
  apply not_lt.mpr
  change 243*H*X.prod*D*N^m ≤ 128*(H+1)*num X*A*(N+1)^m
  exact_mod_cast (show 243*(H:ℚ)*X.prod*D*(N:ℚ)^m ≤
      128*((H:ℚ)+1)*num X*A*((N:ℚ)+1)^m by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using cross)

end Search243.MarkedArithmetic

end

section

/- Strict excess and metric propagation for the marked-prefix checker. -/

namespace Search243.LockCheck
open Finset

/-- Bounding the whole support's weight also bounds every processed prefix. -/
theorem excess_of_upper {Q : Finset ℕ} (prime : ∀ p∈Q, p.Prime)
    (upper : (∏p∈Q,(((p:ℚ)+1)/p)) < 243/128) :
    ∀ X N, Prefix Q X N → 128*num X < 243*X.prod := by
  classical
  intro X N h
  have sub : X.toFinset ⊆ Q := fun p hp => ((h.2 p).mp (List.mem_toFinset.mp hp)).1
  have pos : 0<X.prod := List.prod_pos fun p hp => (prime p ((h.2 p).mp hp).1).pos
  have pn : (∏p∈X.toFinset,(p+1)) = num X := List.prod_toFinset _ h.1
  have pd : (∏p∈X.toFinset,p) = X.prod := by simpa using List.prod_toFinset id h.1
  have numQ := congrArg (Nat.cast : ℕ → ℚ) pn
  have denQ := congrArg (Nat.cast : ℕ → ℚ) pd
  simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one] at numQ denQ
  apply OMA.TailGap.integer_prefix pos _ upper
  rw [← numQ,← denQ,← prod_div_distrib]
  apply prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity)
  exact fun p hp _ => (one_le_div (by exact_mod_cast (prime p hp).pos)).mpr (by linarith)

/-- The metric-floor argument of `Search243.prefix_metric`, using only its
strict prefix-excess hypothesis. -/
theorem metric_of_excess {Q : Finset ℕ}
    (excess : ∀ X N, Prefix Q X N → 128*num X < 243*X.prod) :
    ∀ X N, Prefix Q X N → Prefix Q X (metricFloor X N) := by
  intro X N h
  classical
  refine ⟨h.1, fun p => ?_⟩
  rw [h.2 p]
  constructor
  · exact fun ⟨hp,lt⟩ => ⟨hp,lt.trans_le (Nat.le_max_left ..)⟩
  rintro ⟨hp,lt⟩
  refine ⟨hp,?_⟩
  by_contra! hn
  let S := Q.filter (N ≤ ·)
  have pm : p ∈ S := mem_filter.mpr ⟨hp,hn⟩
  let m := S.min' ⟨p,pm⟩
  have hm : m ∈ S := S.min'_mem _
  have mq := (mem_filter.mp hm).1
  have nm := (mem_filter.mp hm).2
  have mp : m ≤ p := S.min'_le p pm
  have hmin {q} (hq : q ∈ Q) (nq : N ≤ q) : m ≤ q :=
    S.min'_le q (mem_filter.mpr ⟨hq,nq⟩)
  have add : Prefix Q (m::X) (m+1) := by
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (not_lt_of_ge nm) ((h.2 m).mp hx).2,h.1⟩,?_⟩
    intro q
    simp only [List.mem_cons,h.2]
    constructor
    · rintro (rfl|⟨hq,qn⟩)
      · exact ⟨mq,by omega⟩
      · exact ⟨hq,by omega⟩
    · rintro ⟨hq,qm⟩
      by_cases qn : q<N
      · exact Or.inr ⟨hq,qn⟩
      · exact Or.inl (by have := hmin hq (by omega); omega)
  have hit := excess _ _ add
  simp only [num,List.map_cons,List.prod_cons] at hit
  have gap := excess _ _ h
  have le := Nat.sub_add_cancel gap.le
  have ub : 128*num X < (243*X.prod - 128*num X)*m := by
    change 128*((m+1)*num X) < 243*(m*X.prod) at hit
    nlinarith only [hit,congrArg (fun t : ℕ => t*m) le]
  have div : 128*num X/(243*X.prod - 128*num X) < m :=
    (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt gap)).mpr (by simpa [Nat.mul_comm] using ub)
  change p < max N _ at lt
  omega

end Search243.LockCheck

end

section

/- Cancel a set of forced prime factors and keep the successor contributions
from distinct donor primes, including donors assigned to the same root. -/

namespace OMA.CompositeLocks

theorem prod_primes_dvd (S : Finset ℕ) (b : ℕ)
    (hprime : ∀ s ∈ S, s.Prime) (hdvd : ∀ s ∈ S, s ∣ b) :
    (∏ s ∈ S, s) ∣ b := by
  by_cases hb : b = 0
  · simp [hb]
  have hsub : S ⊆ b.primeFactors := fun s hs =>
    Nat.mem_primeFactors.mpr ⟨hprime s hs, hdvd s hs, hb⟩
  exact (Finset.prod_dvd_prod_of_subset S b.primeFactors (fun s => s) hsub).trans
    (Nat.prod_primeFactors_dvd b)

theorem locked_divisibility (P S D : Finset ℕ) (B K : ℕ)
    (hS : S ⊆ P) (hD : D ⊆ P) (hprime : ∀ p ∈ P, p.Prime)
    (hroot : ∀ s ∈ S, s ∣ B) (hedge : ∀ d ∈ D, ∃ s ∈ S, d ∣ s+1)
    (heq : B*(∏ p ∈ P, (p+1)) = K*(∏ p ∈ P, p)) :
    (∏ d ∈ D, d)*(∏ s ∈ P \ S, (s+1)) ∣ K*(∏ s ∈ P \ S, s) := by
  obtain ⟨b, hb⟩ := prod_primes_dvd S B (fun s hs => hprime s (hS hs)) hroot
  have hdonor : ∀ d ∈ D, d ∣ ∏ s ∈ S, (s+1) := by
    intro d hd
    obtain ⟨s, hs, hds⟩ := hedge d hd
    exact hds.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hs)
  obtain ⟨c, hc⟩ := prod_primes_dvd D _ (fun d hd => hprime d (hD hd)) hdonor
  have hpos : 0 < ∏ s ∈ S, s := Finset.prod_pos (fun s hs => (hprime s (hS hs)).pos)
  refine ⟨b*c, Nat.eq_of_mul_eq_mul_left hpos ?_⟩
  calc
    (∏ s ∈ S, s) * (K * ∏ s ∈ P \ S, s) =
        K * ((∏ s ∈ P \ S, s) * ∏ s ∈ S, s) := by ac_rfl
    _ = K * ∏ p ∈ P, p := by rw [Finset.prod_sdiff hS]
    _ = B * ∏ p ∈ P, (p+1) := heq.symm
    _ = ((∏ s ∈ S, s)*b) * ((∏ s ∈ P \ S, (s+1))*((∏ d ∈ D, d)*c)) := by
      rw [hb, ← hc, Finset.prod_sdiff hS]
    _ = (∏ s ∈ S, s) * (((∏ d ∈ D, d)*(∏ s ∈ P \ S, (s+1))) * (b*c)) := by ac_rfl

end OMA.CompositeLocks

end

section

/- Valuation bounds after reserving one copy of each donor prime. -/

namespace OMA.CompositeLocks
open Finset

theorem locked_ledger {Q D : Finset ℕ} {N : ℕ} (sub : D ⊆ Q)
    (pr : ∀ p ∈ Q, p.Prime ∧ 3 < p)
    (hd : (∏ d ∈ D, d)*(∏ s ∈ Q, (s+1)) ∣ 2^N*3^4*(∏ s ∈ Q, s)) :
    ((∑ s ∈ Q, (s+1).factorization 3) ≤ 4) ∧
    ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ s ∈ Q, (s+1).factorization r) ≤ if r ∈ Q \ D then 1 else 0 := by
  classical
  have qpos : 0 < ∏ p ∈ Q, p := prod_pos fun p hp => (pr p hp).1.pos
  have dpos : 0 < ∏ p ∈ D, p := prod_pos fun p hp => (pr p (sub hp)).1.pos
  have spos : 0 < ∏ p ∈ Q, (p+1) := prod_pos fun p _ => Nat.succ_pos p
  have raw := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero dpos.ne' spos.ne')
    (Nat.mul_ne_zero (by positivity) qpos.ne')).mpr hd
  have count (T : Finset ℕ) (ts : T ⊆ Q) (r : ℕ) : (∏ p ∈ T, p).factorization r =
      if r ∈ T then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (pr p (ts hp)).1.ne_zero)]
    calc
      _ = ∑ p ∈ T, (if p = r then 1 else 0) := by
        apply sum_congr rfl
        intro p hp
        rw [(pr p (ts hp)).1.factorization, Finsupp.single_apply]
      _ = _ := by simp
  have bound (r : ℕ) :
      (if r ∈ D then 1 else 0) + (∑ s ∈ Q, (s+1).factorization r) ≤
        ((if 2=r then N else 0) + (if 3=r then 4 else 0)) + (if r ∈ Q then 1 else 0) := by
    have h := raw r
    rw [Nat.factorization_mul dpos.ne' spos.ne', Finsupp.add_apply,
      Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p), count D sub,
      Nat.factorization_mul (by positivity) qpos.ne', Finsupp.add_apply,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) (by decide), Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
      Finsupp.single_apply, Finsupp.single_apply, count Q Finset.Subset.rfl] at h
    exact h
  have h3 : 3 ∉ Q := fun hp => (Nat.lt_irrefl 3) (pr 3 hp).2
  constructor
  · have d3 : 3 ∉ D := fun h => h3 (sub h)
    simpa [h3,d3] using bound 3
  · intro r _ hr
    have n2 : 2 ≠ r := by omega
    have n3 : 3 ≠ r := by omega
    have h := bound r
    by_cases hd : r ∈ D
    · have hq := sub hd
      simp [hd,hq,n2,n3] at h ⊢
      omega
    · simpa [hd,n2,n3] using h

end OMA.CompositeLocks

end

section

/- The weight retained after removing up to three large primes from a stripped balance. -/

namespace OMA.CompositeLocks
open Finset

theorem locked_weight {a H : ℕ} {P S : Finset ℕ} (sub : S ⊆ P) (card : S.card ≤ 3)
    (large_root : ∀ t ∈ S, 8*(H+1) ≤ t) (large : 7 ≤ a) (hx : 8*(H+1) ≤ 2^a)
    (hH : 0 < H) (nonzero : ∀ p ∈ P, 0 < p)
    (balance : (2^a+1)*(∏ p ∈ P, (p+1)) = 2^(a-7)*243*(∏ p ∈ P, p)) :
    (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ (∏ p ∈ P \ S, (((p:ℚ)+1)/p)) ∧
      (∏ p ∈ P \ S, (((p:ℚ)+1)/p)) < (243/128 : ℚ) := by
  classical
  let f := fun p : ℕ => ((p:ℚ)+1)/p
  let g := fun p : ℕ => (p:ℚ)/(p+1)
  let D : ℚ := ∏ p ∈ P, (p:ℚ)
  let N : ℚ := ∏ p ∈ P, ((p:ℚ)+1)
  have dpos : 0 < D := prod_pos fun p hp => (by exact_mod_cast nonzero p hp)
  have x0 : 0 < (2:ℚ)^a := by positivity
  have double : (2:ℚ)^a = 128*(2:ℚ)^(a-7) := by
    conv_lhs => rw [show a=7+(a-7) by omega,pow_add]
    norm_num
  have eq : ((2:ℚ)^a+1)*N = (2:ℚ)^(a-7)*243*D := by
    have cast := congrArg (fun z : ℕ => (z:ℚ)) balance
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_one,
      Nat.cast_ofNat,N,D] using cast
  have weight : (∏ p ∈ P, f p) = (243/128 : ℚ)*((2:ℚ)^a/((2:ℚ)^a+1)) := by
    dsimp [f]
    rw [prod_div_distrib]
    change N/D = _
    field_simp
    linear_combination 128*eq - 243*D*double
  have cancel : (∏ p ∈ P, f p)*(∏ p ∈ S, g p) = ∏ p ∈ P \ S, f p := by
    rw [← prod_sdiff (f := f) sub, mul_assoc, ← prod_mul_distrib]
    have factors : ∀ p ∈ S, f p*g p=1 := by
      intro p hp
      have pp : (0 : ℚ) < p := by exact_mod_cast nonzero p (sub hp)
      dsimp [f,g]
      field_simp
    rw [prod_eq_one factors,mul_one]
  let B := 8*((H:ℚ)+1)
  let b := B/(B+1)
  have Bpos : 0 < B := by dsimp [B]; positivity
  have bpos : 0 ≤ b := by dsimp [b]; positivity
  have b1 : b ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have mono {z : ℚ} (hz : B ≤ z) : b ≤ z/(z+1) := by
    dsimp [b]
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have base : b ≤ (2:ℚ)^a/((2:ℚ)^a+1) := mono (by dsimp [B]; exact_mod_cast hx)
  have removed : b^3 ≤ ∏ p ∈ S, g p := calc
    b^3 ≤ b^S.card := pow_le_pow_of_le_one bpos b1 card
    _ = ∏ _p ∈ S, b := (prod_const _).symm
    _ ≤ ∏ p ∈ S, g p := Finset.prod_le_prod (fun _ _ => bpos)
      (fun p hp => mono (by dsimp [B]; exact_mod_cast large_root p hp))
  have four : (H:ℚ)/(H+1) ≤ b^4 := by
    dsimp [b,B]
    rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),← sub_nonneg]
    ring_nf
    positivity
  change _ ≤ (∏ p ∈ P \ S, f p) ∧ (∏ p ∈ P \ S, f p) < _
  constructor
  · rw [← cancel,weight,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply four.trans
    rw [show b^4=b*b^3 by ring]
    exact mul_le_mul base removed (pow_nonneg bpos _) (by positivity)
  · have monoP : (∏ p ∈ P \ S, f p) ≤ ∏ p ∈ P, f p := by
      apply prod_le_prod_of_subset_of_one_le (sdiff_subset (s:=P) (t:=S))
        (fun p _ => by dsimp [f]; positivity)
      intro p hp _
      exact (one_le_div (by exact_mod_cast nonzero p hp)).mpr (by linarith)
    rw [weight] at monoP
    apply monoP.trans_lt
    have frac : (2:ℚ)^a/((2:ℚ)^a+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith

end OMA.CompositeLocks

end

section

/- Remove at most three binary seed primes. Their charged children stay in the
support, while their occurrences in the deleted successors reserve those
children against any later use. The three parents may coincide. -/

namespace OMA.CompositeLocks
open Finset

/-- Conditions on the support and its three reserved prime divisors. -/
structure LockedResidual (H : ℕ) (Q D : Finset ℕ) : Prop where
  allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}:Finset ℕ)
  marked : D ⊆ Q
  card : D.card = 3
  charged : ∀ d ∈ D, d%3=2
  unused : ∀ d ∈ D, ∀ p ∈ Q, ¬ d ∣ p+1
  ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 4
  ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
    (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q \ D then 1 else 0
  lower : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ (∏ p ∈ Q, (((p:ℚ)+1)/p))
  upper : (∏ p ∈ Q, (((p:ℚ)+1)/p)) < (243/128 : ℚ)

theorem locked_support {a H : ℕ} {P : Finset ℕ}
    (hH : 0 < H) (large : 4*(H+1) ≤ a) (odd : Odd a)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}:Finset ℕ))
    (balance : (2^a+1)*(∏ p ∈ P, (p+1)) = 2^(a-7)*243*(∏ p ∈ P, p))
    (roots : ∀ s ∈ P, s ∣ (2^a+1)/3 → s%3=1 ∧ 2*a+1 ≤ s)
    (many : 3 ≤ (P.filter (fun d => d%3=2 ∧
      ∃ s ∈ P, s.Prime ∧ s ∣ (2^a+1)/3 ∧ d ∣ s+1)).card) :
    ∃ S ⊆ P, S.card ≤ 3 ∧ ∃ D, LockedResidual H (P \ S) D := by
  classical
  obtain ⟨D,inside,count⟩ := Finset.exists_subset_card_eq many
  have donor (d : ℕ) (hd : d ∈ D) := Finset.mem_filter.mp (inside hd)
  have charge (d : ℕ) (hd : d ∈ D) : d%3=2 := (donor d hd).2.1
  have pick (d : ℕ) : ∃ s : ℕ, d ∈ D → s ∈ P ∧ s ∣ (2^a+1)/3 ∧ d ∣ s+1 := by
    by_cases hd : d ∈ D
    · obtain ⟨s,hs,_,dv,edge⟩ := (donor d hd).2.2
      exact ⟨s,fun _ => ⟨hs,dv,edge⟩⟩
    · exact ⟨0,fun h => (hd h).elim⟩
  choose f hf using pick
  let S := D.image f
  have seed (s : ℕ) (hs : s ∈ S) : s ∈ P ∧ s ∣ (2^a+1)/3 := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    exact ⟨(hf d hd).1,(hf d hd).2.1⟩
  have sub : S ⊆ P := fun s hs => (seed s hs).1
  have nroot : S.card ≤ 3 := (Finset.card_image_le).trans count.le
  have keep : D ⊆ P \ S := by
    intro d hd
    refine mem_sdiff.mpr ⟨(donor d hd).1,?_⟩
    intro hs
    have one := (roots d (seed d hs).1 (seed d hs).2).1
    have two := charge d hd
    omega
  have dv3 : 3 ∣ 2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have eq3 : 2^a+1 = 3*((2^a+1)/3) := (Nat.mul_div_cancel' dv3).symm
  have normal : ((2^a+1)/3)*(∏ p ∈ P, (p+1)) = (2^(a-7)*3^4)*(∏ p ∈ P,p) := by
    apply Nat.eq_of_mul_eq_mul_left (n:=3) (by decide)
    rw [eq3] at balance
    linear_combination balance
  have divides := locked_divisibility P S D ((2^a+1)/3) (2^(a-7)*3^4) sub
    (fun d hd => (donor d hd).1) (fun p hp => (pr p hp).1) (fun s hs => (seed s hs).2)
    (fun d hd => ⟨f d,mem_image_of_mem f hd,(hf d hd).2.2⟩) normal
  have allowed (p : ℕ) (hp : p ∈ P \ S) := pr p (mem_sdiff.mp hp).1
  obtain ⟨ternary,ledger⟩ := locked_ledger keep
    (fun p hp => ⟨(allowed p hp).1,(allowed p hp).2.1⟩) divides
  have unused (d : ℕ) (hd : d ∈ D) (p : ℕ) (hp : p ∈ P \ S) : ¬ d ∣ p+1 := by
    intro edge
    have dp := pr d (donor d hd).1
    have two := charge d hd
    have d5 : 5 ≤ d := by omega
    have val := ledger d dp.1 d5
    have none : d ∉ (P \ S) \ D := by simp [hd]
    rw [if_neg none] at val
    have pos : 0 < (p+1).factorization d := dp.1.factorization_pos_of_dvd (Nat.succ_ne_zero p) edge
    have le := Finset.single_le_sum (f:=fun p : ℕ => (p+1).factorization d) (fun _ _ => Nat.zero_le _) hp
    exact (not_lt_of_ge val) (pos.trans_le le)
  have root_size (s : ℕ) (hs : s ∈ S) : 8*(H+1) ≤ s := by
    have bs := (roots s (seed s hs).1 (seed s hs).2).2
    omega
  have pow_size : 8*(H+1) ≤ 2^a := by
    have before : a-1 < 2^(a-1) := Nat.lt_two_pow_self
    have eqpow : 2^a = 2^(a-1)*2 := by conv_lhs => rw [show a=a-1+1 by omega,pow_succ]
    omega
  obtain ⟨lo,hi⟩ := locked_weight (H:=H) sub nroot root_size (by omega : 7 ≤ a)
    pow_size hH (fun p hp => (pr p hp).1.pos) balance
  exact ⟨S,sub,nroot,D,⟨allowed,keep,count,charge,unused,ternary,ledger,lo,hi⟩⟩

end OMA.CompositeLocks

end

section

/- The finite search model for an arbitrary number of reserved prime labels. -/

namespace Search243.LockCheck.Family
open Finset OMA.CompositeLocks OMA.HeteroTail

/-- The arithmetic hypotheses of the reservation search for an arbitrary marked set. -/
structure Support (H : ℕ) (Q D : Finset ℕ) : Prop where
  allowed : ∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}:Finset ℕ)
  marked : D ⊆ Q
  charged : ∀ d ∈ D, d%3=2
  unused : ∀ d ∈ D, ∀ p ∈ Q, ¬ d ∣ p+1
  ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 4
  ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
    (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q \ D then 1 else 0
  lower : (243/128 : ℚ)*((H:ℚ)/(H+1)) ≤ (∏ p ∈ Q, (((p:ℚ)+1)/p))
  upper : (∏ p ∈ Q, (((p:ℚ)+1)/p)) < (243/128 : ℚ)

private theorem ordinary_ledger {Q D : Finset ℕ} {H : ℕ} (res : Support H Q D)
    (r : ℕ) (pr : r.Prime) (five : 5 ≤ r) :
    (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0 := by
  apply (res.ledger r pr five).trans
  by_cases hq : r ∈ Q <;> by_cases hd : r ∈ D <;> simp [hq,hd]

private theorem charged_dvd {Q D : Finset ℕ} {H : ℕ} (res : Support H Q D)
    (d : ℕ) (hd : d ∈ D) : 3 ∣ d+1 := by have := res.charged d hd; omega

private theorem prefix_marks {Q D : Finset ℕ} {X Z : List ℕ} {N : ℕ}
    (sub : D ⊆ Q) (px : Prefix Q X N) (pz : Prefix D Z N) :
    Z.toFinset = D ∩ X.toFinset := by
  ext r
  simp only [List.mem_toFinset,mem_inter,px.2,pz.2]
  constructor
  · exact fun ⟨hd,lt⟩ => ⟨hd,sub hd,lt⟩
  · exact fun ⟨hd,_,lt⟩ => ⟨hd,lt⟩

private theorem free_mem {D : Finset ℕ} {X Z : List ℕ} {N : ℕ}
    (pz : Prefix D Z N) {r : ℕ} (ha : r ∈ avail X) (unmarked : r ∉ D) : r ∈ free X Z := by
  have nz : r ∉ Z := fun h => unmarked ((pz.2 r).mp h).1
  simp [free,ha,nz]

private theorem suffix_bound {Q D : Finset ℕ} {H : ℕ} {reject : ℕ → Bool}
    (res : Support H Q D) (accepted : ∀ p ∈ Q, reject p = false)
    (X Z : List ℕ) (N : ℕ) (n4 : 4 ≤ N) (px : Prefix Q X N) (pz : Prefix D Z N) :
    upper reject H D.card X Z N = false := by
  classical
  let V := Q \ X.toFinset
  let S := D \ X.toFinset
  let F := free X Z
  let m := D.card-Z.length
  let k := rem X-m
  let lo r := RootFloor.lookup (16*N) r (RootFloor.table reject N (16*N) 7 F k)
  have prime (q : ℕ) (hq : q ∈ Q) := (res.allowed q hq).1
  have incl : X.toFinset ⊆ Q := fun r h => ((px.2 r).mp (List.mem_toFinset.mp h)).1
  have sv : S ⊆ V := fun r h => mem_sdiff.mpr ⟨res.marked (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have sc : S.card = m := MarkedWeights.pending_eq pz.1 (prefix_marks res.marked px pz)
  have total : (∑ p ∈ V, (p+1).factorization 3) ≤ rem X :=
    MarkedWeights.suffix_le px.1 incl res.ternary
  have spent : S.card ≤ ∑ p ∈ S, (p+1).factorization 3 := calc
    S.card = ∑ _ ∈ S, 1 := by simp
    _ ≤ _ := sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd
      (Nat.succ_ne_zero p) (charged_dvd res p (mem_sdiff.mp hp).1)
  have sum_partition := Finset.sum_sdiff sv (f := fun p : ℕ => (p+1).factorization 3)
  have diff : V \ S = V \ D := by
    ext p
    simp only [V,S,mem_sdiff]
    tauto
  have rest : (∑ p ∈ V \ D, (p+1).factorization 3) ≤ k := by
    rw [← diff]
    dsimp only [k]
    omega
  have lower (p : ℕ) (hp : p ∈ V) : N ≤ p := by
    by_contra! lt
    obtain ⟨hq,hx⟩ := mem_sdiff.mp hp
    exact hx (List.mem_toFinset.mpr ((px.2 p).mpr ⟨hq,lt⟩))
  have floor4 (r : ℕ) : 4 ≤ lo r := n4.trans (RootFloor.floor_lo F (by omega))
  have htail := OMA.MarkedTail.bound V S F.toFinset N (rem X) lo n4
    (fun r _ => (show 2≤4 by decide).trans (floor4 r)) ((show 2≤4 by decide).trans (floor4 3)) (floor4 0)
    (fun q h => prime q (mem_sdiff.mp h).1) lower total (fun c pc five p hp dv => by
      obtain ⟨edge,uniq⟩ := ledger_frontier_child incl (ordinary_ledger res) pc five hp dv
      refine ⟨edge.imp_right (fun hav => List.mem_toFinset.mpr (free_mem pz (List.mem_toFinset.mp hav) ?_)),uniq⟩
      exact fun cd => res.unused c cd p (mem_sdiff.mp hp).1 dv)
    sv (fun p hp => charged_dvd res p (mem_sdiff.mp hp).1)
    (fun r hr p hp => res.unused r (mem_sdiff.mp hr).1 p (mem_sdiff.mp hp).1)
    (fun p hp ht => by
      rw [diff] at hp
      exact MarkedShape.floor prime n4 px (ordinary_ledger res) res.unused (fun _ => free_mem pz)
        rest hp (accepted p (mem_sdiff.mp (mem_sdiff.mp hp).1).1) (fun h => ht (mem_sdiff.mp h).1))
  rw [sc] at htail
  have nd : F.Nodup := (avail_nodup px.1).filter _
  have h := MarkedArithmetic.deficit_false prime px F nd lo floor4 n4 res.lower htail
  exact decide_eq_false h

/-- The checker's reservation target equals the cardinality of the marked set. -/
theorem model_of_support {H : ℕ} {Q D : Finset ℕ} {reject : ℕ → Bool}
    (res : Support H Q D) (accepted : ∀ p ∈ Q, reject p = false) :
    Model Q D reject H D.card := by
  classical
  have prime (p : ℕ) (hp : p ∈ Q) := (res.allowed p hp).1
  have excess := excess_of_upper prime res.upper
  refine ⟨res.marked,rfl,res.charged,accepted,excess,?_,metric_of_excess excess,?_,suffix_bound res accepted⟩
  · intro X Z N px pz
    have incl : X.toFinset ⊆ Q := fun r h => ((px.2 r).mp (List.mem_toFinset.mp h)).1
    have hm := MarkedWeights.pending_eq pz.1 (prefix_marks res.marked px pz)
    rw [← hm]
    exact MarkedWeights.pending_le px.1 incl res.ternary res.marked (charged_dvd res)
  · intro X Z N n4 px pz p hp low hi
    have incl : X.toFinset ⊆ Q := fun r h => ((px.2 r).mp (List.mem_toFinset.mp h)).1
    exact MarkedShape.scan prime n4 px (ordinary_ledger res) res.unused (fun _ => free_mem pz)
      (MarkedWeights.suffix_le px.1 incl res.ternary) hp low hi

/-- The established three-reservation residual as an instance of the family. -/
theorem model_of_locked {H : ℕ} {Q D : Finset ℕ} {reject : ℕ → Bool}
    (res : LockedResidual H Q D) (accepted : ∀ p ∈ Q, reject p = false) :
    Model Q D reject H 3 := by
  rw [← res.card]
  exact model_of_support ⟨res.allowed,res.marked,res.charged,res.unused,res.ternary,
    res.ledger,res.lower,res.upper⟩ accepted

end Search243.LockCheck.Family

end

section

/- Exact ternary charges for a single reserved prime in a successor-product search. -/

namespace Search243.OneLock
open Finset OMA.HeteroTail LockCheck

private theorem weighted_tail (V D O : Finset ℕ) (N k : ℕ) (lo : ℕ → ℕ) (hN : 4≤N)
    (hlo : ∀ r∈O, 2≤lo r) (h3 : 2≤lo 3) (h0 : 4≤lo 0)
    (prime : ∀ p∈V, p.Prime) (ge : ∀ p∈V, N≤p)
    (ordinaryBudget : (∑ p∈V\D, (p+1).factorization 3) ≤ k)
    (child : ∀ c : ℕ, c.Prime → 5≤c → ∀ p∈V, c∣p+1 →
      (c∈V ∨ c∈O) ∧ ∀ r∈V, c∣r+1 → r=p)
    (sub : D⊆V)
    (unused : ∀ r∈D, ∀ p∈V, ¬r∣p+1)
    (heads : ∀ p∈V\D, top p∉V → lo (if top p=0 ∧ 3∣p+1 then 3 else top p) ≤ p) :
    (∏p∈V,(1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^D.card *
      ((∏r∈O, B (lo r)) * B (lo 3)^k * (((lo 0):ℚ)+1)/(((lo 0):ℚ)-3)) := by
  classical
  have rest := OMA.HeteroTail.bound (V\D) O N k lo hN hlo h3 h0
    (fun p hp => prime p (mem_sdiff.mp hp).1) (fun p hp => ge p (mem_sdiff.mp hp).1)
    ordinaryBudget (fun c pc lc p hp dv => by
      have pV := (mem_sdiff.mp hp).1
      obtain ⟨edge,unique⟩ := child c pc lc p pV dv
      refine ⟨edge.imp_left (fun cV => mem_sdiff.mpr ⟨cV,fun cD => unused c cD p pV dv⟩), ?_⟩
      exact fun r hr => unique r (mem_sdiff.mp hr).1) (fun p hp outside => by
        apply heads p hp
        intro tV
        have nz := (prime _ tV).ne_zero
        have dv := Nat.dvd_of_mem_primeFactors (mem_filter.mp (top_mem nz)).1
        exact outside (mem_sdiff.mpr ⟨tV,fun tD => unused _ tD p (mem_sdiff.mp hp).1 dv⟩))
  have npos : (0:ℚ)<N := by exact_mod_cast (by omega : 0<N)
  have marks : (∏p∈D,(1+1/(p:ℚ))) ≤ (((N:ℚ)+1)/N)^D.card := by
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => by positivity)
    intro p hp
    have inv := one_div_le_one_div_of_le npos (by exact_mod_cast ge p (sub hp) : (N:ℚ)≤p)
    calc 1 + 1/(p:ℚ) ≤ 1 + 1/(N:ℚ) := by linarith
      _ = ((N:ℚ)+1)/N := by field_simp
  rw [← prod_sdiff sub (f:=fun p : ℕ => 1+1/(p:ℚ)), mul_comm _ (∏p∈D,(1+1/(p:ℚ)))]
  exact mul_le_mul marks rest (prod_nonneg fun _ _ => by positivity) (by positivity)

def reserve (j : ℕ) : List ℕ → ℕ
  | [] => j
  | _::_ => 0

def markCount : List ℕ → ℕ
  | [] => 1
  | _::_ => 0

def under (reject : ℕ → Bool) (H j : ℕ) (X Z : List ℕ) (N : ℕ) : Bool :=
  let F := free X Z
  let k := rem X - reserve j Z
  let m := markCount Z
  let rows := RootFloor.table reject N (16*N) 7 F k
  let lo r := RootFloor.lookup (16*N) r rows
  decide (128*(H+1)*num X*tailNumer (F.map lo) (lo 3) (lo 0) k*(N+1)^m <
    243*H*X.prod*tailDenom (F.map lo) (lo 3) (lo 0) k*N^m)

theorem ordinaryLedger {H d : ℕ} {Q : Finset ℕ} (res : Family.Support H Q {d})
    (r : ℕ) (pr : r.Prime) (five : 5 ≤ r) :
    (∑ q ∈ Q, (q+1).factorization r) ≤ if r ∈ Q then 1 else 0 := by
  apply (res.ledger r pr five).trans
  by_cases hq : r ∈ Q <;> by_cases hd : r=d <;> simp [hq,hd]

private theorem available {d N : ℕ} {X Z : List ℕ} (pz : Prefix {d} Z N)
    {r : ℕ} (hr : r ∈ avail X) (nd : r ∉ ({d}:Finset ℕ)) : r ∈ free X Z := by
  have nz : r ∉ Z := fun h => nd ((pz.2 r).mp h).1
  simp [free,hr,nz]

theorem chargeData {Q : Finset ℕ} {H d j N : ℕ} {X Z : List ℕ}
    (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (px : Prefix Q X N) (pz : Prefix {d} Z N) :
    let V := Q \ X.toFinset
    let S := ({d} : Finset ℕ) \ X.toFinset
    S.card = markCount Z ∧ reserve j Z ≤ rem X ∧
      (∑ p ∈ V \ {d}, (p+1).factorization 3) ≤ rem X - reserve j Z := by
  classical
  dsimp only
  have memd : d ∈ Q := res.marked (mem_singleton_self d)
  have sub : X.toFinset ⊆ Q := fun p hp => ((px.2 p).mp (List.mem_toFinset.mp hp)).1
  have total := MarkedWeights.suffix_le px.1 sub res.ternary
  change (∑ p ∈ Q \ X.toFinset, (p+1).factorization 3) ≤ rem X at total
  have iffX : d ∈ X.toFinset ↔ d ∈ Z := by simp [px.2,pz.2,memd]
  cases Z with
  | nil =>
    have out : d ∉ X.toFinset := fun h => List.not_mem_nil (iffX.mp h)
    have sv : ({d} : Finset ℕ) ⊆ Q \ X.toFinset := by
      simpa only [singleton_subset_iff] using mem_sdiff.mpr ⟨memd,out⟩
    have part := Finset.sum_sdiff sv (f := fun p : ℕ => (p+1).factorization 3)
    simp only [sum_singleton,cd] at part
    have eq : ({d}:Finset ℕ) \ X.toFinset = {d} := by ext r; by_cases hr : r=d <;> simp_all
    rw [eq,card_singleton]
    exact ⟨rfl,by change j ≤ rem X; omega,by change _ ≤ rem X-j; omega⟩
  | cons z zs =>
    have zmem := ((pz.2 z).mp (by simp)).1
    have eqz : z=d := Finset.mem_singleton.mp zmem
    have dx : d ∈ X.toFinset := iffX.mpr (by simp [eqz])
    have ee : ({d}:Finset ℕ) \ X.toFinset = ∅ :=
      sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr dx)
    have subV : (Q \ X.toFinset) \ {d} ⊆ Q \ X.toFinset := sdiff_subset
    refine ⟨by simp [ee,markCount],Nat.zero_le _,?_⟩
    simpa only [reserve,Nat.sub_zero] using
      (sum_le_sum_of_subset_of_nonneg subV (f:=fun p:ℕ => (p+1).factorization 3) (by simp)).trans total

theorem under_false {H d j : ℕ} {Q : Finset ℕ} {reject : ℕ → Bool}
    (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (accepted : ∀ p ∈ Q, reject p = false)
    {X Z : List ℕ} {N : ℕ} (n4 : 4 ≤ N) (px : Prefix Q X N) (pz : Prefix {d} Z N) :
    under reject H j X Z N = false := by
  classical
  let V := Q \ X.toFinset
  let S := ({d}:Finset ℕ) \ X.toFinset
  let F := free X Z
  let k := rem X-reserve j Z
  let lo t := RootFloor.lookup (16*N) t (RootFloor.table reject N (16*N) 7 F k)
  have prime (q : ℕ) (hq : q ∈ Q) := (res.allowed q hq).1
  have sub : X.toFinset ⊆ Q := fun r h => ((px.2 r).mp (List.mem_toFinset.mp h)).1
  have sv : S ⊆ V := fun r h => mem_sdiff.mpr ⟨res.marked (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  obtain ⟨sc,_,ordinary⟩ := chargeData res cd px pz
  have diff : V \ S = V \ {d} := by ext p; simp only [V,S,mem_sdiff]; tauto
  have budget : (∑ p ∈ V \ S, (p+1).factorization 3) ≤ k := diff ▸ ordinary
  have lower (p : ℕ) (hp : p ∈ V) : N ≤ p := by
    by_contra! lt
    obtain ⟨hq,hx⟩ := mem_sdiff.mp hp
    exact hx (List.mem_toFinset.mpr ((px.2 p).mpr ⟨hq,lt⟩))
  have floor4 (r : ℕ) : 4 ≤ lo r := n4.trans (RootFloor.floor_lo F (by omega))
  have htail := weighted_tail V S F.toFinset N k lo n4
    (fun r _ => (show 2≤4 by decide).trans (floor4 r)) ((show 2≤4 by decide).trans (floor4 3)) (floor4 0)
    (fun q h => prime q (mem_sdiff.mp h).1) lower budget (fun c pc five p hp dv => by
      obtain ⟨edge,uniq⟩ := ledger_frontier_child sub (ordinaryLedger res) pc five hp dv
      refine ⟨edge.imp_right (fun hav => List.mem_toFinset.mpr (available pz (List.mem_toFinset.mp hav) ?_)),uniq⟩
      exact fun dc => res.unused c dc p (mem_sdiff.mp hp).1 dv)
    sv (fun r hr p hp => res.unused r (mem_sdiff.mp hr).1 p (mem_sdiff.mp hp).1)
    (fun p hp ht => by
      rw [diff] at hp
      exact MarkedShape.floor prime n4 px (ordinaryLedger res) res.unused (fun _ => available pz)
        ordinary hp (accepted p (mem_sdiff.mp (mem_sdiff.mp hp).1).1) (fun h => ht (mem_sdiff.mp h).1))
  change S.card = markCount Z at sc
  rw [sc] at htail
  have nd : F.Nodup := (avail_nodup px.1).filter _
  exact decide_eq_false (MarkedArithmetic.deficit_false prime px F nd lo floor4 n4 res.lower htail)

end Search243.OneLock

end

section

/- Conservative jumps and complete case splits for a single prime of fixed ternary charge. -/

namespace Search243.OneLock
open Finset LockCheck

def ordinary (j : ℕ) (X Z : List ℕ) (p : ℕ) : Bool :=
  decide (valCost p ≤ rem X - reserve j Z)

def marked (j : ℕ) (Z : List ℕ) (p : ℕ) : Bool :=
  Z.isEmpty && (valCost p == j)

def next (reject : ℕ → Bool) (j : ℕ) (X Z : List ℕ) (N : ℕ) : ℕ :=
  firstAllowed (fun p => reject p || !(ordinary j X Z p || marked j Z p))
    N (2*N-1) (raw N (rem X) (free X Z))

theorem valCost_eq {Q : Finset ℕ} {H d p : ℕ} (res : Family.Support H Q {d}) (hp : p ∈ Q) :
    valCost p = (p+1).factorization 3 := by
  have e := MarkedWeights.prefix_sum (X:=[p]) (by simp) (Q:=Q) (by simpa using hp) res.ternary
  change MarkedWeights.valCost4 p = _
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
    List.toFinset_cons,List.toFinset_nil,insert_empty_eq,sum_singleton] using e

theorem mark_ok {Q : Finset ℕ} {H d j N : ℕ} {Z : List ℕ} (res : Family.Support H Q {d})
    (cost : (d+1).factorization 3 = j) (pz : Prefix {d} Z N) (nd : N ≤ d) :
    marked j Z d = true := by
  have cv := valCost_eq res (res.marked (mem_singleton_self d))
  cases Z with
  | nil => simp [marked,cv,cost]
  | cons r rs =>
    have hh := (pz.2 r).mp (by simp)
    have er := mem_singleton.mp hh.1
    omega

theorem ordinary_ok {Q : Finset ℕ} {H d j p N : ℕ} {X Z : List ℕ}
    (res : Family.Support H Q {d}) (cost : (d+1).factorization 3 = j)
    (px : Prefix Q X N) (pz : Prefix {d} Z N) (pq : p ∈ Q)
    (np : N ≤ p) (pd : p ≠ d) : ordinary j X Z p = true := by
  have outside : p ∉ X.toFinset := fun hx => np.not_gt ((px.2 _).mp (List.mem_toFinset.mp hx)).2
  have ps : p ∈ (Q \ X.toFinset) \ ({d}:Finset ℕ) :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨pq,outside⟩, by simpa using pd⟩
  have h := (Finset.single_le_sum (f:=fun r:ℕ => (r+1).factorization 3)
    (fun _ _ => Nat.zero_le _) ps).trans (chargeData res cost px pz).2.2
  simpa [ordinary,valCost_eq res pq] using h

theorem next_prefix {Q : Finset ℕ} {H d j N : ℕ} {X Z : List ℕ} {reject : ℕ → Bool}
    (res : Family.Support H Q {d}) (cost : (d+1).factorization 3 = j)
    (accepted : ∀ p∈Q,reject p=false) (n4 : 4≤N) (px : Prefix Q X N) (pz : Prefix {d} Z N) :
    N ≤ next reject j X Z N ∧ Prefix Q X (next reject j X Z N) := by
  classical
  let discard := fun p => reject p || !(ordinary j X Z p || marked j Z p)
  have bb := firstAllowed_bounds discard (N:=N) (stop:=2*N-1) (by omega) (raw N (rem X) (free X Z))
  change N ≤ next reject j X Z N ∧ next reject j X Z N ≤ 2*N-1 at bb
  refine ⟨bb.1,px.1,?_⟩
  intro p
  rw [px.2]
  constructor
  · exact fun ⟨pq,lo⟩ => ⟨pq,lo.trans_le bb.1⟩
  rintro ⟨pq,lt⟩
  refine ⟨pq,?_⟩
  by_contra! np
  have hit := (Family.model_of_support res accepted).scan X Z N n4 px pz p pq np (lt.trans_le bb.2)
  have eligible : discard p = false := by
    by_cases pd : p=d
    · subst p
      simp [discard,accepted d pq,mark_ok res cost pz np]
    · simp [discard,accepted p pq,ordinary_ok res cost px pz pq np pd]
  exact lt.not_ge (firstAllowed_le hit np eligible)

/-- Every representation of a search state may implement the same four tests and
three transitions. The semantic proof need not store lists in the evaluator. -/
structure Ops (A : Type) where
  dead : A → Bool
  floor : A → ℕ → ℕ
  cut : A → ℕ → Bool
  jump : A → ℕ → ℕ
  ordinary : A → ℕ → Bool
  mark : A → ℕ → Bool
  take : A → ℕ → Bool → A

def run {A : Type} (ops : Ops A) : ℕ → A → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, s, n =>
    if ops.dead s then true else
    let L := ops.floor s n
    if ops.cut s L then true else
    let M := ops.jump s L
    if L<M then run ops fuel s M else
    (!ops.mark s L || run ops fuel (ops.take s L true) (L+1)) &&
      ((!ops.ordinary s L || run ops fuel (ops.take s L false) (L+1)) &&
        run ops fuel s (L+1))

structure Valid {A : Type} (ops : Ops A) (d : ℕ) (Q : Finset ℕ) (holds : A → ℕ → Prop) : Prop where
  dead : ∀ s n, holds s n → ops.dead s = false
  floor : ∀ s n, holds s n → holds s (ops.floor s n)
  cut : ∀ s n, holds s n → ops.cut s n = false
  jump : ∀ s n, holds s n → holds s (ops.jump s n)
  marked : ∀ s n, holds s n → n=d → ops.mark s n=true ∧ holds (ops.take s n true) (n+1)
  ordinary : ∀ s n, holds s n → n≠d → n∈Q → ops.ordinary s n=true ∧ holds (ops.take s n false) (n+1)
  absent : ∀ s n, holds s n → n∉Q → holds s (n+1)

theorem run_sound {A : Type} {ops : Ops A} {d : ℕ} {Q : Finset ℕ} {holds : A → ℕ → Prop}
    (rules : Valid ops d Q holds) (fuel : ℕ) (s : A) (n : ℕ)
    (h : holds s n) (check : run ops fuel s n = true) : False := by
  induction fuel generalizing s n with
  | zero => simp [run] at check
  | succ f ih =>
    let L := ops.floor s n
    have hl := rules.floor s n h
    simp only [run,rules.dead s n h,rules.cut s _ hl,Bool.false_eq_true,if_false] at check
    split at check
    · exact ih _ _ (rules.jump _ _ hl) check
    · obtain ⟨locked,ord,excluded⟩ := (show _ ∧ _ ∧ _ by simpa only [Bool.and_eq_true] using check)
      by_cases eq : L=d
      · obtain ⟨v,w⟩ := rules.marked s L hl eq
        dsimp only [L] at v
        exact ih _ _ w (by simpa [v] using locked)
      by_cases mem : L∈Q
      · obtain ⟨v,w⟩ := rules.ordinary s L hl eq mem
        dsimp only [L] at v
        exact ih _ _ w (by simpa [v] using ord)
      · exact ih _ _ (rules.absent _ _ hl mem) excluded

end Search243.OneLock

end

section

/- An interface between a compressed search state and the prime-set and marked-set prefixes. -/

namespace Search243.OneLock
open Finset LockCheck

def baseOps (reject : ℕ → Bool) (H j : ℕ) : Ops (List ℕ × List ℕ) where
  dead := fun ⟨X,Z⟩ => decide (243*X.prod ≤ 128*num X ∨ rem X < reserve j Z)
  floor := fun ⟨X,_⟩ N => metricFloor X N
  cut := fun ⟨X,Z⟩ N => under reject H j X Z N
  jump := fun ⟨X,Z⟩ N => next reject j X Z N
  ordinary := fun ⟨X,Z⟩ p => OneLock.ordinary j X Z p
  mark := fun ⟨_,Z⟩ p => OneLock.marked j Z p
  take := fun ⟨X,Z⟩ p b => (p::X, if b then p::Z else Z)

structure Agrees {A : Type} (ops : Ops A) (pack : List ℕ → List ℕ → A)
    (reject : ℕ → Bool) (H j : ℕ) : Prop where
  dead : ∀ X Z, ops.dead (pack X Z) = (baseOps reject H j).dead (X,Z)
  floor : ∀ X Z N, ops.floor (pack X Z) N = metricFloor X N
  cut : ∀ X Z N, 4 ≤ N → (∀ p ∈ X, p.Prime ∧ 3 < p) →
    X.Pairwise (· > ·) → ops.cut (pack X Z) N = true → under reject H j X Z N = true
  jump : ∀ X Z N, 4 ≤ N → (∀ p ∈ X, p.Prime ∧ 3 < p) →
    X.Pairwise (· > ·) → N ≤ ops.jump (pack X Z) N ∧ ops.jump (pack X Z) N ≤ next reject j X Z N
  ordinary : ∀ X Z p, ops.ordinary (pack X Z) p = OneLock.ordinary j X Z p
  mark : ∀ X Z p, ops.mark (pack X Z) p = OneLock.marked j Z p
  take : ∀ {Q D : Finset ℕ} X Z p b, (∀ q∈Q,q.Prime) → 4 ≤ p →
    Prefix Q X p → Prefix D Z p → p∈Q →
    ops.take (pack X Z) p b = pack (p::X) (if b then p::Z else Z)

theorem base_agrees (reject : ℕ → Bool) (H j : ℕ) :
    Agrees (baseOps reject H j) (fun X Z => (X,Z)) reject H j := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ _ h => h,?_,
    fun _ _ _ => rfl,fun _ _ _ => rfl,fun {_ _} _ _ _ _ _ _ _ _ _ => rfl⟩
  intro X Z N n4 _ _
  exact ⟨(firstAllowed_bounds _ (show N ≤ 2*N-1 by omega) _).1,le_rfl⟩

def Represents {A : Type} (pack : List ℕ → List ℕ → A) (Q : Finset ℕ) (d : ℕ)
    (s : A) (N : ℕ) : Prop :=
  4 ≤ N ∧ ∃ X Z, s = pack X Z ∧ Prefix Q X N ∧ Prefix {d} Z N ∧ X.Pairwise (· > ·)

theorem validOfAgrees {A : Type} {ops : Ops A} {pack} {Q : Finset ℕ} {H d j : ℕ}
    {reject : ℕ → Bool} (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (accepted : ∀ p∈Q,reject p=false) (agreement : Agrees ops pack reject H j) :
    Valid ops d Q (Represents pack Q d) := by
  let model := Family.model_of_support res accepted
  have allowed {X N} (px : Prefix Q X N) (p) (hp : p∈X) :
      p.Prime ∧ 3<p := ⟨(res.allowed p ((px.2 p).mp hp).1).1,(res.allowed p ((px.2 p).mp hp).1).2.1⟩
  have prime (p) (hp : p∈Q) := (res.allowed p hp).1
  constructor
  · rintro _ N ⟨_,X,Z,rfl,px,pz,_⟩
    rw [agreement.dead]
    change decide (_ ∨ _) = false
    have exc := model.excess _ _ px
    have budget := (chargeData res cd px pz).2.1
    exact decide_eq_false (by omega)
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩
    rw [agreement.floor]
    have le : N ≤ metricFloor X N := Nat.le_max_left ..
    have xp := model.metric X N px
    exact ⟨n4.trans le,X,Z,rfl,xp,advance_sub res.marked le px pz xp,sorted⟩
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩
    apply Bool.eq_false_iff.mpr
    intro ok
    have h := agreement.cut X Z N n4 (allowed px) sorted ok
    rw [under_false res cd accepted n4 px pz] at h
    contradiction
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩
    obtain ⟨le,up⟩ := agreement.jump X Z N n4 (allowed px) sorted
    obtain ⟨_,big⟩ := next_prefix res cd accepted n4 px pz
    have xp : Prefix Q X (ops.jump (pack X Z) N) := by
      refine ⟨px.1,fun p => ?_⟩
      constructor
      · exact fun hp => ⟨((px.2 _).mp hp).1,((px.2 _).mp hp).2.trans_le le⟩
      · exact fun ⟨hp,lt⟩ => (big.2 p).mpr ⟨hp,lt.trans_le up⟩
    exact ⟨n4.trans le,X,Z,rfl,xp,advance_sub res.marked le px pz xp,sorted⟩
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩ eq
    subst N
    have dQ : d∈Q := res.marked (mem_singleton_self d)
    refine ⟨(agreement.mark ..).trans (mark_ok res cd pz le_rfl),by omega,d::X,d::Z,?_,
      prefix_include px dQ,prefix_include pz (mem_singleton_self d),?_⟩
    · exact agreement.take X Z d true prime n4 px pz dQ
    · exact List.pairwise_cons.mpr ⟨fun p hp => ((px.2 _).mp hp).2,sorted⟩
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩ nd nq
    have dm : N ∉ ({d}:Finset ℕ) := by simpa using nd
    refine ⟨(agreement.ordinary ..).trans (ordinary_ok res cd px pz nq le_rfl nd),
      by omega,N::X,Z,?_,prefix_include px nq,prefix_exclude pz dm,?_⟩
    · exact agreement.take X Z N false prime n4 px pz nq
    · exact List.pairwise_cons.mpr ⟨fun p hp => ((px.2 _).mp hp).2,sorted⟩
  · rintro _ N ⟨n4,X,Z,rfl,px,pz,sorted⟩ nq
    exact ⟨by omega,X,Z,rfl,prefix_exclude px nq,prefix_exclude pz (fun md => nq (res.marked md)),sorted⟩

theorem closeRoot {A : Type} {ops : Ops A} {pack} {H d j : ℕ} {Q : Finset ℕ}
    {reject : ℕ → Bool} (agreement : Agrees ops pack reject H j)
    (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (accepted : ∀ p∈Q,reject p=false) (fuel : ℕ) (ok : run ops fuel (pack [] []) 5 = true) : False := by
  have init (S : Finset ℕ) (sub : S⊆Q) : Prefix S [] 5 := by
    refine ⟨List.nodup_nil,fun p => ?_⟩
    simp only [List.not_mem_nil,false_iff,not_and]
    intro ps lt
    have pr := res.allowed p (sub ps)
    have ne : p≠4 := fun hp => (by decide : ¬Nat.Prime 4) (hp ▸ pr.1)
    omega
  exact run_sound (validOfAgrees res cd accepted agreement) fuel _ 5
    ⟨by decide,[],[],rfl,init Q (fun _ h => h),init {d} res.marked,List.Pairwise.nil⟩ ok

end Search243.OneLock

end

section

/- An untrusted compact search tape. The cursor may use any encoding and
may omit bits when an inexpensive rule already predicts the next instruction. -/

namespace Search243.OneLock

inductive Step where
  | upper | advance | split

def branches {A : Type} (ops : Ops A) (call : A → ℕ → ℕ → ℕ) (s : A) (N i : ℕ) : ℕ :=
  let a := if ops.mark s N then call (ops.take s N true) (N+1) i else i
  if a=0 then 0 else
  let b := if ops.ordinary s N then call (ops.take s N false) (N+1) a else a
  if b=0 then 0 else call s (N+1) b

def tape {A : Type} (ops : Ops A) (select : A → ℕ → ℕ → Step × ℕ) :
    ℕ → A → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | f+1, s, n, i =>
    let L := ops.floor s n
    let (step,k) := select s L i
    match step with
    | .upper => if ops.dead s || ops.cut s L then k else 0
    | .advance =>
      let M := ops.jump s L
      if L<M then tape ops select f s M k else branches ops (tape ops select f) s L k
    | .split => branches ops (tape ops select f) s L k

private theorem branches_sound {A : Type} {ops : Ops A} {d : ℕ} {Q : Finset ℕ}
    {holds : A → ℕ → Prop} (rules : Valid ops d Q holds)
    {call : A → ℕ → ℕ → ℕ} (ih : ∀ s n i, holds s n → call s n i ≠ 0 → False)
    (s : A) (n i : ℕ) (h : holds s n) (ok : branches ops call s n i ≠ 0) : False := by
  let a := if ops.mark s n then call (ops.take s n true) (n+1) i else i
  let b := if ops.ordinary s n then call (ops.take s n false) (n+1) a else a
  change (if a=0 then 0 else if b=0 then 0 else call s (n+1) b) ≠ 0 at ok
  by_cases az : a=0
  · exact ok (if_pos az)
  rw [if_neg az] at ok
  by_cases bz : b=0
  · exact ok (if_pos bz)
  rw [if_neg bz] at ok
  by_cases pd : n=d
  · obtain ⟨test,hp⟩ := rules.marked s n h pd
    exact ih _ _ _ hp (by simpa [a,test] using az)
  by_cases pq : n∈Q
  · obtain ⟨test,hp⟩ := rules.ordinary s n h pd pq
    exact ih _ _ _ hp (by simpa [b,test] using bz)
  · exact ih _ _ _ (rules.absent s n h pq) ok

theorem tape_sound {A : Type} {ops : Ops A} {d : ℕ} {Q : Finset ℕ}
    {holds : A → ℕ → Prop} (rules : Valid ops d Q holds) (select : A → ℕ → ℕ → Step × ℕ)
    (fuel : ℕ) (s : A) (n i : ℕ) (h : holds s n)
    (ok : tape ops select fuel s n i ≠ 0) : False := by
  induction fuel generalizing s n i with
  | zero => exact ok rfl
  | succ f ih =>
    let L := ops.floor s n
    have hl := rules.floor s n h
    generalize hz : select s L i = z
    rcases z with ⟨step,k⟩
    simp only [tape, ← show L = ops.floor s n from rfl,hz] at ok
    cases step with
    | upper =>
      simp [rules.dead s n h,rules.cut s L hl] at ok
    | advance =>
      by_cases more : L < ops.jump s L
      · exact ih _ _ _ (rules.jump s L hl) (by simpa only [more,if_true] using ok)
      · exact branches_sound rules ih _ _ _ hl (by simpa only [more,if_false] using ok)
    | split => exact branches_sound rules ih _ _ _ hl ok

end Search243.OneLock

end

section

/- Cached prefix arithmetic and free labels for a search with one reserved prime. -/

namespace Search243.OneCache
open Finset

structure State where
  num : ℕ
  den : ℕ
  free : List ℕ
  remaining : ℕ
  pending : Bool
  deriving DecidableEq, Repr

def fromPrefix (X Z : List ℕ) : State :=
  ⟨128*num X,243*X.prod,LockCheck.free X Z,LockCheck.rem X,Z.isEmpty⟩

def insert (s : State) (p : ℕ) (marked : Bool) : State :=
  let free := s.free.filter (fun r => (p+1)%r != 0)
  ⟨(p+1)*s.num,p*s.den,if marked then free else p::free,
   s.remaining-LockCheck.valCost p,if marked then false else s.pending⟩

def metric (s : State) (N : ℕ) : ℕ := max N (s.num/(s.den-s.num)+1)

def excess (s : State) : Bool := decide (s.den ≤ s.num)

def reservedCost (s : State) (j : ℕ) : ℕ := if s.pending then j else 0

def depleted (s : State) (j : ℕ) : Bool := decide (s.remaining < reservedCost s j)

def under (reject : ℕ → Bool) (H j : ℕ) (s : State) (N : ℕ) : Bool :=
  let k := s.remaining-reservedCost s j
  let m := if s.pending then 1 else 0
  let rows := RootFloor.table reject N (16*N) 7 s.free k
  let lo r := RootFloor.lookup (16*N) r rows
  decide (s.num*(H+1)*tailNumer (s.free.map lo) (lo 3) (lo 0) k*(N+1)^m <
    s.den*H*tailDenom (s.free.map lo) (lo 3) (lo 0) k*N^m)

theorem metric_eq (X Z : List ℕ) (N : ℕ) : metric (fromPrefix X Z) N = metricFloor X N := rfl

theorem excess_eq (X Z : List ℕ) : excess (fromPrefix X Z) = decide (243*X.prod ≤ 128*num X) := rfl

theorem reservedCost_eq (X Z : List ℕ) (j : ℕ) :
    reservedCost (fromPrefix X Z) j = OneLock.reserve j Z := by cases Z <;> rfl

theorem depleted_eq (X Z : List ℕ) (j : ℕ) :
    depleted (fromPrefix X Z) j = decide (LockCheck.rem X < OneLock.reserve j Z) := by
  cases Z <;> rfl

theorem under_eq (reject : ℕ → Bool) (H j : ℕ) (X Z : List ℕ) (N : ℕ) :
    under reject H j (fromPrefix X Z) N = OneLock.under reject H j X Z N := by
  cases Z <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [under,OneLock.under,fromPrefix,reservedCost,OneLock.reserve,OneLock.markCount,
      List.isEmpty_nil,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] <;>
    rw [Nat.mul_right_comm 128 (num X) (H+1), Nat.mul_right_comm 243 X.prod H] <;>
    exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩

private theorem avail_insert {Q : Finset ℕ} {X : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (hp : p ∈ Q) :
    avail (p::X) = p :: (avail X).filter (fun r => (p+1)%r != 0) := by
  have po := (prime p hp).odd_of_ne_two (by omega)
  have earlier : X.all (fun q => (q+1)%p != 0) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    have ⟨qQ,lt⟩ := (px.2 q).mp hq
    have notPrev : q ≠ p-1 := by
      by_cases h2 : q=2
      · omega
      obtain ⟨a,ha⟩ := (prime q qQ).odd_of_ne_two h2
      obtain ⟨b,hb⟩ := po
      omega
    rw [Nat.mod_eq_of_lt (show q+1<p by omega)]
    simp
  have one : (p+1)%p=1 := by rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  simp [avail,List.all_cons,earlier,one,List.filter_filter]

private theorem marked_free {Q : Finset ℕ} {X Z : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (hp : p ∈ Q) :
    LockCheck.free (p::X) (p::Z) = (LockCheck.free X Z).filter (fun r => (p+1)%r != 0) := by
  let keep := fun r : ℕ => (p+1)%r != 0
  calc
    LockCheck.free (p::X) (p::Z) = ((avail X).filter keep).filter (fun r => !(p::Z).contains r) := by
      simp [LockCheck.free,avail_insert prime p4 px hp,keep]
    _ = ((avail X).filter keep).filter (fun r => !Z.contains r) := by
      apply List.filter_congr
      intro r hr
      have rx : r ∈ X := (List.mem_filter.mp (List.mem_filter.mp hr).1).1
      have ne : r ≠ p := ne_of_lt ((px.2 r).mp rx).2
      simp [ne]
    _ = _ := by simp [LockCheck.free,keep,List.filter_filter,Bool.and_comm]

private theorem ordinary_free {Q : Finset ℕ} {X Z : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (hp : p ∈ Q) (no : p ∉ Z) :
    LockCheck.free (p::X) Z = p :: (LockCheck.free X Z).filter (fun r => (p+1)%r != 0) := by
  simp [LockCheck.free,avail_insert prime p4 px hp,no,List.filter_filter,Bool.and_comm]

private theorem rem_insert (X : List ℕ) (p : ℕ) :
    LockCheck.rem (p::X) = LockCheck.rem X-LockCheck.valCost p := by
  simp only [LockCheck.rem,List.map_cons,List.sum_cons]
  omega

theorem insert_marked {Q : Finset ℕ} {X Z : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (hp : p ∈ Q) :
    insert (fromPrefix X Z) p true = fromPrefix (p::X) (p::Z) := by
  simp only [insert,fromPrefix,marked_free prime p4 px hp,rem_insert,num,List.map_cons,
    List.prod_cons,List.isEmpty_cons,if_true]
  congr 1 <;> ac_rfl

theorem insert_ordinary {Q D : Finset ℕ} {X Z : List ℕ} {p : ℕ}
    (prime : ∀ q∈Q, q.Prime) (p4 : 4 ≤ p) (px : Prefix Q X p) (pz : Prefix D Z p) (hp : p ∈ Q) :
    insert (fromPrefix X Z) p false = fromPrefix (p::X) Z := by
  have no : p ∉ Z := fun h => (Nat.lt_irrefl p) ((pz.2 p).mp h).2
  simp only [insert,fromPrefix,ordinary_free prime p4 px hp no,rem_insert,num,List.map_cons,
    List.prod_cons,Bool.false_eq_true,↓reduceIte]
  congr 1 <;> ac_rfl

end Search243.OneCache

end

section

/- Evaluate the first doubling above the bound with a quotient and one binary shift. -/

namespace Search243

def fastDouble (N b : ℕ) : ℕ :=
  if N < b then b else b <<< ((N / b).log2 + 1)

theorem firstDouble_fast (N b : ℕ) :
    firstDouble (N+1) (2*N).log2 b = fastDouble N b := by
  by_cases hb : N < b
  · rw [fastDouble, if_pos hb]
    cases (2*N).log2 <;> simp [firstDouble, show N+1 ≤ b by omega]
  rw [fastDouble, if_neg hb, Nat.shiftLeft_eq, Nat.mul_comm b]
  by_cases b0 : b = 0
  · subst b
    have zero (f : ℕ) : firstDouble (N+1) f 0 = 0 := by
      induction f with
      | zero => rfl
      | succ f ih => simpa [firstDouble] using ih
    simp [zero]
  have bp : 0 < b := Nat.pos_of_ne_zero b0
  have bn : b ≤ N := Nat.le_of_not_gt hb
  have n0 : N ≠ 0 := by omega
  have dv : 0 < N / b := Nat.div_pos bn bp
  have bound := Nat.log2_self_le dv.ne'
  have lower : 2^(N/b).log2 * b ≤ N := (Nat.le_div_iff_mul_le bp).mp bound
  have upper : N < 2^((N/b).log2+1)*b := (Nat.div_lt_iff_lt_mul bp).mp Nat.lt_log2_self
  apply firstDouble_eq
  · rw [Nat.log2_two_mul n0]
    exact Nat.add_le_add_right ((Nat.le_log2 n0).mpr (bound.trans (Nat.div_le_self _ _))) 1
  · omega
  · calc
      2 ^ ((N/b).log2 + 1) * b = 2 * (2 ^ (N/b).log2 * b) := by rw [pow_succ]; ac_rfl
      _ < 2 * (N + 1) := by omega

def fastRaw (N k : ℕ) (O : List ℕ) : List ℕ :=
  (products N O).flatMap fun z => (List.range (k+1)).map fun j =>
    fastDouble N (2*(3^j*z)) - 1

theorem raw_eq_fastRaw (N k : ℕ) (O : List ℕ) : raw N k O = fastRaw N k O := by
  simp only [raw, fastRaw, firstDouble_fast]

theorem fastRaw_eq {N : ℕ} (_hN : 4 ≤ N) (k : ℕ) (O : List ℕ) : fastRaw N k O = raw N k O :=
  (raw_eq_fastRaw N k O).symm

end Search243

end

section

/- Carry the prefix products, remaining factors and ternary budget through the search.
The correctness proof identifies the carried values with the original scan rules. -/

namespace Search243

structure Cache where
  avail : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ

def cacheFrom (X : List ℕ) : Cache := ⟨avail X, budget X, 128*num X, 243*X.prod⟩

def cacheInsert (s : Cache) (p : ℕ) : Cache :=
  ⟨p :: s.avail.filter (fun q => (p+1)%q != 0), s.budget - cost (p+1),
   (p+1)*s.num, p*s.den⟩

theorem avail_prefix_cons {Q : Finset ℕ} (R : Rules Q) {X : List ℕ} {N : ℕ}
    (hN : 4 ≤ N) (h : Prefix Q X N) (hn : N ∈ Q) :
    avail (N::X) = N :: (avail X).filter (fun q => (N+1)%q != 0) := by
  have hodd := (R.prime N hn).odd_of_ne_two (by omega)
  have all : X.all (fun p => (p+1)%N != 0) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have ⟨hq,lt⟩ := (h.2 p).mp hp
    have hne : p ≠ N-1 := by
      have pn := R.prime p hq
      by_cases hp2 : p = 2
      · omega
      obtain ⟨u,hu⟩ := pn.odd_of_ne_two hp2
      obtain ⟨v,hv⟩ := hodd
      omega
    rw [Nat.mod_eq_of_lt (show p+1<N by omega)]
    simp
  have one : (N+1)%N = 1 := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  simp [avail, List.all_cons, all, one, List.filter_filter]

theorem cacheInsert_eq {Q : Finset ℕ} (R : Rules Q) {X : List ℕ} {N : ℕ}
    (hN : 4 ≤ N) (h : Prefix Q X N) (hn : N ∈ Q) :
    cacheInsert (cacheFrom X) N = cacheFrom (N::X) := by
  simp only [cacheInsert,cacheFrom,avail_prefix_cons R hN h hn,num,List.map_cons,List.prod_cons,
    budget,List.sum_cons]
  congr 1 <;> first | omega | ac_rfl

def upperTest (s : Cache) (N : ℕ) : Bool :=
  let m := s.avail.length+s.budget
  decide (s.num*(2^64+1)*(N+1)^(m+1) < s.den*2^64*(N-1)^m*(N-3))

set_option maxRecDepth 4000 in
theorem upperTest_eq (X : List ℕ) (N : ℕ) :
    upperTest (cacheFrom X) N = true ↔ goodUpper X N := by
  rw [upperTest, decide_eq_true_eq]
  unfold goodUpper
  change 128*num X*(2^64+1)*_ < 243*X.prod*2^64*_*(N-3) ↔ _
  rw [Nat.mul_right_comm 128, Nat.mul_right_comm 243]
  rfl

def cacheNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  firstAllowed reject N (2*N-1) (fastRaw N s.budget s.avail)

theorem cacheNext_eq (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) :
    cacheNext reject (cacheFrom X) N = nextAllowed reject X N := by
  simp only [cacheNext, nextAllowed, cacheFrom, raw_eq_fastRaw]

def cacheCheck (reject : ℕ → Bool) : ℕ → Cache → ℕ → Bool
  | 0, _, _ => false
  | f+1, s, N =>
    if s.den ≤ s.num then true else
    if upperTest s N then true else
    let M := cacheNext reject s N
    if 2*N-1 ≤ M then cacheCheck reject f s M else
    if N<M && upperTest s M then true else
    cacheCheck reject f (cacheInsert s M) (M+1) && cacheCheck reject f s (M+1)

theorem cachedSound {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) (fuel : ℕ) (X : List ℕ) (N : ℕ) (hN : 4 ≤ N)
    (h : Prefix Q X N) (checked : cacheCheck reject fuel (cacheFrom X) N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [cacheCheck] at checked
  | succ f ih =>
    have b := firstAllowed_bounds reject (N := N) (stop := 2*N-1) (by omega)
      (raw N (budget X) (avail X))
    change N ≤ nextAllowed reject X N ∧ nextAllowed reject X N ≤ 2*N-1 at b
    let M := nextAllowed reject X N
    have hp : Prefix Q X M := prefix_jump R hr hN h
    have hl : 4 ≤ M := hN.trans b.1
    simp only [cacheCheck,cacheNext_eq] at checked
    split at checked
    · rename_i hle
      exact (Nat.not_le.mpr (R.excess X N h)) hle
    split at checked
    · rename_i hu
      exact R.deficit X N hN h ((upperTest_eq X N).mp hu)
    split at checked
    · exact ih X M hl hp checked
    split at checked
    · rename_i hu
      have t : upperTest (cacheFrom X) M = true := by
        exact (show _ ∧ _ by simpa only [Bool.and_eq_true] using hu).2
      exact R.deficit X M hl hp ((upperTest_eq X M).mp t)
    · obtain ⟨yes,no⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using checked)
      by_cases hm : M ∈ Q
      · change cacheCheck reject f (cacheInsert (cacheFrom X) M) (M+1) = true at yes
        rw [cacheInsert_eq R hl hp hm] at yes
        exact ih (M::X) (M+1) (by omega) (prefix_include hp hm) yes
      · exact ih X (M+1) (by omega) (prefix_exclude hp hm) no

theorem closeCached {reject : ℕ → Bool} {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (checked : cacheCheck reject fuel (cacheFrom X) N = true) : NoPrefix reject X N :=
  fun _ R hr h => cachedSound R hr fuel X N hN h checked

end Search243

end

section

/- A common soundness theorem for a fast scanner and a sharper upper-bound test.
The context predicate can express additional information about the surviving support. -/

namespace Search243

def stateCheck (next floor : Cache → ℕ → ℕ) (upper : Cache → ℕ → Bool) :
    ℕ → Cache → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, s, N =>
    if s.den ≤ s.num then true else
    let L := floor s N
    if upper s L then true else
    let M := next s L
    if 2*L-1 ≤ M then stateCheck next floor upper fuel s M else
    if L<M && upper s M then true else
    stateCheck next floor upper fuel (cacheInsert s M) (M+1) &&
      stateCheck next floor upper fuel s (M+1)

theorem stateSound {Q : Finset ℕ} (R : Rules Q) {reject : ℕ → Bool}
    (hr : ∀ p ∈ Q, reject p = false) {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s N, next s N = cacheNext reject s N) {floor : Cache → ℕ → ℕ}
    (hfloor : ∀ X N, Prefix Q X N → N ≤ floor (cacheFrom X) N ∧ Prefix Q X (floor (cacheFrom X) N))
    {upper : Cache → ℕ → Bool}
    (hupper : ∀ X N, 4 ≤ N → Prefix Q X N → upper (cacheFrom X) N = true → False)
    (fuel : ℕ) (X : List ℕ) (N : ℕ) (hN : 4 ≤ N) (h : Prefix Q X N)
    (ok : stateCheck next floor upper fuel (cacheFrom X) N = true) : False := by
  induction fuel generalizing X N with
  | zero => simp [stateCheck] at ok
  | succ f ih =>
    let L := floor (cacheFrom X) N
    have ⟨nl, hL⟩ := hfloor X N h
    have l4 : 4 ≤ L := hN.trans nl
    have b := firstAllowed_bounds reject (N := L) (stop := 2*L-1) (by omega)
      (raw L (budget X) (avail X))
    change L ≤ nextAllowed reject X L ∧ nextAllowed reject X L ≤ 2*L-1 at b
    let M := nextAllowed reject X L
    have hp : Prefix Q X M := prefix_jump R hr l4 hL
    have hl : 4 ≤ M := l4.trans b.1
    simp only [stateCheck,hnxt,cacheNext_eq] at ok
    split at ok
    · rename_i hle
      exact (Nat.not_le.mpr (R.excess X N h)) hle
    split at ok
    · rename_i hu
      exact hupper X L l4 hL hu
    split at ok
    · exact ih X M hl hp ok
    split at ok
    · rename_i hu
      exact hupper X M hl hp (show _ ∧ _ by simpa only [Bool.and_eq_true] using hu).2
    · obtain ⟨yes,no⟩ := (show _ ∧ _ by simpa only [Bool.and_eq_true] using ok)
      by_cases hm : M ∈ Q
      · change stateCheck next floor upper f (cacheInsert (cacheFrom X) M) (M+1) = true at yes
        rw [cacheInsert_eq R hl hp hm] at yes
        exact ih (M::X) (M+1) (by omega) (prefix_include hp hm) yes
      · exact ih X (M+1) (by omega) (prefix_exclude hp hm) no

theorem closeStateCheck {reject : ℕ → Bool} {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s N, next s N = cacheNext reject s N) {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (ok : stateCheck next (fun _ n => n) upperTest fuel (cacheFrom X) N = true) :
    NoPrefix reject X N := by
  intro Q R hr h
  apply stateSound R hr hnxt (fun _ _ hx => ⟨le_rfl,hx⟩) _ fuel X N hN h ok
  intro xs n hn hx hu
  exact R.deficit xs n hn hx ((upperTest_eq xs n).mp hu)

end Search243

end

section

/- A decidable heterogeneous deficit rule for the residual prime ledger. -/

namespace Search243
open Finset OMA.HeteroTail

def heteroUpper (reject : ℕ → Bool) (N cap fuel : ℕ) (X : List ℕ) : Bool :=
  let rows := RootFloor.table reject N cap fuel (avail X) (budget X)
  floorDeficit X (fun t => RootFloor.lookup cap t rows)

theorem heteroDeficit {Q : Finset ℕ} {reject : ℕ → Bool} {N cap fuel : ℕ} {X : List ℕ}
    (pr : ∀ q ∈ Q, q.Prime) (ternary : (∑ p ∈ Q, (p+1).factorization 3) ≤ 3)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q then 1 else 0)
    (lower : (243/128 : ℚ)*((2^64:ℚ)/(2^64+1)) ≤ ∏ p ∈ Q, (((p:ℚ)+1)/p))
    (ok : ∀ p ∈ Q, reject p = false) (n4 : 4 ≤ N) (capLe : N ≤ cap) (pref : Prefix Q X N) :
    heteroUpper reject N cap fuel X = false := by
  classical
  let lo t := RootFloor.lookup cap t (RootFloor.table reject N cap fuel (avail X) (budget X))
  have lc t : 4 ≤ lo t := n4.trans (RootFloor.floor_lo (avail X) capLe)
  have sub : X.toFinset ⊆ Q := fun p hp => ((pref.2 p).mp (List.mem_toFinset.mp hp)).1
  have ge {p : ℕ} (hp : p ∈ Q \ X.toFinset) : N ≤ p := by
    obtain ⟨pq,px⟩ := mem_sdiff.mp hp
    by_contra! h
    exact px (List.mem_toFinset.mpr ((pref.2 p).mpr ⟨pq,h⟩))
  apply floorDeficit_false pr pref lo lc lower
  apply OMA.HeteroTail.bound (Q \ X.toFinset) (avail X).toFinset N (budget X) lo n4
    (fun r _ => (by omega : 2 ≤ 4).trans (lc r)) ((by omega : 2 ≤ 4).trans (lc 3)) (lc 0)
    (fun _ hp => pr _ (mem_sdiff.mp hp).1) (fun _ hp => ge hp) (prefix_budget_le pref.1 sub ternary)
    (fun _ pc lc _ hp dv => ledger_frontier_child sub ledger pc lc hp dv)
  intro p hp htop
  let F := ordinary p
  have ha : ∀ h : F.Nonempty, F.max' h ∈ (avail X).toFinset := by
    intro ne
    have ht : top p = F.max' ne := by simp [top,F,ne]
    obtain ⟨inF,lt⟩ := Finset.mem_filter.mp (Finset.max'_mem F ne)
    have c := (ledger_frontier_child sub ledger (Nat.prime_of_mem_primeFactors inF) lt hp
      (Nat.dvd_of_mem_primeFactors inF)).1
    exact c.resolve_left (ht ▸ htop)
  have floor := RootFloor.suffix_floor (cap:=cap) (fuel:=fuel) pr n4 pref hp
    (ok _ (mem_sdiff.mp hp).1) ternary ledger ha
  change lo (if h : F.Nonempty then F.max' h else if (p+1).factorization 3=0 then 0 else 3) ≤ p at floor
  by_cases ne : F.Nonempty
  · have ht : top p = F.max' ne := by simp [top,F,ne]
    have nz : F.max' ne ≠ 0 := by
      have hl : 5 ≤ F.max' ne := (mem_filter.mp (Finset.max'_mem F ne)).2
      omega
    simpa [ne,ht,nz] using floor
  · have ht : top p = 0 := by simp [top,F,ne]
    by_cases dv : 3 ∣ p+1
    · have pv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) dv
      simpa [ne,ht,dv,pv.ne'] using floor
    · have z := Nat.factorization_eq_zero_of_not_dvd dv
      simpa [ne,ht,dv,z] using floor

end Search243

end

section

/- Semantic interface for a cached checker using the label-dependent tail estimate. -/

namespace Search243

def cacheMetric (s : Cache) (N : ℕ) : ℕ := max N (s.num/(s.den-s.num)+1)

def cacheHetero (reject : ℕ → Bool) (s : Cache) (N : ℕ) : Bool :=
  let cap := 16*N
  let rows := RootFloor.table reject N cap 6 s.avail s.budget
  let lo := fun t => RootFloor.lookup cap t rows
  let values := s.avail.map lo
  decide (s.num*(2^64+1)*tailNumer values (lo 3) (lo 0) s.budget <
    s.den*2^64*tailDenom values (lo 3) (lo 0) s.budget)

theorem cacheHetero_eq (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) :
    cacheHetero reject (cacheFrom X) N = heteroUpper reject N (16*N) 6 X := by
  unfold cacheHetero heteroUpper floorDeficit
  apply Bool.eq_iff_iff.mpr
  change decide (_ < _) = true ↔ decide (_ < _) = true
  simp only [decide_eq_true_eq]
  change 128*num X*(2^64+1)*_ < 243*X.prod*2^64*_ ↔ _
  rw [Nat.mul_right_comm 128,Nat.mul_right_comm 243]
  rfl

def cacheTight (reject : ℕ → Bool) (s : Cache) (N : ℕ) : Bool :=
  upperTest s N || cacheHetero reject s N

def TightPrefix (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) →
    (∀ xs n, 4 ≤ n → Prefix Q xs n → heteroUpper reject n (16*n) 6 xs = false) →
    Prefix Q X N → False

theorem tightClose {reject : ℕ → Bool} {next : Cache → ℕ → ℕ}
    (hnxt : ∀ s N, next s N = cacheNext reject s N) {fuel N : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (ok : stateCheck next cacheMetric (cacheTight reject) fuel (cacheFrom X) N = true) :
    TightPrefix reject X N := by
  intro Q R hr ht h
  apply stateSound R hr hnxt _ _ fuel X N hN h ok
  · intro xs n hx
    exact ⟨Nat.le_max_left .., prefix_metric R hx⟩
  · intro xs n hn hx hu
    have hh := ht xs n hn hx
    have hcoarse : upperTest (cacheFrom xs) n = false := by
      by_contra! hne
      exact R.deficit xs n hn hx ((upperTest_eq xs n).mp (by simpa using hne))
    simp [cacheTight,hcoarse,cacheHetero_eq,hh] at hu

theorem tightJump {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (step : cacheNext reject (cacheFrom X) (cacheMetric (cacheFrom X) N) = M)
    (child : TightPrefix reject X M) : TightPrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step,cacheNext_eq]
  exact prefix_jump R hr (hN.trans (Nat.le_max_left ..)) (prefix_metric R h)

theorem tightSplit {reject : ℕ → Bool} {N : ℕ} {X : List ℕ}
    (yes : TightPrefix reject (N::X) (N+1)) (no : TightPrefix reject X (N+1)) :
    TightPrefix reject X N := by
  intro Q R hr ht h
  by_cases hn : N ∈ Q
  · exact yes Q R hr ht (prefix_include h hn)
  · exact no Q R hr ht (prefix_exclude h hn)

theorem tightMetric {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ}
    (step : cacheMetric (cacheFrom X) N = M) (child : TightPrefix reject X M) :
    TightPrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step]
  exact prefix_metric R h

end Search243

end

section

/- A certificate may use a different cutoff for the label floors at each leaf. -/

namespace Search243

def flexHetero (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) : Bool :=
  let rows := RootFloor.table reject N cap 6 s.avail s.budget
  let lo := fun t => RootFloor.lookup cap t rows
  let values := s.avail.map lo
  decide (s.num*(2^64+1)*tailNumer values (lo 3) (lo 0) s.budget <
    s.den*2^64*tailDenom values (lo 3) (lo 0) s.budget)

theorem flexHetero_eq (reject : ℕ → Bool) (cap : ℕ) (X : List ℕ) (N : ℕ) :
    flexHetero reject cap (cacheFrom X) N = heteroUpper reject N cap 6 X := by
  unfold flexHetero heteroUpper floorDeficit
  apply Bool.eq_iff_iff.mpr
  change decide (_ < _) = true ↔ decide (_ < _) = true
  simp only [decide_eq_true_eq]
  change 128*num X*(2^64+1)*_ < 243*X.prod*2^64*_ ↔ _
  rw [Nat.mul_right_comm 128,Nat.mul_right_comm 243]
  rfl

def FlexibleOracle (Q : Finset ℕ) (reject : ℕ → Bool) : Prop :=
  ∀ xs n cap, 4 ≤ n → n ≤ cap → Prefix Q xs n → heteroUpper reject n cap 6 xs = false

def FlexiblePrefix (reject : ℕ → Bool) (X : List ℕ) (N : ℕ) : Prop :=
  ∀ (Q : Finset ℕ) (_ : Rules Q), (∀ p ∈ Q, reject p = false) →
    FlexibleOracle Q reject → Prefix Q X N → False

theorem flexHetero_false {Q : Finset ℕ} {reject : ℕ → Bool} (ht : FlexibleOracle Q reject)
    {X : List ℕ} {N cap : ℕ} (hn : 4 ≤ N) (hl : N ≤ cap) (h : Prefix Q X N) :
    flexHetero reject cap (cacheFrom X) N = false :=
  (flexHetero_eq ..).trans (ht X N cap hn hl h)

theorem flexJump {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ} (hN : 4 ≤ N)
    (step : cacheNext reject (cacheFrom X) (cacheMetric (cacheFrom X) N) = M)
    (child : FlexiblePrefix reject X M) : FlexiblePrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step,cacheNext_eq]
  exact prefix_jump R hr (hN.trans (Nat.le_max_left ..)) (prefix_metric R h)

theorem flexSplit {reject : ℕ → Bool} {N : ℕ} {X : List ℕ}
    (yes : FlexiblePrefix reject (N::X) (N+1)) (no : FlexiblePrefix reject X (N+1)) :
    FlexiblePrefix reject X N := by
  intro Q R hr ht h
  by_cases hn : N ∈ Q
  · exact yes Q R hr ht (prefix_include h hn)
  · exact no Q R hr ht (prefix_exclude h hn)

theorem flexMetric {reject : ℕ → Bool} {N M : ℕ} {X : List ℕ}
    (step : cacheMetric (cacheFrom X) N = M) (child : FlexiblePrefix reject X M) :
    FlexiblePrefix reject X N := by
  intro Q R hr ht h
  apply child Q R hr ht
  rw [← step]
  exact prefix_metric R h

end Search243

end

section

/- Scan candidates in subset order and then increasing powers of three. -/

namespace Search243

def scanCandidate (reject : ℕ → Bool) (N stop p : ℕ) : ℕ :=
  if N ≤ p ∧ p < stop ∧ reject p = false then p else stop

theorem firstAllowed_cons_scan (reject : ℕ → Bool) (N stop p : ℕ) (ps : List ℕ) :
    firstAllowed reject N stop (p :: ps) = firstAllowed reject N (scanCandidate reject N stop p) ps := by
  simp only [firstAllowed, scanCandidate]
  split <;> rfl

theorem firstAllowed_skip {reject : ℕ → Bool} {N stop : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, ¬ (N ≤ p ∧ p < stop)) : firstAllowed reject N stop ps = stop := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [firstAllowed, if_neg (fun hp => h p (by simp) ⟨hp.1, hp.2.1⟩)]
    exact ih (fun v hv => h v (by simp [hv]))

theorem fastDouble_ge (N b : ℕ) : b ≤ fastDouble N b := by
  rw [fastDouble]
  split
  · exact le_rfl
  · rw [Nat.shiftLeft_eq]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

def scanThrees (reject : ℕ → Bool) (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, stop => stop
  | count+1, base, stop =>
    if stop ≤ N ∨ stop < base then stop else
      scanThrees reject N count (3*base) (scanCandidate reject N stop (fastDouble N base - 1))

theorem scanThrees_eq (reject : ℕ → Bool) (N count base stop : ℕ) :
    scanThrees reject N count base stop = firstAllowed reject N stop
      ((List.range count).map fun j => fastDouble N (3^j*base) - 1) := by
  induction count generalizing base stop with
  | zero => rfl
  | succ count ih =>
    rw [scanThrees]
    split
    · rename_i h
      symm
      apply firstAllowed_skip
      intro p hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      have hb : base ≤ 3^j*base := Nat.le_mul_of_pos_left _ (by positivity)
      have hg := fastDouble_ge N (3^j*base)
      omega
    · rw [ih, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, pow_zero, one_mul, firstAllowed_cons_scan]
      congr 1
      apply List.map_congr_left
      intro j _
      simp [pow_succ, Nat.mul_assoc]

theorem firstAllowed_append_scan (reject : ℕ → Bool) (N stop : ℕ) (xs ys : List ℕ) :
    firstAllowed reject N stop (xs ++ ys) = firstAllowed reject N (firstAllowed reject N stop xs) ys := by
  induction xs generalizing stop with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.cons_append, firstAllowed_cons_scan, ih]

theorem threes_fold_eq (reject : ℕ → Bool) (N k : ℕ) (zs : List ℕ) (stop : ℕ) :
    zs.foldl (fun m z => scanThrees reject N (k+1) (2*z) m) stop = firstAllowed reject N stop
      (zs.flatMap fun z => (List.range (k+1)).map fun j => fastDouble N (2*(3^j*z)) - 1) := by
  induction zs generalizing stop with
  | nil => rfl
  | cons z zs ih =>
    rw [List.foldl_cons, List.flatMap_cons, firstAllowed_append_scan, ih, scanThrees_eq]
    simp only [Nat.mul_left_comm (3^_) 2]

def foldNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  (products N s.avail).foldl (fun stop z => scanThrees reject N (s.budget+1) (2*z) stop) (2*N-1)

theorem foldNext_eq (reject : ℕ → Bool) (s : Cache) (N : ℕ) :
    foldNext reject s N = cacheNext reject s N :=
  threes_fold_eq reject N s.budget (products N s.avail) (2*N-1)

def subsetScan (f : ℕ → ℕ → ℕ) (N : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], a, s => f a s
  | q :: qs, a, s =>
      let after := subsetScan f N qs a s
      if a*q ≤ N then subsetScan f N qs (a*q) after else after

theorem scanProdBounds {N : ℕ} (hn : 0<N) {O : List ℕ} (hp : ∀ q ∈ O, 0<q) :
    ∀ z ∈ products N O, 0<z ∧ z≤N := by
  induction O with
  | nil => simp [products]; omega
  | cons q qs ih =>
    have hq := hp q (List.mem_cons_self ..)
    have tail := ih (fun u hu => hp u (List.mem_cons_of_mem q hu))
    intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · exact tail z hm
    · obtain ⟨hm,hz⟩ := List.mem_filter.mp hm
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      exact ⟨Nat.mul_pos hq (tail w hw).1, of_decide_eq_true hz⟩

theorem scanFoldCong (D : List ℕ) {f g : ℕ → ℕ → ℕ}
    (h : ∀ s z, z ∈ D → f s z = g s z) (s : ℕ) : D.foldl f s = D.foldl g s := by
  induction D generalizing s with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.foldl_cons]
    rw [h s z (List.mem_cons_self ..)]
    exact ih (fun a u hu => h a u (List.mem_cons_of_mem z hu)) _

theorem subsetScan_spec (f : ℕ → ℕ → ℕ) (N : ℕ) (hn : 0<N) (O : List ℕ)
    (hp : ∀ q ∈ O, 0<q) (a s : ℕ) (ha : 0<a) (ac : a≤N) :
    subsetScan f N O a s = (products N O).foldl (fun t z => if a*z≤N then f (a*z) t else t) s := by
  induction O generalizing a s with
  | nil => simp [subsetScan, products, ac]
  | cons q qs ih =>
    have hq := hp q (List.mem_cons_self ..)
    have tail : ∀ z ∈ qs, 0<z := fun z hz => hp z (List.mem_cons_of_mem q hz)
    simp only [subsetScan, products, List.foldl_append, List.foldl_filter, List.foldl_map,
      decide_eq_true_eq]
    rw [← ih tail a s ha ac]
    have norm (t z : ℕ) :
        (if q*z≤N then if a*(q*z)≤N then f (a*(q*z)) t else t else t) =
        (if (a*q)*z≤N then f ((a*q)*z) t else t) := by
      by_cases h : a*(q*z)≤N
      · have h' := (Nat.le_mul_of_pos_left (q*z) ha).trans h
        simp [Nat.mul_assoc,h,h']
      · simp [Nat.mul_assoc,h]
    simp only [norm]
    split
    · rename_i cap
      exact ih tail _ _ (Nat.mul_pos ha hq) cap
    · rename_i cap
      have keep (t z : ℕ) (hz : z ∈ products N qs) :
          (if a*q*z≤N then f (a*q*z) t else t) = t := by
        have pos := (scanProdBounds hn tail z hz).1
        have large := Nat.le_mul_of_pos_right (a*q) pos
        rw [if_neg (by omega)]
      rw [scanFoldCong (products N qs) keep]
      simp

theorem subsetScan_eq (f : ℕ → ℕ → ℕ) {N : ℕ} (hn : 0<N) (O : List ℕ)
    (hp : ∀ q ∈ O, 0<q) (s : ℕ) :
    subsetScan f N O 1 s = (products N O).foldl (fun t z => f z t) s := by
  rw [subsetScan_spec f N hn O hp 1 s (by decide) hn]
  apply scanFoldCong
  intro t z hz
  simp [(scanProdBounds hn hp z hz).2]

def fusedNext (reject : ℕ → Bool) (s : Cache) (N : ℕ) : ℕ :=
  if N = 0 ∨ 0 ∈ s.avail then foldNext reject s N else
    subsetScan (fun z stop => scanThrees reject N (s.budget+1) (2*z) stop) N s.avail 1 (2*N-1)

theorem fusedNext_eq (reject : ℕ → Bool) (s : Cache) (N : ℕ) :
    fusedNext reject s N = cacheNext reject s N := by
  rw [← foldNext_eq, fusedNext]
  split
  · rfl
  · rename_i h
    apply subsetScan_eq
    · omega
    · intro q hq
      by_contra! he
      exact h (Or.inr (show 0 ∈ s.avail by simpa [show q = 0 by omega] using hq))

end Search243

end

section

/- Bounds for scanning one power-of-two series with a decreasing cap. -/

namespace Search243.RootFloor

theorem series_ge_of_start (reject : ℕ → Bool) (N : ℕ) {lower cap : ℕ}
    (hc : lower ≤ cap) (fuel s : ℕ) (hs : lower ≤ s-1) :
    lower ≤ series reject N cap fuel s := by
  induction fuel generalizing s with
  | zero => exact le_min hc (hs.trans (le_max_right ..))
  | succ f ih =>
    rw [series]
    split
    · exact hc
    split
    · exact hs
    · exact ih (2*s) (by omega)

theorem series_cap_min (reject : ℕ → Bool) (N : ℕ) {c cap : ℕ} (hc : c ≤ cap)
    (fuel s : ℕ) : series reject N c fuel s = min c (series reject N cap fuel s) := by
  induction fuel generalizing s with
  | zero => simp only [series, ← min_assoc, min_eq_left hc]
  | succ f ih =>
    by_cases early : c ≤ s-1
    · rw [min_eq_left (series_ge_of_start reject N hc (f+1) s early)]
      simp [series, early]
    · have later : ¬ cap ≤ s-1 := fun h => early (hc.trans h)
      simp only [series, if_neg early, if_neg later]
      split
      · exact (min_eq_right (by omega)).symm
      · exact ih _

theorem baseFloor_cap_min (reject : ℕ → Bool) (N : ℕ) {c cap : ℕ} (hc : c ≤ cap)
    (fuel u : ℕ) : baseFloor reject N c fuel u = min c (baseFloor reject N cap fuel u) :=
  series_cap_min reject N hc fuel _

def shiftBaseFloor (reject : ℕ → Bool) (N cap fuel u : ℕ) : ℕ :=
  let v := 2*u
  series reject N cap fuel (v <<< ((N+1)/v).log2)

theorem shiftBaseFloor_eq (reject : ℕ → Bool) (N cap fuel u : ℕ) :
    shiftBaseFloor reject N cap fuel u = baseFloor reject N cap fuel u := by
  simp only [shiftBaseFloor, baseFloor, Nat.shiftLeft_eq]
  rw [Nat.mul_comm (2*u)]

end Search243.RootFloor

end

section

/- A new largest ordinary label contributes exactly its own rows to the floor table. -/

namespace Search243.RootFloor

def groupRows (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  ((tagged cap rs).filter (fun zu => r*zu.1 ≤ cap)).flatMap fun zu =>
    (List.range (k+1)).map fun j => (r, baseFloor reject N cap fuel (3^j*(r*zu.1)))

theorem tagged_lt_largest {r cap : ℕ} (hr : 0 < r) (rs : List ℕ)
    (hs : ∀ q ∈ rs, q < r) : ∀ u ∈ tagged cap rs, u.2 < r := by
  induction rs with
  | nil => simpa [tagged] using hr
  | cons q qs ih =>
    have hq := hs q (List.mem_cons_self ..)
    have htail := ih (fun v hv => hs v (List.mem_cons_of_mem q hv))
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact htail u h
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      exact max_lt hq (htail v hv)

theorem table_cons_group (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) : table reject N cap fuel (r :: rs) k =
      table reject N cap fuel rs k ++ groupRows reject N cap fuel r rs k := by
  simp only [table, tagged, List.flatMap_append, groupRows, List.filter_map, List.flatMap_map,
    Function.comp_def]
  apply congrArg (List.append (table reject N cap fuel rs k))
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro u hu
  have b := tagged_lt_largest (by omega : 0 < r) rs hs u (List.mem_filter.mp hu).1
  simp only [max_eq_left b.le, label, show r ≠ 0 by omega, false_and, if_false]

theorem groupRows_tag (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ) :
    ∀ s ∈ groupRows reject N cap fuel r rs k, s.1 = r := by
  intro s hs
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
  rfl

theorem table_lt_largest (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) : ∀ u ∈ table reject N cap fuel rs k, u.1 < r := by
  intro u hu
  obtain ⟨z, hz, hj⟩ := List.mem_flatMap.mp hu
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj
  have b := tagged_lt_largest (by omega : 0 < r) rs hs z hz
  change label z.2 j < r
  unfold label
  split <;> assumption

theorem group_lookup_append (cap t : ℕ) (xs ys : List (ℕ × ℕ)) :
    lookup cap t (xs ++ ys) = min (lookup cap t xs) (lookup cap t ys) := by
  induction xs with
  | nil => simp [lookup, min_eq_right (lookup_le_cap cap t ys)]
  | cons x xs ih =>
    by_cases h : x.1 = t <;> simp [lookup, h, ih, min_assoc]

theorem group_lookup_missing (cap t : ℕ) (xs : List (ℕ × ℕ)) (h : ∀ x ∈ xs, x.1 ≠ t) :
    lookup cap t xs = cap := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [lookup, if_neg (h x (List.mem_cons_self ..))]
    exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem lookup_cons_other (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) (t : ℕ) (hne : t ≠ r) :
    lookup cap t (table reject N cap fuel (r :: rs) k) = lookup cap t (table reject N cap fuel rs k) := by
  rw [table_cons_group reject N cap fuel r rs k hr hs, group_lookup_append,
    group_lookup_missing cap t (groupRows reject N cap fuel r rs k)
      (fun u hu => (groupRows_tag reject N cap fuel r rs k u hu) ▸ Ne.symm hne)]
  exact min_eq_left (lookup_le_cap ..)

theorem lookup_cons_self (reject : ℕ → Bool) (N cap fuel r : ℕ) (rs : List ℕ) (k : ℕ)
    (hr : 3 < r) (hs : ∀ q ∈ rs, q < r) :
    lookup cap r (table reject N cap fuel (r :: rs) k) = lookup cap r (groupRows reject N cap fuel r rs k) := by
  rw [table_cons_group reject N cap fuel r rs k hr hs, group_lookup_append,
    group_lookup_missing cap r (table reject N cap fuel rs k)
      (fun u hu => (table_lt_largest reject N cap fuel r rs k hr hs u hu).ne)]
  exact min_eq_right (lookup_le_cap ..)

end Search243.RootFloor

end

section

/- Compute the floor for subsets with a prescribed largest ordinary prime. -/

namespace Search243

open RootFloor

def floorStream (reject : ℕ → Bool) (N fuel : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, stop => stop
  | j+1, base, stop =>
    floorStream reject N fuel j (3*base) (shiftBaseFloor reject N stop fuel base)

theorem floorStream_eq (reject : ℕ → Bool) (N cap fuel count base stop : ℕ) (hc : stop ≤ cap) :
    floorStream reject N fuel count base stop =
      (List.range count).foldl (fun acc j => min acc (baseFloor reject N cap fuel (3^j * base))) stop := by
  induction count generalizing base stop with
  | zero => rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq, baseFloor_cap_min reject N hc]
    rw [ih _ _ ((min_le_left ..).trans hc), List.range_succ_eq_map]
    simp only [List.foldl_cons, List.foldl_map, pow_zero, one_mul, pow_succ, Nat.mul_assoc]

theorem floorStream_le (reject : ℕ → Bool) (N fuel count base stop : ℕ) :
    floorStream reject N fuel count base stop ≤ stop := by
  induction count generalizing base stop with
  | zero => exact le_rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq, baseFloor_cap_min reject N (le_refl stop)]
    exact (ih _ _).trans (min_le_left ..)

theorem floor_lookup_min (c s t : ℕ) (rows : List (ℕ × ℕ)) :
    lookup (min c s) t rows = min c (lookup s t rows) := by
  induction rows with
  | nil => rfl
  | cons p ps ih => simp only [lookup, ih]; split <;> simp [min_left_comm]

theorem floor_lookup_fold (s t : ℕ) (rows : List (ℕ × ℕ)) :
    lookup s t rows = rows.foldl (fun c p => if p.1=t then min p.2 c else c) s := by
  induction rows generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [lookup, List.foldl_cons]
    split
    · rw [← ih, floor_lookup_min]
    · exact ih _

theorem tagged_products (cap : ℕ) (rs : List ℕ) :
    (tagged cap rs).map Prod.fst = products cap rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [tagged, products, List.map_append, ← ih]
    congr 1
    generalize tagged cap rs = D
    induction D with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filter_cons]
      split <;> simp_all

theorem group_scan_fold (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) :
    lookup cap r (groupRows reject N cap fuel r rs k) =
      (products cap rs).foldl (fun s z => if r*z ≤ cap then
          floorStream reject N fuel (k+1) (r*z) s else s) cap := by
  rw [floor_lookup_fold, groupRows, List.foldl_flatMap, List.foldl_filter, ← tagged_products, List.foldl_map]
  generalize tagged cap rs = D
  suffices hs : ∀ s ≤ cap,
    D.foldl (fun w z => if r*z.1 ≤ cap then (List.range (k+1)).foldl
      (fun a j => min a (baseFloor reject N cap fuel (3^j*(r*z.1)))) w else w) s =
    D.foldl (fun w z => if r*z.1 ≤ cap then floorStream reject N fuel (k+1) (r*z.1) w else w) s by
    simpa only [List.foldl_map, decide_eq_true_eq, if_true, min_comm] using hs cap le_rfl
  induction D with
  | nil => intros; rfl
  | cons z zs ih =>
    intro s hs
    simp only [List.foldl_cons]
    by_cases hz : r*z.1 ≤ cap
    · simp only [if_pos hz, ← floorStream_eq reject N cap fuel (k+1) (r*z.1) s hs]
      exact ih _ ((floorStream_le ..).trans hs)
    · simpa only [if_neg hz] using ih s hs

def ordinaryFloor (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) : ℕ :=
  if r ≤ cap then subsetScan (fun u s => floorStream reject N fuel (k+1) u s) cap rs r cap
  else cap

theorem ordinaryFloor_eq (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ)
    (hr : 0 < r) (hs : ∀ q ∈ rs, 0 < q) :
    ordinaryFloor reject N cap fuel k r rs = lookup cap r (groupRows reject N cap fuel r rs k) := by
  rw [group_scan_fold, ordinaryFloor]
  split
  · rename_i h
    exact subsetScan_spec _ _ (hr.trans_le h) _ hs _ _ hr h
  · rename_i h
    have pos : ∀ z ∈ products cap rs, 0 < z := by
      induction rs with
      | nil => simp [products]
      | cons q qs ih =>
        intro z hz
        rcases List.mem_append.mp hz with hm | hm
        · exact ih (fun y hy => hs y (by simp [hy])) z hm
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hm).1
          exact Nat.mul_pos (hs _ (by simp)) (ih (fun y hy => hs y (by simp [hy])) _ hx)
    have skip (t z : ℕ) (hz : z ∈ products cap rs) :
        (if r*z ≤ cap then floorStream reject N fuel (k+1) (r*z) t else t) = t := by
      have := Nat.le_mul_of_pos_right r (pos z hz)
      rw [if_neg (by omega)]
    rw [scanFoldCong (products cap rs) skip]
    simp

end Search243

end

section

/- Evaluate each ordinary floor only on subsets whose largest label is the requested one. -/

namespace Search243

def groupedFloors (reject : ℕ → Bool) (N cap fuel k : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => ordinaryFloor reject N cap fuel k r rs :: groupedFloors reject N cap fuel k rs

theorem groupedFloors_eq (reject : ℕ → Bool) (N cap fuel k : ℕ) (O : List ℕ)
    (hs : O.Pairwise (· > ·)) (hp : ∀ q ∈ O, 3 < q) :
    groupedFloors reject N cap fuel k O =
      O.map (fun t => RootFloor.lookup cap t (RootFloor.table reject N cap fuel O k)) := by
  induction O with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hr := hp r (List.mem_cons_self ..)
    have ht : ∀ q ∈ rs, 3 < q := fun q hq => hp q (List.mem_cons_of_mem r hq)
    simp only [groupedFloors, List.map_cons]
    congr 1
    · rw [RootFloor.lookup_cons_self reject N cap fuel r rs k hr hhead]
      apply ordinaryFloor_eq
      · omega
      · intro q hq; exact lt_trans (by decide) (ht q hq)
    · rw [ih htail ht]
      apply List.map_congr_left
      intro t htr
      exact (RootFloor.lookup_cons_other reject N cap fuel r rs k hr hhead t (hhead t htr).ne).symm

theorem floor_small_label (reject : ℕ → Bool) (N cap fuel k tag : ℕ) (hsmall : tag ≤ 3)
    (O : List ℕ) (hs : O.Pairwise (· > ·)) (hp : ∀ q ∈ O, 3 < q) :
    RootFloor.lookup cap tag (RootFloor.table reject N cap fuel O k) =
      RootFloor.lookup cap tag (RootFloor.table reject N cap fuel [] k) := by
  induction O with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hr := hp r (List.mem_cons_self ..)
    rw [RootFloor.lookup_cons_other reject N cap fuel r rs k hr hhead tag (by omega)]
    exact ih htail (fun q hq => hp q (List.mem_cons_of_mem r hq))

def fastFlexHetero (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) : Bool :=
  if s.avail.Pairwise (· > ·) ∧ (s.avail.all fun q => decide (3 < q)) = true then
    let emptyRows := RootFloor.table reject N cap 6 [] s.budget
    let v := groupedFloors reject N cap 6 s.budget s.avail
    let u := RootFloor.lookup cap 3 emptyRows
    let m := RootFloor.lookup cap 0 emptyRows
    decide (s.num*(2^64+1)*tailNumer v u m s.budget < s.den*2^64*tailDenom v u m s.budget)
  else flexHetero reject cap s N

theorem fastFlexHetero_eq (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) :
    fastFlexHetero reject cap s N = flexHetero reject cap s N := by
  rw [fastFlexHetero]
  split
  · rename_i h
    have hp : ∀ q ∈ s.avail, 3 < q := by simpa using List.all_eq_true.mp h.2
    simp only [flexHetero, groupedFloors_eq _ _ _ _ _ _ h.1 hp,
      floor_small_label reject N cap 6 s.budget 3 (by decide) s.avail h.1 hp,
      floor_small_label reject N cap 6 s.budget 0 (by decide) s.avail h.1 hp]
  · rfl

def fastHetero (reject : ℕ → Bool) (s : Cache) (N : ℕ) : Bool :=
  fastFlexHetero reject (16*N) s N

theorem fastHetero_eq (reject : ℕ → Bool) (s : Cache) (N : ℕ) :
    fastHetero reject s N = cacheHetero reject s N := fastFlexHetero_eq reject (16*N) s N

end Search243

end

section

/- Prune all supersets of a product whose first double already exceeds the current floor. -/

namespace Search243

open RootFloor

theorem floorStream_of_large (reject : ℕ → Bool) (N fuel count a stop : ℕ)
    (hs : stop ≤ 2*a-1) : floorStream reject N fuel count a stop = stop := by
  induction count generalizing a with
  | zero => rfl
  | succ count ih =>
    rw [floorStream, shiftBaseFloor_eq]
    have big : stop ≤ baseFloor reject N stop fuel a := by
      unfold baseFloor
      apply series_ge_of_start reject N le_rfl
      have hmul := Nat.le_mul_of_pos_left (2*a) (Nat.two_pow_pos (((N+1)/(2*a)).log2))
      omega
    have bounded := baseFloor_cap_min reject N (le_refl stop) fuel a
    have hcut : baseFloor reject N stop fuel a = stop := by omega
    rw [hcut]
    exact ih (3*a) (by omega)

theorem floorSubset_le (reject : ℕ → Bool) (N cap fuel t : ℕ) (rs : List ℕ) (a stop : ℕ) :
    subsetScan (fun u s => floorStream reject N fuel t u s) cap rs a stop ≤ stop := by
  induction rs generalizing a stop with
  | nil => exact floorStream_le ..
  | cons r rs ih =>
    simp only [subsetScan]
    split
    · exact (ih _ _).trans (ih _ _)
    · exact ih _ _

theorem floorSubset_of_large (reject : ℕ → Bool) (N cap fuel t : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) (a stop : ℕ) (hs : stop ≤ 2*a-1) :
    subsetScan (fun u s => floorStream reject N fuel t u s) cap rs a stop = stop := by
  induction rs generalizing a with
  | nil => exact floorStream_of_large _ _ _ _ _ _ hs
  | cons q qs ih =>
    have hq := pos q (List.mem_cons_self ..)
    have tail : ∀ y ∈ qs, 0<y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [subsetScan, ih tail a hs]
    split
    · apply ih tail
      have h := Nat.le_mul_of_pos_right a hq
      omega
    · rfl

def floorSubsetTight (reject : ℕ → Bool) (N fuel t : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], a, stop => floorStream reject N fuel t a stop
  | q::qs, a, stop =>
    let after := floorSubsetTight reject N fuel t qs a stop
    let next := a*q
    if 2*next ≤ after then floorSubsetTight reject N fuel t qs next after else after

theorem floorSubsetTight_eq (reject : ℕ → Bool) (N cap fuel t : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) (a stop : ℕ) (hs : stop ≤ cap) :
    floorSubsetTight reject N fuel t rs a stop =
    subsetScan (fun u s => floorStream reject N fuel t u s) cap rs a stop := by
  induction rs generalizing a stop with
  | nil => rfl
  | cons q qs ih =>
    have tail : ∀ y ∈ qs, 0<y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [floorSubsetTight, subsetScan, ih tail a stop hs]
    generalize he : subsetScan (fun u s => floorStream reject N fuel t u s) cap qs a stop = d
    have hd : d ≤ cap := he ▸ (floorSubset_le reject N cap fuel t qs a stop).trans hs
    by_cases h : 2*(a*q) ≤ d
    · rw [if_pos h, if_pos (show a*q ≤ cap by omega)]
      exact ih tail _ _ hd
    · rw [if_neg h]
      split
      · exact (floorSubset_of_large _ _ _ _ _ _ tail _ _ (by omega)).symm
      · rfl

def tightOrdinary (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ) : ℕ :=
  if 2*r ≤ cap then floorSubsetTight reject N fuel (k+1) rs r cap else cap

theorem tightOrdinary_eq (reject : ℕ → Bool) (N cap fuel k r : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) : tightOrdinary reject N cap fuel k r rs = ordinaryFloor reject N cap fuel k r rs := by
  rw [tightOrdinary, ordinaryFloor]
  by_cases h : 2*r ≤ cap
  · rw [if_pos h, if_pos (show r ≤ cap by omega)]
    exact floorSubsetTight_eq _ _ _ _ _ _ pos _ _ le_rfl
  · rw [if_neg h]
    split
    · exact (floorSubset_of_large _ _ _ _ _ _ pos _ _ (by omega)).symm
    · rfl

def tightGroupedFloors (reject : ℕ → Bool) (N cap fuel k : ℕ) : List ℕ → List ℕ
  | [] => []
  | r :: rs => tightOrdinary reject N cap fuel k r rs :: tightGroupedFloors reject N cap fuel k rs

theorem tightGroupedFloors_eq (reject : ℕ → Bool) (N cap fuel k : ℕ) (rs : List ℕ)
    (pos : ∀ q ∈ rs, 0 < q) :
    tightGroupedFloors reject N cap fuel k rs = groupedFloors reject N cap fuel k rs := by
  induction rs with
  | nil => rfl
  | cons q qs ih =>
    have ht : ∀ y ∈ qs, 0<y := fun y hy => pos y (List.mem_cons_of_mem q hy)
    simp only [tightGroupedFloors, groupedFloors, ih ht, tightOrdinary_eq _ _ _ _ _ _ _ ht]

def tightFlexHetero (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) : Bool :=
  if s.avail.Pairwise (· > ·) ∧ (s.avail.all fun q => decide (3 < q)) = true then
    let specialRows := RootFloor.table reject N cap 6 [] s.budget
    let v := tightGroupedFloors reject N cap 6 s.budget s.avail
    let u := RootFloor.lookup cap 3 specialRows
    let m := RootFloor.lookup cap 0 specialRows
    decide (s.num*(2^64+1)*tailNumer v u m s.budget < s.den*2^64*tailDenom v u m s.budget)
  else flexHetero reject cap s N

theorem tightFlexHetero_eq (reject : ℕ → Bool) (cap : ℕ) (s : Cache) (N : ℕ) :
    tightFlexHetero reject cap s N = flexHetero reject cap s N := by
  rw [← fastFlexHetero_eq, tightFlexHetero, fastFlexHetero]
  split
  · rename_i h
    have hp : ∀ q ∈ s.avail, 3 < q := by simpa using List.all_eq_true.mp h.2
    rw [tightGroupedFloors_eq _ _ _ _ _ _ (fun q hq => lt_trans (by decide) (hp q hq))]
  · rfl

end Search243

end

section

/- Cached singleton-mark operations, with grouped successor floors and a streamed candidate scan. -/

namespace Search243.OneLock
open Finset LockCheck

def cacheOrdinary (j : ℕ) (s : OneCache.State) (p : ℕ) : Bool :=
  decide (valCost p ≤ s.remaining-OneCache.reservedCost s j)

def cacheMark (j : ℕ) (s : OneCache.State) (p : ℕ) : Bool :=
  s.pending && (valCost p == j)

def discard (reject : ℕ → Bool) (j : ℕ) (s : OneCache.State) (p : ℕ) : Bool :=
  reject p || !(cacheOrdinary j s p || cacheMark j s p)

def basicJump (reject : ℕ → Bool) (j : ℕ) (s : OneCache.State) (N : ℕ) : ℕ :=
  firstAllowed (discard reject j s) N (2*N-1) (raw N s.remaining s.free)

def cachedOps (reject : ℕ → Bool) (H j : ℕ) : Ops OneCache.State where
  dead := fun s => decide (s.den ≤ s.num ∨ s.remaining < OneCache.reservedCost s j)
  floor := OneCache.metric
  cut := OneCache.under reject H j
  jump := basicJump reject j
  ordinary := cacheOrdinary j
  mark := cacheMark j
  take := OneCache.insert

theorem basicJump_eq (reject : ℕ → Bool) (j : ℕ) (X Z : List ℕ) (N : ℕ) :
    basicJump reject j (OneCache.fromPrefix X Z) N = next reject j X Z N := by cases Z <;> rfl

theorem cached_agrees (reject : ℕ → Bool) (H j : ℕ) :
    Agrees (cachedOps reject H j) OneCache.fromPrefix reject H j := by
  constructor
  · intro X Z; cases Z <;> rfl
  · exact OneCache.metric_eq
  · intro X Z N _ _ _ h
    exact OneCache.under_eq reject H j X Z N ▸ h
  · intro X Z N n4 _ _
    change N ≤ basicJump .. ∧ _
    rw [show (cachedOps reject H j).jump = basicJump reject j from rfl, basicJump_eq]
    exact ⟨(firstAllowed_bounds _ (show N ≤ 2*N-1 by omega) _).1,le_rfl⟩
  · intro X Z p; cases Z <;> rfl
  · intro X Z p; rfl
  · intro Q D X Z p b prime p4 px pz hp
    cases b
    · exact OneCache.insert_ordinary prime p4 px pz hp
    · exact OneCache.insert_marked prime p4 px hp

def fastCut (reject : ℕ → Bool) (H j : ℕ) (s : OneCache.State) (N : ℕ) : Bool :=
  let k := s.remaining-OneCache.reservedCost s j
  let m := if s.pending then 1 else 0
  let cap := 16*N
  let rows := RootFloor.table reject N cap 7 [] k
  let values := tightGroupedFloors reject N cap 7 k s.free
  let lo3 := RootFloor.lookup cap 3 rows
  let lo0 := RootFloor.lookup cap 0 rows
  decide (s.num*(H+1)*tailNumer values lo3 lo0 k*(N+1)^m < s.den*H*tailDenom values lo3 lo0 k*N^m)

theorem fastCut_eq (reject : ℕ → Bool) (H j : ℕ) (s : OneCache.State) (N : ℕ)
    (hs : s.free.Pairwise (· > ·)) (hp : ∀ q ∈ s.free, 3 < q) :
    fastCut reject H j s N = OneCache.under reject H j s N := by
  have pos : ∀ q ∈ s.free, 0 < q := fun q h => (by decide : 0 < 3).trans (hp q h)
  simp only [fastCut,OneCache.under,
    tightGroupedFloors_eq reject N (16*N) 7 (s.remaining-OneCache.reservedCost s j) s.free pos,
    groupedFloors_eq reject N (16*N) 7 (s.remaining-OneCache.reservedCost s j) s.free hs hp,
    floor_small_label reject N (16*N) 7 (s.remaining-OneCache.reservedCost s j) 3 (by decide) s.free hs hp,
    floor_small_label reject N (16*N) 7 (s.remaining-OneCache.reservedCost s j) 0 (by decide) s.free hs hp]

def fastJump (reject : ℕ → Bool) (j : ℕ) (s : OneCache.State) (N : ℕ) : ℕ :=
  subsetScan (fun z stop => scanThrees (discard reject j s) N (s.remaining+1) (2*z) stop)
    N s.free 1 (2*N-1)

theorem fastJump_eq (reject : ℕ → Bool) (j : ℕ) (s : OneCache.State) (N : ℕ)
    (n0 : 0<N) (pos : ∀ r ∈ s.free, 0<r) :
    fastJump reject j s N = basicJump reject j s N := by
  rw [fastJump,subsetScan_eq _ n0 s.free pos,threes_fold_eq]
  unfold basicJump
  rw [raw_eq_fastRaw]
  rfl

def fastOps (reject : ℕ → Bool) (H j : ℕ) : Ops OneCache.State :=
  { cachedOps reject H j with cut := fastCut reject H j, jump := fastJump reject j }

theorem fast_agrees (reject : ℕ → Bool) (H j : ℕ) :
    Agrees (fastOps reject H j) OneCache.fromPrefix reject H j := by
  have prior := cached_agrees reject H j
  have member {X Z : List ℕ} {q : ℕ} (hq : q∈(OneCache.fromPrefix X Z).free) : q∈X :=
    (List.mem_filter.mp (List.mem_filter.mp hq).1).1
  refine ⟨prior.dead,prior.floor,?_,?_,prior.ordinary,prior.mark,prior.take⟩
  · intro X Z N n4 prime sorted h
    have hs : (OneCache.fromPrefix X Z).free.Pairwise (· > ·) := (sorted.filter _).filter _
    have hp (q) (hq : q∈(OneCache.fromPrefix X Z).free) := (prime q (member hq)).2
    change fastCut reject H j (OneCache.fromPrefix X Z) N = true at h
    rw [fastCut_eq reject H j _ N hs hp,OneCache.under_eq] at h
    exact h
  · intro X Z N n4 prime sorted
    have pos (q) (hq : q∈(OneCache.fromPrefix X Z).free) : 0<q := (prime q (member hq)).1.pos
    change N ≤ fastJump reject j (OneCache.fromPrefix X Z) N ∧ _
    change N ≤ fastJump reject j (OneCache.fromPrefix X Z) N ∧ fastJump reject j (OneCache.fromPrefix X Z) N ≤ _
    rw [fastJump_eq reject j _ N (by omega) pos]
    exact prior.jump X Z N n4 prime sorted

end Search243.OneLock

end

section

/- Reusable joins for independently kernel-evaluated search subtrees. -/

namespace Search243.OneLock
open Finset LockCheck

def Block {A : Type} (ops : Ops A) (s : A) (N : ℕ) : Prop :=
  ∀ (d : ℕ) (Q : Finset ℕ) (holds : A → ℕ → Prop), Valid ops d Q holds → holds s N → False

/-- Two bits encode an instruction. Zero at the end of a subtree signals failure. -/
def twoBits {A : Type} (_ : A) (_ : ℕ) (bits : ℕ) : Step × ℕ :=
  (if bits%4=0 then .upper else if bits%4=1 then .advance else .split, bits/4)

theorem blockTape {A : Type} {ops : Ops A} (s : A) (N f bits : ℕ)
    (verified : tape ops twoBits f s N bits ≠ 0) : Block ops s N :=
  fun _ _ _ rules h => tape_sound rules twoBits f s N bits h verified

theorem blockJump {A : Type} {ops : Ops A} {s : A} {N M : ℕ}
    (step : ops.jump s (ops.floor s N) = M) (child : Block ops s M) : Block ops s N := by
  intro d Q holds rules h
  apply child d Q holds rules
  rw [← step]
  exact rules.jump s _ (rules.floor s N h)

theorem blockSplit {A : Type} {ops : Ops A} {s : A} {N L : ℕ}
    (floor : ops.floor s N = L)
    (marked : ops.mark s L=true → Block ops (ops.take s L true) (L+1))
    (ordinary : ops.ordinary s L=true → Block ops (ops.take s L false) (L+1))
    (absent : Block ops s (L+1)) : Block ops s N := by
  intro d Q holds rules h
  have hl := rules.floor s N h
  rw [floor] at hl
  by_cases md : L=d
  · obtain ⟨test,p⟩ := rules.marked s L hl md
    exact marked test d Q holds rules p
  by_cases pq : L∈Q
  · obtain ⟨test,p⟩ := rules.ordinary s L hl md pq
    exact ordinary test d Q holds rules p
  · exact absent d Q holds rules (rules.absent s L hl pq)

theorem closeBlock {A : Type} {ops : Ops A} {pack} {H d j : ℕ} {Q : Finset ℕ}
    {reject : ℕ → Bool} (agreement : Agrees ops pack reject H j)
    (res : Family.Support H Q {d}) (cd : (d+1).factorization 3=j)
    (accepted : ∀ p∈Q,reject p=false) (block : Block ops (pack [] []) 5) : False := by
  have start (S : Finset ℕ) (sub : S⊆Q) : Prefix S [] 5 := by
    refine ⟨List.nodup_nil,fun p => ?_⟩
    simp only [List.not_mem_nil,false_iff,not_and]
    intro hs lt
    have pr := res.allowed p (sub hs)
    have ne : p≠4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ pr.1)
    omega
  exact block _ _ _ (validOfAgrees res cd accepted agreement)
    ⟨by decide,[],[],rfl,start Q (fun _ h => h),start {d} res.marked,List.Pairwise.nil⟩

end Search243.OneLock

end

section

/- Exact one-charge roots for the six compulsory primes. The two-bit
inputs guide the search. Each root is established by kernel reduction. -/
namespace Search243.OneLock.FastForcing
open Finset LockCheck

private def bad (p g : ℕ) := decide (1 < p.gcd g ∧ p.gcd g < p)
private theorem prime_ok {p : ℕ} (hp : p.Prime) (g : ℕ) : bad p g=false := by
  rcases hp.eq_one_or_self_of_dvd (p.gcd g) (Nat.gcd_dvd_left _ _) with h|h <;> simp [bad,h]

def reject (t p : ℕ) : Bool :=
  p == t || p == 23 || p == 137 || p == 547 || bad p 7942729612677039947722341450570808890062517938023690989673179442246955242934697097398917038801572130578015613848933330687793707972777581942722806925177026398495285721993736821323398022497818761223507923506079661938019952648996210193667510982297568975297078090514538661109390366254077954430522652279992071479344211688402012550596767215090635739002734000020316997438184683436973033137954457868850532526250589953810416283688894794055 || bad p 163278126013676917478235 || bad p 3457939485 || bad p 285285 || bad p 15015 || bad p 1155 || bad p 105 || bad p 15 || bad p 3

theorem reject_false {p t : ℕ} (hp : p.Prime) (out : p ≠ t)
    (h23 : p ≠ 23) (h137 : p ≠ 137) (h547 : p ≠ 547) : reject t p=false := by
  simp [reject,out,h23,h137,h547,prime_ok hp]

abbrev Missing (t : ℕ) := Block (fastOps (reject t) (2^90) 1) (OneCache.fromPrefix [] []) 5



set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private theorem skip {b : Bool} {P : Prop} (no : b=false) (yes : b=true) : P := by
  rw [no] at yes
  contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private structure Checked (t : ℕ) (state : OneCache.State) (cutoff : ℕ) : Type where
  exclusion : Block (fastOps (reject t) (2^90) 1) state cutoff


namespace T5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s0 : OneCache.State := ⟨128,243,[],4,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p0 : Checked 5 s0 5 :=
  ⟨blockTape _ _ 10 0x40909099090990909999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem root : Missing 5 := p0.exclusion
end T5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem absent_5 : Missing 5 := T5.root

namespace T7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s0 : OneCache.State := ⟨128,243,[],4,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p0 : Checked 7 s0 5 :=
  ⟨blockTape _ _ 8 0x4090906426424266 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem root : Missing 7 := p0.exclusion
end T7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem absent_7 : Missing 7 := T7.root

namespace T11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s0 : OneCache.State := ⟨128,243,[],4,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s1 : OneCache.State := ⟨768,1215,[],3,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s2 : OneCache.State := ⟨768,1215,[5],3,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s3 : OneCache.State := ⟨6144,8505,[7,5],3,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s4 : OneCache.State := ⟨86016,110565,[13,5],3,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s5 : OneCache.State := ⟨1548288,1879605,[17,13,5],1,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s6 : OneCache.State := ⟨30965760,35712495,[19,17,13],1,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s7 : OneCache.State := ⟨990904320,1107087345,[31,19,17,13],1,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s8 : OneCache.State := ⟨37654364160,40962231765,[37,31,17,13],1,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s9 : OneCache.State := ⟨1807409479680,1925224892955,[37,31,17,13],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s10 : OneCache.State := ⟨112059387740160,117438718470255,[61,37,17,13],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s11 : OneCache.State := ⟨7620038366330880,7868394137507085,[67,61,37,13],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s12 : OneCache.State := ⟨563882839108485120,574392772038017205,[73,67,61,13],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s13 : OneCache.State := ⟨58643815267282452480,59162455519915772115,[103,73,67,61],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s14 : OneCache.State := ⟨7506408354212153917440,7513631851029303058605,[127,103,73,67,61],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s15 : OneCache.State := ⟨14652509107422124446842880,14659095741358170267338355,[1951,127,103,73,67],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s16 : OneCache.State := ⟨120033354608002043468536872960,120072653217464772659768465805,[8191,1951,127,103,73,67],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s17 : OneCache.State := ⟨1121591665457171094170008540938240,1121838799010773370960216776016115,[9343,8191,1951,127,103,67],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p0 : Checked 11 s1 6 :=
  ⟨blockTape _ _ 10 0x425090909999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p1 : Checked 11 s17 9344 :=
  ⟨blockTape _ _ 40 0x424242664240999092409640965090990099910640909109666664509109025665999999944196666666441964425942509099090999640990166659999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p2 : Checked 11 s16 9344 :=
  ⟨blockTape _ _ 17 0x42409266409909090259999909009999090259999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p3 : Checked 11 s16 9343 :=
  ⟨blockSplit (L:=9343) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p1.exclusion) p2.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p4 : Checked 11 s16 8192 :=
  ⟨blockJump (M:=9343) (by decide +kernel) p3.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p5 : Checked 11 s15 8192 :=
  ⟨blockTape _ _ 8 0x109099099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p6 : Checked 11 s15 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p4.exclusion) p5.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p7 : Checked 11 s15 4449 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p6.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p8 : Checked 11 s15 1952 :=
  ⟨blockJump (M:=4449) (by decide +kernel) p7.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p9 : Checked 11 s14 1952 :=
  ⟨blockTape _ _ 17 0x1094099092419264099241906666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p10 : Checked 11 s14 1951 :=
  ⟨blockSplit (L:=1951) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p8.exclusion) p9.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p11 : Checked 11 s14 128 :=
  ⟨blockJump (M:=1951) (by decide +kernel) p10.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p12 : Checked 11 s13 128 :=
  ⟨blockTape _ _ 4 0x45 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p13 : Checked 11 s13 127 :=
  ⟨blockSplit (L:=127) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p11.exclusion) p12.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p14 : Checked 11 s13 104 :=
  ⟨blockJump (M:=127) (by decide +kernel) p13.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p15 : Checked 11 s12 104 :=
  ⟨blockTape _ _ 4 0x109 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p16 : Checked 11 s12 103 :=
  ⟨blockSplit (L:=103) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p14.exclusion) p15.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p17 : Checked 11 s12 74 :=
  ⟨blockJump (M:=103) (by decide +kernel) p16.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p18 : Checked 11 s11 74 :=
  ⟨blockTape _ _ 6 0x109099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p19 : Checked 11 s11 73 :=
  ⟨blockSplit (L:=73) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p17.exclusion) p18.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p20 : Checked 11 s11 68 :=
  ⟨blockJump (M:=73) (by decide +kernel) p19.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p21 : Checked 11 s10 68 :=
  ⟨blockTape _ _ 10 0x40990905999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p22 : Checked 11 s10 67 :=
  ⟨blockSplit (L:=67) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p20.exclusion) p21.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p23 : Checked 11 s10 62 :=
  ⟨blockJump (M:=67) (by decide +kernel) p22.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p24 : Checked 11 s9 62 :=
  ⟨blockTape _ _ 10 0x100999090909999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p25 : Checked 11 s9 61 :=
  ⟨blockSplit (L:=61) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p23.exclusion) p24.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p26 : Checked 11 s9 48 :=
  ⟨blockJump (M:=61) (by decide +kernel) p25.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p27 : Checked 11 s8 48 :=
  ⟨blockTape _ _ 14 0x102499106664249109902666409909099999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p28 : Checked 11 s8 47 :=
  ⟨blockSplit (L:=47) (by decide +kernel) (fun _ => p26.exclusion) (skip (by decide +kernel)) p27.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p29 : Checked 11 s8 38 :=
  ⟨blockJump (M:=47) (by decide +kernel) p28.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p30 : Checked 11 s7 38 :=
  ⟨blockTape _ _ 12 0x10906642424099999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p31 : Checked 11 s7 37 :=
  ⟨blockSplit (L:=37) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p29.exclusion) p30.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p32 : Checked 11 s7 32 :=
  ⟨blockJump (M:=37) (by decide +kernel) p31.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p33 : Checked 11 s6 32 :=
  ⟨blockTape _ _ 10 0x102409999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p34 : Checked 11 s6 31 :=
  ⟨blockSplit (L:=31) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p32.exclusion) p33.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p35 : Checked 11 s6 20 :=
  ⟨blockJump (M:=31) (by decide +kernel) p34.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p36 : Checked 11 s5 20 :=
  ⟨blockTape _ _ 7 0x419099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p37 : Checked 11 s5 19 :=
  ⟨blockSplit (L:=19) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p35.exclusion) p36.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p38 : Checked 11 s5 18 :=
  ⟨blockJump (M:=19) (by decide +kernel) p37.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p39 : Checked 11 s4 18 :=
  ⟨blockTape _ _ 14 0x1009909099009909026424264099090999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p40 : Checked 11 s4 17 :=
  ⟨blockSplit (L:=17) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p38.exclusion) p39.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p41 : Checked 11 s4 14 :=
  ⟨blockJump (M:=17) (by decide +kernel) p40.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p42 : Checked 11 s3 14 :=
  ⟨blockTape _ _ 14 0x424240090999901999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p43 : Checked 11 s3 13 :=
  ⟨blockSplit (L:=13) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p41.exclusion) p42.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p44 : Checked 11 s3 8 :=
  ⟨blockJump (M:=13) (by decide +kernel) p43.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p45 : Checked 11 s2 8 :=
  ⟨blockTape _ _ 5 0x425 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p46 : Checked 11 s2 7 :=
  ⟨blockSplit (L:=7) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p44.exclusion) p45.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p47 : Checked 11 s2 6 :=
  ⟨blockJump (M:=7) (by decide +kernel) p46.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p48 : Checked 11 s0 6 :=
  ⟨blockTape _ _ 8 0x4090999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p49 : Checked 11 s0 5 :=
  ⟨blockSplit (L:=5) (by decide +kernel) (fun _ => p0.exclusion) (fun _ => p47.exclusion) p48.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem root : Missing 11 := p49.exclusion
end T11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem absent_11 : Missing 11 := T11.root

namespace T13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s0 : OneCache.State := ⟨128,243,[],4,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s1 : OneCache.State := ⟨768,1215,[],3,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s2 : OneCache.State := ⟨768,1215,[5],3,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s3 : OneCache.State := ⟨6144,8505,[7,5],3,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s4 : OneCache.State := ⟨73728,93555,[7,5],2,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s5 : OneCache.State := ⟨73728,93555,[11,7,5],2,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p0 : Checked 13 s1 6 :=
  ⟨blockTape _ _ 14 0x4242642409264099999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p1 : Checked 13 s4 12 :=
  ⟨blockTape _ _ 20 0x4092642640926424909909099009999090266666642402642409990264240999999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p2 : Checked 13 s5 12 :=
  ⟨blockTape _ _ 22 0x10026409990902499902409026424266409091026664090999090999100999026424099990099024242664240926640990924242666664099026642409990264242666640990266402664240999999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p3 : Checked 13 s3 12 :=
  ⟨blockTape _ _ 14 0x424240090999901999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p4 : Checked 13 s3 11 :=
  ⟨blockSplit (L:=11) (by decide +kernel) (fun _ => p1.exclusion) (fun _ => p2.exclusion) p3.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p5 : Checked 13 s3 8 :=
  ⟨blockJump (M:=11) (by decide +kernel) p4.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p6 : Checked 13 s2 8 :=
  ⟨blockTape _ _ 7 0x42419099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p7 : Checked 13 s2 7 :=
  ⟨blockSplit (L:=7) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p5.exclusion) p6.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p8 : Checked 13 s2 6 :=
  ⟨blockJump (M:=7) (by decide +kernel) p7.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p9 : Checked 13 s0 6 :=
  ⟨blockTape _ _ 8 0x40909090999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p10 : Checked 13 s0 5 :=
  ⟨blockSplit (L:=5) (by decide +kernel) (fun _ => p0.exclusion) (fun _ => p8.exclusion) p9.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem root : Missing 13 := p10.exclusion
end T13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem absent_13 : Missing 13 := T13.root

namespace T19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s0 : OneCache.State := ⟨128,243,[],4,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s1 : OneCache.State := ⟨768,1215,[],3,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s2 : OneCache.State := ⟨6144,8505,[7],3,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s3 : OneCache.State := ⟨73728,93555,[11,7],2,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s4 : OneCache.State := ⟨1032192,1216215,[13,11],2,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s5 : OneCache.State := ⟨18579456,20675655,[17,13,11],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s6 : OneCache.State := ⟨594542592,640945305,[31,17,13,11],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s7 : OneCache.State := ⟨26159874048,27560648115,[43,31,17,13],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s8 : OneCache.State := ⟨1621912190976,1681199535015,[61,43,17,13],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s9 : OneCache.State := ⟨110290028986368,112640368846005,[67,61,43,13],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s10 : OneCache.State := ⟨11470163014582272,11601957991138515,[103,67,61,43],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s11 : OneCache.State := ⟨1468180865866530816,1473448664874591405,[127,103,67,61,43],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s12 : OneCache.State := ⟨716472262542867038208,717569499793926014235,[487,127,103,67,43],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s13 : OneCache.State := ⟨590373144335322439483392,590559698330401109715405,[823,487,127,67,43],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s14 : OneCache.State := ⟨3249413786421614706916589568,3249850019912197306763873715,[5503,823,487,127,67],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s15 : OneCache.State := ⟨26619197738365867679060701741056,26619521513100808139702889599565,[8191,5503,823,487,127,67],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s16 : OneCache.State := ⟨2935618364982464619382172309407137792,2935627451986270222454574367929627765,[110281,8191,5503,487,127],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s17 : OneCache.State := ⟨3489031485963091008429844298603692032,3489047304243636023678997442704584115,[131071,8191,5503,823,487,127,67],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s18 : OneCache.State := ⟨910748866843917572112459116953118938497024,910749506874020554896952381466620296122565,[261031,131071,8191,5503,823,127],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s19 : OneCache.State := ⟨914517020848757710401563348795610925891584,914517677962603681802525698704741246966765,[262111,131071,5503,823,487,127,67],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s20 : OneCache.State := ⟨950021405249918124503345444378202096009216,950022223330586921979483176681703094921005,[272287,131071,8191,5503,823,487],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s21 : OneCache.State := ⟨1539109481339926410366640355754449458692096,1539112970179082428217445104907945076897605,[441127,131071,8191,5503,487,127],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s22 : OneCache.State := ⟨1829257339712617058627666207626332488073216,1829262143999983199946590532243258291901005,[524287,131071,8191,5503,823,487,127,67],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s23 : OneCache.State := ⟨1917881199307013929884059380053413044455387168768,1917884407090350386034403003758847426368732989235,[1048447,524287,131071,5503,823,487,127,67],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s24 : OneCache.State := ⟨2011040360682152824514247680380127529676763145103736832,2011041806395949975335252060860425922409741456721111655,[1048573,1048447,131071,5503,823,487,127,67],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s25 : OneCache.State := ⟨2810955796627807296298683866223487816136051807226489401769984,2810955806349809433474577255840329797733362628287957748004455,[1397761,1048573,1048447,131071,823,487,67],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s26 : OneCache.State := ⟨768,1215,[5],3,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s27 : OneCache.State := ⟨6144,8505,[7,5],3,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s28 : OneCache.State := ⟨73728,93555,[7,5],2,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s29 : OneCache.State := ⟨73728,93555,[11,7,5],2,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p0 : Checked 19 s16 110282 :=
  ⟨blockTape _ _ 21 0x40190066666642424999100996402659991916499 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p1 : Checked 19 s18 261032 :=
  ⟨blockTape _ _ 6 0x4519 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p2 : Checked 19 s19 262112 :=
  ⟨blockTape _ _ 13 0x1090994426425266424099959 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p3 : Checked 19 s20 272288 :=
  ⟨blockTape _ _ 6 0x11099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p4 : Checked 19 s21 441128 :=
  ⟨blockTape _ _ 26 0x106419090640266402659966466640642566466444166599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p5 : Checked 19 s25 1397762 :=
  ⟨blockTape _ _ 13 0x1026426409909099994190266424166659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p6 : Checked 19 s24 1397762 :=
  ⟨blockTape _ _ 31 0x109099424916409910649990902666424266424199090999942426490924249909990909264641924419641999006666664099091424666642442499916665909026659991099094999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p7 : Checked 19 s24 1397761 :=
  ⟨blockSplit (L:=1397761) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p5.exclusion) p6.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p8 : Checked 19 s24 1048574 :=
  ⟨blockJump (M:=1397761) (by decide +kernel) p7.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p9 : Checked 19 s23 1048574 :=
  ⟨blockTape _ _ 24 0x1025911125966419090990942590640999419999909090266506419199990099642510659266599142424415999910664259964249090266424264241999909099665999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p10 : Checked 19 s23 1048573 :=
  ⟨blockSplit (L:=1048573) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p8.exclusion) p9.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p11 : Checked 19 s23 1048448 :=
  ⟨blockJump (M:=1048573) (by decide +kernel) p10.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p12 : Checked 19 s22 1048448 :=
  ⟨blockTape _ _ 29 0x10402666641909026424250666664425106659640992409909940990909990909990909909066642419999909099664099090999599999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p13 : Checked 19 s22 1048447 :=
  ⟨blockSplit (L:=1048447) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p11.exclusion) p12.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p14 : Checked 19 s22 524288 :=
  ⟨blockJump (M:=1048447) (by decide +kernel) p13.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p15 : Checked 19 s17 524288 :=
  ⟨blockTape _ _ 10 0x4009999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p16 : Checked 19 s17 524287 :=
  ⟨blockSplit (L:=524287) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p14.exclusion) p15.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p17 : Checked 19 s17 441128 :=
  ⟨blockJump (M:=524287) (by decide +kernel) p16.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p18 : Checked 19 s17 441127 :=
  ⟨blockSplit (L:=441127) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p4.exclusion) p17.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p19 : Checked 19 s17 272288 :=
  ⟨blockJump (M:=441127) (by decide +kernel) p18.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p20 : Checked 19 s17 272287 :=
  ⟨blockSplit (L:=272287) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p3.exclusion) p19.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p21 : Checked 19 s17 262112 :=
  ⟨blockJump (M:=272287) (by decide +kernel) p20.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p22 : Checked 19 s17 262111 :=
  ⟨blockSplit (L:=262111) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p2.exclusion) p21.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p23 : Checked 19 s17 261032 :=
  ⟨blockJump (M:=262111) (by decide +kernel) p22.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p24 : Checked 19 s17 261031 :=
  ⟨blockSplit (L:=261031) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p1.exclusion) p23.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p25 : Checked 19 s17 131072 :=
  ⟨blockJump (M:=261031) (by decide +kernel) p24.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p26 : Checked 19 s15 131072 :=
  ⟨blockTape _ _ 24 0x424099909909026641066642400999901991999990199019999900999024099109009999999990099090649999026502666409940999099999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p27 : Checked 19 s15 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p25.exclusion) p26.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p28 : Checked 19 s15 110282 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p27.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p29 : Checked 19 s15 110281 :=
  ⟨blockSplit (L:=110281) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p0.exclusion) p28.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p30 : Checked 19 s15 8192 :=
  ⟨blockJump (M:=110281) (by decide +kernel) p29.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p31 : Checked 19 s14 8192 :=
  ⟨blockTape _ _ 10 0x4250909659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p32 : Checked 19 s14 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p30.exclusion) p31.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p33 : Checked 19 s14 5504 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p32.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p34 : Checked 19 s13 5504 :=
  ⟨blockTape _ _ 14 0x10096425090965999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p35 : Checked 19 s13 5503 :=
  ⟨blockSplit (L:=5503) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p33.exclusion) p34.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p36 : Checked 19 s13 824 :=
  ⟨blockJump (M:=5503) (by decide +kernel) p35.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p37 : Checked 19 s12 824 :=
  ⟨blockTape _ _ 9 0x101965 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p38 : Checked 19 s12 823 :=
  ⟨blockSplit (L:=823) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p36.exclusion) p37.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p39 : Checked 19 s12 488 :=
  ⟨blockJump (M:=823) (by decide +kernel) p38.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p40 : Checked 19 s11 488 :=
  ⟨blockTape _ _ 9 0x402659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p41 : Checked 19 s11 487 :=
  ⟨blockSplit (L:=487) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p39.exclusion) p40.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p42 : Checked 19 s11 128 :=
  ⟨blockJump (M:=487) (by decide +kernel) p41.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p43 : Checked 19 s10 128 :=
  ⟨blockTape _ _ 2 0x4 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p44 : Checked 19 s10 127 :=
  ⟨blockSplit (L:=127) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p42.exclusion) p43.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p45 : Checked 19 s10 104 :=
  ⟨blockJump (M:=127) (by decide +kernel) p44.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p46 : Checked 19 s9 104 :=
  ⟨blockTape _ _ 4 0x109 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p47 : Checked 19 s9 103 :=
  ⟨blockSplit (L:=103) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p45.exclusion) p46.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p48 : Checked 19 s9 68 :=
  ⟨blockJump (M:=103) (by decide +kernel) p47.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p49 : Checked 19 s8 68 :=
  ⟨blockTape _ _ 6 0x109099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p50 : Checked 19 s8 67 :=
  ⟨blockSplit (L:=67) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p48.exclusion) p49.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p51 : Checked 19 s8 62 :=
  ⟨blockJump (M:=67) (by decide +kernel) p50.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p52 : Checked 19 s7 62 :=
  ⟨blockTape _ _ 8 0x4099090999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p53 : Checked 19 s7 61 :=
  ⟨blockSplit (L:=61) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p51.exclusion) p52.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p54 : Checked 19 s7 44 :=
  ⟨blockJump (M:=61) (by decide +kernel) p53.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p55 : Checked 19 s6 44 :=
  ⟨blockTape _ _ 10 0x4242409999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p56 : Checked 19 s6 43 :=
  ⟨blockSplit (L:=43) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p54.exclusion) p55.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p57 : Checked 19 s6 32 :=
  ⟨blockJump (M:=43) (by decide +kernel) p56.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p58 : Checked 19 s5 32 :=
  ⟨blockTape _ _ 4 0x109 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p59 : Checked 19 s5 31 :=
  ⟨blockSplit (L:=31) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p57.exclusion) p58.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p60 : Checked 19 s5 18 :=
  ⟨blockJump (M:=31) (by decide +kernel) p59.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p61 : Checked 19 s4 18 :=
  ⟨blockTape _ _ 14 0x102640990990909900999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p62 : Checked 19 s4 17 :=
  ⟨blockSplit (L:=17) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p60.exclusion) p61.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p63 : Checked 19 s4 14 :=
  ⟨blockJump (M:=17) (by decide +kernel) p62.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p64 : Checked 19 s3 14 :=
  ⟨blockTape _ _ 10 0x4092640999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p65 : Checked 19 s3 13 :=
  ⟨blockSplit (L:=13) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p63.exclusion) p64.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p66 : Checked 19 s3 12 :=
  ⟨blockJump (M:=13) (by decide +kernel) p65.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p67 : Checked 19 s2 12 :=
  ⟨blockTape _ _ 8 0x109090999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p68 : Checked 19 s2 11 :=
  ⟨blockSplit (L:=11) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p66.exclusion) p67.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p69 : Checked 19 s2 8 :=
  ⟨blockJump (M:=11) (by decide +kernel) p68.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p70 : Checked 19 s1 8 :=
  ⟨blockTape _ _ 6 0x109099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p71 : Checked 19 s1 7 :=
  ⟨blockSplit (L:=7) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p69.exclusion) p70.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p72 : Checked 19 s1 6 :=
  ⟨blockJump (M:=7) (by decide +kernel) p71.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p73 : Checked 19 s28 12 :=
  ⟨blockTape _ _ 48 0x1024990990990909099240266499902409999900266409099990909019999026424409025909409645009909024096659999665999999999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p74 : Checked 19 s29 12 :=
  ⟨blockTape _ _ 27 0x1002640999090249994090264066424241992400999926419109099990909902644242666409990099902642402666664099999910906644099909090999999090909902426642424266666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p75 : Checked 19 s27 12 :=
  ⟨blockTape _ _ 12 0x10909240264242641909999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p76 : Checked 19 s27 11 :=
  ⟨blockSplit (L:=11) (by decide +kernel) (fun _ => p73.exclusion) (fun _ => p74.exclusion) p75.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p77 : Checked 19 s27 8 :=
  ⟨blockJump (M:=11) (by decide +kernel) p76.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p78 : Checked 19 s26 8 :=
  ⟨blockTape _ _ 6 0x424099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p79 : Checked 19 s26 7 :=
  ⟨blockSplit (L:=7) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p77.exclusion) p78.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p80 : Checked 19 s26 6 :=
  ⟨blockJump (M:=7) (by decide +kernel) p79.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p81 : Checked 19 s0 6 :=
  ⟨blockTape _ _ 10 0x40909099090990909999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p82 : Checked 19 s0 5 :=
  ⟨blockSplit (L:=5) (by decide +kernel) (fun _ => p72.exclusion) (fun _ => p80.exclusion) p81.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem root : Missing 19 := p82.exclusion
end T19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem absent_19 : Missing 19 := T19.root

namespace T31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s0 : OneCache.State := ⟨128,243,[],4,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s1 : OneCache.State := ⟨768,1215,[],3,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s2 : OneCache.State := ⟨768,1215,[5],3,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s3 : OneCache.State := ⟨6144,8505,[7,5],3,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s4 : OneCache.State := ⟨73728,93555,[7,5],2,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s5 : OneCache.State := ⟨1032192,1216215,[13,5],2,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s6 : OneCache.State := ⟨18579456,20675655,[17,13,5],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s7 : OneCache.State := ⟨371589120,392837445,[19,17,13],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s8 : OneCache.State := ⟨14120386560,14534985465,[37,17,13],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s9 : OneCache.State := ⟨960186286080,973844026155,[67,37,13],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s10 : OneCache.State := ⟨1044908605440,1061053938945,[73,17,13],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s11 : OneCache.State := ⟨108670494965760,109288555711335,[103,73,17],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s12 : OneCache.State := ⟨29558374630686720,29617198597771785,[271,103,73],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s13 : OneCache.State := ⟨16020639049832202240,16022904441394535685,[541,103,73],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s14 : OneCache.State := ⟨131241075096225400750080,131243610279462641795835,[8191,541,103,73],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s15 : OneCache.State := ⟨9088181968263416551141539840,9088226281021949556436186245,[69247,8191,103,73],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s16 : OneCache.State := ⟨17202030195012455727114485760,17202231242939447922821889285,[131071,8191,541,103,73],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s17 : OneCache.State := ⟨2571772322275142181026524079063040,2571785177513176282805640913775355,[149503,131071,8191,541,103],0,false⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private abbrev s18 : OneCache.State := ⟨73728,93555,[11,7,5],2,true⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p0 : Checked 31 s1 6 :=
  ⟨blockTape _ _ 15 0x42424264240994259999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p1 : Checked 31 s9 68 :=
  ⟨blockTape _ _ 24 0x1091902499099090909002659999994096425099999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p2 : Checked 31 s15 69248 :=
  ⟨blockTape _ _ 23 0x100999090909066664242426642426426499994252640966459 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p3 : Checked 31 s17 149504 :=
  ⟨blockTape _ _ 21 0x40909101996666516402596499 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p4 : Checked 31 s16 149504 :=
  ⟨blockTape _ _ 34 0x1094240099999909404099966466640266502510642514240999596641666416424099909009999902642424266640990919909199990909909099949911266426666645999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p5 : Checked 31 s16 149503 :=
  ⟨blockSplit (L:=149503) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p3.exclusion) p4.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p6 : Checked 31 s16 131072 :=
  ⟨blockJump (M:=149503) (by decide +kernel) p5.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p7 : Checked 31 s14 131072 :=
  ⟨blockTape _ _ 15 0x100999026640266425026411999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p8 : Checked 31 s14 131071 :=
  ⟨blockSplit (L:=131071) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p6.exclusion) p7.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p9 : Checked 31 s14 69248 :=
  ⟨blockJump (M:=131071) (by decide +kernel) p8.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p10 : Checked 31 s14 69247 :=
  ⟨blockSplit (L:=69247) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p2.exclusion) p9.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p11 : Checked 31 s14 8192 :=
  ⟨blockJump (M:=69247) (by decide +kernel) p10.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p12 : Checked 31 s13 8192 :=
  ⟨blockTape _ _ 17 0x40265642402599025906506666659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p13 : Checked 31 s13 8191 :=
  ⟨blockSplit (L:=8191) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p11.exclusion) p12.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p14 : Checked 31 s13 542 :=
  ⟨blockJump (M:=8191) (by decide +kernel) p13.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p15 : Checked 31 s12 542 :=
  ⟨blockTape _ _ 8 0x40959 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p16 : Checked 31 s12 541 :=
  ⟨blockSplit (L:=541) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p14.exclusion) p15.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p17 : Checked 31 s12 272 :=
  ⟨blockJump (M:=541) (by decide +kernel) p16.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p18 : Checked 31 s11 272 :=
  ⟨blockTape _ _ 2 0x4 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p19 : Checked 31 s11 271 :=
  ⟨blockSplit (L:=271) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p17.exclusion) p18.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p20 : Checked 31 s11 104 :=
  ⟨blockJump (M:=271) (by decide +kernel) p19.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p21 : Checked 31 s10 104 :=
  ⟨blockTape _ _ 12 0x40096659 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p22 : Checked 31 s10 103 :=
  ⟨blockSplit (L:=103) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p20.exclusion) p21.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p23 : Checked 31 s10 74 :=
  ⟨blockJump (M:=103) (by decide +kernel) p22.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p24 : Checked 31 s8 74 :=
  ⟨blockTape _ _ 10 0x42406599 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p25 : Checked 31 s8 73 :=
  ⟨blockSplit (L:=73) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p23.exclusion) p24.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p26 : Checked 31 s8 68 :=
  ⟨blockJump (M:=73) (by decide +kernel) p25.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p27 : Checked 31 s8 67 :=
  ⟨blockSplit (L:=67) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p1.exclusion) p26.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p28 : Checked 31 s8 38 :=
  ⟨blockJump (M:=67) (by decide +kernel) p27.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p29 : Checked 31 s7 38 :=
  ⟨blockTape _ _ 8 0x4099090999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p30 : Checked 31 s7 37 :=
  ⟨blockSplit (L:=37) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p28.exclusion) p29.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p31 : Checked 31 s7 20 :=
  ⟨blockJump (M:=37) (by decide +kernel) p30.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p32 : Checked 31 s6 20 :=
  ⟨blockTape _ _ 2 0x4 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p33 : Checked 31 s6 19 :=
  ⟨blockSplit (L:=19) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p31.exclusion) p32.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p34 : Checked 31 s6 18 :=
  ⟨blockJump (M:=19) (by decide +kernel) p33.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p35 : Checked 31 s5 18 :=
  ⟨blockTape _ _ 14 0x4249092409902664099090999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p36 : Checked 31 s5 17 :=
  ⟨blockSplit (L:=17) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p34.exclusion) p35.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p37 : Checked 31 s5 14 :=
  ⟨blockJump (M:=17) (by decide +kernel) p36.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p38 : Checked 31 s4 14 :=
  ⟨blockTape _ _ 12 0x4024999099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p39 : Checked 31 s4 13 :=
  ⟨blockSplit (L:=13) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p37.exclusion) p38.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p40 : Checked 31 s4 12 :=
  ⟨blockJump (M:=13) (by decide +kernel) p39.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p41 : Checked 31 s18 12 :=
  ⟨blockTape _ _ 24 0x409024090264242666409026442644096419412650924249966424242664240999090990902666642426424199909099090490966664241266409264242491999999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p42 : Checked 31 s3 12 :=
  ⟨blockTape _ _ 16 0x42440266402409999999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p43 : Checked 31 s3 11 :=
  ⟨blockSplit (L:=11) (by decide +kernel) (fun _ => p40.exclusion) (fun _ => p41.exclusion) p42.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p44 : Checked 31 s3 8 :=
  ⟨blockJump (M:=11) (by decide +kernel) p43.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p45 : Checked 31 s2 8 :=
  ⟨blockTape _ _ 6 0x10099 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p46 : Checked 31 s2 7 :=
  ⟨blockSplit (L:=7) (by decide +kernel) (skip (by decide +kernel)) (fun _ => p44.exclusion) p45.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p47 : Checked 31 s2 6 :=
  ⟨blockJump (M:=7) (by decide +kernel) p46.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p48 : Checked 31 s0 6 :=
  ⟨blockTape _ _ 10 0x102409910990909999 (by decide +kernel)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
private def p49 : Checked 31 s0 5 :=
  ⟨blockSplit (L:=5) (by decide +kernel) (fun _ => p0.exclusion) (fun _ => p47.exclusion) p48.exclusion⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem root : Missing 31 := p49.exclusion
end T31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem absent_31 : Missing 31 := T31.root

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem member_of_missing {Q : Finset ℕ} {t d : ℕ}
    (res : Family.Support (2^90) Q {d}) (cost : (d+1).factorization 3=1)
    (block : Missing t) : t ∈ Q := by
  by_contra absent
  refine closeBlock (fast_agrees (reject t) (2^90) 1) res cost ?_ block
  intro p hp
  obtain ⟨pr,_,ex⟩ := res.allowed p hp
  simp only [mem_insert,mem_singleton,not_or] at ex
  exact reject_false pr (fun e => absent (e ▸ hp)) ex.1 ex.2.1 ex.2.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000000 in
theorem mandatory {Q : Finset ℕ} {d : ℕ} (res : Family.Support (2^90) Q {d})
    (cost : (d+1).factorization 3=1) : ({5,7,11,13,19,31}:Finset ℕ) ⊆ Q := by
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact member_of_missing res cost absent_5
  · exact member_of_missing res cost absent_7
  · exact member_of_missing res cost absent_11
  · exact member_of_missing res cost absent_13
  · exact member_of_missing res cost absent_19
  · exact member_of_missing res cost absent_31

end Search243.OneLock.FastForcing

end

section

/- Prefixes below 32 in a support with a single reserved prime label. -/

namespace Search243.OneRouting
open Finset Search243.LockCheck.Family

def mandatoryPrimes : Finset ℕ := {5,7,11,13,19,31}

abbrev base : List ℕ := [31,19,13,11,7,5]
abbrev with17 : List ℕ := [31,19,17,13,11,7,5]

/-- The first three cases fix the marked prime. In the last two cases it occurs
later, with its ternary valuation fixed for the remaining search. -/
def Cases (Q : Finset ℕ) (d : ℕ) : Prop :=
  (Prefix Q base 32 ∧ Prefix {d} [11] 32 ∧ d=11) ∨
  (Prefix Q with17 32 ∧ Prefix {d} [11] 32 ∧ d=11) ∨
  (Prefix Q with17 32 ∧ Prefix {d} [17] 32 ∧ d=17) ∨
  (Prefix Q base 32 ∧ Prefix {d} [] 32 ∧ 32≤d ∧ (d+1).factorization 3=1) ∨
  (Prefix Q base 32 ∧ Prefix {d} [] 32 ∧ 32≤d ∧ (d+1).factorization 3=2)

private theorem small_primes : ∀ i : Fin 32, i.val.Prime → (3 < i.val) →
    i.val=5 ∨ i.val=7 ∨ i.val=11 ∨ i.val=13 ∨ i.val=17 ∨
    i.val=19 ∨ i.val=23 ∨ i.val=29 ∨ i.val=31 := by decide

private theorem suffix_cost {H : ℕ} {Q : Finset ℕ} {d : ℕ} {X : List ℕ}
    (res : Support H Q {d}) (px : Prefix Q X 32) (large : 32 ≤ d) :
    (d+1).factorization 3 ≤ MarkedWeights.remaining X := by
  have sub : X.toFinset ⊆ Q := fun _ h => ((px.2 _).mp (List.mem_toFinset.mp h)).1
  have hd : d ∈ Q \ X.toFinset := mem_sdiff.mpr ⟨res.marked (by simp),
    fun h => large.not_gt ((px.2 d).mp (List.mem_toFinset.mp h)).2⟩
  exact (single_le_sum (f:=fun p : ℕ => (p+1).factorization 3) (fun _ _ => Nat.zero_le _) hd).trans
    (MarkedWeights.suffix_le px.1 sub res.ternary)

private theorem singleton_prefix {d : ℕ} (h : d<32) : Prefix {d} [d] 32 := by
  refine ⟨by simp,?_⟩
  intro r
  simp
  omega

private theorem future_prefix {d : ℕ} (h : 32≤d) : Prefix {d} [] 32 := by
  refine ⟨by simp,?_⟩
  intro r
  simp
  omega

theorem route {H : ℕ} {Q : Finset ℕ} {d : ℕ} (res : Support H Q {d})
    (mandatory : mandatoryPrimes ⊆ Q) : Cases Q d := by
  classical
  have h19 : 19 ∈ Q := mandatory (by decide)
  have h5 : 5 ∈ Q := mandatory (by decide)
  have dQ : d ∈ Q := res.marked (by simp)
  have charged := res.charged d (by simp)
  have d5 : d ≠ 5 := by
    rintro rfl
    exact res.unused 5 (by simp) 19 h19 (by decide)
  have no29 : 29 ∉ Q := by
    intro h29
    have led := res.ledger 5 (by decide) (by decide)
    have notmark : 5 ≠ d := Ne.symm d5
    have le : (∑ p ∈ Q, (p+1).factorization 5) ≤ if 5 ∈ Q then 1 else 0 := by
      simpa [h5,notmark] using led
    have same := (OMA.ShiftTreeTail.ordinary_label (by decide : Nat.Prime 5) le).2
      19 h19 29 h29 (by decide) (by decide)
    exact (by decide : 19 ≠ 29) same
  have classify (q : ℕ) (hq : q∈Q) (lt : q<32) :
      q∈base ∨ q=17 := by
    have facts := res.allowed q hq
    have no23 : q ≠ 23 := by
      rintro rfl
      exact facts.2.2 (by decide)
    have choice := small_primes ⟨q,lt⟩ facts.1 facts.2.1
    change q=5 ∨ q=7 ∨ q=11 ∨ q=13 ∨ q=17 ∨ q=19 ∨ q=23 ∨ q=29 ∨ q=31 at choice
    have ne29 : q ≠ 29 := fun e => no29 (e ▸ hq)
    simp only [base,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have base_ok (q : ℕ) (h : q∈base) : q∈Q ∧ q<32 := by
    have core : q∈mandatoryPrimes := by
      simp only [base,List.mem_cons,List.not_mem_nil,or_false] at h
      simp only [mandatoryPrimes,mem_insert,mem_singleton]
      omega
    refine ⟨mandatory core,?_⟩
    simp only [base,List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  have smallMark (h : d<32) : d=11 ∨ d=17 := by
    have incl := classify d dQ h
    simp only [base,List.mem_cons,List.not_mem_nil,or_false] at incl
    omega
  have costpos : 0 < (d+1).factorization 3 :=
    Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero d) (by omega)
  by_cases present : 17 ∈ Q
  · have px : Prefix Q with17 32 := by
      refine ⟨by decide,?_⟩
      intro q
      have eqv : q ∈ with17 ↔ q∈base ∨ q=17 := by
        simp only [with17,base,List.mem_cons,List.not_mem_nil,or_false]
        tauto
      rw [eqv]
      constructor
      · rintro (h|rfl)
        · exact base_ok q h
        · exact ⟨present,by decide⟩
      · rintro ⟨h,l⟩
        exact classify q h l
    have lt : d<32 := by
      by_contra! large
      have le := suffix_cost res px large
      have no : MarkedWeights.remaining with17 = 0 := by decide
      omega
    obtain rfl|rfl := smallMark lt
    · exact Or.inr (Or.inl ⟨px,singleton_prefix lt,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨px,singleton_prefix lt,rfl⟩))
  · have px : Prefix Q base 32 := by
      refine ⟨by decide,?_⟩
      intro q
      refine ⟨base_ok q,?_⟩
      rintro ⟨hq,lt⟩
      exact (classify q hq lt).resolve_right (fun e => present (e ▸ hq))
    by_cases lt : d<32
    · have eq11 := (smallMark lt).resolve_right (fun e => present (e ▸ dQ))
      subst d
      exact Or.inl ⟨px,singleton_prefix lt,rfl⟩
    · have ge : 32 ≤ d := by omega
      have le := suffix_cost res px ge
      have two : MarkedWeights.remaining base = 2 := by decide
      have choices : (d+1).factorization 3 = 1 ∨ (d+1).factorization 3 = 2 := by omega
      apply Or.inr <| Or.inr <| Or.inr ?_
      exact choices.imp (fun h => ⟨px,future_prefix ge,ge,h⟩) (fun h => ⟨px,future_prefix ge,ge,h⟩)

end Search243.OneRouting

end

section

/- Fermat compositeness screening with kernel-reducible modular squaring. -/

namespace FermatChargeScreen

def binary2 (p : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | f+1, e => if e=0 then 1 else
      let x := binary2 p f (e/2)
      if e%2=0 then (x*x)%p else (2*x*x)%p

def failsFermat (p : Nat) : Bool :=
  decide (2 < p ∧ p < 2^61) && binary2 p 62 (p-1) != 1

theorem binary2_eq {p f e : ℕ} (hp : 1 < p) (h : e < 2^f) :
    binary2 p f e = (2^e) % p := by
  induction f generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he,binary2,Nat.mod_eq_of_lt hp]
  | succ f ih =>
    by_cases ez : e=0
    · simp [ez,binary2,Nat.mod_eq_of_lt hp]
    rw [binary2,if_neg ez]
    have se : e/2 < 2^f := by rw [pow_succ] at h; omega
    have hx : binary2 p f (e/2) ≡ 2^(e/2) [MOD p] := by
      rw [ih se]
      exact Nat.mod_mod _ _
    split_ifs with ev
    · calc
        _ = (2^(e/2)*2^(e/2)) % p := hx.mul hx
        _ = _ := by rw [←pow_add]; congr 2; omega
    · calc
        _ = (2*2^(e/2)*2^(e/2)) % p := ((Nat.ModEq.refl 2).mul hx).mul hx
        _ = _ := by
          rw [mul_assoc,←pow_add,mul_comm 2 _,←pow_succ]
          congr 2
          omega

theorem failsFermat_prime {p : ℕ} (hp : p.Prime) : failsFermat p = false := by
  by_cases h : 2 < p ∧ p < 2^61
  · have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have modp := Nat.ModEq.pow_totient cop
    rw [Nat.totient_prime hp] at modp
    have one : 2^(p-1)%p = 1 := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] using modp
    have exp : p-1 < 2^62 := by omega
    simp [failsFermat,h,binary2_eq hp.one_lt exp,one]
  · unfold failsFermat
    rw [decide_eq_false h]
    rfl

private def bad (p m : Nat) : Bool := decide (1 < p.gcd m ∧ p.gcd m < p)
private theorem bad_false {p : Nat} (hp : p.Prime) (m : Nat) : bad p m = false := by
  rcases hp.eq_one_or_self_of_dvd (p.gcd m) (Nat.gcd_dvd_left _ _) with e | e <;> simp [bad,e]
def reject (p : Nat) : Bool :=
  p == 23 || p == 137 || p == 547 || bad p 307444891294245705 || bad p 66360244323288571876159650561595147095 || bad p 129 || failsFermat p

theorem reject_false {p : Nat} (hp : p.Prime) (h23 : p ≠ 23) (h137 : p ≠ 137)
    (h547 : p ≠ 547) : reject p = false := by
  simp [reject,h23,h137,h547,bad_false hp,failsFermat_prime hp]

end FermatChargeScreen

end

section

/- The unit-charge support has four possible small-prime heads.  Only the
six compulsory-prime certificates and the absent-37-and-43 certificate enter
this routing argument. -/

namespace Search243.OneLock.CutFork
open Finset LockCheck

private abbrev o := fastOps FermatChargeScreen.reject (2^90) 1
private abbrev s := OneCache.fromPrefix OneRouting.base []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem tail_absent : Block o s 44 :=
  blockTape _ _ 22 0x424242409990099026409090990909999092424990909901906664266640992409926449092426499099090992424924249905999099999 (by decide +kernel)

private theorem firstJump : o.jump s 32 = 37 := by decide +kernel
private theorem secondJump : o.jump s 38 = 43 := by decide +kernel

theorem later_one_forces_37_or_43 {Q : Finset ℕ} {d : ℕ}
    (res : Family.Support (2^90) Q {d}) (cost : (d+1).factorization 3=1)
    (px : Prefix Q OneRouting.base 32) (pz : Prefix {d} [] 32) :
    37 ∈ Q ∨ 43 ∈ Q := by
  classical
  by_cases h37 : 37 ∈ Q
  · exact Or.inl h37
  by_cases h43 : 43 ∈ Q
  · exact Or.inr h43
  exfalso
  have accepted (p : ℕ) (hp : p ∈ Q) : FermatChargeScreen.reject p=false := by
    obtain ⟨pr,_,ex⟩ := res.allowed p hp
    simp only [mem_insert,mem_singleton,not_or] at ex
    exact FermatChargeScreen.reject_false pr ex.1 ex.2.1 ex.2.2
  have rules := validOfAgrees res cost accepted (fast_agrees FermatChargeScreen.reject (2^90) 1)
  have start : Represents OneCache.fromPrefix Q d s 32 :=
    ⟨by decide,OneRouting.base,[],rfl,px,pz,by decide⟩
  have at37 := rules.jump s 32 start
  change Represents OneCache.fromPrefix Q d s (o.jump s 32) at at37
  rw [firstJump] at at37
  have at38 := rules.absent s 37 at37 h37
  have at43 := rules.jump s 38 at38
  change Represents OneCache.fromPrefix Q d s (o.jump s 38) at at43
  rw [secondJump] at at43
  exact tail_absent d Q _ rules (rules.absent s 43 at43 h43)

end Search243.OneLock.CutFork


namespace OMA.UnitRoute
open Finset Search243 Search243.LockCheck Search243.OneLock

abbrev core : Finset ℕ := OneRouting.mandatoryPrimes
abbrev has37 : Finset ℕ := insert 37 core
abbrev has43 : Finset ℕ := insert 43 core
abbrev hasBoth : Finset ℕ := insert 43 has37

def Later (Q X : Finset ℕ) (d : ℕ) : Prop :=
  X ⊆ Q ∧ d ∈ Q \ X ∧ ∀ p ∈ Q \ X, 47 ≤ p

private theorem below47 : ∀ i : Fin 47, 32 ≤ i.val → i.val.Prime →
    i.val = 37 ∨ i.val = 41 ∨ i.val = 43 := by decide

private theorem base_mem (p : ℕ) : p ∈ OneRouting.base ↔ p ∈ core := by
  simp only [OneRouting.base,core,OneRouting.mandatoryPrimes,List.mem_cons,
    List.not_mem_nil,mem_insert,mem_singleton,or_false]
  tauto

private theorem with17_mem (p : ℕ) : p ∈ OneRouting.with17 ↔ p ∈ core ∨ p=17 := by
  simp only [OneRouting.with17,core,OneRouting.mandatoryPrimes,List.mem_cons,
    List.not_mem_nil,mem_insert,mem_singleton,or_false]
  tauto

private theorem late_head {Q : Finset ℕ} {d : ℕ} (res : Family.Support (2^90) Q {d})
    (cost : (d+1).factorization 3=1) (px : Prefix Q OneRouting.base 32)
    (pz : Prefix {d} [] 32) (dl : 32 ≤ d) (mandatory : core ⊆ Q) :
    Later Q has37 d ∨ Later Q has43 d ∨ Later Q hasBoth d := by
  have dQ : d ∈ Q := res.marked (by simp)
  have no41 : 41 ∉ Q := by
    intro h41
    have h13 : 13 ∈ Q := mandatory (by decide)
    have led := ordinaryLedger res 7 (by decide) (by decide)
    have same := (OMA.ShiftTreeTail.ordinary_label (by decide : Nat.Prime 7) led).2
      13 h13 41 h41 (by decide) (by decide)
    exact (by decide : 13 ≠ 41) same
  have choices (q : ℕ) (hq : q∈Q) (lt : q<47) : q∈core ∨ q=37 ∨ q=43 := by
    by_cases small : q<32
    · exact Or.inl ((base_mem q).mp ((px.2 q).mpr ⟨hq,small⟩))
    have lower : 32 ≤ q := by omega
    obtain eq|eq|eq := below47 ⟨q,lt⟩ lower (res.allowed q hq).1
    · exact Or.inr (Or.inl eq)
    · exact False.elim (no41 (eq ▸ hq))
    · exact Or.inr (Or.inr eq)
  have late : 47 ≤ d := by
    by_contra! lt
    have ch := res.charged d (by simp)
    rcases choices d dQ lt with hc|e|e
    · exact (Nat.not_lt_of_le dl) ((px.2 d).mp ((base_mem d).mpr hc)).2
    · omega
    · omega
  have among := CutFork.later_one_forces_37_or_43 res cost px pz
  have build (X : Finset ℕ) (sub : X⊆Q) (short : ∀i∈X, i<47)
      (closed : ∀i∈Q, i<47 → i∈X) : Later Q X d := by
    refine ⟨sub,mem_sdiff.mpr ⟨dQ,fun h => (Nat.not_lt_of_le late) (short d h)⟩,?_⟩
    intro p hp
    by_contra! h
    exact (mem_sdiff.mp hp).2 (closed p (mem_sdiff.mp hp).1 h)
  by_cases a : 37∈Q
  · by_cases b : 43∈Q
    · refine Or.inr (Or.inr (build hasBoth (insert_subset b (insert_subset a mandatory)) (by decide) ?_))
      intro p hp lt
      rcases choices p hp lt with c|rfl|rfl <;> simp_all [hasBoth,has37]
    · refine Or.inl (build has37 (insert_subset a mandatory) (by decide) ?_)
      intro p hp lt
      rcases choices p hp lt with c|rfl|rfl <;> simp_all [has37]
  · have b := among.resolve_left a
    refine Or.inr (Or.inl (build has43 (insert_subset b mandatory) (by decide) ?_))
    intro p hp lt
    rcases choices p hp lt with c|rfl|rfl <;> simp_all [has43]

theorem route {Q : Finset ℕ} {d : ℕ} (res : Family.Support (2^90) Q {d})
    (cost : (d+1).factorization 3=1) :
    (d = 11 ∧ core ⊆ Q ∧ (∀ q∈Q\core, q=17 ∨ 32 ≤ q)) ∨
      Later Q has37 d ∨ Later Q has43 d ∨ Later Q hasBoth d := by
  have mandatory := FastForcing.mandatory res cost
  have withBase (px : Prefix Q OneRouting.base 32) :
      ∀ q∈Q\core, q=17 ∨ 32 ≤ q := by
    intro q hq
    by_cases h : 32 ≤ q
    · exact Or.inr h
    · exact False.elim ((mem_sdiff.mp hq).2 ((base_mem q).mp
          ((px.2 q).mpr ⟨(mem_sdiff.mp hq).1,by omega⟩)))
  have withExtra (px : Prefix Q OneRouting.with17 32) :
      ∀ q∈Q\core, q=17 ∨ 32 ≤ q := by
    intro q hq
    by_cases h : 32 ≤ q
    · exact Or.inr h
    · exact Or.inl (((with17_mem q).mp
        ((px.2 q).mpr ⟨(mem_sdiff.mp hq).1,by omega⟩)).resolve_left (mem_sdiff.mp hq).2)
  rcases OneRouting.route res mandatory with h|h|h|h|h
  · exact Or.inl ⟨h.2.2,mandatory,withBase h.1⟩
  · exact Or.inl ⟨h.2.2,mandatory,withExtra h.1⟩
  · have eq := h.2.2
    subst d
    exact False.elim ((by decide +kernel : (17+1).factorization 3 ≠ 1) cost)
  · exact Or.inr (late_head res cost h.1 h.2.1 h.2.2.1 mandatory)
  · have bad := h.2.2.2
    omega

end OMA.UnitRoute

end

section

/- Arithmetic interface for ruling out a support with one reserved prime. -/

namespace OMA.CompositeLocks
open Finset

def OneLockGap (H : ℕ) : Prop :=
  ∀ (Q D : Finset ℕ) (N : ℕ),
    (∀ p ∈ Q, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) →
    D ⊆ Q → D.card = 1 → (∀ d ∈ D, d % 3 = 2) →
    (∏ d ∈ D, d) * (∏ p ∈ Q, (p+1)) ∣ 2^N * 81 * (∏ p ∈ Q, p) →
    (243/128 : ℚ) * ((H : ℚ)/(H+1)) ≤ (∏ p ∈ Q, (((p : ℚ)+1)/p)) →
    (∏ p ∈ Q, (((p : ℚ)+1)/p)) < (243/128 : ℚ) →
    False

/-- Every reserved label has already spent its only copy in the supplier balance. -/
theorem locked_labels_unused {D Q : Finset ℕ} (sub : D ⊆ Q)
    (pr : ∀ p ∈ Q, p.Prime ∧ 3 < p)
    (charged : ∀ d ∈ D, d%3 = 2)
    (ledger : ∀ r : ℕ, r.Prime → 5 ≤ r →
      (∑ p ∈ Q, (p+1).factorization r) ≤ if r ∈ Q \ D then 1 else 0) :
    ∀ d ∈ D, ∀ p ∈ Q, ¬ d ∣ p+1 := by
  intro d hd p hp dvd
  obtain ⟨prime, large⟩ := pr d (sub hd)
  have mod := charged d hd
  have cap := ledger d prime (by omega)
  have zero : (∑ s ∈ Q, (s+1).factorization d) ≤ 0 := by simpa [hd] using cap
  have pos := prime.factorization_pos_of_dvd (Nat.succ_ne_zero p) dvd
  have le := Finset.single_le_sum (f := fun s : ℕ => (s+1).factorization d)
    (fun _ _ => Nat.zero_le _) hp
  exact (Nat.not_lt_zero _) (pos.trans_le (le.trans zero))

end OMA.CompositeLocks

end

section

/- Relate the two separate children to checker certificates with an exact charge. -/

namespace OMA.CompositeOneNumerical
open Finset Search243.LockCheck.Family

theorem support_of_divides {Q : Finset ℕ} {d N : ℕ}
    (allowed : ∀ p∈Q,p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) (hd : d∈Q) (ch : d%3=2)
    (divides : d*(∏ p∈Q,(p+1)) ∣ 2^N*81*(∏ p∈Q,p))
    (lo : (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ ∏ p∈Q, (((p:ℚ)+1)/p))
    (hi : (∏ p∈Q, (((p:ℚ)+1)/p)) < (243/128:ℚ)) : Support (2^90) Q {d} := by
  have sub : ({d}:Finset ℕ) ⊆ Q := singleton_subset_iff.mpr hd
  have prime (p : ℕ) (hp : p∈Q) := And.intro (allowed p hp).1 (allowed p hp).2.1
  have charge : ∀ r∈({d}:Finset ℕ),r%3=2 := by simpa using ch
  obtain ⟨budget,ledger⟩ := CompositeLocks.locked_ledger (N:=N) sub prime (by simpa using divides)
  exact ⟨allowed,sub,charge,CompositeLocks.locked_labels_unused sub prime charge ledger,
    budget,ledger,by exact_mod_cast lo,hi⟩

end OMA.CompositeOneNumerical

end

section

namespace OMA.UnitRoute
open Finset

theorem support_forcing :
  ∀ (Q : Finset ℕ) (d N : ℕ),
    (∀ p∈Q, p.Prime ∧ 3<p ∧ p∉({23,137,547}:Finset ℕ)) →
    d∈Q → d%3=2 → (d+1).factorization 3=1 →
    d*(∏ p∈Q,(p+1)) ∣ 2^N*81*(∏ p∈Q,p) →
    (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (∏ p∈Q, (((p:ℚ)+1)/p)) →
    (∏ p∈Q, (((p:ℚ)+1)/p)) < (243/128:ℚ) →
    ({5,7,11,13,19,31}:Finset ℕ) ⊆ Q ∧
      ((d=11 ∧ ∀ q∈Q\({5,7,11,13,19,31}:Finset ℕ), q=17 ∨ 32≤q) ∨
       (d∉({5,7,11,13,19,31}:Finset ℕ) ∧ 47≤d ∧ (37∈Q ∨ 43∈Q) ∧
        ∀ q∈Q\({5,7,11,13,19,31,37,43}:Finset ℕ), 47≤q)) := by
  intro Q d N allowed hd ch val div lo hi
  have support := OMA.CompositeOneNumerical.support_of_divides allowed hd ch div lo hi
  have step (Y : Finset ℕ) (route : OMA.UnitRoute.Later Q Y d)
      (base : ({5,7,11,13,19,31}:Finset ℕ) ⊆ Y)
      (large : Y ⊆ ({5,7,11,13,19,31,37,43}:Finset ℕ))
      (choice : 37∈Y ∨ 43∈Y) :
      ({5,7,11,13,19,31}:Finset ℕ) ⊆ Q ∧ d∉({5,7,11,13,19,31}:Finset ℕ) ∧
        47≤d ∧ (37∈Q ∨ 43∈Q) ∧
        ∀q∈Q\({5,7,11,13,19,31,37,43}:Finset ℕ), 47≤q := by
    obtain ⟨sub,mark,cut⟩ := route
    refine ⟨base.trans sub,fun h => (mem_sdiff.mp mark).2 (base h),cut d mark,
      choice.imp (fun h => sub h) (fun h => sub h),?_⟩
    intro q hq
    exact cut q (mem_sdiff.mpr ⟨(mem_sdiff.mp hq).1,fun m => (mem_sdiff.mp hq).2 (large m)⟩)
  rcases OMA.UnitRoute.route support val with h|h|h|h
  · exact ⟨h.2.1,Or.inl ⟨h.1,h.2.2⟩⟩
  · obtain ⟨sub,tail⟩ := step _ h (by decide) (by decide) (by decide)
    exact ⟨sub,Or.inr tail⟩
  · obtain ⟨sub,tail⟩ := step _ h (by decide) (by decide) (by decide)
    exact ⟨sub,Or.inr tail⟩
  · obtain ⟨sub,tail⟩ := step _ h (by decide) (by decide) (by decide)
    exact ⟨sub,Or.inr tail⟩

end OMA.UnitRoute

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R1.H1 := OMA.UnitRoute.support_forcing
