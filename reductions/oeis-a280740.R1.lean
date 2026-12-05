import OMAStatements.S_oeis_a280740

/-!
# The four exceptional records of the cup-of-coffee sequence

The cup-of-coffee sequence takes the earliest possible unused positive integer, subject to every prime dividing terms in consecutive runs of exactly two. A280740 records the smallest positive integer still missing after each step. Sloane conjectures that these records list every prime in order, with exactly four exceptions equal to 25.

This file proves two of the four registered conclusions outright. The exceptional record equals 25 precisely at indices 31, 32, 33 and 34. The records are nondecreasing for all indices, so their prime values occur in order. The initial calculation certifies the defining minimality at each step against all smaller choices and checks the first 39 records inside Lean.

The infinite lexicographic definition has exactly one solution and is equivalent at each step to a decidable finite condition. Every locally legal prefix, including every actual greedy prefix, can be completed to a valid permutation of all positive integers. Any prescribed unused positive integer can be placed exactly three positions after that prefix, and its two preceding spacers can both exceed any chosen bound. One permutation completion per prefix of length N reaches every m by position N+3m. These completion theorems do not assert that the greedy sequence itself is surjective.

Numbers with the same prime divisors can enter the greedy sequence only in increasing order. This proves Sloane's square criterion for greedy surjectivity against the registered definition. The entire conjecture is equivalent to two outstanding conditions: the underlying sequence reaches every positive square, and after index 39 every strict increase of the smallest missing number lands on the next prime. Both directions of the reduction are proved.

Sources: https://oeis.org/A280740 and https://oeis.org/A280864 . The square criterion is Theorem 5 of N. J. A. Sloane, Properties of A280864 (2017), https://oeis.org/A280864/a280864_5.txt .
-/

namespace CoffeePairs

private def last (l : List ℕ) := l.headD 1
private def prev (l : List ℕ) := (l.drop 1).headD 1

private def localRule (y x z : ℕ) : Prop := ∀ p ∈ x.primeFactors, (p ∣ y ↔ ¬ p ∣ z)

private def allowed (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ localRule (prev l) (last l) m

private def clean : List ℕ → Prop
  | [] => True
  | x :: xs => clean xs ∧ allowed xs x

private def required (y x : ℕ) := (x.primeFactors.filter (fun p => ¬p ∣ y)).prod id

theorem required_pos (y x : ℕ) : 0 < required y x := by
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

theorem required_spec {p y x : ℕ} (hp : p.Prime) :
    p ∣ required y x ↔ p ∈ x.primeFactors ∧ ¬p ∣ y := by
  unfold required
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨qf,qn⟩ := Finset.mem_filter.mp hq
    have e : p=q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors qf)).1 h
    simpa [e] using And.intro qf qn
  · intro h
    exact ⟨p,Finset.mem_filter.mpr h,dvd_rfl⟩

theorem last_pos {l : List ℕ} (hl : clean l) : 0 < last l := by
  cases l with
  | nil => decide
  | cons x xs => exact hl.2.1

/-- Two new terms suffice to place any prescribed positive, unused target next.
The same construction gives infinitely many choices of spacer primes. -/
theorem insert_after_two {l : List ℕ} (hl : clean l) {m : ℕ} (hm : 0 < m) (unused : m ∉ l)
    (B : ℕ) : ∃ z w : ℕ, B < z ∧ B < w ∧ clean (m :: w :: z :: l) := by
  let R := required (prev l) (last l)
  obtain ⟨q,hq,qpr⟩ := Nat.exists_infinite_primes (max B (max m (max (last l) (l.sum+R))) + 1)
  have lastlt : last l < q := by omega
  have mlt : m < q := by omega
  have blt : B < q := by omega
  have slt : l.sum < q := by omega
  have rlt : R < q := by omega
  have rp : 0 < R := required_pos _ _
  have lb : q ≤ R*q := by simpa using Nat.mul_le_mul_right q (show 1≤R by omega)
  have qb : q < q*q := by nlinarith [qpr.two_le]
  have neq : R*q ≠ q*q := by nlinarith [Nat.mul_lt_mul_of_pos_right rlt qpr.pos]
  have newval (v : ℕ) (hv : q≤v) : v ∉ l := by
    intro h
    have := List.single_le_sum (fun (i : ℕ) (_ : i∈l) => Nat.zero_le i) v h
    omega
  have zx : allowed l (R*q) := by
    refine ⟨Nat.mul_pos rp qpr.pos,newval _ lb,?_⟩
    intro p hpx
    have pp := Nat.prime_of_mem_primeFactors hpx
    have dp := Nat.dvd_of_mem_primeFactors hpx
    have pl : p < q := (Nat.le_of_dvd (last_pos hl) dp).trans_lt lastlt
    have nq : ¬p∣q := fun h => pl.ne ((Nat.prime_dvd_prime_iff_eq pp qpr).1 h)
    rw [pp.dvd_mul, or_iff_left nq]
    change p ∣ prev l ↔ ¬ p ∣ required (prev l) (last l)
    rw [required_spec pp]
    simp [hpx]
  have wz : allowed (R*q::l) (q*q) := by
    refine ⟨Nat.mul_pos qpr.pos qpr.pos,?_,?_⟩
    · simp [neq.symm,newval _ qb.le]
    · intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have d : p ∣ R*q := Nat.dvd_of_mem_primeFactors hp
      change p ∣ last l ↔ ¬p ∣ q*q
      rw [pp.dvd_mul,or_self, Nat.prime_dvd_prime_iff_eq pp qpr]
      constructor
      · intro px e
        subst p
        have := Nat.le_of_dvd (last_pos hl) px
        omega
      · intro ne
        have dR := (pp.dvd_mul.mp d).resolve_right (fun pdiv => ne ((Nat.prime_dvd_prime_iff_eq pp qpr).1 pdiv))
        exact Nat.dvd_of_mem_primeFactors ((required_spec pp).1 dR).1
  have mw : allowed (q*q :: R*q :: l) m := by
    refine ⟨hm,by simp [show m≠q*q by omega,show m≠R*q by omega,unused],?_⟩
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have d : p ∣ q*q := Nat.dvd_of_mem_primeFactors hp
    have e := (Nat.prime_dvd_prime_iff_eq pp qpr).1 ((pp.dvd_mul.mp d).elim id id)
    subst p
    change q∣R*q ↔ ¬q∣m
    exact iff_of_true (dvd_mul_left q R) (fun h => (Nat.le_of_dvd hm h).not_gt mlt)
  exact ⟨R*q,q*q,by omega,by omega,⟨⟨⟨hl,zx⟩,wz⟩,mw⟩⟩

end CoffeePairs

namespace CoffeePairs

theorem clean_drop {l : List ℕ} (cl : clean l) (k : ℕ) : clean (l.drop k) := by
  induction k generalizing l with
  | zero => simpa using cl
  | succ k ih => cases l with
    | nil => trivial
    | cons a l => exact ih cl.1

theorem clean_nodup {l : List ℕ} (cl : clean l) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih => exact List.nodup_cons.mpr ⟨cl.2.2.1,ih cl.1⟩


private theorem extend (l : List ℕ) (cl : clean l) (m : ℕ) (hm : 0 < m) :
    ∃ s : List ℕ, s.length=3 ∧ clean (s++l) ∧ m ∈ s++l := by
  by_cases old : m ∈ l
  · have fresh : l.sum+1 ∉ l := by
      intro mem
      have := List.single_le_sum (fun (i : ℕ) (_ : i∈l) => Nat.zero_le i) (l.sum+1) mem
      omega
    obtain ⟨z,w,_,_,good⟩ := insert_after_two cl (Nat.succ_pos l.sum) fresh 0
    exact ⟨[l.sum+1,w,z],rfl,good,by simp [old]⟩
  · obtain ⟨z,w,_,_,good⟩ := insert_after_two cl hm old 0
    exact ⟨[m,w,z],rfl,good,by simp⟩

private noncomputable def stages (l : List ℕ) (cl : clean l) : ℕ → {s : List ℕ // clean s}
  | 0 => ⟨l,cl⟩
  | n+1 =>
    let t := stages l cl n
    let u := extend t.val t.property (n+1) (Nat.succ_pos n)
    ⟨u.choose++t.val,u.choose_spec.2.1⟩

/-- Every clean prefix, including every greedy prefix, extends to an enumeration
of all positive integers. The completion reaches m within at most 3m further terms. -/
theorem permutation_completion (l : List ℕ) (cl : clean l) :
    ∃ b : ℕ → ℕ, (∀ n, clean (((List.range n).map b).reverse)) ∧
      (List.range l.length).map b=l.reverse ∧
      ∀ m, 0 < m → ∃ i<l.length+3*m, b i=m := by
  let R := stages l cl
  let U := fun n => (extend (R n).val (R n).property (n+1) (Nat.succ_pos n)).choose
  have ex (n : ℕ) := (extend (R n).val (R n).property (n+1) (Nat.succ_pos n)).choose_spec
  have step (n : ℕ) : (R (n+1)).val=U n++(R n).val := rfl
  have len (n : ℕ) : (R n).val.length=l.length+3*n := by
    induction n with
    | zero => simp [R,stages]
    | succ n ih => rw [step,List.length_append,(ex n).1,ih]; omega
  let F := fun k => (R k).val.reverse
  have fl (k : ℕ) : (F k).length=l.length+3*k := by simpa [F] using len k
  have fs (k : ℕ) : F (k+1)=F k++(U k).reverse := by simp [F,step]
  let val := fun (k i : ℕ) => ((F k)[i]?).getD 0
  have stable {s t i : ℕ} (st : s≤t) (hi : i<l.length+3*s) : val t i=val s i := by
    induction t,st using Nat.le_induction with
    | base => rfl
    | succ t le ih =>
      have hit : i<(F t).length := by rw [fl]; omega
      dsimp only [val] at *
      rw [fs, List.getElem?_append_left hit,ih]
  let b := fun i => val (i+1) i
  have agrees (k i : ℕ) (hi : i<l.length+3*k) : b i=val k i := by
    rcases le_total k (i+1) with h|h
    · exact stable h hi
    · exact (stable h (by omega)).symm
  have pref {n k : ℕ} (hn : n≤l.length+3*k) : (List.range n).map b=(F k).take n := by
    apply List.ext_getElem
    · simp [fl,Nat.min_eq_left hn]
    · intro i hi hj
      have ii : i<n := by simpa using hi
      have hit : i<(F k).length := (fl k) ▸ (by omega)
      simp [List.getElem_take,agrees k i (by omega),val,List.getElem?_eq_getElem hit]
  refine ⟨b,?_,?_,?_⟩
  · intro n
    rw [pref (k:=n) (by omega),show F n=(R n).val.reverse from rfl,List.take_reverse,List.reverse_reverse]
    exact clean_drop (R n).property _
  · have h := pref (n:=l.length) (k:=0) (by omega)
    change (List.range l.length).map b=l.reverse.take l.length at h
    rwa [List.take_of_length_le (by simp)] at h
  · intro m np
    have nz : m≠0 := np.ne'
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have contains : n+1∈F (n+1) := List.mem_reverse.mpr ((ex n).2.2)
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp contains
    rw [fl] at hi
    exact ⟨i,hi,by rw [agrees _ _ hi]; simpa [val,List.getElem?_eq_getElem (show i<(F (n+1)).length by rwa [fl])] using eq⟩

end CoffeePairs

namespace CoffeePairs
open OMA.S_oeis_a280740

private def hist (b : ℕ → ℕ) (n : ℕ) := ((List.range n).map b).reverse

private def pad (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => b i

theorem hist_zero (b : ℕ → ℕ) : hist b 0 = [] := rfl

theorem hist_step (b : ℕ → ℕ) (n : ℕ) : hist b (n+1) = b n :: hist b n := by
  simp [hist,List.range_succ]

theorem mem_hist {b : ℕ → ℕ} {n m : ℕ} : m ∈ hist b n ↔ ∃ i < n, b i=m := by
  simp [hist]

theorem pad_valid {b : ℕ → ℕ} (h : ∀ n, clean (hist b n)) : Valid (pad b) := by
  have st (n : ℕ) : allowed (hist b n) (b n) := by
    have c := h (n+1)
    rw [hist_step] at c
    exact c.2
  have distinct {i j : ℕ} (hij : i<j) : b i ≠ b j := by
    intro e
    exact (st j).2.1 (mem_hist.mpr ⟨i,hij,e⟩)
  refine ⟨rfl,?_,?_,?_⟩
  · rintro (_|i) (_|j) hi hj eq <;> try omega
    change b i=b j at eq
    rcases lt_trichotomy i j with lt|eq'|gt
    · exact (distinct lt eq).elim
    · omega
    · exact (distinct gt eq.symm).elim
  · rintro (_|i) hi
    · omega
    · exact (st i).1
  · rintro p hp (_|i) hi hd
    · omega
    · have local' := (st (i+1)).2.2
      rw [hist_step] at local'
      have mem : p ∈ (b i).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,(st i).1.ne'⟩
      have rule := local' p mem
      change (p ∣ last (hist b i) ↔ ¬p ∣ b (i+1)) at rule
      cases i with
      | zero => simpa [last,hist_zero,pad,hp.not_dvd_one] using rule
      | succ i => simpa [hist_step,last,pad] using rule

theorem valid_hist {f : ℕ → ℕ} (hf : Valid f) (n : ℕ) :
    clean (hist (fun i => f (i+1)) n) := by
  let b := fun i => f (i+1)
  obtain ⟨_,inj,pos,rule⟩ := hf
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [hist_step]
    refine ⟨ih,pos _ (by omega),?_,?_⟩
    · intro mem
      obtain ⟨i,hi,e⟩ := mem_hist.mp mem
      have := inj (i+1) (n+1) (by omega) (by omega) e
      omega
    · cases n with
      | zero => simp [localRule,last,hist_zero]
      | succ n =>
        rw [hist_step]
        intro p hp
        have pp := Nat.prime_of_mem_primeFactors hp
        have rel := rule p pp (n+1) (by omega) (Nat.dvd_of_mem_primeFactors hp)
        change p ∣ last (hist (fun i => f (i+1)) n) ↔ ¬p∣f (n+1+1)
        cases n with
        | zero => simpa [last,hist_zero,pp.not_dvd_one] using rel
        | succ n => simpa [last,hist_step] using rel

theorem extend_prefix (l : List ℕ) (hl : clean l) :
    ∃ f : ℕ → ℕ, Valid f ∧ hist (fun i => f (i+1)) l.length = l ∧
      ∀ m > 0, ∃ i, 1 ≤ i ∧ i ≤ l.length+3*m ∧ f i=m := by
  obtain ⟨b,all,ag,cover⟩ := permutation_completion l hl
  refine ⟨pad b,pad_valid all,?_,?_⟩
  · change ((List.range l.length).map b).reverse = l
    simp [ag]
  · intro m hm
    obtain ⟨i,hi,e⟩ := cover m hm
    exact ⟨i+1,by omega,by omega,e⟩

end CoffeePairs

namespace CoffeePairs
open OMA.S_oeis_a280740

private def past (f : ℕ → ℕ) := hist (fun i => f (i+1))

theorem past_len (f : ℕ → ℕ) (n : ℕ) : (past f n).length = n := by simp [past,hist]

theorem hist_eq {b c : ℕ → ℕ} {n : ℕ} : hist b n = hist c n ↔ ∀ i < n, b i=c i := by
  induction n with
  | zero => simp [hist_zero]
  | succ n ih =>
    rw [hist_step,hist_step,List.cons.injEq,ih]
    constructor
    · rintro ⟨e,h⟩ i hi
      rcases eq_or_lt_of_le (show i ≤ n by omega) with rfl|lt
      · exact e
      · exact h _ lt
    · intro h
      exact ⟨h n (by omega),fun i hi => h i (by omega)⟩

private def possible (S : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {v | ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i=S i) ∧ f n=v}

theorem possible_step {S : ℕ → ℕ} (h0 : S 0=0) {n : ℕ} (cl : clean (past S n)) :
    possible S (n+1) = {v | allowed (past S n) v} := by
  ext v
  constructor
  · rintro ⟨f,hf,ag,rfl⟩
    have c := valid_hist hf (n+1)
    rw [hist_step] at c
    have match' : past f n = past S n := hist_eq.2 (fun i hi => ag (i+1) (by omega))
    change allowed (past S n) (f (n+1))
    rw [← match']
    exact c.2
  · intro hv
    have c : clean (v::past S n) := ⟨cl,hv⟩
    obtain ⟨f,hf,history,_⟩ := extend_prefix _ c
    rw [List.length_cons,past_len,hist_step,List.cons.injEq] at history
    refine ⟨f,hf,?_,history.1⟩
    rintro (_|i) hi
    · exact hf.1.trans h0.symm
    · exact hist_eq.1 history.2 i (by omega)

theorem possible_zero (S : ℕ → ℕ) : possible S 0 = {0} := by
  ext v
  constructor
  · rintro ⟨f,hf,_,rfl⟩
    exact hf.1
  · rintro rfl
    obtain ⟨f,hf,_,_⟩ := extend_prefix [] (by trivial)
    exact ⟨f,hf,by omega,hf.1⟩

theorem exists_allowed {l : List ℕ} (hl : clean l) : ∃ z, allowed l z := by
  have fresh : l.sum+1 ∉ l := by
    intro h
    have := List.single_le_sum (fun (i : ℕ) (_ : i∈l) => Nat.zero_le i) (l.sum+1) h
    omega
  obtain ⟨z,w,_,_,g⟩ := insert_after_two hl (Nat.succ_pos l.sum) fresh 0
  exact ⟨z,g.1.1.2⟩

theorem lex_local {S : ℕ → ℕ} (h : IsLexEarliest S) :
    S 0=0 ∧ ∀ n, clean (past S n) ∧ IsLeast {z | allowed (past S n) z} (S (n+1)) := by
  have start := h 0
  change S 0 = sInf (possible S 0) at start
  rw [possible_zero,csInf_singleton] at start
  have step (n : ℕ) (c : clean (past S n)) : IsLeast {z | allowed (past S n) z} (S (n+1)) := by
    have e := h (n+1)
    change S (n+1) = sInf (possible S (n+1)) at e
    rw [possible_step start c] at e
    rw [e]
    exact ⟨Nat.sInf_mem (exists_allowed c), fun _ hz => Nat.sInf_le hz⟩
  refine ⟨start,?_⟩
  intro n
  have all : ∀ i, clean (past S i) := by
    intro i
    induction i with
    | zero => trivial
    | succ i ih =>
      change clean (hist _ (i+1))
      rw [hist_step]
      exact ⟨ih,(step i ih).1⟩
  exact ⟨all n,step n (all n)⟩

end CoffeePairs

namespace CoffeePairs
open OMA.S_oeis_a280740

theorem missing_spec (S : ℕ → ℕ) (n : ℕ) : IsLeast {m | 0 < m ∧ m∉past S n} (r S n) := by
  have miss (m : ℕ) : (∀ j, 1 ≤ j → j ≤ n → S j ≠ m) ↔ m ∉ past S n := by
    change _ ↔ m ∉ hist _ _
    rw [mem_hist]
    constructor
    · rintro h ⟨i,hi,e⟩
      exact h (i+1) (by omega) (by omega) e
    · rintro h (_|j) hj hn e
      · omega
      · exact h ⟨j,by omega,e⟩
  have eq : {m : ℕ | 0 < m ∧ ∀ j,1≤j → j≤n → S j≠m} = {m | 0 < m ∧ m∉past S n} := by
    ext m
    exact and_congr_right' (miss m)
  rw [r,eq]
  have nonempty : ∃ m, 0 < m ∧ m∉past S n := by
    let l := past S n
    refine ⟨l.sum+1,Nat.succ_pos _,?_⟩
    intro h
    have := List.single_le_sum (fun (i : ℕ) (_ : i∈l) => Nat.zero_le i) (l.sum+1) h
    omega
  exact ⟨Nat.sInf_mem nonempty,fun _ hm => Nat.sInf_le hm⟩

theorem missing_mono (S : ℕ → ℕ) : Monotone (r S) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := (missing_spec S (n+1)).1
  apply (missing_spec S n).2
  change 0 < r S (n+1) ∧ _ at h ⊢
  refine ⟨h.1,?_⟩
  intro hit
  apply h.2
  change _ ∈ hist _ (n+1)
  rw [hist_step]
  exact List.mem_cons_of_mem _ hit

/-- Positive integers with identical prime divisors can only enter the greedy
sequence in increasing order. This applies to every pair of powers of a prime. -/
theorem same_support_first {S : ℕ → ℕ} (lex : IsLexEarliest S) {x n : ℕ}
    (hx : 0 < x) (lt : x < S (n+1))
    (support : ∀ p, p.Prime → (p∣x ↔ p∣S (n+1))) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ S i=x := by
  obtain ⟨_,least⟩ := (lex_local lex).2 n
  by_contra! no
  have missing : x∉past S n := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_hist.mp h
    exact no _ (by omega) (by omega) e
  have elig : allowed (past S n) x := by
    refine ⟨hx,missing,?_⟩
    intro p hp
    rw [support p (Nat.prime_of_mem_primeFactors hp)]
    exact least.1.2.2 p hp
  exact lt.not_ge (least.2 elig)

end CoffeePairs

namespace CoffeePairs
open OMA.S_oeis_a280740

private noncomputable def next (l : List ℕ) := sInf {z | allowed l z}
private noncomputable def ledger : ℕ → List ℕ
  | 0 => []
  | n+1 => next (ledger n) :: ledger n
private noncomputable def greedy : ℕ → ℕ
  | 0 => 0
  | n+1 => next (ledger n)

theorem ledger_clean (n : ℕ) : clean (ledger n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih,Nat.sInf_mem (exists_allowed ih)⟩

theorem greedy_past (n : ℕ) : past greedy n=ledger n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change hist _ (n+1)=_
    rw [hist_step]
    exact congrArg (next (ledger n) :: ·) ih

theorem unique_greedy : ∃! S : ℕ → ℕ, IsLexEarliest S := by
  refine ⟨greedy,?_,?_⟩
  · intro n
    change greedy n=sInf (possible greedy n)
    cases n with
    | zero => rw [possible_zero,csInf_singleton]; rfl
    | succ n =>
      have c : clean (past greedy n) := greedy_past n ▸ ledger_clean n
      rw [possible_step rfl c,greedy_past]
      rfl
  · intro S hs
    obtain ⟨h0,hst⟩ := lex_local hs
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact h0
      | succ n =>
        have hd : past S n = past greedy n := hist_eq.2 (fun i hi => ih (i+1) (by omega))
        have ls := (hst n).2
        rw [hd,greedy_past] at ls
        exact ls.unique ⟨Nat.sInf_mem (exists_allowed (ledger_clean n)),fun _ h => Nat.sInf_le h⟩

theorem unbounded_missing_iff_cover (S : ℕ → ℕ) :
    (∀ m, 0 < m → ∃ i,1 ≤ i ∧ S i=m) ↔ ∀ M, ∃ n, M < r S n := by
  constructor
  · intro cover M
    induction M with
    | zero => exact ⟨0,(missing_spec S 0).1.1⟩
    | succ m ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨j,hj,e⟩ := cover (m+1) (by omega)
      let t := max n j
      have lower := missing_mono S (show n≤t from le_max_left _ _)
      have past' : m+1 ∈ past S t := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
        exact mem_hist.mpr ⟨j,by dsimp [t]; omega,e⟩
      have ne := (missing_spec S t).1.2
      refine ⟨t,?_⟩
      by_contra! small
      exact ne ((show r S t=m+1 by omega) ▸ past')
  · intro escape m hm
    obtain ⟨n,hn⟩ := escape m
    have inside : m∈past S n := by
      by_contra mis
      exact hn.not_ge ((missing_spec S n).2 ⟨hm,mis⟩)
    obtain ⟨i,_,e⟩ := mem_hist.mp inside
    exact ⟨i+1,by omega,e⟩

/-- Sloane's square criterion for the underlying sequence, obtained from
the order within each prime-support class. -/
theorem square_coverage_iff {S : ℕ → ℕ} (lex : IsLexEarliest S) :
    (∀ m, 0 < m → ∃ i, 1 ≤ i ∧ S i=m^2) ↔
    (∀ m, 0 < m → ∃ i, 1 ≤ i ∧ S i=m) := by
  constructor
  · intro squares m pos
    obtain ⟨j,jpos,hit⟩ := squares m pos
    by_cases one : m=1
    · exact ⟨j,jpos,by simpa [one] using hit⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have bigger : m < S (n+1) := by rw [hit]; nlinarith [show 2 ≤ m by omega]
    have supp (p : ℕ) (pp : p.Prime) : p∣m ↔ p∣S (n+1) := by
      rw [hit,pow_two,pp.dvd_mul,or_self]
    obtain ⟨i,hi,_,e⟩ := same_support_first lex pos bigger supp
    exact ⟨i,hi,e⟩
  · intro all m hm
    exact all (m^2) (by positivity)

end CoffeePairs

namespace CoffeePairs
open OMA.S_oeis_a280740

private def allowedCheck (l : List ℕ) (x : ℕ) : Bool :=
  decide (0 < x ∧ x∉l) && (List.range (last l+1)).all (fun p =>
    decide (p.Prime → p∣last l → (p∣prev l ↔ ¬p∣x)))

theorem allowedCheck_spec {l : List ℕ} (hl : clean l) (x : ℕ) :
    allowedCheck l x = true ↔ allowed l x := by
  simp only [allowedCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨⟨hx,fresh⟩,test⟩
    refine ⟨hx,fresh,?_⟩
    intro p mem
    have d := Nat.dvd_of_mem_primeFactors mem
    exact test p (by have := Nat.le_of_dvd (last_pos hl) d; omega)
      (Nat.prime_of_mem_primeFactors mem) d
  · rintro ⟨hx,fresh,rule⟩
    exact ⟨⟨hx,fresh⟩,fun p _ pp d => rule p (Nat.mem_primeFactors.mpr ⟨pp,d,(last_pos hl).ne'⟩)⟩

private def minimalCheck (l : List ℕ) (x : ℕ) : Bool :=
  allowedCheck l x && (List.range x).all (fun y => !(allowedCheck l y))

theorem minimalCheck_sound {l : List ℕ} {x : ℕ} (hl : clean l) (h : minimalCheck l x = true) :
    IsLeast {y | allowed l y} x := by
  simp only [minimalCheck,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.not_eq_true'] at h
  refine ⟨(allowedCheck_spec hl x).1 h.1,?_⟩
  intro y hy
  by_contra! small
  have e := (allowedCheck_spec hl y).2 hy
  have f := h.2 y small
  simp_all

private def traceCheck (l : List ℕ) : List ℕ → Bool
  | [] => true
  | x::xs => minimalCheck l x && traceCheck (x::l) xs

theorem trace_sound {S : ℕ → ℕ} (lex : IsLexEarliest S) (n : ℕ) (l xs : List ℕ)
    (agree : past S n=l) (ok : traceCheck l xs = true) :
    ∀ k ≤ xs.length, past S (n+k) = (xs.take k).reverse ++ l := by
  induction xs generalizing l n with
  | nil =>
    intro k hk
    have : k=0 := by simpa using hk
    simpa [this] using agree
  | cons x xs ih =>
    simp only [traceCheck,Bool.and_eq_true] at ok
    obtain ⟨cl,least⟩ := (lex_local lex).2 n
    rw [agree] at least cl
    have e : S (n+1)=x := least.unique (minimalCheck_sound cl ok.1)
    have next : past S (n+1)=x::l := by
      unfold past
      rw [hist_step,e]
      exact congrArg _ agree
    intro k hk
    cases k with
    | zero => simpa using agree
    | succ k =>
      have rest := ih (n+1) (x::l) next ok.2 k (by simpa using hk)
      have idx : n+(k+1)=n+1+k := by omega
      simpa [idx,List.append_assoc] using rest

private def firstBlock : List ℕ := [1,2,4,3,6,8,5,10,12,9,7,14,16,11,22,18,15,20,24,21,28,26,
  13,17,34,30,45,19,38,32,23,46,36,27,25,35,42,48,29]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem firstBlock_checked : traceCheck [] firstBlock = true := by decide

theorem firstBlock_prefix {S : ℕ → ℕ} (lex : IsLexEarliest S) (n : ℕ) (hn : n ≤ 39) :
    past S n = (firstBlock.take n).reverse := by
  simpa using trace_sound lex 0 [] firstBlock rfl firstBlock_checked n hn

private def missingCheck (l : List ℕ) (v : ℕ) : Bool :=
  decide (0 < v ∧ v∉l) && (List.range v).all (fun y => decide (y=0 ∨ y∈l))

theorem missingCheck_sound {S : ℕ → ℕ} {n v : ℕ} (h : missingCheck (past S n) v = true) :
    r S n=v := by
  simp [missingCheck,List.all_eq_true] at h
  apply (missing_spec S n).unique
  refine ⟨h.1,?_⟩
  intro y ⟨hp,hy⟩
  by_contra! lt
  rcases h.2 _ lt with z|mem
  · omega
  · exact hy mem

private def missingSamples : List ℕ :=
  [1,2,3,3,5,5,5,7,7,7,7,11,11,11,13,13,13,13,13,13,13,13,13,17,19,19,19,19,23,23,23,25,25,25,25,29,29,29,29,31]

set_option maxRecDepth 4096 in
theorem missingSamples_checked : ∀ i : Fin 40,
    missingCheck ((firstBlock.take i.val).reverse) (missingSamples[i.val]!) = true := by decide

theorem early_missing {S : ℕ → ℕ} (lex : IsLexEarliest S) {i : ℕ} (hi : i ≤ 39) :
    r S i = missingSamples[i]! := by
  apply missingCheck_sound
  rw [firstBlock_prefix lex _ hi]
  exact missingSamples_checked ⟨i,by omega⟩

theorem equal_twentyfive_iff {S : ℕ → ℕ} (lex : IsLexEarliest S) (n : ℕ) :
    r S n=25 ↔ 31≤n ∧ n≤34 := by
  have num (i : ℕ) (hi : i≤39) := early_missing lex hi
  have h30 : r S 30=23 := (num 30 (by decide)).trans (by decide)
  have h31 : r S 31=25 := (num 31 (by decide)).trans (by decide)
  have h34 : r S 34=25 := (num 34 (by decide)).trans (by decide)
  have h35 : r S 35=29 := (num 35 (by decide)).trans (by decide)
  constructor
  · intro e
    constructor
    · by_contra! lt
      have := missing_mono S (show n≤30 by omega)
      omega
    · by_contra! lt
      have := missing_mono S (show 35≤n by omega)
      omega
  · rintro ⟨lo,hi⟩
    have := missing_mono S lo
    have := missing_mono S hi
    omega

theorem exact_four {S : ℕ → ℕ} (lex : IsLexEarliest S) :
    {n : ℕ | 1 ≤ n ∧ r S n=25}.ncard = 4 := by
  have e : {n : ℕ | 1 ≤ n ∧ r S n=25} = (Finset.Icc 31 34 : Finset ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_Icc,equal_twentyfive_iff lex]
    omega
  rw [e,Set.ncard_coe_finset]
  decide

end CoffeePairs

namespace OMA.R_oeis_a280740_R1
open CoffeePairs OMA.S_oeis_a280740

/-- Every positive square occurs in the underlying cup-of-coffee sequence. -/
def H1 : Prop := ∀ S : ℕ → ℕ, IsLexEarliest S →
  ∀ m, 0 < m → ∃ i, 1 ≤ i ∧ S i=m^2

/-- Beyond the certified initial block, an increase of the least missing number
lands on the next prime. -/
def H2 : Prop := ∀ S : ℕ → ℕ, IsLexEarliest S → ∀ n ≥ 39, r S n < r S (n+1) →
  (r S (n+1)).Prime ∧ ∀ p : ℕ, p.Prime → r S n < p → ¬ p < r S (n+1)

theorem necessary (mainResult : type_of% @OMA.S_oeis_a280740.main) : H1 ∧ H2 := by
  constructor
  · intro S lex
    apply (square_coverage_iff lex).2
    apply (unbounded_missing_iff_cover S).2
    intro M
    obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (M+1)
    obtain ⟨i,_,e⟩ := (mainResult S lex).2.2.1 p prime
    exact ⟨i,by omega⟩
  · intro S lex n late jump
    have src := mainResult S lex
    have ne : r S (n+1) ≠ 25 := fun eq => by have := (equal_twentyfive_iff lex _).1 eq; omega
    refine ⟨src.2.1 _ (by omega) ne,?_⟩
    intro p pp lo hi
    obtain ⟨j,_,eq⟩ := src.2.2.1 p pp
    rcases le_or_gt j n with earlier|later
    · have := missing_mono S earlier
      omega
    · have := missing_mono S (show n+1 ≤ j by omega)
      omega

private theorem initial_primes (S : ℕ → ℕ) (lex : IsLexEarliest S) :
    (∀ n, 1 ≤ n → n≤39 → r S n≠25 → (r S n).Prime) ∧
    (∀ p, p.Prime → p≤31 → ∃ n,1 ≤ n ∧ r S n=p) := by
  have classification : ∀ i : Fin 40, 1 ≤ i.val → missingSamples[i.val]! ≠ 25 →
      (missingSamples[i.val]!).Prime := by decide
  have coverage : ∀ p : Fin 32, p.val.Prime → ∃ i : Fin 40, 1 ≤ i.val ∧ missingSamples[i.val]! = p.val := by decide
  constructor
  · intro n lo hi
    rw [early_missing lex hi]
    exact classification ⟨n,by omega⟩ lo
  · intro p pp bound
    obtain ⟨i,pos,hit⟩ := coverage ⟨p,by omega⟩ pp
    exact ⟨i,pos,(early_missing lex (by have := i.isLt; omega : i.val≤39)).trans hit⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a280740.main := by
  intro cover jumps S lex
  have base : r S 39=31 := (early_missing lex (by decide : 39≤39)).trans (by decide)
  obtain ⟨early,known⟩ := initial_primes S lex
  have prime_late (n : ℕ) (late : 39 ≤ n) : (r S n).Prime := by
    induction n,late using Nat.le_induction with
    | base => rw [base]; decide
    | succ n late ih =>
      rcases (missing_mono S (Nat.le_succ n)).lt_or_eq with rise|same
      · exact (jumps S lex n late rise).1
      · rwa [← same]
  refine ⟨exact_four lex,?_,?_,fun m n _ le _ _ => missing_mono S le⟩
  · intro n pos ne
    rcases le_or_gt n 39 with l|l
    · exact early n pos l ne
    · exact prime_late n (by omega)
  · intro p pp
    rcases le_or_gt p 31 with low|large
    · exact known p pp low
    · obtain ⟨n,above⟩ := (unbounded_missing_iff_cover S).1 ((square_coverage_iff lex).1 (cover S lex)) p
      let P (j : ℕ) := p ≤ r S j
      have event : ∃ i, P i := ⟨n,above.le⟩
      let i := Nat.find event
      have hi : p ≤ r S i := Nat.find_spec event
      have late : 39 < i := by
        by_contra! lo
        have := missing_mono S lo
        omega
      obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show i≠0 by omega)
      have before : r S j < p := Nat.lt_of_not_ge (Nat.find_min event (show j < i by omega))
      have hi' : p ≤ r S (j+1) := by simpa only [eq] using hi
      have gap := (jumps S lex j (by omega) (before.trans_le hi')).2 p pp before
      exact ⟨j+1,by omega,by omega⟩

end OMA.R_oeis_a280740_R1
