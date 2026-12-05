import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H2
-- Credit: @mfmiami

/-!
Split the bound according to the number of repeated odd primes. When there
are exactly three, the third prime p lies in {3331, 3391, 3709, 3769},
the valuation at two is at least 2624, and 8191 and 16381 divide n once.
The calculations enumerate the possible low simple divisors, bound the
entire remaining prime product, and charge each low prime its exact
contribution to the two-adic valuation.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1

namespace Erdos1052Cutoff

private def Supported (S : Finset ℕ) (u : ℕ) : Prop :=
  u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S

private def tailMass (S D : Finset ℕ) (N X : ℕ) : ℚ :=
  (N : ℚ)*(2/X) + 4*((D.card : ℚ)*(2/X) +
    (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ)))

private def simple (n : ℕ) (S : Finset ℕ) := (n.primeFactors.erase 2).filter (fun r ↦ r ∉ S)
private def low (n : ℕ) (S : Finset ℕ) (X : ℕ) := (simple n S).filter (fun r ↦ r ≤ X)
private def high (n : ℕ) (S : Finset ℕ) (X : ℕ) := (simple n S).filter (fun r ↦ X < r)
private def budget (n : ℕ) (S : Finset ℕ) (X : ℕ) :=
  padicValNat 2 n + 1 - S.card - ∑ q ∈ low n S X, (q+1).factorization 2

theorem mem_simple {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0) :
    q ∈ simple n S ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.Erdos1052Cutoff.mem_simple hn

theorem two_budget {n X : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) :
    S.card + ∑ q ∈ low n S X, (q+1).factorization 2 + (high n S X).card ≤ padicValNat 2 n+1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.Erdos1052Cutoff.two_budget h hs

private def abundance (T : Finset ℕ) : ℚ := ∏ q ∈ T, (1+1/(q : ℚ))
private def boost (n : ℕ) (S : Finset ℕ) : ℚ :=
  (1+1/(2 : ℚ)^(padicValNat 2 n)) * ∏ r ∈ S, (1+1/(r : ℚ)^2)

/-- The actual low simple factors must attain the stated lower abundance thresholds. -/
private def Window (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ X : ℕ, 2 ≤ X →
    abundance (low n S X) ≤ 2 ∧
    (S.card + (∑ q ∈ low n S X, (q+1).factorization 2) + (high n S X).card ≤ padicValNat 2 n+1) ∧
    (∀ C D : Finset ℕ, low n S X ⊆ C → (∀ u ∈ D, Supported S u) →
      tailMass S D C.card X < 1 →
      2*(1-tailMass S D C.card X) ≤ boost n S * abundance (low n S X)) ∧
    (budget n S X < X →
      2*(1-(budget n S X : ℚ)/X) ≤ boost n S * abundance (low n S X))

theorem window_of_perfect {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (h2 : 2 ∣ n) : Window n S := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.Erdos1052Cutoff.window_of_perfect h hs h2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- All bounded products of the indicated prime powers. The first coordinate
is the prime and the second coordinate is its largest allowed exponent. -/
private def products (V : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (r,e) :: rest =>
    let smaller := products V rest
    (List.range (e+1)).flatMap fun k ↦
      (smaller.map (fun u ↦ r^k*u)).filter (fun t ↦ t ≤ V)

/-- Every positive bounded integer supported by the listed primes appears.
Repeating a base in the list only enlarges the set of generated products. -/
theorem products_complete (V : ℕ) (G : List (ℕ × ℕ)) {t : ℕ} (ht : 0 < t) (small : t ≤ V)
    (allowed : ∀ f : ℕ, f.Prime → f ∣ t → ∃ e, (f,e) ∈ G ∧ t.factorization f ≤ e) :
    t ∈ products V G := by
  induction G generalizing t with
  | nil =>
    by_cases he : t = 1
    · simp [he,products]
    · obtain ⟨_,im,_⟩ := allowed t.minFac (Nat.minFac_prime he) (Nat.minFac_dvd _)
      simp at im
  | cons head rest ih =>
    obtain ⟨r,e⟩ := head
    by_cases useHead : r.Prime ∧ r ∣ t ∧ t.factorization r ≤ e
    · obtain ⟨pr,dv,le⟩ := useHead
      let u := t / r^t.factorization r
      have up : 0 < u := Nat.ordCompl_pos r ht.ne'
      have du : u ∣ t := Nat.ordCompl_dvd _ _
      have recombine : r^t.factorization r * u = t := Nat.ordProj_mul_ordCompl_eq_self _ _
      have inside : u ∈ products V rest := by
        apply ih up ((Nat.le_of_dvd ht du).trans small)
        intro f pf fd
        have ne : f ≠ r := fun h ↦ by subst f; exact Nat.not_dvd_ordCompl pr ht.ne' fd
        obtain ⟨a,mem,cap⟩ := allowed f pf (fd.trans du)
        refine ⟨a,?_,(Nat.factorization_le_iff_dvd up.ne' ht.ne').mpr du f |>.trans cap⟩
        rcases List.mem_cons.mp mem with h | h
        · exact (ne (congrArg Prod.fst h)).elim
        · exact h
      apply List.mem_flatMap.mpr
      refine ⟨t.factorization r,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨?_,by simpa using small⟩⟩
      exact List.mem_map.mpr ⟨u,inside,recombine⟩
    · have inside : t ∈ products V rest := by
        apply ih ht small
        intro f pf fd
        obtain ⟨a,mem,cap⟩ := allowed f pf fd
        rcases List.mem_cons.mp mem with he | he
        · cases he
          exact (useHead ⟨pf,fd,cap⟩).elim
        · exact ⟨a,he,cap⟩
      apply List.mem_flatMap.mpr
      refine ⟨0,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨?_,by simpa using small⟩⟩
      exact List.mem_map.mpr ⟨t,inside,by simp⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private def generators (s spent c : List ℕ) (h : ℕ) : List (ℕ × ℕ) :=
  ((2 :: s).map (fun r ↦ (r,h))) ++ ((c.filter (fun r ↦ r ∉ spent)).map (fun r ↦ (r,1)))

theorem closed_cover {P : Finset ℕ} {s spent c : List ℕ} {a K K' X h : ℕ}
    (height : X+1 < 2^(h+1))
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ r : ℕ, r.Prime → r ∣ K → r ∈ s.toFinset)
    (E : (2^a+1)*K'*∏ q ∈ P,(q+1) = 2^(a+1)*K*∏ q ∈ P,q)
    (spentParent : ∀ r ∈ spent, ∃ m ∈ P, m ∈ c ∧ r ∣ m+1)
    (eligible : ℕ → Prop) (necessary : ∀ q ∈ P, q ≤ X → q ∉ c → eligible q)
    (closed : ∀ t ∈ products (X+1) (generators s spent c h),
      (t-1).Prime → eligible (t-1) → t-1 ∈ c) :
    ∀ q ∈ P, q ≤ X → q ∈ c := by
  obtain ⟨cl,_,uni,_,_,sq,_⟩ := facts hP hK E
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq small
    by_contra nc
    have pos : 0 < q+1 := by omega
    have member : q+1 ∈ products (X+1) (generators s spent c h) := by
      apply products_complete _ _ pos (by omega)
      intro r pr dv
      by_cases big : r = 2 ∨ r ∈ s
      · refine ⟨h,List.mem_append_left _ (List.mem_map.mpr ⟨r,List.mem_cons.mpr big,rfl⟩),?_⟩
        by_contra! tooLarge
        have power : 2^(h+1) ≤ r^(q+1).factorization r := by
          calc
            2^(h+1) ≤ r^(h+1) := Nat.pow_le_pow_left pr.two_le _
            _ ≤ _ := Nat.pow_le_pow_right pr.pos tooLarge
        have le := Nat.le_of_dvd pos (Nat.ordProj_dvd (q+1) r)
        omega
      · push Not at big
        have ns : r ∉ s.toFinset := by simpa using big.2
        have rp := cl r pr big.1 ns q hq dv
        have twice := two_mul_le pr big.1 (hP q hq).1 (hP q hq).2 dv
        have rc := ih r (by have := pr.two_le; omega) rp (by have := pr.two_le; omega)
        have free : r ∉ spent := by
          intro used
          obtain ⟨m,hm,hmc,edge⟩ := spentParent r used
          exact nc (uni r pr big.1 ns q hq m hm dv edge ▸ hmc)
        refine ⟨1,List.mem_append_right _ (List.mem_map.mpr
          ⟨r,List.mem_filter.mpr ⟨rc,by simpa using free⟩,rfl⟩),?_⟩
        by_contra! large
        exact sq r pr big.1 ns q hq (by simpa only [pow_two] using
          (pr.pow_dvd_iff_le_factorization pos.ne').mpr (show 2 ≤ (q+1).factorization r from large))
    have answer := closed (q+1) member (by simpa using (hP q hq).1) (by simpa using necessary q hq small nc)
    exact nc (by simpa using answer)

private def core : List ℕ := [3,5,7,19,31,223,991,1783]
private def spent : List ℕ := [3,5,7,31,223]
private def support (p b : ℕ) := [p,b,67280421310721]
private def special (p b : ℕ) : Finset ℕ := {1,p,b}

private def wheel : ℕ := 47627803207274453619963653825415154198868504558788460306577031095690996304833866367853846554459837743042494582533182406897119126001431157676093742699129145211825537313906204004496951856874480902011541778167678448172335706365891574629246095092690412384818482374147632159071698831569502331749042841444805614514123485534720656630761789931262880928748635612684026600101676149174250561675478326645695928409486293774932426506138252092846319788855403795522097478498584726963004980878593001434507958074120208490719784192904561100600871187255774657425702183486710721464891585160294197787846590956039933993827485455477808046724102962858996216259571434141551832717031614623477118189968288374019119906300018606924708900172580225074366991513258360488732182849722778777906376311846616276205088366955473657367965910

set_option maxRecDepth 8192 in
private theorem wheel_factorial : wheel ∣ Nat.factorial 1898 := by decide

theorem wheel_prime {q : ℕ} (qprime : q.Prime) (qlo : 1899 ≤ q) : Nat.gcd q wheel = 1 := by
  change q.Coprime wheel
  apply qprime.coprime_iff_not_dvd.mpr
  intro dv
  have := (Nat.Prime.dvd_factorial qprime).mp (dv.trans wheel_factorial)
  omega

private def eligible (p b : ℕ) (once : Bool) (q : ℕ) : Bool :=
  1899 ≤ q && q % 3 == 1 && !(support p b).contains q &&
    (once || q != 7927) && q.gcd wheel == 1

private structure Trial where
  cutoff : ℕ
  height : ℕ
  pool : List ℕ

private structure Conditions (n p b : ℕ) (once : Bool) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  evenN : 2 ∣ n
  large : 64 ≤ padicValNat 2 n
  repeats : ∀ r, r ∈ (support p b).toFinset ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n
  coreIn : ∀ r ∈ core, r ∈ simple n (support p b).toFinset
  small : ∀ r ∈ simple n (support p b).toFinset, r < 1899 → r ∈ core
  modThree : ∀ r ∈ simple n (support p b).toFinset, 1899 ≤ r → r % 3 = 1
  flag : 7927 ∈ simple n (support p b).toFinset → once = true

private def upperBoost (p b : ℕ) : ℚ :=
  (1+1/(2 : ℚ)^64) * ∏ r ∈ (support p b).toFinset, (1+1/(r : ℚ)^2)

private def separated (p b : ℕ) (t : Trial) : Prop :=
  let d := tailMass (support p b).toFinset (special p b) t.pool.toFinset.card t.cutoff
  d < 1 ∧ upperBoost p b * abundance t.pool.toFinset < 2*(1-d)

private instance (p b : ℕ) (t : Trial) : Decidable (separated p b t) := by
  unfold separated
  infer_instance

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private theorem coreFacts {q : ℕ} (hq : q ∈ core) : q.Prime ∧ q ≠ 2 ∧ q < 1899 := by
  simp only [core,List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem outsideSmall {q p b : ℕ} (lt : q < 1899) (lo : 3151 ≤ p) (hb : b = 137089 ∨ b = 274177) :
    q ∉ ({p,b,67280421310721} : Finset ℕ) := by
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

private theorem threeRemainder {q : ℕ} (h1 : ¬ 3 ∣ q+1) (h0 : ¬ 3 ∣ q) : q % 3 = 1 := by omega

theorem actual_conditions {n p b : ℕ} {S : Finset ℕ} {flag : Bool} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) (shape : S = {p,b,67280421310721})
    (lo : 3151 ≤ p) (fixed : b = 137089 ∨ b = 274177)
    (a64 : 64 ≤ padicValNat 2 n)
    (small : ∀ q, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q ∈ core)
    (anchor : ∀ q ∈ core, q ∣ n)
    (once : (7927 ∣ n ∧ ¬7927^2 ∣ n) → flag = true) :
    Conditions n p b flag := by
  have equal : S = (support p b).toFinset := by simpa [support] using shape
  have two : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
  have lowMem (q) (hq : q ∈ core) : q ∈ simple n S := by
    obtain ⟨pr,ne,lt⟩ := coreFacts hq
    exact (mem_simple h.2.ne').mpr ⟨pr,ne,anchor q hq,shape ▸ outsideSmall lt lo fixed⟩
  obtain ⟨K,K',P,hP,hK,_,_,E,pm⟩ := setup7 h hs two
  have pp : P = simple n S := Finset.ext fun q ↦ (pm q).trans (mem_simple h.2.ne').symm
  subst P
  obtain ⟨_,_,unique,_⟩ := facts hP hK E
  have threeP := lowMem 3 (by decide)
  have fiveP := lowMem 5 (by decide)
  have ns := ((mem_simple h.2.ne').mp threeP).2.2.2
  constructor
  · exact h
  · exact two
  · exact a64
  · simpa only [← equal] using hs
  · simpa only [← equal] using lowMem
  · rw [← equal]
    intro q hq qlo
    obtain ⟨pr,ne,dv,_⟩ := (mem_simple h.2.ne').mp hq
    exact (small q pr dv qlo).resolve_left ne
  · rw [← equal]
    intro q hq qlo
    have no3 : ¬3 ∣ q+1 := by
      intro dvd
      have e := unique 3 (by decide) (by decide) ns q hq 5 fiveP dvd (by decide)
      omega
    have no3q : ¬3 ∣ q := by
      intro dvd
      have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hP q hq).1).mp dvd
      omega
    exact threeRemainder no3 no3q
  · rw [← equal]
    intro hq
    obtain ⟨prime,ne,dv,out⟩ := (mem_simple h.2.ne').mp hq
    exact once ⟨dv,fun sq ↦ out ((hs _).mpr ⟨prime,ne,sq⟩)⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def roots : List (ℕ × ℕ) := [(3,5),(5,19),(7,223),(31,991),(223,1783)]

private def restrictedCheck (p b : ℕ) (o : Bool) (edges : List (ℕ × ℕ)) (out : List ℕ) (t : Trial) : Bool :=
  2 ≤ t.cutoff && t.cutoff+1 < 2^(t.height+1) && core.all (fun q ↦ t.pool.contains q) &&
  edges.all (fun e ↦ t.pool.contains e.2 && (e.2+1) % e.1 == 0) &&
  (products (t.cutoff+1) (generators (support p b) (edges.map Prod.fst) t.pool t.height)).all
    (fun k ↦ !(eligible p b o (k-1)) || out.contains (k-1) || t.pool.contains (k-1))

theorem restricted_listed {n p b : ℕ} {o : Bool} (h : Conditions n p b o) (t : Trial)
    (edges : List (ℕ × ℕ)) (out : List ℕ)
    (known : ∀ e ∈ edges, e.2 ∈ simple n (support p b).toFinset)
    (banned : ∀ r ∈ out, r ∉ simple n (support p b).toFinset)
    (test : restrictedCheck p b o edges out t = true) :
    2 ≤ t.cutoff ∧ low n (support p b).toFinset t.cutoff ⊆ t.pool.toFinset := by
  simp only [restrictedCheck,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨x2,height⟩,base⟩,links⟩,check⟩ := test
  obtain ⟨K,K',P,hP,hK,_,_,E,pm⟩ := setup7 h.perfect h.repeats h.evenN
  have link : P = simple n (support p b).toFinset := Finset.ext fun q ↦ (pm q).trans (mem_simple h.perfect.2.ne').symm
  subst P
  have parents (r) (hr : r ∈ edges.map Prod.fst) : ∃ m ∈ simple n (support p b).toFinset, m ∈ t.pool ∧ r ∣ m+1 := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have hx := List.all_eq_true.mp links e he
    simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at hx
    exact ⟨e.2,known e he,hx.1,Nat.dvd_of_mod_eq_zero hx.2⟩
  let Ok := fun q ↦ eligible p b o q = true ∧ q ∉ out
  have necessary (q) (hq : q ∈ simple n (support p b).toFinset) (_ : q ≤ t.cutoff) (nc : q ∉ t.pool) : Ok q := by
    have lo : 1899 ≤ q := by
      by_contra! v
      exact nc (by simpa using List.all_eq_true.mp base q (h.small q hq v))
    have ns : q ∉ support p b := by simpa using ((mem_simple h.perfect.2.ne').mp hq).2.2.2
    have flag : o = true ∨ q ≠ 7927 := by by_cases eq : q = 7927; exact Or.inl (h.flag (eq ▸ hq)); exact Or.inr eq
    exact ⟨by simpa [eligible,lo,h.modThree q hq lo,ns,wheel_prime (hP q hq).1 lo] using flag,
      fun ho ↦ banned q ho hq⟩
  have closed (k) (hk : k ∈ products (t.cutoff+1) (generators (support p b) (edges.map Prod.fst) t.pool t.height))
      (_ : (k-1).Prime) (ok : Ok (k-1)) : k-1 ∈ t.pool := by
    have := List.all_eq_true.mp check k hk
    simpa [ok.1,ok.2] using this
  refine ⟨x2,fun r hr ↦ ?_⟩
  obtain ⟨rp,rX⟩ := Finset.mem_filter.mp hr
  exact List.mem_toFinset.mpr (closed_cover height hP hK E parents Ok necessary closed r rp rX)

theorem required_child {n p b r q : ℕ} {o : Bool} (h : Conditions n p b o)
    (qP : q ∈ simple n (support p b).toFinset) (pr : r.Prime) (odd : r ≠ 2)
    (out : r ∉ (support p b).toFinset) (dvd : r ∣ q+1) : r ∈ simple n (support p b).toFinset := by
  obtain ⟨K,K',P,hP,hK,_,_,E,pm⟩ := setup7 h.perfect h.repeats h.evenN
  have eq : P = simple n (support p b).toFinset := Finset.ext fun q ↦ (pm q).trans (mem_simple h.perfect.2.ne').symm
  subst P
  exact (facts hP hK E).1 r pr odd out q qP dvd

theorem excluded_by_cover {n p b : ℕ} {once : Bool} (actual : Conditions n p b once) (t : Trial)
    (X2 : 2 ≤ t.cutoff) (cover : low n (support p b).toFinset t.cutoff ⊆ t.pool.toFinset)
    (sepTest : separated p b t) : False := by
  obtain ⟨hm,sep⟩ := sepTest
  let S := (support p b).toFinset
  have supported (r) (hr : r ∈ S) : Supported S r := by
    have prime := ((actual.repeats r).mp hr).1
    exact ⟨prime.ne_zero,fun d hd dv ↦ (Nat.prime_dvd_prime_iff_eq hd prime).mp dv ▸ hr⟩
  have dOk : ∀ d ∈ special p b, Supported S d := by
    intro d member
    simp only [special,Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl
    · exact ⟨by decide,fun r hr dv ↦ absurd (Nat.dvd_one.mp dv) hr.ne_one⟩
    · exact supported _ (by simp [S,support])
    · exact supported _ (by simp [S,support])
  have w := window_of_perfect actual.perfect actual.repeats actual.evenN t.cutoff X2
  have bound := w.2.2.1 t.pool.toFinset (special p b) cover dOk hm
  have cap : boost n S ≤ upperBoost p b := by
    have le : (2 : ℚ)^64 ≤ (2 : ℚ)^(padicValNat 2 n) := pow_le_pow_right₀ (by norm_num) actual.large
    have f : (1+1/(2 : ℚ)^(padicValNat 2 n)) ≤ 1+1/(2 : ℚ)^64 := by linarith [one_div_le_one_div_of_le (by positivity) le]
    apply mul_le_mul_of_nonneg_right f
    exact Finset.prod_nonneg fun _ _ ↦ by positivity
  have full : abundance (low n S t.cutoff) ≤ abundance t.pool.toFinset := by
    apply Finset.prod_le_prod_of_subset_of_one_le cover
    · intro q _; positivity
    · intro q _ _; exact le_add_of_nonneg_right (by positivity)
  have upper0 : 0 ≤ upperBoost p b := by
    apply mul_nonneg (by positivity)
    exact Finset.prod_nonneg fun _ _ ↦ by positivity
  have low0 : 0 ≤ abundance (low n S t.cutoff) := Finset.prod_nonneg fun _ _ ↦ by positivity
  exact (not_lt_of_ge (bound.trans (mul_le_mul cap full low0 upper0))) sep

private def standardEdges := roots ++ [(991,7927)]

theorem true_exclusion {n p b : ℕ} (h : Conditions n p b true)
    (present : 7927 ∈ simple n (support p b).toFinset) (t : Trial)
    (extra : List (ℕ × ℕ)) (out : List ℕ)
    (known : ∀ e ∈ extra, e.2 ∈ simple n (support p b).toFinset)
    (banned : ∀ r ∈ out, r ∉ simple n (support p b).toFinset)
    (cert : restrictedCheck p b true (standardEdges ++ extra) out t = true ∧ separated p b t) : False := by
  have parents (e : ℕ × ℕ) (he : e ∈ standardEdges ++ extra) : e.2 ∈ simple n (support p b).toFinset := by
    rcases List.mem_append.mp he with hr | hx
    · simp only [standardEdges,roots,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hr
      rcases hr with (rfl | rfl | rfl | rfl | rfl) | rfl
      all_goals first | exact present | exact h.coreIn _ (by decide)
    · exact known e hx
  obtain ⟨x2,cover⟩ := restricted_listed h t (standardEdges ++ extra) out parents banned cert.1
  exact excluded_by_cover h t x2 cover cert.2

private def candidates : List ℕ := [3191,3251,3319,3323,3331,3391,3407,3491,3499,3527,3529,3581,3607,3671,3697,3709,3739,3769,3797,3833,3863,3877,3911,3917,3947,3967,4027,4051,4091,4111,4159,4177,4211,4231,4241,4253,4261,4339,4357,4373,4421,4447,4457,4463,4481,4493,4507,4567,4591,4621,4639,4673,4801,4817,4831,4861,4871,4877,4909,4951,4967,4973,4987,5003,5081,5087,5153,5167,5179,5227,5237,5297,5303,5381,5419,5431,5479,5501,5507,5531,5557,5573,5581,5659,5741,5749,5783,5801,5807,5813,5839,5843,5851,6011,6037,6079,6121,6143,6151,6173,6211,6217,6229,6271,6277,6287,6301,6361,6379,6421,6427,6547,6691,6709,6841,6961,6967,7219,7297,7369,7411,7507,7537,7561,7621,7639,7681,7687,7867,7951,8017,8167,8191,8209,8287,8317,8329,8461,8521,8527,8539,8629,8647,8689,8941,9007,9049,9067,9091,9109,9127,9151,9157,9199,9241,9277,9319,9397,9619,9721,9739,9859,9901,9907,9931,10177,10267,10321,10429,10501,10531,10597,10639,10657,10789,10831,10837,10909,11047,11251,11287,11311,11497,11527,11587,11779,11839,11887,11959,12049,12211,12241,12391,12421,12517,12577]
private def companion (p : ℕ) := if p%3 = 1 then 2*p-1 else 4*p-1
private def inTable (p : ℕ) : Bool :=
  25179 ≤ companion p + 1 || p.gcd wheel != 1 || (companion p).gcd wheel != 1 || candidates.contains p

set_option maxRecDepth 4096 in
private theorem listed_3188 : ((List.range' 3188 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_3348 : ((List.range' 3348 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_3508 : ((List.range' 3508 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_3668 : ((List.range' 3668 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_3828 : ((List.range' 3828 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_3988 : ((List.range' 3988 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_4148 : ((List.range' 4148 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_4308 : ((List.range' 4308 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_4468 : ((List.range' 4468 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_4628 : ((List.range' 4628 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_4788 : ((List.range' 4788 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_4948 : ((List.range' 4948 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_5108 : ((List.range' 5108 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_5268 : ((List.range' 5268 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_5428 : ((List.range' 5428 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_5588 : ((List.range' 5588 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_5748 : ((List.range' 5748 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_5908 : ((List.range' 5908 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_6068 : ((List.range' 6068 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_6228 : ((List.range' 6228 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_6388 : ((List.range' 6388 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_6548 : ((List.range' 6548 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_6708 : ((List.range' 6708 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_6868 : ((List.range' 6868 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_7028 : ((List.range' 7028 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_7188 : ((List.range' 7188 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_7348 : ((List.range' 7348 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_7508 : ((List.range' 7508 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_7668 : ((List.range' 7668 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_7828 : ((List.range' 7828 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_7988 : ((List.range' 7988 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_8148 : ((List.range' 8148 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_8308 : ((List.range' 8308 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_8468 : ((List.range' 8468 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_8628 : ((List.range' 8628 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_8788 : ((List.range' 8788 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_8948 : ((List.range' 8948 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_9108 : ((List.range' 9108 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_9268 : ((List.range' 9268 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_9428 : ((List.range' 9428 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_9588 : ((List.range' 9588 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_9748 : ((List.range' 9748 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_9908 : ((List.range' 9908 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_10068 : ((List.range' 10068 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_10228 : ((List.range' 10228 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_10388 : ((List.range' 10388 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_10548 : ((List.range' 10548 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_10708 : ((List.range' 10708 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_10868 : ((List.range' 10868 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_11028 : ((List.range' 11028 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_11188 : ((List.range' 11188 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_11348 : ((List.range' 11348 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_11508 : ((List.range' 11508 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_11668 : ((List.range' 11668 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_11828 : ((List.range' 11828 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_11988 : ((List.range' 11988 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_12148 : ((List.range' 12148 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_12308 : ((List.range' 12308 160).all inTable) = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem listed_12468 : ((List.range' 12468 123).all inTable) = true := by decide +kernel

theorem candidates_complete {p : ℕ} (lo : 3188 ≤ p) (cap : companion p+1 < 25179)
    (pr : p.Prime) (qr : (companion p).Prime) : p ∈ candidates := by
  have qp : 1899 ≤ companion p := by unfold companion; split <;> omega
  have hi : p ≤ 12590 := by unfold companion at cap; split at cap <;> omega
  have test {i k : ℕ} (h : (List.range' i k).all inTable = true) (lo : i ≤ p) (hi : p < i+k) :
      inTable p = true := List.all_eq_true.mp h p (List.mem_range'_1.mpr ⟨lo,hi⟩)
  have hit : inTable p = true := by
    by_cases v7828 : p < 7828
    · by_cases v5428 : p < 5428
      · by_cases v4308 : p < 4308
        · by_cases v3668 : p < 3668
          · by_cases v3348 : p < 3348
            · exact test listed_3188 (by omega) (by omega)
            · by_cases v3508 : p < 3508
              · exact test listed_3348 (by omega) (by omega)
              · exact test listed_3508 (by omega) (by omega)
          · by_cases v3988 : p < 3988
            · by_cases v3828 : p < 3828
              · exact test listed_3668 (by omega) (by omega)
              · exact test listed_3828 (by omega) (by omega)
            · by_cases v4148 : p < 4148
              · exact test listed_3988 (by omega) (by omega)
              · exact test listed_4148 (by omega) (by omega)
        · by_cases v4788 : p < 4788
          · by_cases v4468 : p < 4468
            · exact test listed_4308 (by omega) (by omega)
            · by_cases v4628 : p < 4628
              · exact test listed_4468 (by omega) (by omega)
              · exact test listed_4628 (by omega) (by omega)
          · by_cases v5108 : p < 5108
            · by_cases v4948 : p < 4948
              · exact test listed_4788 (by omega) (by omega)
              · exact test listed_4948 (by omega) (by omega)
            · by_cases v5268 : p < 5268
              · exact test listed_5108 (by omega) (by omega)
              · exact test listed_5268 (by omega) (by omega)
      · by_cases v6548 : p < 6548
        · by_cases v5908 : p < 5908
          · by_cases v5588 : p < 5588
            · exact test listed_5428 (by omega) (by omega)
            · by_cases v5748 : p < 5748
              · exact test listed_5588 (by omega) (by omega)
              · exact test listed_5748 (by omega) (by omega)
          · by_cases v6228 : p < 6228
            · by_cases v6068 : p < 6068
              · exact test listed_5908 (by omega) (by omega)
              · exact test listed_6068 (by omega) (by omega)
            · by_cases v6388 : p < 6388
              · exact test listed_6228 (by omega) (by omega)
              · exact test listed_6388 (by omega) (by omega)
        · by_cases v7188 : p < 7188
          · by_cases v6868 : p < 6868
            · by_cases v6708 : p < 6708
              · exact test listed_6548 (by omega) (by omega)
              · exact test listed_6708 (by omega) (by omega)
            · by_cases v7028 : p < 7028
              · exact test listed_6868 (by omega) (by omega)
              · exact test listed_7028 (by omega) (by omega)
          · by_cases v7508 : p < 7508
            · by_cases v7348 : p < 7348
              · exact test listed_7188 (by omega) (by omega)
              · exact test listed_7348 (by omega) (by omega)
            · by_cases v7668 : p < 7668
              · exact test listed_7508 (by omega) (by omega)
              · exact test listed_7668 (by omega) (by omega)
    · by_cases v10228 : p < 10228
      · by_cases v8948 : p < 8948
        · by_cases v8308 : p < 8308
          · by_cases v7988 : p < 7988
            · exact test listed_7828 (by omega) (by omega)
            · by_cases v8148 : p < 8148
              · exact test listed_7988 (by omega) (by omega)
              · exact test listed_8148 (by omega) (by omega)
          · by_cases v8628 : p < 8628
            · by_cases v8468 : p < 8468
              · exact test listed_8308 (by omega) (by omega)
              · exact test listed_8468 (by omega) (by omega)
            · by_cases v8788 : p < 8788
              · exact test listed_8628 (by omega) (by omega)
              · exact test listed_8788 (by omega) (by omega)
        · by_cases v9588 : p < 9588
          · by_cases v9268 : p < 9268
            · by_cases v9108 : p < 9108
              · exact test listed_8948 (by omega) (by omega)
              · exact test listed_9108 (by omega) (by omega)
            · by_cases v9428 : p < 9428
              · exact test listed_9268 (by omega) (by omega)
              · exact test listed_9428 (by omega) (by omega)
          · by_cases v9908 : p < 9908
            · by_cases v9748 : p < 9748
              · exact test listed_9588 (by omega) (by omega)
              · exact test listed_9748 (by omega) (by omega)
            · by_cases v10068 : p < 10068
              · exact test listed_9908 (by omega) (by omega)
              · exact test listed_10068 (by omega) (by omega)
      · by_cases v11348 : p < 11348
        · by_cases v10708 : p < 10708
          · by_cases v10388 : p < 10388
            · exact test listed_10228 (by omega) (by omega)
            · by_cases v10548 : p < 10548
              · exact test listed_10388 (by omega) (by omega)
              · exact test listed_10548 (by omega) (by omega)
          · by_cases v11028 : p < 11028
            · by_cases v10868 : p < 10868
              · exact test listed_10708 (by omega) (by omega)
              · exact test listed_10868 (by omega) (by omega)
            · by_cases v11188 : p < 11188
              · exact test listed_11028 (by omega) (by omega)
              · exact test listed_11188 (by omega) (by omega)
        · by_cases v11988 : p < 11988
          · by_cases v11668 : p < 11668
            · by_cases v11508 : p < 11508
              · exact test listed_11348 (by omega) (by omega)
              · exact test listed_11508 (by omega) (by omega)
            · by_cases v11828 : p < 11828
              · exact test listed_11668 (by omega) (by omega)
              · exact test listed_11828 (by omega) (by omega)
          · by_cases v12308 : p < 12308
            · by_cases v12148 : p < 12148
              · exact test listed_11988 (by omega) (by omega)
              · exact test listed_12148 (by omega) (by omega)
            · by_cases v12468 : p < 12468
              · exact test listed_12308 (by omega) (by omega)
              · exact test listed_12468 (by omega) (by omega)
  simpa [inTable,not_le.mpr cap,wheel_prime pr (by omega),wheel_prime qr qp] using hit

set_option maxRecDepth 16384 in
private theorem remaining_137089_3191 {n : ℕ} (h : Conditions n 3191 137089 true) (present : 7927 ∈ simple n (support 3191 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,12763,16381,102103,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3251 {n : ℕ} (h : Conditions n 3251 137089 true) (present : 7927 ∈ simple n (support 3251 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,13003,16381,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3319 {n : ℕ} (h : Conditions n 3319 137089 true) (present : 7927 ∈ simple n (support 3319 137089).toFinset) : False := by
  apply true_exclusion h present ⟨5000000,22,[3,5,7,19,31,223,991,1783,6637,7927,8191,16381,106207,131071,212383,228223,262111,274177,524221,524287,622477,1048447,1048573,1244953,1699063,2096893,4194271,4386847,4980127]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3323 {n : ℕ} (h : Conditions n 3323 137089 true) (present : 7927 ∈ simple n (support 3323 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,13291,16381,131071,212671,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3407 {n : ℕ} (h : Conditions n 3407 137089 true) (present : 7927 ∈ simple n (support 3407 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,13627,16381,27253,131071,218047,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3491 {n : ℕ} (h : Conditions n 3491 137089 true) (present : 7927 ∈ simple n (support 3491 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,13963,16381,131071,223423,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3499 {n : ℕ} (h : Conditions n 3499 137089 true) (present : 7927 ∈ simple n (support 3499 137089).toFinset) : False := by
  apply true_exclusion h present ⟨5000000,22,[3,5,7,19,31,223,991,1783,6997,7927,8191,16381,131071,132961,223903,228223,262111,265921,274177,524221,524287,531841,531847,622477,1048447,1048573,1063693,1244953,1791487,2096893,3582463,3582973,4194271,4386847,4980127]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3527 {n : ℕ} (h : Conditions n 3527 137089 true) (present : 7927 ∈ simple n (support 3527 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,14107,16381,56431,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3529 {n : ℕ} (h : Conditions n 3529 137089 true) (present : 7927 ∈ simple n (support 3529 137089).toFinset) : False := by
  apply true_exclusion h present ⟨2000000,20,[3,5,7,19,31,223,991,1783,7057,7927,8191,16381,112927,131071,228223,262111,274177,524221,524287,536407,622477,1048447,1048573,1244953]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3581 {n : ℕ} (h : Conditions n 3581 137089 true) (present : 7927 ∈ simple n (support 3581 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,14323,16381,131071,228223,262111,274177,524221,524287,544273]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3607 {n : ℕ} (h : Conditions n 3607 137089 true) (present : 7927 ∈ simple n (support 3607 137089).toFinset) : False := by
  apply true_exclusion h present ⟨2000000,20,[3,5,7,19,31,223,991,1783,7213,7927,8191,16381,131071,228223,262111,274093,274177,524221,524287,548263,622477,1048447,1048573,1244953]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3671 {n : ℕ} (h : Conditions n 3671 137089 true) (present : 7927 ∈ simple n (support 3671 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,14683,16381,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3697 {n : ℕ} (h : Conditions n 3697 137089 true) (present : 7927 ∈ simple n (support 3697 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7393,7927,8191,16381,131071,228223,262111,274177,280933,524221,524287,561943,622477,1048447,1048573,1244953]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3739 {n : ℕ} (h : Conditions n 3739 137089 true) (present : 7927 ∈ simple n (support 3739 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7477,7927,8191,16381,131071,228223,239263,262111,274177,524221,524287,622477,1048447,1048573,1244953]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3797 {n : ℕ} (h : Conditions n 3797 137089 true) (present : 7927 ∈ simple n (support 3797 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,15187,16381,131071,228223,262111,274177,288571,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3833 {n : ℕ} (h : Conditions n 3833 137089 true) (present : 7927 ∈ simple n (support 3833 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,15331,16381,30661,131071,228223,262111,274177,490591,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3863 {n : ℕ} (h : Conditions n 3863 137089 true) (present : 7927 ∈ simple n (support 3863 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,15451,16381,131071,228223,262111,274177,524221,524287,587137]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3877 {n : ℕ} (h : Conditions n 3877 137089 true) (present : 7927 ∈ simple n (support 3877 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7753,7927,8191,16381,131071,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3911 {n : ℕ} (h : Conditions n 3911 137089 true) (present : 7927 ∈ simple n (support 3911 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,15643,16381,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3917 {n : ℕ} (h : Conditions n 3917 137089 true) (present : 7927 ∈ simple n (support 3917 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,15667,16381,31333,131071,228223,250687,262111,274177,297691,501343,524221,524287,595381,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3947 {n : ℕ} (h : Conditions n 3947 137089 true) (present : 7927 ∈ simple n (support 3947 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,15787,16381,31573,131071,228223,252583,252607,262111,274177,505213,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_3967 {n : ℕ} (h : Conditions n 3967 137089 true) (present : 7927 ∈ simple n (support 3967 137089).toFinset) : False := by
  apply true_exclusion h present ⟨3000000,21,[3,5,7,19,31,223,991,1783,7927,7933,8191,16381,63463,126943,131071,228223,262111,274177,524221,524287,602983,622477,1015423,1048447,1048573,1244953,2031103,2096893,2411593]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4027 {n : ℕ} (h : Conditions n 4027 137089 true) (present : 7927 ∈ simple n (support 4027 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8053,8191,16381,131071,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4051 {n : ℕ} (h : Conditions n 4051 137089 true) (present : 7927 ∈ simple n (support 4051 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7927,8101,8191,16381,129631,131071,228223,262111,274177,524221,524287,615751,622477,1048447,1048573,1244953]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4091 {n : ℕ} (h : Conditions n 4091 137089 true) (present : 7927 ∈ simple n (support 4091 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16363,16381,131071,228223,261823,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4111 {n : ℕ} (h : Conditions n 4111 137089 true) (present : 7927 ∈ simple n (support 4111 137089).toFinset) : False := by
  apply true_exclusion h present ⟨5000000,22,[3,5,7,19,31,223,991,1783,7927,8191,8221,16381,32887,131071,156217,228223,262111,263071,274177,312397,524221,524287,622477,1048447,1048573,1052287,1244953,2096893,2104567,4194271,4209151,4386847,4980127,4998823,4998943]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4159 {n : ℕ} (h : Conditions n 4159 137089 true) (present : 7927 ∈ simple n (support 4159 137089).toFinset) : False := by
  by_cases v16381 : 16381 ∈ simple n (support 4159 137089).toFinset
  · apply true_exclusion h present ⟨30000000,24,[3,5,7,19,31,223,991,1783,7927,8191,8317,16381,16633,131071,133087,228223,274177,524287,622477,632053,1048573,1244953,4194271,4386847,5209381,8517631,10112863,10418761,14830993,16777183,17035261,17345023,19278463,20837521,24018013,29212543]⟩ [(8191,16381)] []
    · intro e mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      subst e
      exact v16381
    · simp
    · decide +kernel
  · apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,8317,16633,131071,133087,228223,262111,274177,524221,524287,632053]⟩ [] [16381]
    · simp
    · intro r mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      subst r
      exact v16381
    · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4177 {n : ℕ} (h : Conditions n 4177 137089 true) (present : 7927 ∈ simple n (support 4177 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,8353,16381,131071,228223,262111,274177,524221,524287,622477,634903]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4211 {n : ℕ} (h : Conditions n 4211 137089 true) (present : 7927 ∈ simple n (support 4211 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,16843,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4231 {n : ℕ} (h : Conditions n 4231 137089 true) (present : 7927 ∈ simple n (support 4231 137089).toFinset) : False := by
  by_cases v16381 : 16381 ∈ simple n (support 4231 137089).toFinset
  · by_cases v135367 : 135367 ∈ simple n (support 4231 137089).toFinset
    · have v16921 : 16921 ∈ simple n (support 4231 137089).toFinset := required_child h v135367 (by norm_num) (by decide) (by decide) (by decide)
      apply true_exclusion h present ⟨30000000,24,[3,5,7,19,31,223,991,1783,7927,8191,8461,16381,16921,131071,135367,135391,228223,274177,524287,622477,1048573,1244953,4194271,4386847,5209381,10418761,16777183,17345023,19278463,20579431,20837521,29212543]⟩ [(8191,16381),(8461,16921),(16921,135367)] []
      · intro e mem
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl | mem
        · exact v16381
        rcases mem with rfl | mem
        · exact v16921
        subst e
        exact v135367
      · simp
      · decide +kernel
    · apply true_exclusion h present ⟨30000000,24,[3,5,7,19,31,223,991,1783,7927,8191,8461,16381,16921,131071,135391,228223,274177,524287,622477,642997,1048573,1083007,1244953,1285993,1286071,4194271,4386847,5144287,5209381,10288573,10418761,16777183,17328127,17345023,19278463,20579431,20837521,29212543]⟩ [(8191,16381)] [135367]
      · intro e mem
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
        subst e
        exact v16381
      · intro r mem
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
        subst r
        exact v135367
      · decide +kernel
  · apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7927,8191,8461,16921,131071,135367,135391,228223,262111,274177,524221,524287,642997,1048447,1048573,1083007,1285993,1286071]⟩ [] [16381]
    · simp
    · intro r mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      subst r
      exact v16381
    · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4241 {n : ℕ} (h : Conditions n 4241 137089 true) (present : 7927 ∈ simple n (support 4241 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,16963,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4253 {n : ℕ} (h : Conditions n 4253 137089 true) (present : 7927 ∈ simple n (support 4253 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,17011,131071,228223,262111,272191,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4261 {n : ℕ} (h : Conditions n 4261 137089 true) (present : 7927 ∈ simple n (support 4261 137089).toFinset) : False := by
  by_cases v16381 : 16381 ∈ simple n (support 4261 137089).toFinset
  · by_cases v136327 : 136327 ∈ simple n (support 4261 137089).toFinset
    · have v17041 : 17041 ∈ simple n (support 4261 137089).toFinset := required_child h v136327 (by norm_num) (by decide) (by decide) (by decide)
      apply true_exclusion h present ⟨100000000,26,[3,5,7,19,31,223,991,1783,7927,8191,8521,16381,17041,131071,136327,136351,228223,274177,524287,622477,1048573,1090807,1244953,4194271,4363231,4386847,5209381,8726461,8726527,10418761,16777183,17345023,17453053,19278463,20837521,29212543,33548287,33554167,39845887,41674903,67108351]⟩ [(8191,16381),(8521,17041),(17041,136327)] []
      · intro e mem
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl | mem
        · exact v16381
        rcases mem with rfl | mem
        · exact v17041
        subst e
        exact v136327
      · simp
      · decide +kernel
    · by_cases v17041 : 17041 ∈ simple n (support 4261 137089).toFinset
      · apply true_exclusion h present ⟨30000000,24,[3,5,7,19,31,223,991,1783,7927,8191,8521,16381,17041,131071,136351,228223,274177,524287,622477,647557,1048573,1090807,1244953,1295113,2181247,4194271,4363231,4386847,5209381,8726461,8726527,10418761,16777183,17345023,17453053,19278463,20721823,20837521,29212543]⟩ [(8191,16381),(8521,17041)] [136327]
        · intro e mem
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
          rcases mem with rfl | mem
          · exact v16381
          subst e
          exact v17041
        · intro r mem
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
          subst r
          exact v136327
        · decide +kernel
      · apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,8521,16381,131071,136351,228223,274177,323797,524287,622477,647593]⟩ [(8191,16381)] [17041,136327]
        · intro e mem
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
          subst e
          exact v16381
        · intro r mem
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
          rcases mem with rfl | mem
          · exact v17041
          subst r
          exact v136327
        · decide +kernel
  · apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7927,8191,8521,17041,131071,136327,136351,228223,262111,274177,323797,524221,524287,647557,647593,1048447,1048573,1090807,1295113,1295191]⟩ [] [16381]
    · simp
    · intro r mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      subst r
      exact v16381
    · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4339 {n : ℕ} (h : Conditions n 4339 137089 true) (present : 7927 ∈ simple n (support 4339 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7927,8191,8677,16381,131071,164881,228223,262111,274177,277663,329761,524221,524287,555391,622477,659521,1048447,1048573,1244953,1318903]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4357 {n : ℕ} (h : Conditions n 4357 137089 true) (present : 7927 ∈ simple n (support 4357 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,8713,16381,131071,139423,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4373 {n : ℕ} (h : Conditions n 4373 137089 true) (present : 7927 ∈ simple n (support 4373 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,17491,34981,131071,228223,262111,274177,279847,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4421 {n : ℕ} (h : Conditions n 4421 137089 true) (present : 7927 ∈ simple n (support 4421 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,17683,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4447 {n : ℕ} (h : Conditions n 4447 137089 true) (present : 7927 ∈ simple n (support 4447 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,8893,16381,71143,131071,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4457 {n : ℕ} (h : Conditions n 4457 137089 true) (present : 7927 ∈ simple n (support 4457 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,17827,131071,228223,262111,274177,338731,524221,524287,570463]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4463 {n : ℕ} (h : Conditions n 4463 137089 true) (present : 7927 ∈ simple n (support 4463 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,17851,131071,228223,262111,274177,285631,339187,524221,524287,571231,571261]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4481 {n : ℕ} (h : Conditions n 4481 137089 true) (present : 7927 ∈ simple n (support 4481 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,17923,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4493 {n : ℕ} (h : Conditions n 4493 137089 true) (present : 7927 ∈ simple n (support 4493 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,17971,71887,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4507 {n : ℕ} (h : Conditions n 4507 137089 true) (present : 7927 ∈ simple n (support 4507 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7927,8191,9013,16381,72103,131071,144223,228223,262111,274177,524221,524287,622477,685063,1048447,1048573,1244953]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4567 {n : ℕ} (h : Conditions n 4567 137089 true) (present : 7927 ∈ simple n (support 4567 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,9133,16381,73063,131071,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4591 {n : ℕ} (h : Conditions n 4591 137089 true) (present : 7927 ∈ simple n (support 4591 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,9181,16381,131071,174457,228223,262111,274177,293791,524221,524287,622477,697831]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4621 {n : ℕ} (h : Conditions n 4621 137089 true) (present : 7927 ∈ simple n (support 4621 137089).toFinset) : False := by
  apply true_exclusion h present ⟨8000000,22,[3,5,7,19,31,223,991,1783,7927,8191,9241,16381,18481,131071,228223,262111,274177,351157,524221,524287,591391,622477,702313,702391,1048447,1048573,1182781,1182847,1244953,2096893,2809567,4194271,4386847,4980127,5209381]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4639 {n : ℕ} (h : Conditions n 4639 137089 true) (present : 7927 ∈ simple n (support 4639 137089).toFinset) : False := by
  apply true_exclusion h present ⟨5000000,22,[3,5,7,19,31,223,991,1783,7927,8191,9277,16381,18553,131071,228223,262111,274177,524221,524287,622477,705013,705127,1048447,1048573,1244953,1410103,2096893,2375167,4194271,4386847,4980127]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4673 {n : ℕ} (h : Conditions n 4673 137089 true) (present : 7927 ∈ simple n (support 4673 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,18691,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4801 {n : ℕ} (h : Conditions n 4801 137089 true) (present : 7927 ∈ simple n (support 4801 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,9601,16381,131071,228223,262111,274177,524221,524287,614527,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4817 {n : ℕ} (h : Conditions n 4817 137089 true) (present : 7927 ∈ simple n (support 4817 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,19267,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4831 {n : ℕ} (h : Conditions n 4831 137089 true) (present : 7927 ∈ simple n (support 4831 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,9661,16381,131071,154591,183577,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4861 {n : ℕ} (h : Conditions n 4861 137089 true) (present : 7927 ∈ simple n (support 4861 137089).toFinset) : False := by
  apply true_exclusion h present ⟨3000000,21,[3,5,7,19,31,223,991,1783,7927,8191,9721,16381,19441,131071,228223,262111,274177,524221,524287,622477,738757,1048447,1048573,1244953,1477513,2096893]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4871 {n : ℕ} (h : Conditions n 4871 137089 true) (present : 7927 ∈ simple n (support 4871 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,19483,131071,155863,228223,262111,274177,311743,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4877 {n : ℕ} (h : Conditions n 4877 137089 true) (present : 7927 ∈ simple n (support 4877 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,19507,78031,131071,156061,228223,262111,274177,312121,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4909 {n : ℕ} (h : Conditions n 4909 137089 true) (present : 7927 ∈ simple n (support 4909 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,9817,16381,131071,228223,262111,274177,524221,524287,622477,746167]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4951 {n : ℕ} (h : Conditions n 4951 137089 true) (present : 7927 ∈ simple n (support 4951 137089).toFinset) : False := by
  by_cases v16381 : 16381 ∈ simple n (support 4951 137089).toFinset
  · apply true_exclusion h present ⟨100000000,26,[3,5,7,19,31,223,991,1783,7927,8191,9901,16381,19801,39607,131071,158407,188137,228223,274177,376237,524287,622477,1048573,1244953,2534527,3009751,4194271,4386847,5069023,5209381,6020263,10418761,12039007,12039583,16777183,17345023,19278463,20837521,28596823,29212543,33548287,33554167,39845887,41674903,67108351,81104383,81108991]⟩ [(8191,16381)] []
    · intro e mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      subst e
      exact v16381
    · simp
    · decide +kernel
  · apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7927,8191,9901,19801,39607,131071,158407,188137,228223,262111,274177,376237,524221,524287,1048447,1048573]⟩ [] [16381]
    · simp
    · intro r mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      subst r
      exact v16381
    · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4967 {n : ℕ} (h : Conditions n 4967 137089 true) (present : 7927 ∈ simple n (support 4967 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,19867,39733,131071,228223,262111,274177,317887,377491,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4973 {n : ℕ} (h : Conditions n 4973 137089 true) (present : 7927 ∈ simple n (support 4973 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,19891,131071,228223,262111,274177,318271,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_4987 {n : ℕ} (h : Conditions n 4987 137089 true) (present : 7927 ∈ simple n (support 4987 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,9973,16381,131071,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5003 {n : ℕ} (h : Conditions n 5003 137089 true) (present : 7927 ∈ simple n (support 5003 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,20011,131071,160087,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5081 {n : ℕ} (h : Conditions n 5081 137089 true) (present : 7927 ∈ simple n (support 5081 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,20323,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5087 {n : ℕ} (h : Conditions n 5087 137089 true) (present : 7927 ∈ simple n (support 5087 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,20347,40693,131071,228223,262111,274177,325543,386611,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5153 {n : ℕ} (h : Conditions n 5153 137089 true) (present : 7927 ∈ simple n (support 5153 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,20611,41221,131071,228223,262111,274177,391627,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5167 {n : ℕ} (h : Conditions n 5167 137089 true) (present : 7927 ∈ simple n (support 5167 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,10333,16381,131071,165343,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5179 {n : ℕ} (h : Conditions n 5179 137089 true) (present : 7927 ∈ simple n (support 5179 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,10357,16381,131071,228223,262111,274177,331423,524221,524287,622477,787207]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5227 {n : ℕ} (h : Conditions n 5227 137089 true) (present : 7927 ∈ simple n (support 5227 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,10453,16381,131071,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5237 {n : ℕ} (h : Conditions n 5237 137089 true) (present : 7927 ∈ simple n (support 5237 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,20947,41893,83791,131071,228223,262111,274177,398011,524221,524287,622477,670303]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5297 {n : ℕ} (h : Conditions n 5297 137089 true) (present : 7927 ∈ simple n (support 5297 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,21187,42373,84751,131071,169501,228223,262111,274177,524221,524287,622477,677983]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5303 {n : ℕ} (h : Conditions n 5303 137089 true) (present : 7927 ∈ simple n (support 5303 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,21211,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5381 {n : ℕ} (h : Conditions n 5381 137089 true) (present : 7927 ∈ simple n (support 5381 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,21523,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5419 {n : ℕ} (h : Conditions n 5419 137089 true) (present : 7927 ∈ simple n (support 5419 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7927,8191,10837,16381,21673,131071,228223,262111,274177,524221,524287,622477,823573,1048447,1048573,1244953]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5431 {n : ℕ} (h : Conditions n 5431 137089 true) (present : 7927 ∈ simple n (support 5431 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,10861,16381,131071,228223,262111,274177,412717,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5479 {n : ℕ} (h : Conditions n 5479 137089 true) (present : 7927 ∈ simple n (support 5479 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,10957,16381,131071,175327,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5501 {n : ℕ} (h : Conditions n 5501 137089 true) (present : 7927 ∈ simple n (support 5501 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,22003,131071,176023,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5507 {n : ℕ} (h : Conditions n 5507 137089 true) (present : 7927 ∈ simple n (support 5507 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,22027,44053,131071,228223,262111,274177,352423,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5531 {n : ℕ} (h : Conditions n 5531 137089 true) (present : 7927 ∈ simple n (support 5531 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,22123,131071,176983,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5557 {n : ℕ} (h : Conditions n 5557 137089 true) (present : 7927 ∈ simple n (support 5557 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,11113,16381,88903,131071,177823,228223,262111,274177,524221,524287,622477,711223]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5573 {n : ℕ} (h : Conditions n 5573 137089 true) (present : 7927 ∈ simple n (support 5573 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,22291,131071,178327,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5581 {n : ℕ} (h : Conditions n 5581 137089 true) (present : 7927 ∈ simple n (support 5581 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7927,8191,11161,16381,44647,89293,131071,228223,262111,274177,424117,524221,524287,622477,1048447,1048573,1244953,1428703]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5659 {n : ℕ} (h : Conditions n 5659 137089 true) (present : 7927 ∈ simple n (support 5659 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,11317,16381,131071,181087,228223,262111,274177,362143,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5741 {n : ℕ} (h : Conditions n 5741 137089 true) (present : 7927 ∈ simple n (support 5741 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,22963,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5749 {n : ℕ} (h : Conditions n 5749 137089 true) (present : 7927 ∈ simple n (support 5749 137089).toFinset) : False := by
  apply true_exclusion h present ⟨2000000,20,[3,5,7,19,31,223,991,1783,7927,8191,11497,16381,22993,131071,183943,218461,228223,262111,274177,524221,524287,622477,735871,1048447,1048573,1244953,1471543]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5783 {n : ℕ} (h : Conditions n 5783 137089 true) (present : 7927 ∈ simple n (support 5783 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,23131,46261,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5801 {n : ℕ} (h : Conditions n 5801 137089 true) (present : 7927 ∈ simple n (support 5801 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,23203,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5807 {n : ℕ} (h : Conditions n 5807 137089 true) (present : 7927 ∈ simple n (support 5807 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,23227,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5813 {n : ℕ} (h : Conditions n 5813 137089 true) (present : 7927 ∈ simple n (support 5813 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,23251,131071,186007,228223,262111,274177,372013,441787,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5839 {n : ℕ} (h : Conditions n 5839 137089 true) (present : 7927 ∈ simple n (support 5839 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,11677,16381,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5843 {n : ℕ} (h : Conditions n 5843 137089 true) (present : 7927 ∈ simple n (support 5843 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,23371,93487,131071,228223,262111,274177,373951,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_5851 {n : ℕ} (h : Conditions n 5851 137089 true) (present : 7927 ∈ simple n (support 5851 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7927,8191,11701,16381,46807,93607,131071,222337,228223,262111,274177,444637,524221,524287,622477,889351,1048447,1048573,1244953]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6011 {n : ℕ} (h : Conditions n 6011 137089 true) (present : 7927 ∈ simple n (support 6011 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,24043,131071,192343,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6037 {n : ℕ} (h : Conditions n 6037 137089 true) (present : 7927 ∈ simple n (support 6037 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,12073,16381,131071,193183,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6079 {n : ℕ} (h : Conditions n 6079 137089 true) (present : 7927 ∈ simple n (support 6079 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,12157,16381,131071,194527,228223,231001,262111,274177,389023,524221,524287,622477,778111]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6121 {n : ℕ} (h : Conditions n 6121 137089 true) (present : 7927 ∈ simple n (support 6121 137089).toFinset) : False := by
  apply true_exclusion h present ⟨2000000,20,[3,5,7,19,31,223,991,1783,7927,8191,12241,16381,24481,97927,131071,228223,232597,262111,274177,391711,524221,524287,622477,783421,783487,930277,1048447,1048573,1244953,1566847]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6143 {n : ℕ} (h : Conditions n 6143 137089 true) (present : 7927 ∈ simple n (support 6143 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,24571,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6151 {n : ℕ} (h : Conditions n 6151 137089 true) (present : 7927 ∈ simple n (support 6151 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,12301,16381,49207,98407,131071,196831,228223,262111,274177,467437,524221,524287,622477,934951]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6173 {n : ℕ} (h : Conditions n 6173 137089 true) (present : 7927 ∈ simple n (support 6173 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,24691,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6211 {n : ℕ} (h : Conditions n 6211 137089 true) (present : 7927 ∈ simple n (support 6211 137089).toFinset) : False := by
  apply true_exclusion h present ⟨5000000,22,[3,5,7,19,31,223,991,1783,7927,8191,12421,16381,24841,49681,99367,131071,198733,228223,236017,262111,274177,471997,524221,524287,622477,795007,944071,1048447,1048573,1244953,1887877,2096893,3180031,4194271,4386847,4980127]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6217 {n : ℕ} (h : Conditions n 6217 137089 true) (present : 7927 ∈ simple n (support 6217 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,12433,16381,131071,198943,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6229 {n : ℕ} (h : Conditions n 6229 137089 true) (present : 7927 ∈ simple n (support 6229 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7927,8191,12457,16381,49831,99661,131071,199321,228223,236701,262111,274177,524221,524287,622477,797287,797311,1048447,1048573,1244953]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6271 {n : ℕ} (h : Conditions n 6271 137089 true) (present : 7927 ∈ simple n (support 6271 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,12541,16381,131071,200671,228223,262111,274177,401311,401341,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6277 {n : ℕ} (h : Conditions n 6277 137089 true) (present : 7927 ∈ simple n (support 6277 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,12553,16381,131071,228223,262111,274177,477013,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6287 {n : ℕ} (h : Conditions n 6287 137089 true) (present : 7927 ∈ simple n (support 6287 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,25147,100591,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6301 {n : ℕ} (h : Conditions n 6301 137089 true) (present : 7927 ∈ simple n (support 6301 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,12601,16381,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6361 {n : ℕ} (h : Conditions n 6361 137089 true) (present : 7927 ∈ simple n (support 6361 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,12721,16381,131071,228223,262111,274177,483397,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6379 {n : ℕ} (h : Conditions n 6379 137089 true) (present : 7927 ∈ simple n (support 6379 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,12757,16381,51031,102061,131071,228223,262111,274177,408223,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6421 {n : ℕ} (h : Conditions n 6421 137089 true) (present : 7927 ∈ simple n (support 6421 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,12841,16381,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6427 {n : ℕ} (h : Conditions n 6427 137089 true) (present : 7927 ∈ simple n (support 6427 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,12853,16381,131071,205663,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6547 {n : ℕ} (h : Conditions n 6547 137089 true) (present : 7927 ∈ simple n (support 6547 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,13093,16381,104743,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6691 {n : ℕ} (h : Conditions n 6691 137089 true) (present : 7927 ∈ simple n (support 6691 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,13381,16381,53527,107053,131071,228223,254257,262111,274177,508477,508513,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6709 {n : ℕ} (h : Conditions n 6709 137089 true) (present : 7927 ∈ simple n (support 6709 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,13417,16381,26833,131071,214663,228223,254941,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6841 {n : ℕ} (h : Conditions n 6841 137089 true) (present : 7927 ∈ simple n (support 6841 137089).toFinset) : False := by
  apply true_exclusion h present ⟨8000000,22,[3,5,7,19,31,223,991,1783,7927,8191,13681,16381,27361,54721,54727,109441,109453,131071,218887,228223,262111,274177,524221,524287,622477,875647,1048447,1048573,1244953,1751293,2096893,3502207,4194271,4386847,4980127,5209381,7004383]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6961 {n : ℕ} (h : Conditions n 6961 137089 true) (present : 7927 ∈ simple n (support 6961 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,13921,16381,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_6967 {n : ℕ} (h : Conditions n 6967 137089 true) (present : 7927 ∈ simple n (support 6967 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,13933,16381,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7219 {n : ℕ} (h : Conditions n 7219 137089 true) (present : 7927 ∈ simple n (support 7219 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,14437,16381,57751,131071,228223,262111,274177,461983,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7297 {n : ℕ} (h : Conditions n 7297 137089 true) (present : 7927 ∈ simple n (support 7297 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,14593,16381,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7369 {n : ℕ} (h : Conditions n 7369 137089 true) (present : 7927 ∈ simple n (support 7369 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,14737,16381,29473,131071,228223,235783,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7411 {n : ℕ} (h : Conditions n 7411 137089 true) (present : 7927 ∈ simple n (support 7411 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1500000,20,[3,5,7,19,31,223,991,1783,7927,8191,14821,16381,29641,59281,131071,228223,237151,262111,274177,524221,524287,563197,622477,1048447,1048573,1126357,1244953]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7507 {n : ℕ} (h : Conditions n 7507 137089 true) (present : 7927 ∈ simple n (support 7507 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,15013,16381,120103,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7537 {n : ℕ} (h : Conditions n 7537 137089 true) (present : 7927 ∈ simple n (support 7537 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,15073,16381,131071,228223,241183,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7561 {n : ℕ} (h : Conditions n 7561 137089 true) (present : 7927 ∈ simple n (support 7561 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,15121,16381,30241,131071,228223,241951,262111,274177,524221,524287,574597,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7621 {n : ℕ} (h : Conditions n 7621 137089 true) (present : 7927 ∈ simple n (support 7621 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,15241,16381,131071,228223,243871,262111,274177,487741,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7639 {n : ℕ} (h : Conditions n 7639 137089 true) (present : 7927 ∈ simple n (support 7639 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,15277,16381,30553,131071,228223,244423,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7681 {n : ℕ} (h : Conditions n 7681 137089 true) (present : 7927 ∈ simple n (support 7681 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,15361,16381,122887,131071,228223,262111,274177,291877,524221,524287,583753]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7687 {n : ℕ} (h : Conditions n 7687 137089 true) (present : 7927 ∈ simple n (support 7687 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,15373,16381,131071,228223,245983,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7867 {n : ℕ} (h : Conditions n 7867 137089 true) (present : 7927 ∈ simple n (support 7867 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,15733,16381,125863,131071,228223,262111,274177,524221,524287,597853]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_7951 {n : ℕ} (h : Conditions n 7951 137089 true) (present : 7927 ∈ simple n (support 7951 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,15901,16381,63607,127207,131071,228223,254413,262111,274177,524221,524287,604237,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8017 {n : ℕ} (h : Conditions n 8017 137089 true) (present : 7927 ∈ simple n (support 8017 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16033,16381,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8167 {n : ℕ} (h : Conditions n 8167 137089 true) (present : 7927 ∈ simple n (support 8167 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16333,16381,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8191 {n : ℕ} (h : Conditions n 8191 137089 true) (present : 7927 ∈ simple n (support 8191 137089).toFinset) : False := by
  apply true_exclusion h present ⟨250000,17,[3,5,7,19,31,223,991,1783,7927,16381,131071,228223]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8209 {n : ℕ} (h : Conditions n 8209 137089 true) (present : 7927 ∈ simple n (support 8209 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,16417,32833,131071,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8287 {n : ℕ} (h : Conditions n 8287 137089 true) (present : 7927 ∈ simple n (support 8287 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,16573,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8317 {n : ℕ} (h : Conditions n 8317 137089 true) (present : 7927 ∈ simple n (support 8317 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,16633,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8329 {n : ℕ} (h : Conditions n 8329 137089 true) (present : 7927 ∈ simple n (support 8329 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,16657,131071,228223,262111,274177,316501,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8461 {n : ℕ} (h : Conditions n 8461 137089 true) (present : 7927 ∈ simple n (support 8461 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,16921,131071,135367,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8521 {n : ℕ} (h : Conditions n 8521 137089 true) (present : 7927 ∈ simple n (support 8521 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,17041,131071,136327,228223,262111,274177,323797,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8527 {n : ℕ} (h : Conditions n 8527 137089 true) (present : 7927 ∈ simple n (support 8527 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,17053,131071,228223,262111,272863,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8539 {n : ℕ} (h : Conditions n 8539 137089 true) (present : 7927 ∈ simple n (support 8539 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,17077,68311,131071,136621,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8629 {n : ℕ} (h : Conditions n 8629 137089 true) (present : 7927 ∈ simple n (support 8629 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,17257,34513,69031,131071,228223,262111,274177,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8647 {n : ℕ} (h : Conditions n 8647 137089 true) (present : 7927 ∈ simple n (support 8647 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,17293,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8689 {n : ℕ} (h : Conditions n 8689 137089 true) (present : 7927 ∈ simple n (support 8689 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,17377,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_8941 {n : ℕ} (h : Conditions n 8941 137089 true) (present : 7927 ∈ simple n (support 8941 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,17881,71527,131071,143053,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9007 {n : ℕ} (h : Conditions n 9007 137089 true) (present : 7927 ∈ simple n (support 9007 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,18013,131071,144103,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9049 {n : ℕ} (h : Conditions n 9049 137089 true) (present : 7927 ∈ simple n (support 9049 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,18097,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9067 {n : ℕ} (h : Conditions n 9067 137089 true) (present : 7927 ∈ simple n (support 9067 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,18133,131071,145063,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9091 {n : ℕ} (h : Conditions n 9091 137089 true) (present : 7927 ∈ simple n (support 9091 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,18181,72727,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9109 {n : ℕ} (h : Conditions n 9109 137089 true) (present : 7927 ∈ simple n (support 9109 137089).toFinset) : False := by
  apply true_exclusion h present ⟨800000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,18217,36433,72871,131071,228223,262111,274177,346141,524221,524287,622477,692281]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9127 {n : ℕ} (h : Conditions n 9127 137089 true) (present : 7927 ∈ simple n (support 9127 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,18253,131071,146023,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9151 {n : ℕ} (h : Conditions n 9151 137089 true) (present : 7927 ∈ simple n (support 9151 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,18301,131071,146407,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9157 {n : ℕ} (h : Conditions n 9157 137089 true) (present : 7927 ∈ simple n (support 9157 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,18313,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9199 {n : ℕ} (h : Conditions n 9199 137089 true) (present : 7927 ∈ simple n (support 9199 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,18397,36793,131071,228223,262111,274177,524221,524287,588703]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9241 {n : ℕ} (h : Conditions n 9241 137089 true) (present : 7927 ∈ simple n (support 9241 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,18481,131071,228223,262111,274177,351157,524221,524287,591391]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9277 {n : ℕ} (h : Conditions n 9277 137089 true) (present : 7927 ∈ simple n (support 9277 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,18553,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9319 {n : ℕ} (h : Conditions n 9319 137089 true) (present : 7927 ∈ simple n (support 9319 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,18637,37273,74551,131071,149101,228223,262111,274177,298201,354121,524221,524287,622477]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9397 {n : ℕ} (h : Conditions n 9397 137089 true) (present : 7927 ∈ simple n (support 9397 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,18793,131071,150343,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9619 {n : ℕ} (h : Conditions n 9619 137089 true) (present : 7927 ∈ simple n (support 9619 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,19237,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9721 {n : ℕ} (h : Conditions n 9721 137089 true) (present : 7927 ∈ simple n (support 9721 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,19441,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9739 {n : ℕ} (h : Conditions n 9739 137089 true) (present : 7927 ∈ simple n (support 9739 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,19477,38953,131071,228223,262111,274177,370081,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9859 {n : ℕ} (h : Conditions n 9859 137089 true) (present : 7927 ∈ simple n (support 9859 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,19717,131071,228223,262111,274177,374641,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9901 {n : ℕ} (h : Conditions n 9901 137089 true) (present : 7927 ∈ simple n (support 9901 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,19801,131071,158407,228223,262111,274177,376237,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9907 {n : ℕ} (h : Conditions n 9907 137089 true) (present : 7927 ∈ simple n (support 9907 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,19813,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_9931 {n : ℕ} (h : Conditions n 9931 137089 true) (present : 7927 ∈ simple n (support 9931 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,19861,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10177 {n : ℕ} (h : Conditions n 10177 137089 true) (present : 7927 ∈ simple n (support 10177 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,20353,131071,162823,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10267 {n : ℕ} (h : Conditions n 10267 137089 true) (present : 7927 ∈ simple n (support 10267 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,20533,131071,228223,262111,274177,328543]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10321 {n : ℕ} (h : Conditions n 10321 137089 true) (present : 7927 ∈ simple n (support 10321 137089).toFinset) : False := by
  apply true_exclusion h present ⟨1000000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,20641,41281,82561,82567,131071,165133,228223,262111,274177,330247,330271,524221,524287,622477,660493]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10429 {n : ℕ} (h : Conditions n 10429 137089 true) (present : 7927 ∈ simple n (support 10429 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,20857,83431,131071,166861,228223,262111,274177,333721,396301,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10501 {n : ℕ} (h : Conditions n 10501 137089 true) (present : 7927 ∈ simple n (support 10501 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,21001,131071,228223,262111,274177,336031]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10531 {n : ℕ} (h : Conditions n 10531 137089 true) (present : 7927 ∈ simple n (support 10531 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,21061,84247,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10597 {n : ℕ} (h : Conditions n 10597 137089 true) (present : 7927 ∈ simple n (support 10597 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,21193,131071,228223,262111,274177,339103]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10639 {n : ℕ} (h : Conditions n 10639 137089 true) (present : 7927 ∈ simple n (support 10639 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,21277,131071,228223,262111,274177,340447]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10657 {n : ℕ} (h : Conditions n 10657 137089 true) (present : 7927 ∈ simple n (support 10657 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,21313,131071,170503,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10789 {n : ℕ} (h : Conditions n 10789 137089 true) (present : 7927 ∈ simple n (support 10789 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,21577,86311,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10831 {n : ℕ} (h : Conditions n 10831 137089 true) (present : 7927 ∈ simple n (support 10831 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,21661,43321,131071,228223,262111,274177,411577,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10837 {n : ℕ} (h : Conditions n 10837 137089 true) (present : 7927 ∈ simple n (support 10837 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,21673,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_10909 {n : ℕ} (h : Conditions n 10909 137089 true) (present : 7927 ∈ simple n (support 10909 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,21817,43633,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_11047 {n : ℕ} (h : Conditions n 11047 137089 true) (present : 7927 ∈ simple n (support 11047 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,22093,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_11251 {n : ℕ} (h : Conditions n 11251 137089 true) (present : 7927 ∈ simple n (support 11251 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,22501,90007,131071,180007,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_11287 {n : ℕ} (h : Conditions n 11287 137089 true) (present : 7927 ∈ simple n (support 11287 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,22573,131071,228223,262111,274177,361183]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_11311 {n : ℕ} (h : Conditions n 11311 137089 true) (present : 7927 ∈ simple n (support 11311 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,22621,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_11497 {n : ℕ} (h : Conditions n 11497 137089 true) (present : 7927 ∈ simple n (support 11497 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,22993,131071,183943,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_11527 {n : ℕ} (h : Conditions n 11527 137089 true) (present : 7927 ∈ simple n (support 11527 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,23053,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_11587 {n : ℕ} (h : Conditions n 11587 137089 true) (present : 7927 ∈ simple n (support 11587 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,23173,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_11779 {n : ℕ} (h : Conditions n 11779 137089 true) (present : 7927 ∈ simple n (support 11779 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,23557,131071,228223,262111,274177,376927]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_11839 {n : ℕ} (h : Conditions n 11839 137089 true) (present : 7927 ∈ simple n (support 11839 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,23677,47353,131071,228223,262111,274177,378823,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_11887 {n : ℕ} (h : Conditions n 11887 137089 true) (present : 7927 ∈ simple n (support 11887 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,23773,131071,228223,262111,274177,380383]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_11959 {n : ℕ} (h : Conditions n 11959 137089 true) (present : 7927 ∈ simple n (support 11959 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,23917,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_12049 {n : ℕ} (h : Conditions n 12049 137089 true) (present : 7927 ∈ simple n (support 12049 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,24097,48193,131071,228223,262111,274177,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_12211 {n : ℕ} (h : Conditions n 12211 137089 true) (present : 7927 ∈ simple n (support 12211 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,24421,97687,131071,228223,262111,274177,390751,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_12241 {n : ℕ} (h : Conditions n 12241 137089 true) (present : 7927 ∈ simple n (support 12241 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,24481,97927,131071,228223,262111,274177,391711,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_12391 {n : ℕ} (h : Conditions n 12391 137089 true) (present : 7927 ∈ simple n (support 12391 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,24781,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_12421 {n : ℕ} (h : Conditions n 12421 137089 true) (present : 7927 ∈ simple n (support 12421 137089).toFinset) : False := by
  apply true_exclusion h present ⟨600000,19,[3,5,7,19,31,223,991,1783,7927,8191,16381,24841,49681,99367,131071,198733,228223,262111,274177,471997,524221,524287]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_12517 {n : ℕ} (h : Conditions n 12517 137089 true) (present : 7927 ∈ simple n (support 12517 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,25033,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem remaining_137089_12577 {n : ℕ} (h : Conditions n 12577 137089 true) (present : 7927 ∈ simple n (support 12577 137089).toFinset) : False := by
  apply true_exclusion h present ⟨400000,18,[3,5,7,19,31,223,991,1783,7927,8191,16381,25153,131071,228223,262111,274177]⟩ [] []
  · simp
  · simp
  · decide +kernel

private def survivor (p : ℕ) : Prop := p = 3331 ∨ p = 3391 ∨ p = 3709 ∨ p = 3769

private theorem group_137089_0 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([3191,3251,3319,3323,3331,3391,3407,3491,3499,3527,3529,3581,3607,3671,3697,3709] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (remaining_137089_3191 h simple7).elim
  · exact (remaining_137089_3251 h simple7).elim
  · exact (remaining_137089_3319 h simple7).elim
  · exact (remaining_137089_3323 h simple7).elim
  · simp [survivor]
  · simp [survivor]
  · exact (remaining_137089_3407 h simple7).elim
  · exact (remaining_137089_3491 h simple7).elim
  · exact (remaining_137089_3499 h simple7).elim
  · exact (remaining_137089_3527 h simple7).elim
  · exact (remaining_137089_3529 h simple7).elim
  · exact (remaining_137089_3581 h simple7).elim
  · exact (remaining_137089_3607 h simple7).elim
  · exact (remaining_137089_3671 h simple7).elim
  · exact (remaining_137089_3697 h simple7).elim
  · simp [survivor]

private theorem group_137089_1 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([3739,3769,3797,3833,3863,3877,3911,3917,3947,3967,4027,4051,4091,4111,4159,4177] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (remaining_137089_3739 h simple7).elim
  · simp [survivor]
  · exact (remaining_137089_3797 h simple7).elim
  · exact (remaining_137089_3833 h simple7).elim
  · exact (remaining_137089_3863 h simple7).elim
  · exact (remaining_137089_3877 h simple7).elim
  · exact (remaining_137089_3911 h simple7).elim
  · exact (remaining_137089_3917 h simple7).elim
  · exact (remaining_137089_3947 h simple7).elim
  · exact (remaining_137089_3967 h simple7).elim
  · exact (remaining_137089_4027 h simple7).elim
  · exact (remaining_137089_4051 h simple7).elim
  · exact (remaining_137089_4091 h simple7).elim
  · exact (remaining_137089_4111 h simple7).elim
  · exact (remaining_137089_4159 h simple7).elim
  · exact (remaining_137089_4177 h simple7).elim

private theorem group_137089_2 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([4211,4231,4241,4253,4261,4339,4357,4373,4421,4447,4457,4463,4481,4493,4507,4567] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (remaining_137089_4211 h simple7).elim
  · exact (remaining_137089_4231 h simple7).elim
  · exact (remaining_137089_4241 h simple7).elim
  · exact (remaining_137089_4253 h simple7).elim
  · exact (remaining_137089_4261 h simple7).elim
  · exact (remaining_137089_4339 h simple7).elim
  · exact (remaining_137089_4357 h simple7).elim
  · exact (remaining_137089_4373 h simple7).elim
  · exact (remaining_137089_4421 h simple7).elim
  · exact (remaining_137089_4447 h simple7).elim
  · exact (remaining_137089_4457 h simple7).elim
  · exact (remaining_137089_4463 h simple7).elim
  · exact (remaining_137089_4481 h simple7).elim
  · exact (remaining_137089_4493 h simple7).elim
  · exact (remaining_137089_4507 h simple7).elim
  · exact (remaining_137089_4567 h simple7).elim

private theorem group_137089_3 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([4591,4621,4639,4673,4801,4817,4831,4861,4871,4877,4909,4951,4967,4973,4987,5003] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (remaining_137089_4591 h simple7).elim
  · exact (remaining_137089_4621 h simple7).elim
  · exact (remaining_137089_4639 h simple7).elim
  · exact (remaining_137089_4673 h simple7).elim
  · exact (remaining_137089_4801 h simple7).elim
  · exact (remaining_137089_4817 h simple7).elim
  · exact (remaining_137089_4831 h simple7).elim
  · exact (remaining_137089_4861 h simple7).elim
  · exact (remaining_137089_4871 h simple7).elim
  · exact (remaining_137089_4877 h simple7).elim
  · exact (remaining_137089_4909 h simple7).elim
  · exact (remaining_137089_4951 h simple7).elim
  · exact (remaining_137089_4967 h simple7).elim
  · exact (remaining_137089_4973 h simple7).elim
  · exact (remaining_137089_4987 h simple7).elim
  · exact (remaining_137089_5003 h simple7).elim

private theorem group_137089_4 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([5081,5087,5153,5167,5179,5227,5237,5297,5303,5381,5419,5431,5479,5501,5507,5531] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (remaining_137089_5081 h simple7).elim
  · exact (remaining_137089_5087 h simple7).elim
  · exact (remaining_137089_5153 h simple7).elim
  · exact (remaining_137089_5167 h simple7).elim
  · exact (remaining_137089_5179 h simple7).elim
  · exact (remaining_137089_5227 h simple7).elim
  · exact (remaining_137089_5237 h simple7).elim
  · exact (remaining_137089_5297 h simple7).elim
  · exact (remaining_137089_5303 h simple7).elim
  · exact (remaining_137089_5381 h simple7).elim
  · exact (remaining_137089_5419 h simple7).elim
  · exact (remaining_137089_5431 h simple7).elim
  · exact (remaining_137089_5479 h simple7).elim
  · exact (remaining_137089_5501 h simple7).elim
  · exact (remaining_137089_5507 h simple7).elim
  · exact (remaining_137089_5531 h simple7).elim

private theorem group_137089_5 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([5557,5573,5581,5659,5741,5749,5783,5801,5807,5813,5839,5843,5851,6011,6037,6079] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (remaining_137089_5557 h simple7).elim
  · exact (remaining_137089_5573 h simple7).elim
  · exact (remaining_137089_5581 h simple7).elim
  · exact (remaining_137089_5659 h simple7).elim
  · exact (remaining_137089_5741 h simple7).elim
  · exact (remaining_137089_5749 h simple7).elim
  · exact (remaining_137089_5783 h simple7).elim
  · exact (remaining_137089_5801 h simple7).elim
  · exact (remaining_137089_5807 h simple7).elim
  · exact (remaining_137089_5813 h simple7).elim
  · exact (remaining_137089_5839 h simple7).elim
  · exact (remaining_137089_5843 h simple7).elim
  · exact (remaining_137089_5851 h simple7).elim
  · exact (remaining_137089_6011 h simple7).elim
  · exact (remaining_137089_6037 h simple7).elim
  · exact (remaining_137089_6079 h simple7).elim

private theorem group_137089_6 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([6121,6143,6151,6173,6211,6217,6229,6271,6277,6287,6301,6361,6379,6421,6427,6547] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (remaining_137089_6121 h simple7).elim
  · exact (remaining_137089_6143 h simple7).elim
  · exact (remaining_137089_6151 h simple7).elim
  · exact (remaining_137089_6173 h simple7).elim
  · exact (remaining_137089_6211 h simple7).elim
  · exact (remaining_137089_6217 h simple7).elim
  · exact (remaining_137089_6229 h simple7).elim
  · exact (remaining_137089_6271 h simple7).elim
  · exact (remaining_137089_6277 h simple7).elim
  · exact (remaining_137089_6287 h simple7).elim
  · exact (remaining_137089_6301 h simple7).elim
  · exact (remaining_137089_6361 h simple7).elim
  · exact (remaining_137089_6379 h simple7).elim
  · exact (remaining_137089_6421 h simple7).elim
  · exact (remaining_137089_6427 h simple7).elim
  · exact (remaining_137089_6547 h simple7).elim

private theorem group_137089_7 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([6691,6709,6841,6961,6967,7219,7297,7369,7411,7507,7537,7561,7621,7639,7681,7687] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (remaining_137089_6691 h simple7).elim
  · exact (remaining_137089_6709 h simple7).elim
  · exact (remaining_137089_6841 h simple7).elim
  · exact (remaining_137089_6961 h simple7).elim
  · exact (remaining_137089_6967 h simple7).elim
  · exact (remaining_137089_7219 h simple7).elim
  · exact (remaining_137089_7297 h simple7).elim
  · exact (remaining_137089_7369 h simple7).elim
  · exact (remaining_137089_7411 h simple7).elim
  · exact (remaining_137089_7507 h simple7).elim
  · exact (remaining_137089_7537 h simple7).elim
  · exact (remaining_137089_7561 h simple7).elim
  · exact (remaining_137089_7621 h simple7).elim
  · exact (remaining_137089_7639 h simple7).elim
  · exact (remaining_137089_7681 h simple7).elim
  · exact (remaining_137089_7687 h simple7).elim

private theorem group_137089_8 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([7867,7951,8017,8167,8191,8209,8287,8317,8329,8461,8521,8527,8539,8629,8647,8689] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (remaining_137089_7867 h simple7).elim
  · exact (remaining_137089_7951 h simple7).elim
  · exact (remaining_137089_8017 h simple7).elim
  · exact (remaining_137089_8167 h simple7).elim
  · exact (remaining_137089_8191 h simple7).elim
  · exact (remaining_137089_8209 h simple7).elim
  · exact (remaining_137089_8287 h simple7).elim
  · exact (remaining_137089_8317 h simple7).elim
  · exact (remaining_137089_8329 h simple7).elim
  · exact (remaining_137089_8461 h simple7).elim
  · exact (remaining_137089_8521 h simple7).elim
  · exact (remaining_137089_8527 h simple7).elim
  · exact (remaining_137089_8539 h simple7).elim
  · exact (remaining_137089_8629 h simple7).elim
  · exact (remaining_137089_8647 h simple7).elim
  · exact (remaining_137089_8689 h simple7).elim

private theorem group_137089_9 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([8941,9007,9049,9067,9091,9109,9127,9151,9157,9199,9241,9277,9319,9397,9619,9721] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (remaining_137089_8941 h simple7).elim
  · exact (remaining_137089_9007 h simple7).elim
  · exact (remaining_137089_9049 h simple7).elim
  · exact (remaining_137089_9067 h simple7).elim
  · exact (remaining_137089_9091 h simple7).elim
  · exact (remaining_137089_9109 h simple7).elim
  · exact (remaining_137089_9127 h simple7).elim
  · exact (remaining_137089_9151 h simple7).elim
  · exact (remaining_137089_9157 h simple7).elim
  · exact (remaining_137089_9199 h simple7).elim
  · exact (remaining_137089_9241 h simple7).elim
  · exact (remaining_137089_9277 h simple7).elim
  · exact (remaining_137089_9319 h simple7).elim
  · exact (remaining_137089_9397 h simple7).elim
  · exact (remaining_137089_9619 h simple7).elim
  · exact (remaining_137089_9721 h simple7).elim

private theorem group_137089_10 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([9739,9859,9901,9907,9931,10177,10267,10321,10429,10501,10531,10597,10639,10657,10789,10831] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (remaining_137089_9739 h simple7).elim
  · exact (remaining_137089_9859 h simple7).elim
  · exact (remaining_137089_9901 h simple7).elim
  · exact (remaining_137089_9907 h simple7).elim
  · exact (remaining_137089_9931 h simple7).elim
  · exact (remaining_137089_10177 h simple7).elim
  · exact (remaining_137089_10267 h simple7).elim
  · exact (remaining_137089_10321 h simple7).elim
  · exact (remaining_137089_10429 h simple7).elim
  · exact (remaining_137089_10501 h simple7).elim
  · exact (remaining_137089_10531 h simple7).elim
  · exact (remaining_137089_10597 h simple7).elim
  · exact (remaining_137089_10639 h simple7).elim
  · exact (remaining_137089_10657 h simple7).elim
  · exact (remaining_137089_10789 h simple7).elim
  · exact (remaining_137089_10831 h simple7).elim

private theorem group_137089_11 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([10837,10909,11047,11251,11287,11311,11497,11527,11587,11779,11839,11887,11959,12049,12211,12241] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (remaining_137089_10837 h simple7).elim
  · exact (remaining_137089_10909 h simple7).elim
  · exact (remaining_137089_11047 h simple7).elim
  · exact (remaining_137089_11251 h simple7).elim
  · exact (remaining_137089_11287 h simple7).elim
  · exact (remaining_137089_11311 h simple7).elim
  · exact (remaining_137089_11497 h simple7).elim
  · exact (remaining_137089_11527 h simple7).elim
  · exact (remaining_137089_11587 h simple7).elim
  · exact (remaining_137089_11779 h simple7).elim
  · exact (remaining_137089_11839 h simple7).elim
  · exact (remaining_137089_11887 h simple7).elim
  · exact (remaining_137089_11959 h simple7).elim
  · exact (remaining_137089_12049 h simple7).elim
  · exact (remaining_137089_12211 h simple7).elim
  · exact (remaining_137089_12241 h simple7).elim

private theorem group_137089_12 {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (hp : p ∈ ([12391,12421,12517,12577] : List ℕ)) : survivor p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (remaining_137089_12391 h simple7).elim
  · exact (remaining_137089_12421 h simple7).elim
  · exact (remaining_137089_12517 h simple7).elim
  · exact (remaining_137089_12577 h simple7).elim

private theorem group_137089 {n p : ℕ} (h : Conditions n p 137089 true) (simple7 : 7927 ∈ simple n (support p 137089).toFinset)
    (hp : p ∈ candidates) : survivor p := by
  change p ∈ (([3191,3251,3319,3323,3331,3391,3407,3491,3499,3527,3529,3581,3607,3671,3697,3709] : List ℕ) ++ (([3739,3769,3797,3833,3863,3877,3911,3917,3947,3967,4027,4051,4091,4111,4159,4177] : List ℕ) ++ (([4211,4231,4241,4253,4261,4339,4357,4373,4421,4447,4457,4463,4481,4493,4507,4567] : List ℕ) ++ (([4591,4621,4639,4673,4801,4817,4831,4861,4871,4877,4909,4951,4967,4973,4987,5003] : List ℕ) ++ (([5081,5087,5153,5167,5179,5227,5237,5297,5303,5381,5419,5431,5479,5501,5507,5531] : List ℕ) ++ (([5557,5573,5581,5659,5741,5749,5783,5801,5807,5813,5839,5843,5851,6011,6037,6079] : List ℕ) ++ (([6121,6143,6151,6173,6211,6217,6229,6271,6277,6287,6301,6361,6379,6421,6427,6547] : List ℕ) ++ (([6691,6709,6841,6961,6967,7219,7297,7369,7411,7507,7537,7561,7621,7639,7681,7687] : List ℕ) ++ (([7867,7951,8017,8167,8191,8209,8287,8317,8329,8461,8521,8527,8539,8629,8647,8689] : List ℕ) ++ (([8941,9007,9049,9067,9091,9109,9127,9151,9157,9199,9241,9277,9319,9397,9619,9721] : List ℕ) ++ (([9739,9859,9901,9907,9931,10177,10267,10321,10429,10501,10531,10597,10639,10657,10789,10831] : List ℕ) ++ (([10837,10909,11047,11251,11287,11311,11497,11527,11587,11779,11839,11887,11959,12049,12211,12241] : List ℕ) ++ (([12391,12421,12517,12577] : List ℕ)))))))))))))) at hp
  simp only [List.mem_append] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp
  · exact group_137089_0 h simple7 hp
  · exact group_137089_1 h simple7 hp
  · exact group_137089_2 h simple7 hp
  · exact group_137089_3 h simple7 hp
  · exact group_137089_4 h simple7 hp
  · exact group_137089_5 h simple7 hp
  · exact group_137089_6 h simple7 hp
  · exact group_137089_7 h simple7 hp
  · exact group_137089_8 h simple7 hp
  · exact group_137089_9 h simple7 hp
  · exact group_137089_10 h simple7 hp
  · exact group_137089_11 h simple7 hp
  · exact group_137089_12 h simple7 hp

private theorem remaining_four {n p : ℕ} (h : Conditions n p 137089 true)
    (simple7 : 7927 ∈ simple n (support p 137089).toFinset) (lo : 3188 ≤ p) (pr : p.Prime)
    (qr : (companion p).Prime) (cap : companion p+1 < 25179) : survivor p :=
  group_137089 h simple7 (candidates_complete lo cap pr qr)

set_option maxRecDepth 16384 in
private theorem chain_137089_3331 {n : ℕ} (h : Conditions n 3331 137089 true)
    (z : 7927 ∈ simple n (support 3331 137089).toFinset) : 16381 ∈ simple n (support 3331 137089).toFinset := by
  by_contra no
  apply true_exclusion h z ⟨1500000,20,[3,5,7,19,31,223,991,1783,6661,7927,8191,26647,106591,131071,213181,228223,262111,274177,524221,524287,1048447,1048573]⟩ [] [16381]
  · simp
  · simpa using no
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem chain_137089_3391 {n : ℕ} (h : Conditions n 3391 137089 true)
    (z : 7927 ∈ simple n (support 3391 137089).toFinset) : 16381 ∈ simple n (support 3391 137089).toFinset := by
  by_contra no
  apply true_exclusion h z ⟨1500000,20,[3,5,7,19,31,223,991,1783,6781,7927,8191,27127,128857,131071,216991,228223,257713,262111,274177,433981,524221,524287,1048447,1048573]⟩ [] [16381]
  · simp
  · simpa using no
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem chain_137089_3709 {n : ℕ} (h : Conditions n 3709 137089 true)
    (z : 7927 ∈ simple n (support 3709 137089).toFinset) : 16381 ∈ simple n (support 3709 137089).toFinset := by
  by_contra no
  apply true_exclusion h z ⟨3000000,21,[3,5,7,19,31,223,991,1783,7417,7927,8191,29671,59341,118681,118687,131071,228223,237343,237361,237373,262111,274177,474751,524221,524287,949471,1048447,1048573,1127383,1898887,1898983,2096893]⟩ [] [16381]
  · simp
  · simpa using no
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem chain_137089_3769 {n : ℕ} (h : Conditions n 3769 137089 true)
    (z : 7927 ∈ simple n (support 3769 137089).toFinset) : 16381 ∈ simple n (support 3769 137089).toFinset := by
  by_contra no
  apply true_exclusion h z ⟨3000000,21,[3,5,7,19,31,223,991,1783,7537,7927,8191,15073,120607,131071,228223,241183,262111,274177,524221,524287,1048447,1048573,1145623,2096893]⟩ [] [16381]
  · simp
  · simpa using no
  · decide +kernel

theorem forced_pair {n p : ℕ} (h : Conditions n p 137089 true)
    (z : 7927 ∈ simple n (support p 137089).toFinset) (hp : survivor p) :
    8191 ∈ simple n (support p 137089).toFinset ∧ 16381 ∈ simple n (support p 137089).toFinset := by
  have big : 16381 ∈ simple n (support p 137089).toFinset := by
    rcases hp with rfl | rfl | rfl | rfl
    · exact chain_137089_3331 h z
    · exact chain_137089_3391 h z
    · exact chain_137089_3709 h z
    · exact chain_137089_3769 h z
  refine ⟨required_child h big (by norm_num) (by decide) ?_ (by decide),big⟩
  rcases hp with rfl | rfl | rfl | rfl <;> decide

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem whole_upper {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (h2 : 2 ∣ n) :
    2 ≤ boost n S * abundance (simple n S) := by
  classical
  obtain ⟨K,K',P,hP,hK,KK,ratio,E,mem⟩ := setup7 h hs h2
  have link : P = simple n S := Finset.ext fun q ↦ (mem q).trans (mem_simple h.2.ne').symm
  subst P
  have K0 : K ≠ 0 := fun e ↦ ((hs 2).mp (hK 2 Nat.prime_two (e ▸ dvd_zero 2))).2.1 rfl
  have Kq : (0 : ℚ) < K := by exact_mod_cast Nat.pos_of_ne_zero K0
  let a := padicValNat 2 n
  let P := simple n S
  have hpos (q) (hq : q ∈ P) : 0 < q := (hP q hq).1.pos
  have hEq : (1+1/(2 : ℚ)^a) * ((K' : ℚ) / K) * abundance P = 2 := by
    have hY : (0 : ℚ) < ∏ q ∈ P, (q : ℚ) :=
      Finset.prod_pos fun q hq ↦ by exact_mod_cast hpos q hq
    have hcast : ((2 : ℚ)^a+1)*K'*∏ q ∈ P, ((q : ℚ)+1) =
        2^(a+1)*K*∏ q ∈ P,(q : ℚ) := by
      have e := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at e
      exact e
    have e : abundance P = (∏ q ∈ P, ((q : ℚ)+1)) / ∏ q ∈ P, (q : ℚ) := by
      rw [abundance,← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have : (0 : ℚ) < q := by exact_mod_cast hpos q hq
      field_simp
    have powpos : (0 : ℚ) < (2 : ℚ)^a := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  calc
    _ = _ := hEq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio (by positivity))
      (Finset.prod_nonneg fun _ _ ↦ by positivity)

private def cost (q : ℕ) := (q+1).factorization 2
private def adjustment (price : ℚ) (q : ℕ) := max 0 (1/(q : ℚ)-price*(cost q : ℚ))
private def priceMass (C F : Finset ℕ) (price : ℚ) (available : ℕ) : ℚ :=
  price*(available : ℚ) + ∑ q ∈ C \ F, adjustment price q

theorem priced_bound {n X A : ℕ} {S C F : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (h2 : 2 ∣ n)
    (Xpos : 0 < X) (coreLow : F ⊆ low n S X) (cover : low n S X ⊆ C)
    (capacity : padicValNat 2 n+1 - S.card - (∑ q ∈ F, cost q) ≤ A)
    (t : ℚ) (price : 1/(X : ℚ) ≤ t) (hm : priceMass C F t A < 1) :
    2*(1-priceMass C F t A) ≤ boost n S * abundance F := by
  classical
  let L := low n S X
  let H := high n S X
  let J := L \ F
  have splitPay := Finset.sum_sdiff (f := cost) coreLow
  have cap0 := two_budget (X := X) h hs
  change S.card + (∑ q ∈ L, cost q) + H.card ≤ _ at cap0
  have cap : (∑ q ∈ J, cost q) + H.card ≤ A := by
    change (∑ q ∈ J, cost q) + ∑ q ∈ F, cost q = ∑ q ∈ L, cost q at splitPay
    omega
  have Xq : (0 : ℚ) < X := by exact_mod_cast Xpos
  have t0 : 0 ≤ t := le_trans (by positivity) price
  have highMass : (∑ q ∈ H, 1/(q : ℚ)) ≤ t*(H.card : ℚ) := by
    simpa only [nsmul_eq_mul,mul_comm] using Finset.sum_le_card_nsmul H (fun q : ℕ ↦ 1/(q : ℚ)) t
      (fun q hq ↦ (one_div_le_one_div_of_le Xq (by exact_mod_cast (Finset.mem_filter.mp hq).2.le)).trans price)
  have adjust : (∑ q ∈ J, adjustment t q) ≤ ∑ q ∈ C \ F, adjustment t q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff_left F cover)
      (fun _ _ _ ↦ le_max_left _ _)
  have lowMass : (∑ q ∈ J, 1/(q : ℚ)) ≤ t*(∑ q ∈ J, (cost q : ℚ)) + ∑ q ∈ J, adjustment t q := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    unfold adjustment
    linarith [le_max_right 0 (1/(q : ℚ)-t*(cost q : ℚ))]
  have capq : (∑ q ∈ J, (cost q : ℚ)) + (H.card : ℚ) ≤ A := by exact_mod_cast cap
  have dis : Disjoint J H := by
    apply Finset.disjoint_left.mpr
    intro q hj hh
    have := (Finset.mem_filter.mp (Finset.sdiff_subset hj : q ∈ L)).2
    have := (Finset.mem_filter.mp (show q ∈ high n S X from hh)).2
    omega
  have mass : (∑ q ∈ J ∪ H, 1/(q : ℚ)) ≤ priceMass C F t A := by
    rw [Finset.sum_union dis,priceMass]
    nlinarith [mul_nonneg t0 (sub_nonneg.mpr capq)]
  have nonneg : 0 ≤ abundance (J ∪ H) := Finset.prod_nonneg fun _ _ ↦ by positivity
  have bound : abundance (J ∪ H) ≤ 1/(1-priceMass C F t A) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-priceMass C F t A)]
    have step := one_sub_sum_mul_prod_le (J ∪ H) (fun q : ℕ ↦ 1/(q : ℚ)) (fun _ _ ↦ by positivity)
    change (1-_) * abundance (J ∪ H) ≤ 1 at step
    nlinarith [mul_nonneg (sub_nonneg.mpr mass) nonneg]
  have split : abundance (simple n S) = abundance F * abundance (J ∪ H) := by
    have part := Finset.prod_filter_mul_prod_filter_not (simple n S) (fun q ↦ q ≤ X) (fun q : ℕ ↦ 1+1/(q : ℚ))
    simp only [not_le] at part
    change abundance L * abundance H = _ at part
    have others := Finset.prod_sdiff (f := fun q : ℕ ↦ 1+1/(q : ℚ)) coreLow
    change abundance J * abundance F = abundance L at others
    have union : abundance (J ∪ H) = abundance J * abundance H := Finset.prod_union dis
    change abundance L * abundance H = abundance (simple n S) at part
    rw [← part,← others,union]
    ring
  have whole := whole_upper h hs h2
  rw [split,← mul_assoc] at whole
  have bn : 0 ≤ boost n S := mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have fn : 0 ≤ abundance F := Finset.prod_nonneg fun _ _ ↦ by positivity
  have result := whole.trans (mul_le_mul_of_nonneg_left bound (mul_nonneg bn fn))
  rw [mul_one_div] at result
  exact (le_div_iff₀ (by linarith)).mp result

private def priceReject (p b : ℕ) (t : Trial) (fs : List ℕ) (d : ℕ) : Prop :=
  let F := fs.toFinset
  let S := (support p b).toFinset
  let paid := S.card + ∑ q ∈ F, cost q
  let mass := priceMass t.pool.toFinset F (1/(d : ℚ)) (65-paid)
  (fs.all (fun q ↦ q ≤ t.cutoff) = true) ∧
    (2 < abundance F ∨ 65 < paid ∨
      (1/(t.cutoff : ℚ) ≤ 1/(d : ℚ) ∧ mass < 1 ∧ upperBoost p b * abundance F < 2*(1-mass)))

private instance (p b : ℕ) (t : Trial) (fs : List ℕ) (d : ℕ) : Decidable (priceReject p b t fs d) := by
  unfold priceReject
  infer_instance

theorem price_exclusion {n p b : ℕ} (h : Conditions n p b true) (a64 : padicValNat 2 n = 64)
    (z : 7927 ∈ simple n (support p b).toFinset) (t : Trial) (extra : List (ℕ × ℕ)) (out fs : List ℕ) (d : ℕ)
    (known : ∀ r ∈ fs, r ∈ simple n (support p b).toFinset)
    (banned : ∀ r ∈ out, r ∉ simple n (support p b).toFinset)
    (cert : restrictedCheck p b true (standardEdges ++ extra) out t = true ∧
      extra.all (fun e ↦ fs.contains e.2) = true ∧ priceReject p b t fs d) : False := by
  obtain ⟨check,extras,xlow,fail⟩ := cert
  let S := (support p b).toFinset
  let F := fs.toFinset
  have parents (e : ℕ × ℕ) (he : e ∈ standardEdges ++ extra) : e.2 ∈ simple n S := by
    rcases List.mem_append.mp he with hr | hx
    · simp only [standardEdges,roots,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hr
      rcases hr with (rfl | rfl | rfl | rfl | rfl) | rfl
      all_goals first | exact z | exact h.coreIn _ (by decide)
    · exact known _ (by simpa using List.all_eq_true.mp extras _ hx)
  obtain ⟨xl,cover⟩ := restricted_listed h t (standardEdges ++ extra) out parents banned check
  have sub : F ⊆ low n S t.cutoff := by
    intro q hq
    obtain hq' : q ∈ fs := List.mem_toFinset.mp hq
    exact Finset.mem_filter.mpr ⟨known q hq',by simpa using List.all_eq_true.mp xlow q hq'⟩
  rcases fail with tooHigh | costOver | ⟨price,mass,sep⟩
  · have le : abundance F ≤ abundance (low n S t.cutoff) := by
      apply Finset.prod_le_prod_of_subset_of_one_le sub
      · intro q _; positivity
      · intro q _ _; exact le_add_of_nonneg_right (by positivity)
    exact (not_lt_of_ge (le.trans (window_of_perfect h.perfect h.repeats h.evenN t.cutoff xl).1)) tooHigh
  · have cap := two_budget (X := t.cutoff) h.perfect h.repeats
    have pay : ∑ q ∈ F, cost q ≤ ∑ q ∈ low n S t.cutoff, cost q := Finset.sum_le_sum_of_subset sub
    change S.card + (∑ q ∈ low n S t.cutoff, cost q) + _ ≤ _ at cap
    rw [a64] at cap
    change 65 < S.card + ∑ q ∈ F, cost q at costOver
    omega
  · have cap : padicValNat 2 n+1-S.card-(∑ q ∈ F, cost q) ≤ 65-(S.card+∑ q ∈ F, cost q) := by
      rw [a64,Nat.sub_sub]
    have bound := priced_bound h.perfect h.repeats h.evenN (by omega : 0 < t.cutoff) sub cover cap (1/(d : ℚ)) price mass
    have eq : boost n S = upperBoost p b := by simp only [boost,upperBoost,a64,S]
    rw [eq] at bound
    exact (not_lt_of_ge bound) sep

set_option maxRecDepth 16384 in
private theorem budget_137089_3331 {n : ℕ} (h : Conditions n 3331 137089 true) (a64 : padicValNat 2 n = 64)
    (v7927 : 7927 ∈ simple n (support 3331 137089).toFinset) (v6661 : 6661 ∈ simple n (support 3331 137089).toFinset) (v16381 : 16381 ∈ simple n (support 3331 137089).toFinset) (v274177 : 274177 ∈ simple n (support 3331 137089).toFinset) : False := by
  have v8191 : 8191 ∈ simple n (support 3331 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
  apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,6661,7927,8191,16381,26647,106591,131071,213181,228223,274177,524287,622477,1048573,1244953,1705447,3410431,4049887,4050457,4194271,4386847,5209381,6821791]⟩ [(8191,16381)] [] [3,5,7,19,31,223,991,1783,6661,7927,8191,16381,274177] 1597561
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem budget_137089_3391 {n : ℕ} (h : Conditions n 3391 137089 true) (a64 : padicValNat 2 n = 64)
    (v7927 : 7927 ∈ simple n (support 3391 137089).toFinset) (v6781 : 6781 ∈ simple n (support 3391 137089).toFinset) (v16381 : 16381 ∈ simple n (support 3391 137089).toFinset) (v274177 : 274177 ∈ simple n (support 3391 137089).toFinset) : False := by
  have v8191 : 8191 ∈ simple n (support 3391 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
  apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,6781,7927,8191,16381,27127,128857,131071,216991,228223,257713,274177,433981,524287,622477,1048573,1244953,1736191,3471847,4123303,4194271,4386847,5209381,6943711,9793093]⟩ [(8191,16381)] [] [3,5,7,19,31,223,991,1783,6781,7927,8191,16381,274177] 1597561
  · intro q mem
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
  · simp
  · decide +kernel

set_option maxRecDepth 16384 in
private theorem budget_137089_3709 {n : ℕ} (h : Conditions n 3709 137089 true) (a64 : padicValNat 2 n = 64)
    (v7927 : 7927 ∈ simple n (support 3709 137089).toFinset) (v7417 : 7417 ∈ simple n (support 3709 137089).toFinset) (v16381 : 16381 ∈ simple n (support 3709 137089).toFinset) (v274177 : 274177 ∈ simple n (support 3709 137089).toFinset) : False := by
  by_cases v237343 : 237343 ∈ simple n (support 3709 137089).toFinset
  · by_cases v237361 : 237361 ∈ simple n (support 3709 137089).toFinset
    · by_cases v237373 : 237373 ∈ simple n (support 3709 137089).toFinset
      · have v8191 : 8191 ∈ simple n (support 3709 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
        have v118681 : 118681 ∈ simple n (support 3709 137089).toFinset := required_child h v237361 (by norm_num) (by decide) (by decide) (by decide)
        have v59341 : 59341 ∈ simple n (support 3709 137089).toFinset := required_child h v118681 (by norm_num) (by decide) (by decide) (by decide)
        have v29671 : 29671 ∈ simple n (support 3709 137089).toFinset := required_child h v59341 (by norm_num) (by decide) (by decide) (by decide)
        have v118687 : 118687 ∈ simple n (support 3709 137089).toFinset := required_child h v237373 (by norm_num) (by decide) (by decide) (by decide)
        apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,59341,118681,118687,131071,228223,237343,237361,237373,274177,474751,524287,622477,1048573,1244953,1898887,1898983,4194271,4386847,5209381,7596031,9020173]⟩ [(7417,237343),(8191,16381),(29671,59341),(59341,118681),(118681,237361),(118687,237373)] [] [3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,59341,118681,118687,237343,237361,237373,274177] 1
        · intro q mem
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
        · simp
        · decide +kernel
      · have v8191 : 8191 ∈ simple n (support 3709 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
        have v118681 : 118681 ∈ simple n (support 3709 137089).toFinset := required_child h v237361 (by norm_num) (by decide) (by decide) (by decide)
        have v59341 : 59341 ∈ simple n (support 3709 137089).toFinset := required_child h v118681 (by norm_num) (by decide) (by decide) (by decide)
        have v29671 : 29671 ∈ simple n (support 3709 137089).toFinset := required_child h v59341 (by norm_num) (by decide) (by decide) (by decide)
        apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,59341,118681,118687,131071,228223,237343,237361,274177,474751,524287,622477,1048573,1244953,1898887,4194271,4386847,5209381,7596031]⟩ [(7417,237343),(8191,16381),(29671,59341),(59341,118681),(118681,237361)] [237373] [3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,59341,118681,237343,237361,274177] 1048573
        · intro q mem
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
        · intro q mem
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
          rcases mem with rfl <;> assumption
        · decide +kernel
    · have v8191 : 8191 ∈ simple n (support 3709 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
      apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,59341,118681,118687,131071,228223,237343,237373,274177,474751,524287,622477,949471,1048573,1244953,1898983,4194271,4386847,5209381,7596031,9019831,9020173]⟩ [(7417,237343),(8191,16381)] [237361] [3,5,7,19,31,223,991,1783,7417,7927,8191,16381,237343,274177] 1048573
      · intro q mem
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
      · intro q mem
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl <;> assumption
      · decide +kernel
  · by_cases v228223 : 228223 ∈ simple n (support 3709 137089).toFinset
    · have v8191 : 8191 ∈ simple n (support 3709 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
      apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,59341,118681,118687,131071,228223,237361,237373,274177,474751,524287,622477,949471,1048573,1127383,1244953,1898887,1898983,4194271,4386847,5209381,7596031,9019831,9020173]⟩ [(1783,228223),(8191,16381)] [237343] [3,5,7,19,31,223,991,1783,7417,7927,8191,16381,228223,274177] 593435
      · intro q mem
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
      · intro q mem
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl <;> assumption
      · decide +kernel
    · by_cases v524287 : 524287 ∈ simple n (support 3709 137089).toFinset
      · have v8191 : 8191 ∈ simple n (support 3709 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
        apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,59341,118681,118687,131071,237361,237373,274177,474751,524287,622477,949471,1048573,1127383,1244953,1898887,1898983,4194271,4386847,5209381,7596031,9019831,9020173]⟩ [(8191,16381)] [228223,237343] [3,5,7,19,31,223,991,1783,7417,7927,8191,16381,274177,524287] 1
        · intro q mem
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
        · intro q mem
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
          rcases mem with rfl | rfl <;> assumption
        · decide +kernel
      · by_cases v131071 : 131071 ∈ simple n (support 3709 137089).toFinset
        · have v8191 : 8191 ∈ simple n (support 3709 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
          apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,59341,118681,118687,131071,237361,237373,274177,474751,622477,949471,1127383,1244953,1898887,1898983,4194271,4386847,5209381,7596031,9019831,9020173]⟩ [(8191,16381)] [228223,237343,524287] [3,5,7,19,31,223,991,1783,7417,7927,8191,16381,131071,274177] 59341
          · intro q mem
            simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
            rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
          · intro q mem
            simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
            rcases mem with rfl | rfl | rfl <;> assumption
          · decide +kernel
        · by_cases v474751 : 474751 ∈ simple n (support 3709 137089).toFinset
          · have v8191 : 8191 ∈ simple n (support 3709 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
            apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,59341,118681,118687,237361,237373,274177,474751,622477,949471,1127383,1244953,1898887,1898983,4386847,5209381,7596031,9019831,9020173]⟩ [(8191,16381)] [131071,228223,237343,524287] [3,5,7,19,31,223,991,1783,7417,7927,8191,16381,274177,474751] 593435
            · intro q mem
              simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
              rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
            · intro q mem
              simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
              rcases mem with rfl | rfl | rfl | rfl <;> assumption
            · decide +kernel
          · by_cases v1244953 : 1244953 ∈ simple n (support 3709 137089).toFinset
            · by_cases v59341 : 59341 ∈ simple n (support 3709 137089).toFinset
              · have v8191 : 8191 ∈ simple n (support 3709 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
                have v29671 : 29671 ∈ simple n (support 3709 137089).toFinset := required_child h v59341 (by norm_num) (by decide) (by decide) (by decide)
                have v622477 : 622477 ∈ simple n (support 3709 137089).toFinset := required_child h v1244953 (by norm_num) (by decide) (by decide) (by decide)
                apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,59341,118681,118687,237361,237373,274177,622477,1244953,1898887,1898983,4386847,7596031]⟩ [(19,622477),(8191,16381),(16381,622477),(29671,59341),(622477,1244953)] [131071,228223,237343,474751,524287] [3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,59341,274177,622477,1244953] 5696661
                · intro q mem
                  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
                  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
                · intro q mem
                  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
                  rcases mem with rfl | rfl | rfl | rfl | rfl <;> assumption
                · decide +kernel
              · have v8191 : 8191 ∈ simple n (support 3709 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
                have v622477 : 622477 ∈ simple n (support 3709 137089).toFinset := required_child h v1244953 (by norm_num) (by decide) (by decide) (by decide)
                apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,118687,237373,274177,622477,949471,1244953,1898983,4386847,7596031]⟩ [(19,622477),(8191,16381),(16381,622477),(622477,1244953)] [59341,131071,228223,237343,474751,524287] [3,5,7,19,31,223,991,1783,7417,7927,8191,16381,274177,622477,1244953] 5696949
                · intro q mem
                  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
                  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
                · intro q mem
                  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
                  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
                · decide +kernel
            · have v8191 : 8191 ∈ simple n (support 3709 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
              apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7417,7927,8191,16381,29671,59341,118681,118687,237361,237373,274177,622477,949471,1127383,1898887,1898983,4386847,5209381,7596031,9019831,9020173]⟩ [(8191,16381)] [131071,228223,237343,474751,524287,1244953] [3,5,7,19,31,223,991,1783,7417,7927,8191,16381,274177] 4747355
              · intro q mem
                simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
                rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
              · intro q mem
                simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
                rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
              · decide +kernel

set_option maxRecDepth 16384 in
private theorem budget_137089_3769 {n : ℕ} (h : Conditions n 3769 137089 true) (a64 : padicValNat 2 n = 64)
    (v7927 : 7927 ∈ simple n (support 3769 137089).toFinset) (v7537 : 7537 ∈ simple n (support 3769 137089).toFinset) (v16381 : 16381 ∈ simple n (support 3769 137089).toFinset) (v274177 : 274177 ∈ simple n (support 3769 137089).toFinset) : False := by
  by_cases v15073 : 15073 ∈ simple n (support 3769 137089).toFinset
  · by_cases v524287 : 524287 ∈ simple n (support 3769 137089).toFinset
    · have v8191 : 8191 ∈ simple n (support 3769 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
      apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,120607,131071,228223,274177,524287,622477,1048573,1244953,4194271,4386847,5209381,9164383]⟩ [(7537,15073),(8191,16381)] [] [3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,274177,524287] 1
      · intro q mem
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
      · simp
      · decide +kernel
    · by_cases v131071 : 131071 ∈ simple n (support 3769 137089).toFinset
      · have v8191 : 8191 ∈ simple n (support 3769 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
        apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,120607,131071,228223,274177,622477,1244953,4194271,4386847,5209381,9164383]⟩ [(7537,15073),(8191,16381)] [524287] [3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,131071,274177] 1
        · intro q mem
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
          rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
        · intro q mem
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
          rcases mem with rfl <;> assumption
        · decide +kernel
      · by_cases v1244953 : 1244953 ∈ simple n (support 3769 137089).toFinset
        · by_cases v120607 : 120607 ∈ simple n (support 3769 137089).toFinset
          · by_cases v228223 : 228223 ∈ simple n (support 3769 137089).toFinset
            · have v8191 : 8191 ∈ simple n (support 3769 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
              have v622477 : 622477 ∈ simple n (support 3769 137089).toFinset := required_child h v1244953 (by norm_num) (by decide) (by decide) (by decide)
              apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,120607,228223,274177,622477,1244953,4386847]⟩ [(19,622477),(1783,228223),(7537,15073),(8191,16381),(16381,622477),(622477,1244953)] [131071,524287] [3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,120607,228223,274177,622477,1244953] 1
              · intro q mem
                simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
                rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
              · intro q mem
                simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
                rcases mem with rfl | rfl <;> assumption
              · decide +kernel
            · have v8191 : 8191 ∈ simple n (support 3769 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
              have v622477 : 622477 ∈ simple n (support 3769 137089).toFinset := required_child h v1244953 (by norm_num) (by decide) (by decide) (by decide)
              apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,120607,274177,622477,1244953,4386847]⟩ [(19,622477),(7537,15073),(8191,16381),(16381,622477),(622477,1244953)] [131071,228223,524287] [3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,120607,274177,622477,1244953] 10000000
              · intro q mem
                simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
                rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
              · intro q mem
                simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
                rcases mem with rfl | rfl | rfl <;> assumption
              · decide +kernel
          · have v8191 : 8191 ∈ simple n (support 3769 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
            have v622477 : 622477 ∈ simple n (support 3769 137089).toFinset := required_child h v1244953 (by norm_num) (by decide) (by decide) (by decide)
            apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,228223,274177,622477,1244953,4386847]⟩ [(19,622477),(7537,15073),(8191,16381),(16381,622477),(622477,1244953)] [120607,131071,524287] [3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,274177,622477,1244953] 10000000
            · intro q mem
              simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
              rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
            · intro q mem
              simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
              rcases mem with rfl | rfl | rfl <;> assumption
            · decide +kernel
        · by_cases v622477 : 622477 ∈ simple n (support 3769 137089).toFinset
          · have v8191 : 8191 ∈ simple n (support 3769 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
            apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,120607,228223,274177,622477,4386847]⟩ [(19,622477),(7537,15073),(8191,16381),(16381,622477)] [131071,524287,1244953] [3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,274177,622477] 10000000
            · intro q mem
              simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
              rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
            · intro q mem
              simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
              rcases mem with rfl | rfl | rfl <;> assumption
            · decide +kernel
          · have v8191 : 8191 ∈ simple n (support 3769 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
            apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,120607,228223,274177,4386847,5209381,9164383]⟩ [(7537,15073),(8191,16381)] [131071,524287,622477,1244953] [3,5,7,19,31,223,991,1783,7537,7927,8191,15073,16381,274177] 10000000
            · intro q mem
              simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
              rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
            · intro q mem
              simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
              rcases mem with rfl | rfl | rfl | rfl <;> assumption
            · decide +kernel
  · have v8191 : 8191 ∈ simple n (support 3769 137089).toFinset := required_child h v16381 (by norm_num) (by decide) (by decide) (by decide)
    apply price_exclusion h a64 v7927 ⟨10000000,23,[3,5,7,19,31,223,991,1783,7537,7927,8191,16381,120607,131071,228223,241183,274177,524287,622477,1048573,1145623,1244953,4194271,4386847,5209381]⟩ [(8191,16381)] [15073] [3,5,7,19,31,223,991,1783,7537,7927,8191,16381,274177] 1597561
    · intro q mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | exact h.coreIn _ (by decide)
    · intro q mem
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
      rcases mem with rfl <;> assumption
    · decide +kernel

theorem from_single_exponent {n p b r : ℕ} (h : Conditions n p b true) (pr : r.Prime)
    (odd : r ≠ 2) (one : n.factorization r = 1) : r ∈ simple n (support p b).toFinset := by
  have dv : r^1 ∣ n := (pr.pow_dvd_iff_le_factorization h.perfect.2.ne').mpr one.ge
  refine (mem_simple h.perfect.2.ne').mpr ⟨pr,odd,by simpa using dv,?_⟩
  intro rs
  have le := (pr.pow_dvd_iff_le_factorization h.perfect.2.ne').mp ((h.repeats r).mp rs).2.2
  omega

theorem rough_valuation {a : ℕ} (h : a%128=64) (ne : a ≠ 64)
    (rough : ∀ q : ℕ, q.Prime → q ∣ a/64 → 41 ≤ q) : 2624 ≤ a := by
  have hd : 64 ∣ a := by omega
  have eq : a/64*64 = a := Nat.div_mul_cancel hd
  have pos : 1 < a/64 := by omega
  have lower := rough _ (Nat.minFac_prime (by omega : a/64 ≠ 1)) (Nat.minFac_dvd (a/64))
  have upper := Nat.minFac_le (by omega : 0 < a/64)
  omega

private theorem floor3151 {p : ℕ} (h : 3188 ≤ p) : 3151 ≤ p := by omega
private theorem ge64 {a : ℕ} (h : a%128=64) : 64 ≤ a := by omega

private theorem survivors_mod {p : ℕ} (h : survivor p) : p%3 = 1 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

private theorem decimal_small {q : ℕ}
    (h : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    q = 2 ∨ q ∈ core := by simpa only [core,List.mem_cons,List.mem_nil_iff,or_false] using h
private theorem decimal_core {n : ℕ}
    (h : 3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) :
    ∀ r ∈ core, r ∣ n := by
  simpa only [core,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] using h

private theorem once_of_member {n r p b : ℕ} (h : Conditions n p b true) (mem : r ∈ simple n (support p b).toFinset) :
    r ∣ n ∧ ¬ r^2 ∣ n := by
  obtain ⟨pr,ne,dv,ns⟩ := (mem_simple h.perfect.2.ne').mp mem
  exact ⟨dv,fun sq ↦ ns ((h.repeats _).mpr ⟨pr,ne,sq⟩)⟩

private theorem member_of_once {n p b r : ℕ} (h : Conditions n p b true) (pr : r.Prime) (odd : r ≠ 2)
    (v : r ∣ n ∧ ¬r^2 ∣ n) : r ∈ simple n (support p b).toFinset :=
  (mem_simple h.perfect.2.ne').mpr ⟨pr,odd,v.1,fun hr ↦ v.2 ((h.repeats _).mp hr).2.2⟩

private theorem partner_odd {p : ℕ} (lo : 3188 ≤ p) : 2*p-1 ≠ 2 := by omega

theorem classified {n p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) (shape : S = {p,137089,67280421310721})
    (lo : 3188 ≤ p) (pr : p.Prime) (a : padicValNat 2 n % 128 = 64)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (known : 3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n)
    (z : 7927 ∣ n ∧ ¬7927^2 ∣ n)
    (pair : (companion p).Prime ∧ companion p ∣ n ∧ ¬ (companion p)^2 ∣ n ∧ companion p+1 < 25179)
    (rough : ∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n / 64 → 41 ≤ q) (expA : n.factorization 274177 = 1) :
    survivor p ∧ 2624 ≤ padicValNat 2 n ∧ (8191 ∣ n ∧ ¬8191^2 ∣ n) ∧
      (16381 ∣ n ∧ ¬16381^2 ∣ n) ∧ (2*p-1).Prime ∧ (2*p-1) ∣ n ∧ ¬(2*p-1)^2 ∣ n := by
  have actual : Conditions n p 137089 true := actual_conditions h hs shape (floor3151 lo) (by decide) (ge64 a)
    (fun q qr dv lt ↦ decimal_small (small q qr dv lt)) (decimal_core known) (fun _ ↦ rfl)
  have zP := member_of_once actual (by norm_num : Nat.Prime 7927) (by decide) z
  have four := remaining_four actual zP lo pr pair.1 pair.2.2.2
  obtain ⟨h8,h16⟩ := forced_pair actual zP four
  have pm := survivors_mod four
  simp only [companion,if_pos pm] at pair
  have cp := member_of_once actual pair.1 (partner_odd lo) ⟨pair.2.1,pair.2.2.1⟩
  have singleA := from_single_exponent actual (by norm_num : Nat.Prime 274177) (by decide) expA
  have ne : padicValNat 2 n ≠ 64 := by
    intro a64
    rcases four with rfl | rfl | rfl | rfl
    · exact budget_137089_3331 actual a64 zP cp h16 singleA
    · exact budget_137089_3391 actual a64 zP cp h16 singleA
    · exact budget_137089_3709 actual a64 zP cp h16 singleA
    · exact budget_137089_3769 actual a64 zP cp h16 singleA
  exact ⟨four,rough_valuation a ne rough,once_of_member actual h8,once_of_member actual h16,pair.1,pair.2.1,pair.2.2.1⟩

end Erdos1052Cutoff

private theorem triple_set {S : Finset ℕ} {p : ℕ} (pS : p ∈ S) (bS : 137089 ∈ S) (qS : 67280421310721 ∈ S)
    (prange : p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089)) (size : S.card = 3) : S = {p,137089,67280421310721} := by
  obtain ⟨bounds,pp,ne⟩ := Finset.mem_filter.mp prange
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp bounds
  have pb : p ≠ 137089 := by omega
  have pq : p ≠ 67280421310721 := by omega
  have sub : ({p,137089,67280421310721} : Finset ℕ) ⊆ S :=
    Finset.insert_subset pS (Finset.insert_subset bS (Finset.singleton_subset_iff.mpr qS))
  exact (Finset.eq_of_subset_of_card_le sub (by simp [size,pb,pq])).symm

private theorem cap_small {q : ℕ} (h : q < 25179) : q < 25179 := by omega
private theorem lower_p {p : ℕ} (h : 3225 ≤ p) : 3188 ≤ p := by omega
private theorem many_of_ne {k : ℕ} (hk : 3 ≤ k) (hne : k ≠ 3) : 4 ≤ k := by omega

/-- The case with exactly three repeated odd primes. -/
def H1 : Prop :=
  ∀ p ∈ ({3331,3391,3709,3769} : Finset ℕ),
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    padicValNat 2 n % 128 = 64 →
    ((padicValNat 2 n).Coprime 39 ∧ ¬ 713 ∣ padicValNat 2 n) →
    S = {p,137089,67280421310721} →
    p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (137089 ^ 8 ∣ n ∧ 8 ∣ n.factorization 137089 ∧ Odd (n.factorization 274177)) →
    (∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 64 → 41 ≤ r) →
    (256 ∣ n.factorization 67280421310721 ∧ n.factorization 274177 = 1 ∧ 8192 ∣ n.factorization 137089) →
    2624 ≤ padicValNat 2 n →
    (7927 ∣ n ∧ ¬7927^2 ∣ n) → (8191 ∣ n ∧ ¬8191^2 ∣ n) → (16381 ∣ n ∧ ¬16381^2 ∣ n) →
    ((2*p-1).Prime ∧ (2*p-1) ∣ n ∧ ¬(2*p-1)^2 ∣ n) → padicValNat 2 n ≤ A

/-- The case with at least four repeated odd primes. -/
def H2 : Prop :=
  ∀ p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089),
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    padicValNat 2 n % 128 = 64 →
    ((padicValNat 2 n).Coprime 39 ∧ ¬ 713 ∣ padicValNat 2 n) →
    4 ≤ S.card → S.card ≤ 18 →
    (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → S.card ≤ 8 ∧ p ≤ 36655) → p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (67280421310721 ^ 8 ∣ n ∧ 8 ∣ n.factorization 67280421310721) →
    (137089 ^ 8 ∣ n ∧ 8 ∣ n.factorization 137089 ∧ Odd (n.factorization 274177)) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  classical
  intro tripleBound manyBound p prange
  obtain ⟨B,many⟩ := manyBound p prange
  let limit := if hp : p ∈ ({3331,3391,3709,3769} : Finset ℕ) then (tripleBound p hp).choose else 0
  refine ⟨max limit B,?_⟩
  intro n hn S hs admissible upper residues small known thick a cop size3 sizeHi absent pS least q8 b8 constraints
  by_cases three : S.card = 3
  · obtain ⟨rough,qexp,expA,bexp,pl,z,pair⟩ := constraints three
    have bS := (hs 137089).mpr ⟨by norm_num,by decide,(pow_dvd_pow 137089 (by decide : 2 ≤ 8)).trans b8.1⟩
    have qS := (hs 67280421310721).mpr ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.prime_67280421310721,by decide,
      (pow_dvd_pow 67280421310721 (by decide : 2 ≤ 8)).trans q8.1⟩
    have shape := triple_set pS bS qS prange three
    have evidence := Erdos1052Cutoff.classified hn hs shape (lower_p pl) ((hs p).mp pS).1 a small known z
      ⟨pair.1,pair.2.1,pair.2.2.1,cap_small pair.2.2.2⟩ rough expA
    obtain ⟨choices,lower,h8,h16,cp⟩ := evidence
    have member : p ∈ ({3331,3391,3709,3769} : Finset ℕ) := by
      simpa only [Finset.mem_insert,Finset.mem_singleton,Erdos1052Cutoff.survivor] using choices
    have bounded := (tripleBound p member).choose_spec n hn S hs admissible upper residues small known thick a cop
      shape pS least q8 b8 rough ⟨qexp,expA,bexp⟩ lower z h8 h16 cp
    have eq : limit = (tripleBound p member).choose := dif_pos member
    exact (bounded.trans_eq eq.symm).trans (le_max_left _ _)
  · exact (many n hn S hs admissible upper residues small known thick a cop (many_of_ne size3 three) sizeHi absent
      pS least q8 b8).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
