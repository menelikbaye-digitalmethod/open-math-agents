import OMAStatements.S_oeis_a387759

/-!
A387759 omits 529 = 23². The OEIS conjecture, its original prime exclusion
and the discussion of descending prime powers are due to Scott R. Shannon.
The prefix values below agree with Shannon's published b-file, and the file
checks them against the official infinite-sequence definition.
-/

/- Data759 -/
namespace A759
open OMA.S_oeis_a387759

def data : List ℕ :=
  [1,4,9,10,21,20,22,15,25,6,8,27,14,16,35,12,26,
   33,28,32,49,18,34,39,38,40,57,44,46,55,24,51,50,52,
   45,63,65,36,56,69,58,62,87,68,70,153,74,76,111,80,82,
   75,81,85,42,48,77,30,54,95,66,72,121,60,64,93,86,88,
   129,92,94,115,78,84,143,90,96,125,98,91,117,112,100,135,104,
   106,169,102,99,209,105,108,119,110,114,145,118,122,177,116,124,203,
   120,123,128,141,130,134,155,126,132,133,136,147,142,146,213,140,148,
   161,144,152,159,154,158,165,164,166,205,138,156,253,150,160,171,170,
   172,175,162,176,183,178,182,267,184,188,207,190,185,259,180,174,319,
   168,186,245,192,194,189,195,196,201,200,202,215,198,187,221,220,206,
   309,208,212,247,204,210,289,214,216,535,218,222,545,219,228,365,224,
   217,279,238,226,339,230,232,225,231,235,234,236,237,242,243,244,249,
   248,250,341,240,246,265,252,254,255,256,261,260,262,273,268,272,335,
   258,264,301,270,274,275,266,276,287,278,282,695,284,286,355,288,291,
   280,290,329,285,295,294,292,803,296,298,333,302,304,453,308,310,297,
   303,352,315,305,488,325,299,322,351,314,316,471,320,326,345,328,332,
   369,334,338,501,340,323,361,306,300,385,312,318,377,321,324,749,327,
   330,763,342,344,357,346,356,519,350,358,371,348,354,493,336,343,360,
   413,362,366,905,363,372,407,364,368,399,370,374,375,376,381,380,382,
   395,378,384,427,386,388,579,392,394,441,398,400,597,404,406,505,396,
   387,559,393,402,655,408,391,437,425,390,403,405,416,411,417,548,423,
   429,470,447,459,596,435,415,581,410,412,445,414,418,465,422,424,633,
   428,430,963,434,436,455,426,432,497,438,440,477,442,446,481,420,448,
   475,444,452,483,454,458,681,460,464,485,456,462,551,450,466,489,472,
   476,531,469,490,603,478,482,717,484,451,533,473,495,602,507,513,520,
   537,494,496,585,502,506,753,500,508,515,468,474,611,480,486,565,492,
   498,697,504,511,510,512,525,514,524,771,518,526,539,516,522,731,528,
   517,799,550,530,689,532,534,553,536,538,737,540,542,543,544,549,527,
   578]

def ruleB (p q v : ℕ) : Bool :=
  if q < p then decide (1 < v.gcd q ∧ v.gcd p = 1)
  else if p < q then decide (v.gcd q = 1 ∧ 1 < v.gcd p)
  else true

def linkB (u v : ℕ) : Bool :=
  decide (∃ p ∈ (min u v).primeFactors, ¬ p ∣ max u v)

def needB (bits u v : ℕ) : Bool :=
  linkB u v && (decide (u ≤ v) || decide (1 < v.primeFactors.card) ||
    (List.range v).any (fun w => !bits.testBit w && ruleB u v w && linkB v w))

def candidateB (bits p q v : ℕ) : Bool :=
  !bits.testBit v && decide (0 < v) && ruleB p q v && needB bits q v

end A759

/- Choice759 -/
namespace A759
open OMA.S_oeis_a387759

def Matches (f : ℕ → ℕ) (xs : List ℕ) : Prop := ∀ i < xs.length, f (i+1) = xs.getD i 0

def options (k : ℕ) : Set ℕ :=
  {v | ∃ f, Good f ∧ (∀ i < k, f (i+1) = (terms k).getD i 0) ∧ f (k+1) = v}

@[simp] theorem terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih]

theorem terms_succ (k : ℕ) : terms (k+1) = terms k ++ [sInf (options k)] := rfl

theorem term_stable (k i : ℕ) (hi : i < k) :
    (terms (k+1)).getD i 0 = (terms k).getD i 0 := by
  rw [terms_succ,List.getD_append _ _ _ _ (by simpa using hi)]

theorem term_agrees {i k : ℕ} (h : i < k) : (terms k).getD i 0 = a (i+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hlt : i < k
    · rw [term_stable k i hlt,ih hlt]
    · obtain rfl : i = k := by omega
      simp [a]

theorem choice_eq (k : ℕ) : a (k+1) = sInf (options k) := by
  simp [a,terms_succ, List.getD_append_right,terms_length]

theorem extendable (hex : ∃ f, Good f) (k : ℕ) : ∃ f, Good f ∧ Matches f (terms k) := by
  induction k with
  | zero =>
    obtain ⟨f,hf⟩ := hex
    exact ⟨f,hf,by simp [Matches]⟩
  | succ k ih =>
    obtain ⟨g,hg,hm⟩ := ih
    have hopt : g (k+1) ∈ options k := ⟨g,hg,fun i hi => hm i (by simpa using hi),rfl⟩
    obtain ⟨f,hf,hpre,hv⟩ := Nat.sInf_mem (s := options k) ⟨_,hopt⟩
    refine ⟨f,hf,fun i hi => ?_⟩
    rw [terms_length] at hi
    by_cases hlt : i < k
    · rw [term_stable _ _ hlt]; exact hpre _ hlt
    · obtain rfl : i=k := by omega
      rw [term_agrees (by omega),choice_eq]
      exact hv

theorem realize (hex : ∃ f, Good f) (k : ℕ) :
    ∃ f, Good f ∧ ∀ n, 1 ≤ n → n ≤ k → f n = a n := by
  obtain ⟨f,hf,hm⟩ := extendable hex k
  refine ⟨f,hf,fun n hn hk => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  exact (hm i (by simp;omega)).trans (term_agrees (by omega))

theorem canonical_good (hex : ∃ f, Good f) : Good a := by
  obtain ⟨g,hg,hm⟩ := realize hex 3
  refine ⟨(hm 1 (by decide) (by decide)).symm.trans hg.1,
    (hm 2 (by decide) (by decide)).symm.trans hg.2.1,
    (hm 3 (by decide) (by decide)).symm.trans hg.2.2.1,?_,?_,?_⟩
  · intro n hn
    obtain ⟨f,hf,hm⟩ := realize hex n
    rw [←hm n hn le_rfl]
    exact hf.2.2.2.1 n hn
  · intro i hi j hj he
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    obtain ⟨f,hf,hm⟩ := realize hex (i+j)
    apply hf.2.2.2.2.1 hi hj
    rwa [hm i hi (by omega),hm j hj (by omega)]
  · intro n hn
    obtain ⟨f,hf,hm⟩ := realize hex n
    rw [←hm n (by omega) le_rfl,←hm (n-1) (by omega) (by omega),
      ←hm (n-2) (by omega) (by omega)]
    exact hf.2.2.2.2.2 n hn

end A759

/- Need759 -/
namespace A759
open OMA.S_oeis_a387759

theorem ruleB_iff {p q v : ℕ} : ruleB p q v = true ↔ Rule p q v := by
  rcases lt_trichotomy p q with h|rfl|h
  · simp [ruleB,Rule,h,not_lt.mpr h.le]
  · simp [ruleB,Rule]
  · simp [ruleB,Rule,h,not_lt.mpr h.le]

private theorem at_different {f : ℕ → ℕ} (hf : Good f) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hne : i ≠ j) : f i ≠ f j :=
  fun h => hne (hf.2.2.2.2.1 hi hj h)

private theorem next_rule {f : ℕ → ℕ} (hf : Good f) {j : ℕ} (hj : 3 ≤ j) :
    Rule (f (j-1)) (f j) (f (j+1)) := by
  simpa only [show j+1-2 = j-1 by omega,Nat.add_sub_cancel] using
    hf.2.2.2.2.2 (j+1) (by omega)

private theorem ordered_gcd {u v w : ℕ} (h : Rule u v w) (hne : u ≠ v) :
    1 < w.gcd (min u v) ∧ w.gcd (max u v) = 1 := by
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨by simpa [min_eq_left hlt.le] using (h.2 hlt).2,
      by simpa [max_eq_right hlt.le] using (h.2 hlt).1⟩
  · simpa [min_eq_right hlt.le,max_eq_left hlt.le] using h.1 hlt

private theorem common_prime {x y : ℕ} (h : 1 < x.gcd y) :
    ∃ p, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  exact ⟨p,hp,hd.trans (Nat.gcd_dvd_left ..),hd.trans (Nat.gcd_dvd_right ..)⟩

theorem link_at {f : ℕ → ℕ} (hf : Good f) {j : ℕ} (hj : 3 ≤ j) :
    linkB (f (j-1)) (f j) = true := by
  obtain ⟨hg,hc⟩ := ordered_gcd (next_rule hf hj) (at_different hf (by omega) (by omega) (by omega))
  obtain ⟨p,hp,hpw,hpm⟩ := common_prime hg
  have hpos : 0 < min (f (j-1)) (f j) :=
    lt_min (hf.2.2.2.1 _ (by omega)) (hf.2.2.2.1 _ (by omega))
  apply decide_eq_true
  refine ⟨p,(Nat.mem_primeFactors_of_ne_zero hpos.ne').mpr ⟨hp,hpm⟩,?_⟩
  intro hmax
  have hd := Nat.dvd_gcd hpw hmax
  rw [hc] at hd
  exact hp.not_dvd_one hd

private theorem no_valley {f : ℕ → ℕ} (hf : Good f) {j : ℕ} (hj : 3 ≤ j)
    (hs : (f j).primeFactors.card ≤ 1)
    (hprev : f j < f (j-1)) (hnext : f j < f (j+1)) : False := by
  have hw := ((next_rule hf hj).1 hprev).1
  have htw := next_rule hf (j := j+1) (by omega)
  rw [Nat.add_sub_cancel] at htw
  obtain ⟨hc,hz⟩ := htw.2 hnext
  obtain ⟨p,hp,hpw,hpv⟩ := common_prime hw
  obtain ⟨q,hq,hqz,hqv⟩ := common_prime hz
  have hpos := hf.2.2.2.1 j (by omega)
  have hpm := (Nat.mem_primeFactors_of_ne_zero hpos.ne').mpr ⟨hp,hpv⟩
  have hqm := (Nat.mem_primeFactors_of_ne_zero hpos.ne').mpr ⟨hq,hqv⟩
  have heq := Finset.card_le_one.mp hs p hpm q hqm
  subst q
  have hdiv := Nat.dvd_gcd hqz hpw
  rw [hc] at hdiv
  exact hp.not_dvd_one hdiv

theorem no_valley_529 {f : ℕ → ℕ} (hf : Good f) {j : ℕ} (hj : 4 ≤ j) (hy : f j=529)
    (hprev : 529 < f (j-1)) (hnext : 529 < f (j+1)) : False := by
  apply no_valley hf (by omega : 3 ≤ j)
  · rw [hy]
    decide +kernel
  · simpa only [hy] using hprev
  · simpa only [hy] using hnext

private theorem must_descend {f : ℕ → ℕ} (hf : Good f) {j : ℕ} (hj : 3 ≤ j)
    (hs : (f j).primeFactors.card ≤ 1) (hprev : f j < f (j-1)) : f (j+1) < f j := by
  have hn := at_different hf (i:=j) (j:=j+1) (by omega) (by omega) (by omega)
  by_contra! h
  exact no_valley hf hj hs hprev (lt_of_le_of_ne h hn)

theorem need_at {f : ℕ→ℕ} (hf : Good f) {j bits : ℕ} (hj : 4 ≤ j)
    (hb : ∀ w, bits.testBit w = true → ∃ i, 1 ≤ i ∧ i ≤ j ∧ f i=w) :
    needB bits (f (j-1)) (f j) = true := by
  have hl := link_at hf (j:=j) (by omega)
  by_cases hup : f (j-1) ≤ f j
  · simp [needB,hl,hup]
  by_cases hmany : 1 < (f j).primeFactors.card
  · simp [needB,hl,hmany]
  have hdown := must_descend hf (by omega : 3 ≤ j) (by omega) (by omega)
  have hnew : bits.testBit (f (j+1)) = false := by
    cases hh : bits.testBit (f (j+1)) with
    | false => rfl
    | true =>
      obtain ⟨i,hi,hij,he⟩ := hb _ hh
      exact False.elim (at_different hf hi (by omega : 1 ≤ j+1) (by omega) he)
  have hstep := ruleB_iff.mpr (next_rule hf (by omega : 3 ≤ j))
  have hlink : linkB (f j) (f (j+1)) = true := by
    simpa only [Nat.add_sub_cancel] using link_at hf (j:=j+1) (by omega)
  have hcheck : ((List.range (f j)).any (fun w =>
      !bits.testBit w && ruleB (f (j-1)) (f j) w && linkB (f j) w)) = true := by
    exact List.any_eq_true.mpr ⟨f (j+1), List.mem_range.mpr hdown, by simp [hnew,hstep,hlink]⟩
  simp [needB,hl,hcheck]

theorem no_prime {f : ℕ → ℕ} (hf : Good f) {j : ℕ} (hj : 1 ≤ j) : ¬ (f j).Prime := by
  by_cases hsmall : j < 4
  · interval_cases j <;> norm_num [hf.1,hf.2.1,hf.2.2.1]
  intro hpr
  have hstep := hf.2.2.2.2.2 j (by omega)
  have hdiff := at_different hf (i:=j-2) (j:=j-1) (by omega) (by omega) (by omega)
  obtain ⟨hg,_⟩ := ordered_gcd hstep hdiff
  obtain ⟨p,hp,hpv,hpmin⟩ := common_prime hg
  have he := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hpv
  subst p
  have hpos : 0 < min (f (j-2)) (f (j-1)) :=
    lt_min (hf.2.2.2.1 _ (by omega)) (hf.2.2.2.1 _ (by omega))
  have hle := (Nat.le_of_dvd hpos hpmin).trans (min_le_right ..)
  have hprev := lt_of_le_of_ne hle (at_different hf hj (by omega) (by omega))
  have hs : (f j).primeFactors.card ≤ 1 := by simp [hpr.primeFactors]
  have hdown := must_descend hf (by omega) hs hprev
  obtain ⟨q,hq,hqw,hqv⟩ := common_prime (((next_rule hf (by omega : 3 ≤ j)).1 hprev).1)
  have hqe := (Nat.prime_dvd_prime_iff_eq hq hpr).mp hqv
  subst q
  exact (not_le_of_gt hdown) (Nat.le_of_dvd (hf.2.2.2.1 _ (by omega)) hqw)

end A759

/- Extension759 -/
namespace A759
open OMA.S_oeis_a387759

/-- Once consecutive terms are increasing and coprime, multiplying the earlier term
by one plus the later term preserves both properties. -/
private def extTail : ℕ → ℕ
  | 0 => 578
  | 1 => 1023
  | k+2 => extTail k * (extTail (k+1)+1)

private theorem tail_props (k : ℕ) : 1 < extTail k ∧ extTail k < extTail (k+1) ∧
    (extTail (k+1)).Coprime (extTail k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 1 < extTail (k+1) ∧ extTail (k+1) < extTail k * (extTail (k+1)+1) ∧
      (extTail k * (extTail (k+1)+1)).Coprime (extTail (k+1))
    refine ⟨ih.1.trans ih.2.1,?_,ih.2.2.symm.mul_left ?_⟩
    · have := Nat.le_mul_of_pos_left (extTail (k+1)+1) (by omega : 0 < extTail k)
      omega
    · exact ((Nat.coprime_self_add_right (m := extTail (k+1)) (n := 1)).mpr (by simp)).symm

private theorem tail_rule (k : ℕ) : Rule (extTail k) (extTail (k+1)) (extTail (k+2)) := by
  refine ⟨fun h => (not_lt_of_gt (tail_props k).2.1 h).elim,fun _ => ⟨(tail_props (k+1)).2.2,?_⟩⟩
  change 1 < (extTail k * (extTail (k+1)+1)).gcd (extTail k)
  rw [Nat.gcd_eq_right (dvd_mul_right ..)]
  exact (tail_props k).1

private theorem tail_strict : StrictMono extTail := strictMono_nat_of_lt_succ fun i => (tail_props i).2.1

private def runRules : List ℕ → Bool
  | p::q::v::s => ruleB p q v && runRules (q::v::s)
  | _ => true

private theorem rule_of_test {p q v : ℕ} (h : ruleB p q v = true) : Rule p q v := by
  by_cases h1 : q < p
  · exact ⟨fun _ => by simpa [ruleB,h1] using h,fun h => (lt_asymm h1 h).elim⟩
  by_cases h2 : p < q
  · exact ⟨fun h => (h1 h).elim,fun _ => by simpa [ruleB,h1,h2] using h⟩
  exact ⟨fun h => (h1 h).elim,fun h => (h2 h).elim⟩

private theorem runRules_at (l : List ℕ) (h : runRules l = true) (i : ℕ) (hi : i+2 < l.length) :
    Rule (l.getD i 0) (l.getD (i+1) 0) (l.getD (i+2) 0) := by
  induction l generalizing i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons p l ih =>
    obtain _ | ⟨q,l⟩ := l
    · simp only [List.length_cons,List.length_nil] at hi; omega
    obtain _ | ⟨v,l⟩ := l
    · simp only [List.length_cons,List.length_nil] at hi; omega
    change (ruleB p q v && runRules (q::v::l)) = true at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => exact rule_of_test ha
    | succ i =>
      exact ih hb i (by simp only [List.length_cons] at hi ⊢;omega)

set_option maxRecDepth 8000 in
private theorem data_length_ext : data.length = 477 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem data_cert : data.Nodup ∧ data.all (fun v => decide (0 < v ∧ v ≤ 963)) = true ∧
    runRules data.tail = true := by decide +kernel

private def prior (n : ℕ) := data.getD (n-1) 0
private def continuation (n : ℕ) := if n ≤ 477 then prior n else extTail (n-477)

private theorem prior_bound {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 477) : 0 < prior n ∧ prior n ≤ 963 := by
  have hi : n-1 < data.length := by rw [data_length_ext];omega
  have hm : prior n ∈ data := by
    rw [prior, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem ..
  have h := List.all_eq_true.mp data_cert.2.1 _ hm
  simpa using h

private theorem prior_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hi' : i ≤ 477) (hj' : j ≤ 477)
    (h : prior i = prior j) : i=j := by
  have hip : i-1 < data.length := by rw [data_length_ext];omega
  have hjp : j-1 < data.length := by rw [data_length_ext];omega
  rw [prior,prior,List.getD_eq_getElem _ _ hip,List.getD_eq_getElem _ _ hjp] at h
  have hh := data_cert.1.getElem_inj_iff.mp h
  omega

private theorem prior_rule {n : ℕ} (h4 : 4 ≤ n) (hn : n ≤ 477) :
    Rule (prior (n-2)) (prior (n-1)) (prior n) := by
  have hlen : data.tail.length = 476 := by rw [List.length_tail,data_length_ext]
  have hi : n-4+2 < data.tail.length := by omega
  have h := runRules_at data.tail data_cert.2.2 (n-4) hi
  have shift (i : ℕ) : data.tail.getD i 0 = data.getD (i+1) 0 := rfl
  rw [shift,shift,shift] at h
  simpa only [prior,show n-4+1 = n-2-1 by omega,show n-2-1+1 = n-1-1 by omega,
    show n-4+2+1 = n-1 by omega] using h

set_option maxRecDepth 8000 in
private theorem continuation_tail {n : ℕ} (hn : 477 ≤ n) : continuation n = extTail (n-477) := by
  by_cases h : n ≤ 477
  · obtain rfl : n=477 := by omega
    rfl
  · simp [continuation,h]

private theorem tail_high {n : ℕ} (hn : 477 < n) : 963 < continuation n := by
  have h : extTail 1 ≤ extTail (n-477) := tail_strict.monotone (by omega)
  rw [continuation_tail hn.le]
  exact (show 963 < extTail 1 by decide).trans_le h

set_option maxRecDepth 8000 in
theorem full_extension : ∃ f, Good f ∧ ∀ i < data.length, f (i+1) = data.getD i 0 := by
  refine ⟨continuation,⟨rfl,rfl,rfl,?_,?_,?_⟩,?_⟩
  · intro n hn
    by_cases h : n ≤ 477
    · simpa only [continuation,if_pos h] using (prior_bound hn h).1
    · exact (by decide : 0 < 963).trans (tail_high (by omega))
  · intro i hi j hj h
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    by_cases hi' : i ≤ 477 <;> by_cases hj' : j ≤ 477
    · simp only [continuation,if_pos hi',if_pos hj'] at h
      exact prior_inj hi hj hi' hj' h
    · have ha : continuation i ≤ 963 := by simpa [continuation,hi'] using (prior_bound hi hi').2
      have hb := tail_high (n := j) (by omega)
      omega
    · have ha : continuation j ≤ 963 := by simpa [continuation,hj'] using (prior_bound hj hj').2
      have hb := tail_high (n := i) (by omega)
      omega
    · rw [continuation_tail (by omega : 477 ≤ i),continuation_tail (by omega : 477 ≤ j)] at h
      have h' := tail_strict.injective h
      omega
  · intro n hn
    by_cases h : n ≤ 477
    · simpa only [continuation,if_pos h,if_pos (by omega : n-1 ≤ 477),if_pos (by omega : n-2 ≤ 477)]
        using prior_rule hn h
    by_cases h478 : n=478
    · subst n
      change Rule 527 578 1023
      unfold Rule
      decide
    · have hx : 477 ≤ n-2 := by omega
      have h' := tail_rule (n-479)
      rw [continuation_tail hx,continuation_tail (by omega : 477 ≤ n-1),continuation_tail (by omega : 477 ≤ n)]
      simpa only [show n-479 = n-2-477 by omega,show n-2-477+1 = n-1-477 by omega,
        show n-2-477+2 = n-477 by omega] using h'
  · intro i hi
    rw [data_length_ext] at hi
    simp [continuation,prior,show i+1 ≤ 477 by omega]

end A759

/- Cert759 -/
namespace A759

def mask : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| mask xs

theorem mask_mem (xs : List ℕ) (v : ℕ) : (mask xs).testBit v = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

private def row759 (k : ℕ) : Bool :=
  let bs := mask (data.take k)
  let a := data.getD (k-2) 0
  let b := data.getD (k-1) 0
  (List.range (data.getD k 0)).all (fun v => !candidateB bs a b v)

private def band759 (b : ℕ) : Bool :=
  (List.range 32).all (fun r =>
    let k := 32*b+r
    if 3 ≤ k ∧ k < data.length then row759 k else true)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem bands759 (b : Fin 15) : band759 b = true := by
  fin_cases b <;> decide +kernel

theorem prefix_min (k : ℕ) (hk : 3 ≤ k) (hb : k < data.length) (v : ℕ) (hv : v < data.getD k 0) :
    candidateB (mask (data.take k)) (data.getD (k-2) 0) (data.getD (k-1) 0) v = false := by
  have len : data.length=477 := by decide +kernel
  have bd : k/32<15 := by omega
  have h := bands759 ⟨k/32,bd⟩
  change band759 (k/32)=true at h
  simp only [band759,List.all_eq_true,List.mem_range] at h
  have r := h (k%32) (Nat.mod_lt _ (by decide))
  have eq : 32*(k/32)+k%32=k := Nat.div_add_mod k 32
  have row : row759 k=true := by simpa only [eq, if_pos (show 3 ≤ k ∧ k < data.length from ⟨hk,hb⟩)] using r
  unfold row759 at row
  simpa using List.all_eq_true.mp row v (List.mem_range.mpr hv)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem data_conditions : data.length=477 ∧ data.getD 476 0=578 ∧ 529∉data ∧
    ∀ x<529, 0 < x → ¬x.Prime → x∈data := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have cover : (List.range 529).all (fun x => x==0 || decide x.Prime || (mask data).testBit x) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range] at cover
  intro x hx hp hn
  apply (mask_mem _ _).mp
  simpa [Nat.ne_of_gt hp,hn] using cover x hx

end A759

/- Prefix759 -/
namespace A759
open OMA.S_oeis_a387759

theorem mem_take_iff {xs : List ℕ} {k v : ℕ} (hk : k ≤ xs.length) :
    v ∈ xs.take k ↔ ∃ i < k, xs.getD i 0 = v := by
  constructor
  · intro hv
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hv
    have hn : i < k := by simpa [List.length_take,Nat.min_eq_left hk] using hi
    refine ⟨i,hn,?_⟩
    rw [List.getD_eq_getElem _ _ (hn.trans_le hk)]
    simpa using he
  · rintro ⟨i,hi,he⟩
    have hlen : i < (xs.take k).length := by simpa [List.length_take,Nat.min_eq_left hk]
    apply List.mem_iff_getElem.mpr
    refine ⟨i,hlen,?_⟩
    rw [List.getD_eq_getElem _ _ (hi.trans_le hk)] at he
    simpa using he

theorem canonical : Good a :=
  canonical_good (let ⟨f,hf,_⟩ := full_extension; ⟨f,hf⟩)

theorem agrees (k : ℕ) (hk : k ≤ data.length) :
    ∀ i < k, a (i+1) = data.getD i 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hkd : k < data.length := by omega
    have past := ih hkd.le
    intro i hi
    by_cases hil : i < k
    · exact past _ hil
    have hik : i=k := by omega
    subst i
    by_cases hsmall : k < 3
    · interval_cases k
      · exact canonical.1
      · exact canonical.2.1
      · exact canonical.2.2.1
    let z := data.getD k 0
    let v := a (k+1)
    let bits := mask (data.take k)
    obtain ⟨f,hf,hmatch⟩ := full_extension
    have hopt : z ∈ options k := ⟨f,hf,fun j hj => (hmatch j (by omega)).trans
      ((past j hj).symm.trans (term_agrees hj).symm),hmatch k hkd⟩
    have hle : v ≤ z := by dsimp [v];rw [choice_eq];exact Nat.sInf_le hopt
    change v = z
    apply le_antisymm hle
    by_contra! hv
    have bitsPrev (w : ℕ) (hw : bits.testBit w = true) :
        ∃ j, 1 ≤ j ∧ j < k+1 ∧ a j = w := by
      have hin : w ∈ data.take k := (mask_mem _ _).mp hw
      obtain ⟨j,hj,he⟩ := (mem_take_iff hkd.le).mp hin
      exact ⟨j+1,by omega,by omega,(past j hj).trans he⟩
    have notused : bits.testBit v = false := by
      cases he : bits.testBit v with
      | false => rfl
      | true =>
        obtain ⟨j,hj,hlt,eq⟩ := bitsPrev v he
        have same := canonical.2.2.2.2.1 (show 1 ≤ j from hj) (show 1 ≤ k+1 by omega) eq
        omega
    have hneed := need_at canonical (j:=k+1) (bits:=bits) (by omega) (by
      intro w hw
      obtain ⟨j,hj,hlt,he⟩ := bitsPrev w hw
      exact ⟨j,hj,hlt.le,he⟩)
    have hr := canonical.2.2.2.2.2 (k+1) (by omega)
    have hprev : a (k+1-1) = data.getD (k-1) 0 := by
      simpa only [show k-1+1=k+1-1 by omega] using past (k-1) (by omega)
    have hprev2 : a (k+1-2) = data.getD (k-2) 0 := by
      simpa only [show k-2+1=k+1-2 by omega] using past (k-2) (by omega)
    rw [hprev2,hprev] at hr
    rw [hprev] at hneed
    change Rule (data.getD (k-2) 0) (data.getD (k-1) 0) v at hr
    change needB bits (data.getD (k-1) 0) v = true at hneed
    have vp : decide (0 < v) = true := decide_eq_true (canonical.2.2.2.1 _ (by omega))
    have cv : candidateB bits (data.getD (k-2) 0) (data.getD (k-1) 0) v = true := by
      unfold candidateB
      rw [notused,vp,ruleB_iff.mpr hr,hneed]
      rfl
    have hn := prefix_min k (by omega) hkd v hv
    exact Bool.noConfusion (cv.symm.trans hn)

theorem all_prefix {j : ℕ} (hj : 1 ≤ j) (hu : j ≤ 477) : a j ∈ data := by
  have len := data_conditions.1
  have hj0 : j-1 < data.length := by omega
  have h := agrees data.length le_rfl (j-1) hj0
  rw [show j-1+1=j by omega] at h
  rw [h,List.getD_eq_getElem _ _ hj0]
  exact List.getElem_mem _

theorem late_lower {j : ℕ} (hj : 477 < j) : 529 ≤ a j := by
  obtain ⟨hl,_,_,hall⟩ := data_conditions
  by_contra! hs
  have hin := hall _ hs (canonical.2.2.2.1 _ (by omega)) (no_prime canonical (by omega))
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hin
  have hx := agrees data.length le_rfl i hi
  rw [List.getD_eq_getElem _ _ hi] at hx
  have hj' := canonical.2.2.2.2.1 (show 1 ≤ i+1 by omega) (show 1 ≤ j by omega) (hx.trans he)
  omega

theorem missing_529 (j : ℕ) (hj : 1 ≤ j) : a j ≠ 529 := by
  intro he
  obtain ⟨hl,hend,hmiss,_⟩ := data_conditions
  have hbig : 477 < j := by by_contra! h;exact hmiss (he ▸ all_prefix hj h)
  have hp : 529 < a (j-1) := by
    by_cases h : j=478
    · subst j
      have hn := agrees data.length le_rfl 476 (by omega)
      change a 477 = _ at hn
      rw [hend] at hn
      change 529 < a 477
      omega
    · have hn := late_lower (j := j-1) (by omega)
      have hne : a (j-1) ≠ a j := fun h => by
        have := canonical.2.2.2.2.1 (show 1 ≤ j-1 by omega) hj h
        omega
      omega
  have hn := late_lower (j := j+1) (by omega)
  have hne : a (j+1) ≠ a j := fun h => by
    have := canonical.2.2.2.2.1 (show 1 ≤ j+1 by omega) hj h
    omega
  exact no_valley_529 canonical (by omega) he hp (by omega)

end A759

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a387759.main) := by
  intro h
  have hin : 529 ∈ OMA.S_oeis_a387759.a '' {n | 1 ≤ n} := by
    rw [h]
    exact ⟨by decide,by norm_num⟩
  obtain ⟨j,hj,he⟩ := hin
  exact A759.missing_529 j hj he
