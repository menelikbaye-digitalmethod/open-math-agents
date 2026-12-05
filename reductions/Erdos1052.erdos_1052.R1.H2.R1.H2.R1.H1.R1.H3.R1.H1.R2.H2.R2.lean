import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2

/-!
# Counting the simple odd primes whose binary chains stop

A simple odd prime means an odd prime occurring in the factorization of `n`
with exponent one. The first hypothesis bounds their number in the residue
class three modulo four. The second bounds the simple primes congruent to one
modulo four for which `(p+1)/2` is composite. Both bounds use the hypotheses
of the registered 3967 branch.

Consecutive primes satisfying `p+1=2q` form chains. Their total contribution
to the unitary divisor product telescopes. Fermat's little theorem bounds the
length of each chain in terms of its least prime. With boundedly many terminal
primes and repeated primes, the resulting finite products have a uniform gap
below two. The unitary-perfect identity then bounds the exponent of two.

The unitary prime-power product is from Adam McCarter's original reduction.
The admissibility lemma `cardinal_bound` below is from @sepivip's merged
3967 refinement (PR #43509). The chain telescoping and finite-product gap
prove the implication from the two counts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R2

open Finset

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
theorem bound_from_halves (maxRepeated maxComposite : ℕ) :
    ∃ B : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → S.card ≤ maxRepeated →
    (((n.primeFactors.erase 2) \ S).filter (fun p => ¬ ((p+1)/2).Prime)).card ≤ maxComposite →
    padicValNat 2 n ≤ B := by
  let value (s : (ℕ × ℕ × ℕ)) : ℚ := (s.2.1 : ℚ) / s.2.2
  let Good (s : (ℕ × ℕ × ℕ)) : Prop :=
    2 ≤ s.1  ∧  0 < s.2.2  ∧  s.2.2 ≤ (s.1+1)*2^s.1  ∧
      1 ≤ value s  ∧  value s ≤ ((s.1+1:ℕ):ℚ)/(s.1-1:ℕ)
  have away_finite {r : ℚ} (hr : 1 < r) :
      ∃F : Finset (ℕ × ℕ × ℕ), ∀s, Good s  →  r < value s  →  s ∈ F := by
    obtain ⟨b,hb⟩ := exists_nat_gt (2/(r-1) : ℚ)
    let D := (b+2)*2^(b+1)
    refine ⟨(range (b+2)) ×ˢ ((range (3*D+1)) ×ˢ (range (D+1))), ?_⟩
    rintro ⟨i,j,k⟩ hg far
    obtain ⟨large,pos,kb,_,up⟩ := hg
    change 2 ≤ i at large
    change 0 < k at pos
    change k ≤ (i+1)*2^i at kb
    change (j:ℚ)/k  ≤  ((i+1:ℕ):ℚ)/(i-1:ℕ) at up
    change r < (j:ℚ)/k at far
    have i1 : 1 ≤ i := by omega
    have largeQ : (2:ℚ) ≤ i := by exact_mod_cast large
    rw [Nat.cast_sub i1,Nat.cast_add,Nat.cast_one] at up
    have ip : (0:ℚ) < i-1 := by linarith
    have hsmall := (lt_div_iff₀ ip).mp (far.trans_le up)
    have scale := (div_lt_iff₀ (by linarith : 0 < r-1)).mp hb
    have le : i ≤ b+1 := by
      by_contra! no
      have c : (b:ℚ)+1 ≤ i := by exact_mod_cast (by omega : b+1 ≤ i)
      nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (show (0:ℚ) ≤ i-1-b by linarith)]
    have kD : k ≤ D := kb.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) le))
    have upper3 : (j:ℚ)/k ≤ 3 := up.trans ((div_le_iff₀ ip).mpr (by linarith))
    have jk := (div_le_iff₀ (show (0:ℚ) < k by exact_mod_cast pos)).mp upper3
    have jD : j ≤ 3*D := (show j ≤ 3*k by exact_mod_cast jk).trans (by omega)
    simp only [mem_product,mem_range]
    exact ⟨by omega,by omega,by omega⟩
  have finite_caps {ι : Type} (F : Finset ι) (p : ι  →  ℚ  →  Prop) (t : ℚ)
      (h : ∀i ∈ F, ∃u < t, ∀y, p i y  →  y ≤ u) :
      ∃u < t, ∀i ∈ F, ∀y, p i y  →  y ≤ u := by
    classical
    induction F using Finset.induction_on with
    | empty => exact ⟨t-1,by linarith,by simp⟩
    | @insert a F ha ih =>
      obtain ⟨x,hx,bc⟩ := h a (mem_insert_self ..)
      obtain ⟨z,hz,rest⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
      refine ⟨max x z,max_lt hx hz,?_⟩
      intro i hi y py
      rcases mem_insert.mp hi with rfl|hi
      · exact (bc y py).trans (le_max_left ..)
      · exact (rest i hi y py).trans (le_max_right ..)
  have list_prod_nonneg (L : List (ℕ × ℕ × ℕ)) :
      0 ≤ (L.map value).prod := by
    induction L with
    | nil => simp
    | cons s l ih =>
      change 0 ≤ value s*(l.map value).prod
      exact mul_nonneg (by unfold value; positivity) ih
  have upper (K : ℕ) (t : ℚ) (tp : 0 < t) :
      ∃u : ℚ, 0 < u  ∧  u < t  ∧  ∀L : List (ℕ × ℕ × ℕ), L.length ≤ K  →
        (∀s ∈ L,Good s)  →  (L.map value).prod < t  →  (L.map value).prod ≤ u := by
    induction K generalizing t with
    | zero =>
      by_cases hi : 1 < t
      · refine ⟨1,by decide,hi,?_⟩
        rintro L h _ _
        have := List.length_eq_zero_iff.mp (by omega : L.length=0)
        simp [this]
      · refine ⟨t/2,by linarith,by linarith,?_⟩
        rintro L h _ lt
        have := List.length_eq_zero_iff.mp (by omega : L.length=0)
        simp [this] at lt
        exact (hi lt).elim
    | succ K ih =>
      obtain ⟨u,up,ut,bc⟩ := ih t tp
      let r : ℚ := (t/u+1)/2
      have rgt : 1 < r := by
        have := (lt_div_iff₀ up).mpr (by simpa using ut : 1*u < t)
        dsimp only [r]
        linarith
      have ru : r*u < t := by
        dsimp only [r]; field_simp; linarith
      obtain ⟨F,Fcap⟩ := away_finite rgt
      let P := fun (s : (ℕ × ℕ × ℕ)) (v : ℚ) => Good s  ∧  ∃L : List (ℕ × ℕ × ℕ),
        L.length ≤ K  ∧  (∀x ∈ L,Good x)  ∧  value s*(L.map value).prod=v  ∧  v < t
      have caps (s : (ℕ × ℕ × ℕ)) (_hs : s ∈ F) : ∃v < t, ∀y, P s y  →  y ≤ v := by
        by_cases gs : Good s
        · have sp : 0 < value s := lt_of_lt_of_le (by decide : (0:ℚ) < 1) gs.2.2.2.1
          obtain ⟨u',_,lt',bc'⟩ := ih (t/value s) (div_pos tp sp)
          refine ⟨value s*u',?_,?_⟩
          · simpa [mul_comm] using (lt_div_iff₀ sp).mp lt'
          · rintro y ⟨_,L,hL,good,rfl,lt⟩
            exact mul_le_mul_of_nonneg_left
              (bc' L hL good ((lt_div_iff₀ sp).mpr (by simpa [mul_comm] using lt))) sp.le
        · exact ⟨t-1,by linarith,fun y hy=>(gs hy.1).elim⟩
      obtain ⟨v,vt,fc⟩ := finite_caps F P t caps
      refine ⟨max (r*u) v,lt_of_lt_of_le (mul_pos (by linarith) up) (le_max_left ..),
        max_lt ru vt,?_⟩
      intro L hL allg lt
      cases L with
      | nil =>
        have one := bc [] (by simp) (by simp) lt
        exact (one.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr rgt.le) up.le] : u ≤ r*u)).trans (le_max_left ..)
      | cons s L =>
        have sk : L.length ≤ K := by simpa using hL
        have gs := allg s (by simp)
        have gL (x : (ℕ × ℕ × ℕ)) (hx : x ∈ L) : Good x := allg x (List.mem_cons_of_mem s hx)
        change value s*(L.map value).prod < t at lt
        change value s*(L.map value).prod ≤ _
        by_cases small : value s ≤ r
        · have le := gs.2.2.2.1
          have ltL : (L.map value).prod < t := by
            exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right le (list_prod_nonneg L)) lt
          exact (mul_le_mul small (bc L sk gL ltL) (list_prod_nonneg L) (by linarith)).trans (le_max_left ..)
        · exact (fc s (Fcap s gs (lt_of_not_ge small)) _ ⟨gs,L,sk,gL,rfl,lt⟩).trans (le_max_right ..)
  have bounded_gap (K : ℕ) :
      ∃δ : ℚ, 0 < δ  ∧  ∀L : List (ℕ × ℕ × ℕ), L.length ≤ K  →  (∀s ∈ L,Good s)  →
      (L.map value).prod < 2  →  (L.map value).prod ≤ 2-δ := by
    obtain ⟨u,_,lt,bound⟩ := upper K 2 (by decide)
    exact ⟨2-u,by linarith,by simpa using bound⟩
  have bounded_binary (K : ℕ) :
      ∃ A : ℕ, ∀ (a : ℕ) (L : List (ℕ × ℕ × ℕ)), L.length ≤ K → (∀s ∈ L, Good s) →
      ((2 : ℚ)^a+1)*(L.map value).prod = 2*(2 : ℚ)^a → a ≤ A := by
    obtain ⟨δ, positive, gap⟩ := bounded_gap K
    obtain ⟨A, hA⟩ := exists_nat_gt (2/δ)
    refine ⟨A, ?_⟩
    intro a L length good balance
    let x : ℚ := 2^a
    let p := (L.map value).prod
    change (x+1)*p=2*x at balance
    have xp : 0< x := by dsimp [x]; positivity
    have lt : p<2 := by
      by_contra! high
      have h := mul_le_mul_of_nonneg_left high (show 0≤ x+1 by linarith)
      linarith
    have bound : p≤2-δ := gap L length good lt
    have tiny := mul_le_mul_of_nonneg_left bound xp.le
    have scale : x≤2/δ := (le_div_iff₀ positive).mpr (by nlinarith)
    have apow : (a:ℚ)≤ x := by
      dsimp only [x]
      exact_mod_cast (Nat.lt_two_pow_self : a<2^a).le
    exact_mod_cast (apow.trans scale).trans hA.le
  have bounded_exponent (K : ℕ) :
      ∃ B : ℕ, ∀ (a : ℕ) (L : List (ℕ × ℕ × ℕ)), L.length ≤ K → (∀s ∈ L, Good s) →
      (((2 : ℚ)^a+1)/(2 : ℚ)^a)*(L.map value).prod=2 → a ≤ B := by
    obtain ⟨B, cap⟩ := bounded_binary K
    refine ⟨B, ?_⟩
    intro a L length good balance
    apply cap a L length good
    rw [div_mul_eq_mul_div] at balance
    exact (div_eq_iff (by positivity : (2 : ℚ)^a≠0)).mp balance
  let binaryValue (p i : ℕ) := (p-1)*2^i+1
  have binary_start {p : ℕ} (h : 0< p) : binaryValue p 0=p := by
    simp [binaryValue,Nat.sub_add_cancel h]
  have binary_succ (p i : ℕ) : binaryValue p (i+1)+1=2*binaryValue p i := by
    simp only [binaryValue,pow_succ]
    ring
  have prime_length {p n : ℕ} (podd : 2< p) (prime : ∀i≤ n,(binaryValue p i).Prime) : n< p := by
    by_contra! high
    have start := prime 0 (Nat.zero_le n)
    rw [binary_start (by omega)] at start
    have cop := (Nat.coprime_primes Nat.prime_two start).mpr (by omega)
    have flt := Nat.ModEq.pow_card_sub_one_eq_one start cop
    have congr := ((Nat.ModEq.refl (p-1)).mul flt).add (Nat.ModEq.refl 1)
    have eq : (p-1)*1+1=p := by omega
    rw [eq] at congr
    have divides : p∣binaryValue p (p-1) := by
      apply Nat.dvd_of_mod_eq_zero
      exact congr.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p))
    have endp := prime (p-1) (by omega)
    have same := (Nat.prime_dvd_prime_iff_eq start endp).mp divides
    unfold binaryValue at same
    have low := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤ p-1 by omega)
    have mult := Nat.mul_le_mul_left (p-1) low
    omega
  let roots (S : Finset ℕ) := S.filter (fun p=>¬∃q∈S,p+1=2*q)
  let chain (e j : ℕ) := (range (j+1)).image (binaryValue e)
  let factor (p : ℕ) : ℚ := (p+1:ℚ)/p
  let chainRatio (c : ℕ×ℕ) : ℚ := (((c.1+1)*2^c.2 : ℕ):ℚ)/(binaryValue c.1 c.2)
  have value_inj {e : ℕ} (he : 2< e) : Function.Injective (binaryValue e) := by
    apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro i
    have pos : 1< binaryValue e i := by
      have v := Nat.mul_le_mul_left (e-1) (Nat.one_le_pow i 2 (by decide))
      unfold binaryValue
      omega
    have h := binary_succ e i
    omega
  have ratio {e : ℕ} (he : 2< e) (j : ℕ) :
      ∏p∈chain e j, factor p = chainRatio (e,j) := by
    unfold chain
    rw [prod_image (value_inj he).injOn]
    induction j with
    | zero =>
      simp [binary_start (by omega : 0< e),chainRatio,factor]
    | succ j ih =>
      rw [prod_range_succ,ih]
      have h := binary_succ e j
      have hq : (binaryValue e (j+1):ℚ)+1=2*(binaryValue e j:ℚ) := by exact_mod_cast h
      have pp (k : ℕ) : (binaryValue e k : ℚ)≠0 := by
        exact_mod_cast (show binaryValue e k≠0 by unfold binaryValue;omega)
      simp only [chainRatio,factor,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
      rw [hq,pow_succ]
      field_simp [pp]
  have ancestor {S : Finset ℕ} (pr : ∀p∈S,p.Prime ∧ 2< p) (p : ℕ) (m : p∈S) :
      ∃e∈roots S, ∃j,p=binaryValue e j ∧ ∀i≤ j,binaryValue e i∈S := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases no : ¬∃q∈S,p+1=2*q
      · have st := binary_start (show 0< p by have := (pr _ m).2;omega)
        refine ⟨p,mem_filter.mpr ⟨m,no⟩,0,st.symm,?_⟩
        intro i h
        obtain rfl := Nat.eq_zero_of_le_zero h
        simpa only [st] using m
      · obtain ⟨q,qm,link⟩ := not_not.mp no
        obtain ⟨e,em,j,qeq,earlier⟩ := ih q (by have:=(pr q qm).2;omega) qm
        have peq : p=binaryValue e (j+1) := by have := binary_succ e j;omega
        refine ⟨e,em,j+1,peq,?_⟩
        intro i h
        rcases Nat.lt_or_eq_of_le h with lt|rfl
        · exact earlier i (by omega)
        · simpa only [←peq] using m
  have partition (S : Finset ℕ) (pr : ∀p∈S,p.Prime ∧ 2< p) :
      ∃C : List (ℕ×ℕ), C.length≤(roots S).card ∧
        (∀c∈C, 2< c.1 ∧ c.2< c.1) ∧ (∏p∈S,factor p)=(C.map chainRatio).prod := by
    classical
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases non : S.Nonempty
      · let p := S.max' non
        have pm : p∈S := max'_mem _ non
        obtain ⟨e,em,j,peq,allmem⟩ := ancestor pr p pm
        have es := (mem_filter.mp em).1
        have big := (pr e es).2
        have len := prime_length big (fun i hi=>(pr _ (allmem i hi)).1)
        let T := chain e j
        let R := S \ T
        have sub : T⊆S := by
          intro x xm
          obtain ⟨i,h,rfl⟩ := mem_image.mp xm
          exact allmem _ (by have hi := mem_range.mp h;omega)
        have er : e∈T := by
          exact mem_image.mpr ⟨0,mem_range.mpr (by omega),binary_start (by omega)⟩
        have rs : R⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun eq=> by
          have ez : e∈R := eq.symm ▸ es
          exact (mem_sdiff.mp ez).2 er⟩
        obtain ⟨C,card,good,ab⟩ := ih R rs (fun z h=> pr z (mem_sdiff.mp h).1)
        have root_sub : roots R ⊆ (roots S).erase e := by
          intro z hz
          obtain ⟨zm,no⟩ := mem_filter.mp hz
          obtain ⟨zs,out⟩ := mem_sdiff.mp zm
          refine mem_erase.mpr ⟨fun eq=> out (eq ▸ er),mem_filter.mpr ⟨zs,?_⟩⟩
          rintro ⟨q,qs,link⟩
          by_cases inside : q∈T
          · obtain ⟨i,im,qeq⟩ := mem_image.mp inside
            have ilow := mem_range.mp im
            have next : z=binaryValue e (i+1) := by have := binary_succ e i;omega
            by_cases lt : i< j
            · exact out (mem_image.mpr ⟨i+1,mem_range.mpr (by omega),next.symm⟩)
            · have eq : i=j := by omega
              have too := le_max' S z zs
              have := (pr _ qs).2
              dsimp only [p] at peq
              subst i
              omega
          · exact no ⟨q,mem_sdiff.mpr ⟨qs,inside⟩,link⟩
        have num := card_le_card root_sub
        have erase := card_erase_add_one em
        refine ⟨(e,j)::C,by simp;omega,?_,?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl|mem
          · exact ⟨big,len⟩
          · exact good c mem
        · have decom := Finset.prod_sdiff sub (f:=factor)
          change (∏x∈R,factor x)*(∏x∈T,factor x)=_ at decom
          rw [←decom,ab,ratio big j]
          simp [mul_comm]
      · have eq := not_nonempty_iff_eq_empty.mp non
        subst S
        exact ⟨[],by simp,by simp,by simp⟩
  let simple (n : ℕ) (S : Finset ℕ) := (n.primeFactors.erase 2) \ S
  have core_subset {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
      (core : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨pp,odd,sq⟩ := (core p).mp hp
    exact mem_erase.mpr ⟨odd,Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self _ (by decide : 2≠0)).trans sq,up.2.ne'⟩⟩
  have simple_prime {n : ℕ} {S : Finset ℕ} {p : ℕ} (pm : p∈simple n S) : p.Prime ∧ 2< p := by
    obtain ⟨_,mem⟩ := mem_erase.mp (mem_sdiff.mp pm).1
    have pp := Nat.prime_of_mem_primeFactors mem
    exact ⟨pp,lt_of_le_of_ne pp.two_le (mem_erase.mp (mem_sdiff.mp pm).1).1.symm⟩
  have simple_valuation {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
      (core : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) {p : ℕ} (pm : p∈simple n S) :
      n.factorization p=1 := by
    obtain ⟨em,notS⟩ := mem_sdiff.mp pm
    obtain ⟨ne,mem⟩ := mem_erase.mp em
    have pp := Nat.prime_of_mem_primeFactors mem
    have lo := pp.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have hi : ¬2≤ n.factorization p := fun b=> notS ((core p).mpr ⟨pp,ne,(pp.pow_dvd_iff_le_factorization up.2.ne').mpr b⟩)
    omega
  have core_ratio {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
      (core : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (apos : 0< padicValNat 2 n) :
      factor (2^padicValNat 2 n) * ((∏p∈simple n S,factor p) *
        (∏p∈S,factor (p^n.factorization p)))=2 := by
    let f := fun p:ℕ => factor (p^n.factorization p)
    have full : ∏p∈n.primeFactors,f p=2 := by
      have top : (∏p∈n.primeFactors,(((p^n.factorization p:ℕ):ℚ)+1))=2*n := by
        simpa only [Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,add_comm 1] using
          (congrArg ((↑) : ℕ→ℚ) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul up))
      have bot : (∏p∈n.primeFactors,((p^n.factorization p:ℕ):ℚ))=n := by
        exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self up.2.ne'
      unfold f factor
      rw [prod_div_distrib,top,bot]
      field_simp [show (n:ℚ)≠0 by exact_mod_cast up.2.ne']
    have em : 2∈n.primeFactors := by
      rw [←Nat.factorization_def n Nat.prime_two] at apos
      apply Nat.mem_primeFactors.mpr
      refine ⟨Nat.prime_two,?_,up.2.ne'⟩
      by_contra dn
      rw [Nat.factorization_eq_zero_of_not_dvd dn] at apos
      omega
    have basics : (∏p∈simple n S,f p)=∏p∈simple n S,factor p := by
      exact prod_congr rfl (fun p hp=> by simp only [f,simple_valuation up core hp,pow_one])
    have ev : f 2=factor (2^padicValNat 2 n) := by simp only [f,Nat.factorization_def n Nat.prime_two]
    have sep := prod_sdiff (core_subset up core) (f:=f)
    change (∏p∈simple n S,f p)*(∏p∈S,f p)=_ at sep
    rw [←mul_prod_erase _ f em,←sep,ev,basics] at full
    exact full
  let chainAtom (c : ℕ×ℕ) : (ℕ × ℕ × ℕ) := (c.1,(c.1+1)*2^c.2,binaryValue c.1 c.2)
  let singleAtom (t : ℕ) : (ℕ × ℕ × ℕ) := (t,t+1,t)
  have chain_good (c : ℕ×ℕ) (large : 2< c.1) (short : c.2< c.1) : Good (chainAtom c) := by
    obtain ⟨s,i⟩ := c
    change 2< s at large
    change i< s at short
    have base : 0< s-1 := by omega
    have sub : (s-1)+1=s := by omega
    have pow : 1≤2^i := Nat.one_le_pow _ _ (by decide)
    have monot := Nat.pow_le_pow_right (by decide : 0<2) short.le
    have bound : binaryValue s i≤(s+1)*2^s := by
      calc
        _ ≤ (s+1)*2^i := by unfold binaryValue; nlinarith [sub]
        _ ≤ _ := Nat.mul_le_mul_left _ monot
    have above : 0< binaryValue s i := by unfold binaryValue;omega
    have pc : (0:ℚ)<2^i := by positivity
    have pos : 0<((s-1:ℕ):ℚ) := by exact_mod_cast base
    have den : 0<(binaryValue s i:ℚ) := by exact_mod_cast above
    have sid : ((s-1:ℕ):ℚ)+1=(s:ℚ) := by exact_mod_cast sub
    refine ⟨by exact large.le,above,bound,?_,?_⟩
    · change 1≤(((s+1)*2^i:ℕ):ℚ)/(binaryValue s i:ℚ)
      apply (one_le_div den).mpr
      exact_mod_cast (show binaryValue s i ≤ (s+1)*2^i by unfold binaryValue; nlinarith [sub])
    · change (((s+1)*2^i:ℕ):ℚ)/(binaryValue s i:ℚ)≤((s+1:ℕ):ℚ)/(s-1:ℕ)
      apply (div_le_div_iff₀ den pos).mpr
      push_cast
      unfold binaryValue
      push_cast
      nlinarith [mul_nonneg (show 0≤(s:ℚ)+1 by positivity) pc.le]
  have single_good {t : ℕ} (large : 2≤ t) : Good (singleAtom t) := by
    have tp : (0:ℚ)< t := by exact_mod_cast (show 0< t by omega)
    have tm : (0:ℚ)<(t-1:ℕ) := by exact_mod_cast (show 0< t-1 by omega)
    have less : ((t-1:ℕ):ℚ)≤ t := by exact_mod_cast Nat.sub_le t 1
    have grows := Nat.mul_le_mul_left (t+1) (Nat.one_le_pow t 2 (by decide))
    refine ⟨large,show 0< t by omega,show t≤(t+1)*2^t by simpa only [Nat.mul_one] using (grows.trans' (by omega : t≤(t+1)*1)),?_,?_⟩
    · change 1≤((t+1:ℕ):ℚ)/t
      apply (one_le_div tp).mpr
      norm_num
    · change ((t+1:ℕ):ℚ)/t≤((t+1:ℕ):ℚ)/(t-1:ℕ)
      exact div_le_div_of_nonneg_left (by positivity) tm less
  have chain_val (c:ℕ×ℕ) : value (chainAtom c)=chainRatio c := rfl
  have single_val (t:ℕ) : value (singleAtom t)=factor t := by simp [value,singleAtom,factor]
  let compositeHalves (S : Finset ℕ) := S.filter (fun p=>¬((p+1)/2).Prime)
  have root_count {n : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
      (core : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
      (roots (simple n S)).card ≤ (compositeHalves (simple n S)).card+S.card+1 := by
    classical
    let P := simple n S
    let exceptional := insert 2 S
    have incl : roots P ⊆ compositeHalves P ∪ exceptional.image (fun q=>2*q-1) := by
      intro p pm
      obtain ⟨inP,stop⟩ := mem_filter.mp pm
      apply mem_union.mpr
      by_cases pr : ((p+1)/2).Prime
      · right
        let q := (p+1)/2
        obtain ⟨pp,large⟩ := simple_prime inP
        have po := pp.odd_of_ne_two (by omega)
        have pair : p+1=2*q := by dsimp [q];have e:=even_iff_two_dvd.mp po.add_one;omega
        have eq : 2*q-1=p := by omega
        refine mem_image.mpr ⟨q,?_,eq⟩
        by_cases is2 : q=2
        · exact mem_insert.mpr (Or.inl is2)
        · apply mem_insert.mpr
          right
          by_contra away
          have dv : q∣p+1 := pair ▸ dvd_mul_left _ _
          have full : 1+p^n.factorization p∣2*n := by
            rw [←OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul up]
            exact dvd_prod_of_mem _ (mem_erase.mp (mem_sdiff.mp inP).1).2
          have shift : q∣1+p^n.factorization p := by
            simpa only [simple_valuation up core inP,pow_one,Nat.add_comm] using dv
          have inN := Nat.mem_primeFactors.mpr ⟨pr,((Nat.coprime_primes pr Nat.prime_two).mpr is2).dvd_of_dvd_mul_left
            (shift.trans full),up.2.ne'⟩
          exact stop ⟨q,mem_sdiff.mpr ⟨mem_erase.mpr ⟨is2,inN⟩,away⟩,pair⟩
      · left
        exact mem_filter.mpr ⟨inP,pr⟩
    have c := (card_le_card incl).trans (card_union_le _ _)
    have i := card_image_le (s:=exceptional) (f:=fun q:ℕ => 2*q-1)
    have b : exceptional.card≤ S.card+1 := card_insert_le ..
    change (roots P).card ≤ (compositeHalves P).card+S.card+1
    omega
  have bounded_by_roots (K H : ℕ) : ∃B : ℕ, ∀n S, Erdos1052.IsUnitaryPerfect n →
      (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → S.card≤ K →
      (roots (simple n S)).card≤ H → padicValNat 2 n≤ B := by
    obtain ⟨B,bound⟩ := bounded_exponent (H+K)
    refine ⟨B,?_⟩
    intro n S up core size stop
    by_cases pos : 0< padicValNat 2 n
    swap
    · omega
    obtain ⟨C,cap,good,ab⟩ := partition (simple n S) (fun _ hp=> simple_prime hp)
    let power (p : ℕ) := p^n.factorization p
    let D := S.toList.map (fun p=> singleAtom (power p))
    let L := C.map chainAtom ++ D
    have length : L.length≤ H+K := by simp only [L,D,List.length_append,List.length_map,length_toList];omega
    have gd : ∀s∈L,Good s := by
      intro s mem
      rcases List.mem_append.mp mem with old|more
      · obtain ⟨c,cm,rfl⟩ := List.mem_map.mp old
        exact chain_good c (good c cm).1 (good c cm).2
      · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp more
        have ps : p∈S := mem_toList.mp pm
        obtain ⟨pp,_,sq⟩ := (core p).mp ps
        have le := (pp.pow_dvd_iff_le_factorization up.2.ne').mp sq
        have pow := Nat.pow_le_pow_right pp.pos (show 1≤ n.factorization p by omega)
        apply single_good
        exact pp.two_le.trans (by simpa only [pow_one,power] using pow)
    have ld : (D.map value).prod = ∏p∈S,factor (power p) := by
      simp only [D,List.map_map,Function.comp_def,single_val]
      exact prod_map_toList _ _
    have lc : ((C.map chainAtom).map value).prod=(C.map chainRatio).prod := by
      simp only [List.map_map,Function.comp_def,chain_val]
    have eq : (L.map value).prod=(∏p∈simple n S,factor p)*(∏p∈S,factor (power p)) := by
      simp only [L,List.map_append,List.prod_append,lc,ld,ab]
    apply bound _ _ length gd
    rw [eq]
    simpa only [factor,Nat.cast_pow,Nat.cast_ofNat,power] using core_ratio up core pos
  have bounded_by_composites (K H : ℕ) : ∃B : ℕ, ∀n S, Erdos1052.IsUnitaryPerfect n →
      (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → S.card≤ K →
      (compositeHalves (simple n S)).card≤ H → padicValNat 2 n≤ B := by
    obtain ⟨B,bb⟩ := bounded_by_roots K (H+K+1)
    refine ⟨B,?_⟩
    intro n S up core size comp
    have r := root_count up core
    exact bb n S up core size (by omega)
  exact bounded_by_composites maxRepeated maxComposite

lemma cardinal_bound {S : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hs : ∀ q ∈ S, S.card + 3 ≤ q)
    (hprod : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * (S.card + 3) ≤ 4 * (p + 1) := by
  have hle (q : ℕ) (hq : q ∈ S) : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hs q hq
  have hcard : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
  have hone (q : ℕ) (hq : q ∈ S) : 1 ≤ ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)) := by
    have := hle q hq
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsub : ({p} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hp
  have h := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) hsub
    (fun q hq => (hone q (hsub hq)).trans' (by norm_num)) (fun q hq _ => hone q hq)
  rw [Finset.prod_singleton] at h
  have hlim := h.trans hprod
  have := hle p hp
  rw [div_le_iff₀ (by linarith)] at hlim
  exact_mod_cast (show 2101 * ((S.card : ℚ) + 3) ≤ 4 * ((p : ℚ) + 1) by linarith)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    Even (n.factorization 3967) →
    n.factorization 3967 % 128 ≠ 64 → n.factorization 3967 % 512 ≠ 256 →
    (∃ q ∈ n.primeFactors, q ≠ 3967 ∧ 31 ∣ 1 + q ^ n.factorization q) →
    (n.factorization 3967 % 2048 = 1024 → 61441 ∈ S) →
    (((n.primeFactors.erase 2) \ S).filter (fun p => p % 4 = 3)).card ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    3967 ∣ n →
    Even (n.factorization 3967) →
    n.factorization 3967 % 128 ≠ 64 → n.factorization 3967 % 512 ≠ 256 →
    (∃ q ∈ n.primeFactors, q ≠ 3967 ∧ 31 ∣ 1 + q ^ n.factorization q) →
    (n.factorization 3967 % 2048 = 1024 → 61441 ∈ S) →
    (((n.primeFactors.erase 2) \ S).filter (fun p => p % 4 = 1 ∧ ¬ ((p+1)/2).Prime)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2.H2 := by
  classical
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  obtain ⟨B, bound⟩ := bound_from_halves 4 (C+D)
  refine ⟨B, ?_⟩
  intro n up nsq S core size cap four h3 h5 h7 h19 ext sixteen a64 h31 small h607 h223 no433 no991 no1213 no1783 fixed even e128 e512 external forced
  have prime : Nat.Prime 3967 := by norm_num
  have pos := prime.factorization_pos_of_dvd up.2.ne' fixed
  have two : 2 ≤ n.factorization 3967 := by
    obtain ⟨k, hk⟩ := even
    clear * - pos hk
    omega
  have anchor := (core 3967).mpr ⟨prime, by decide, (prime.pow_dvd_iff_le_factorization up.2.ne').mpr two⟩
  have counted := cardinal_bound anchor (fun q hq => (size q hq).2) cap
  have rank : S.card ≤ 4 := by
    clear * - counted
    omega
  apply bound n S up core rank
  have first := hC n up nsq S core size cap four h3 h5 h7 h19 ext sixteen a64 h31 small h607 h223 no433 no991 no1213 no1783 fixed even e128 e512 external forced
  have second := hD n up nsq S core size cap four h3 h5 h7 h19 ext sixteen a64 h31 small h607 h223 no433 no991 no1213 no1783 fixed even e128 e512 external forced
  let P := (n.primeFactors.erase 2) \ S
  let T := P.filter (fun p => p % 4 = 3)
  let U := P.filter (fun p => p % 4 = 1 ∧ ¬ ((p+1)/2).Prime)
  have cover : P.filter (fun p => ¬ ((p+1)/2).Prime) ⊆ T ∪ U := by
    intro p hp
    obtain ⟨mem, composite⟩ := Finset.mem_filter.mp hp
    obtain ⟨unequal, primeSupport⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp mem).1
    obtain ⟨k, odd⟩ := (Nat.prime_of_mem_primeFactors primeSupport).odd_of_ne_two unequal
    by_cases mod3 : p % 4 = 3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem, mod3⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem, by clear * - odd mod3; omega, composite⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le T U).trans (Nat.add_le_add first second))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R2
