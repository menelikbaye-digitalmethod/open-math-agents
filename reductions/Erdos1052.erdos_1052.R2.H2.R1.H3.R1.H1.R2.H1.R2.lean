import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2

/-!
Assume a uniform bound for the smaller of any two distinct support primes in the seed
and in each shifted factor. Following a prime down through shifted factors gives a
nondecreasing odd complement bounded by the balance equation. Within a stretch where
the complement is constant, the offset and the residue modulo the final prime form a
finite deterministic state. The final residue does not occur earlier, which bounds
the length of the stretch. Combining the stretches bounds the initial prime and
then the exponent of the seed. Both pair bounds remain open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2

open Finset


lemma no_square {a k d p : ℕ} {T : Finset ℕ}
    (prime : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ ¬x ∣ d) (mem : p ∈ T)
    (bal : (2^a+1)*(∏ q ∈ T, (1+q)) = 2^k*d*∏ q ∈ T,q) :
    ¬p^2 ∣ (2^a+1)*(∏ q ∈ T, (1+q)) := by
  obtain ⟨hp,h2,hd⟩ := prime p mem
  rw [bal, ←T.prod_erase_mul (fun x => x) mem, pow_two]
  intro dv
  have dd : p ∣ 2^k*d*∏ q ∈ T.erase p,q := by
    apply Nat.dvd_of_mul_dvd_mul_right hp.pos
    simpa only [Nat.mul_assoc] using dv
  rcases hp.dvd_mul.mp dd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact hd h
  · obtain ⟨q,hq,dq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact (mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq hp (prime _ (mem_erase.mp hq).2).1).mp dq).symm

lemma strip {T : Finset ℕ} {B p h x z : ℕ}
    (eq : x = p*h) (div : x ∣ z) (once : ¬ p^2 ∣ z)
    (uniq : ∀ r ∈ T, B < r → r ∣ x → r = p) : (∀ r ∈ T, B < r → ¬r ∣ h) := by
  intro r hr hb dv
  have rx : r ∣ x := eq ▸ dvd_mul_of_dvd_right dv p
  obtain rfl := uniq r hr hb rx
  exact once ((show r^2 ∣ x by rw [eq,pow_two]; exact Nat.mul_dvd_mul_left _ dv).trans div)

lemma past_extend {T : Finset ℕ} {p q : ℕ} (qp : p < q) (mem : q ∈ T) :
    (1+q)*(∏ z ∈ T.filter (q < ·), (1+z)) ∣ (∏ z ∈ T.filter (p < ·), (1+z)) := by
  have hq : q ∉ T.filter (q < ·) := by simp
  have sub : insert q (T.filter (q < ·)) ⊆ T.filter (p < ·) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact mem_filter.mpr ⟨mem,qp⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,qp.trans (mem_filter.mp h).2⟩
  simpa [prod_insert hq] using Finset.prod_dvd_prod_of_subset
    (insert q (T.filter (q < ·))) (T.filter (p < ·)) (fun x => 1+x) sub

lemma bounded_clean {T : Finset ℕ} {B a d D : ℕ} (odd : Odd D)
    (pr : ∀ q ∈ T, q.Prime) (cl : (∀ r ∈ T, B < r → ¬r ∣ D)) (dp : 0 < d)
    (dv : D ∣ 2^a*d*∏ p ∈ T,p) : D ≤ d*(B+1)^(B+1) := by
  let V := T.filter (B < ·)
  let W := T \ V
  have cp : D.Coprime (∏ q ∈ V,q) :=
    Nat.coprime_prod_right_iff.mpr fun q hq =>
      ((pr q (mem_filter.mp hq).1).coprime_iff_not_dvd.mpr (cl q (mem_filter.mp hq).1 (mem_filter.mp hq).2)).symm
  have two : D.Coprime (2^a) := odd.coprime_two_right.pow_right a
  have dec : (∏ x ∈ W,x)*(∏ x ∈ V,x) = ∏ x ∈ T,x := prod_sdiff (filter_subset _ _) 
  rw [←dec, ←Nat.mul_assoc] at dv
  have keep : D ∣ d*(∏ x ∈ W,x) := two.dvd_of_dvd_mul_left (by
    rw [←Nat.mul_assoc]; exact cp.dvd_of_dvd_mul_right dv)
  have wl {x} (hx : x ∈ W) : x ≤ B := by
    obtain ⟨xt,nv⟩ := mem_sdiff.mp hx
    by_contra! lt
    exact nv (mem_filter.mpr ⟨xt,lt⟩)
  have wc : W.card ≤ B+1 := by
    simpa using card_le_card (show W ⊆ range (B+1) from fun x hx => mem_range.mpr (by have := wl hx; omega))
  have prodpos : 0 < ∏ x ∈ W,x := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun x hx => (pr x (mem_sdiff.mp hx).1).ne_zero)
  apply (Nat.le_of_dvd (Nat.mul_pos dp prodpos) keep).trans
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ _x ∈ W,(B+1) := prod_le_prod' fun x hx => (wl hx).trans (Nat.le_succ B)
    _ = _ := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) wc

/-- The odd offset, and hence the multiplier, is determined without knowing the exponent a. -/
lemma offset_step {D t q r a v : ℕ} (hd : Odd D) (hr : Odd r)
    (ht : 0 < t) (td : t ≤ D) (hq : 3 < q) (hv : 0 < v)
    (repr : D*q = 2^a+t) (edge : 1+q = 2^v*r) :
    ∃ t', 0 < t' ∧ t' ≤ D ∧ t+D = 2^v*t' ∧
      (t+D).factorization 2 = v ∧ D*r = 2^(a-v)+t' := by
  have dpos : 0 < D := by omega
  have top : t+D < 2^a := by
    have := Nat.mul_le_mul_left D (show 4 ≤ q by omega)
    omega
  have eq : 2^v*(D*r) = 2^a+(t+D) := by
    calc
      _ = D*(2^v*r) := by ring
      _ = _ := by rw [←edge, Nat.mul_add, Nat.mul_one, repr]; omega
  have va : v < a := by
    by_contra! h
    have hdiv : 2^a ∣ 2^a+(t+D) := (pow_dvd_pow 2 h).trans ⟨D*r,eq.symm⟩
    have hdv : 2^a ∣ t+D := (Nat.dvd_add_right (dvd_refl _)).mp hdiv
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have dv : 2^v ∣ t+D := (Nat.dvd_add_right (pow_dvd_pow 2 va.le)).mp ⟨D*r,eq.symm⟩
  obtain ⟨u,hu⟩ := dv
  have hpow : 2^a = 2^v*2^(a-v) := by rw [←pow_add, Nat.add_sub_of_le va.le]
  have hrp : D*r = 2^(a-v)+u := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^v)
    (by rw [eq,hpow,hu,Nat.mul_add])
  have positive : 0 < u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hu; omega
  have ud : u ≤ D := by
    have two := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ v by omega)
    have := Nat.mul_le_mul_right u two
    norm_num at this
    omega
  have huodd : ¬ 2 ∣ u := by
    intro du
    have de : 2 ∣ 2^(a-v) := dvd_pow_self 2 (by omega)
    have ev : 2 ∣ D*r := hrp ▸ dvd_add de du
    exact (Nat.not_even_iff_odd.mpr (hd.mul hr)) (even_iff_two_dvd.mpr ev)
  refine ⟨u,positive,ud,hu,?_,hrp⟩
  rw [hu,Nat.factorization_mul (by positivity) positive.ne', Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd huodd,
    Nat.add_zero]


lemma visit {T : Finset ℕ} {B a k d p : ℕ} (ha : 0 < a) (hB : 3 ≤ B)
    (prime : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ ¬x ∣ d)
    (bal : (2^a+1)*(∏ q ∈ T, (1+q)) = 2^k*d*∏ q ∈ T,q)
    (roots : ∀ p ∈ T, ∀ r ∈ T, B < p → B < r → p ∣ 2^a+1 → r ∣ 2^a+1 → p=r)
    (branches : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, B < p → B < r → p ∣ 1+q → r ∣ 1+q → p=r)
    (mem : p ∈ T) (big : B < p) :
    ∃ D t e : ℕ, Odd D ∧ 0 < t ∧ t ≤ D ∧ D*p = 2^e+t ∧
    (∀ r ∈ T, B < r → ¬r ∣ D) ∧ D ∣ (2^a+1)*(∏ z ∈ T.filter (p < ·), (1+z)) := by
  generalize hm : T.sup id - p = m
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    let z := (2^a+1)*(∏ q ∈ T,(1+q))
    have once := no_square prime mem bal
    have pprime := (prime _ mem).1
    have uodd : Odd (2^a+1) := by
      have de : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
      exact Nat.odd_iff.mpr (by omega)
    by_cases seed : p ∣ 2^a+1
    · obtain ⟨w,hw⟩ := seed
      have wo : Odd w := (Nat.odd_mul.mp (hw ▸ uodd)).2
      have cl := strip hw (dvd_mul_right _ _) once
        (fun r hr rb rd => (roots p mem r hr big rb ⟨w,hw⟩ rd).symm)
      refine ⟨w,1,a,wo,by decide,by obtain ⟨j,hj⟩ := wo; omega,?_,cl,?_⟩
      · rw [hw,Nat.mul_comm]
      · exact (show w ∣ 2^a+1 from hw ▸ dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · have pz : p ∣ z := by
        dsimp [z]; rw [bal]; exact dvd_mul_of_dvd_right (dvd_prod_of_mem id mem) _
      obtain ⟨q,hq,pq⟩ := (pprime.prime.dvd_finsetProd_iff _).mp ((pprime.dvd_mul.mp pz).resolve_left seed)
      have qo := (prime q hq).1.odd_of_ne_two (prime q hq).2.1
      have two : 2 ∣ 1+q := by obtain ⟨j,hj⟩ := qo; omega
      have qp : p < q := by
        have dv := (pprime.odd_of_ne_two (prime p mem).2.1).coprime_two_left.mul_dvd_of_dvd_of_dvd two pq
        have le := Nat.le_of_dvd (by omega : 0 < 1+q) dv
        omega
      have qle : q ≤ T.sup id := le_sup (f := id) hq
      obtain ⟨D,t,e,do',tp,td,repr,cl,dpast⟩ := ih (T.sup id-q) (by omega) hq (big.trans qp) rfl
      let v := (1+q).factorization 2
      let w := ordCompl[2] (1+q)
      have split : 2^v*w = 1+q := Nat.ordProj_mul_ordCompl_eq_self _ _
      have vp : 0 < v := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+q ≠ 0)).mp two
      have pw : p ∣ w := by
        apply (pprime.dvd_mul.mp (split ▸ pq)).resolve_left
        intro dv
        exact (prime p mem).2.1 ((Nat.prime_dvd_prime_iff_eq pprime Nat.prime_two).mp (pprime.dvd_of_dvd_pow dv))
      obtain ⟨u,hu⟩ := pw
      have wo : Odd w := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega : 1+q ≠ 0))
      have uo : Odd u := (Nat.odd_mul.mp (hu ▸ wo)).2
      have up : 0 < u := by obtain ⟨j,hj⟩ := uo; omega
      have wq : w ∣ 1+q := Nat.ordCompl_dvd _ _
      have wz : w ∣ z := wq.trans ((dvd_prod_of_mem (fun x => 1+x) hq).trans (dvd_mul_left _ _))
      have clu := strip hu wz once (fun r hr rb rd => (branches q hq p mem r hr big rb pq (rd.trans wq)).symm)
      obtain ⟨t',tpos,tle,_,_,nxt⟩ := offset_step do' wo tp td (by omega : 3 < q) vp repr split.symm
      refine ⟨D*u,t',e-v,do'.mul uo,tpos,tle.trans (Nat.le_mul_of_pos_right _ up),?_,?_,?_⟩
      · calc
          D*u*p = D*w := by rw [hu]; ring
          _ = _ := nxt
      · intro r hr rb dv
        exact ((prime _ hr).1.dvd_mul.mp dv).elim (cl r hr rb) (clu r hr rb)
      · have uq := (show u ∣ w from hu ▸ dvd_mul_left _ _).trans wq
        have prod := Nat.mul_dvd_mul dpast uq
        apply prod.trans
        rw [Nat.mul_assoc, Nat.mul_comm ((∏ z ∈ T.filter (q < ·), (1+z))) (1+q)]
        exact Nat.mul_dvd_mul_left _ (past_extend qp hq)




/-- Deterministic finite observations cannot repeat before a uniquely terminal observation. -/
lemma no_repeat {X : Type*} [Fintype X] {L : ℕ} (s : ℕ → X)
    (step : ∀ i < L, ∀ j < L, s i = s j → s (i+1) = s (j+1))
    (last : ∀ i < L, s i ≠ s L) : L+1 ≤ Fintype.card X := by
  have propagate {i j : ℕ} (ij : i < j) (h : s i = s j) (t : ℕ) (ht : j+t ≤ L) :
      s (i+t) = s (j+t) := by
    induction t with
    | zero => exact h
    | succ t ih => exact step (i+t) (by omega) (j+t) (by omega) (ih (by omega))
  have no {i j : ℕ} (ij : i < j) (jl : j ≤ L) (h : s i = s j) : False := by
    have hh := propagate ij h (L-j) (by omega)
    rw [Nat.add_sub_of_le jl] at hh
    exact last _ (by omega) hh
  have inj : Function.Injective (fun i : Fin (L+1) => s i.val) := by
    intro i j h
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with ij|ij|ij
    · exact (no ij (by omega) h).elim
    · exact ij
    · exact (no ij (by omega) h.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

/-- A chain driven by finitely many states is bounded linearly in its last prime. -/
lemma prime_chain {D L : ℕ} (g : ℕ → ℕ) (t : ℕ → Fin D)
    (pr : ∀ i ≤ L, (g i).Prime) (odd : g L ≠ 2)
    (anti : ∀ i < L, g L < g i)
    (exp : ℕ → ℕ) (edge : ∀ i < L, 1 + g i = 2^(exp i)*g (i+1))
    (det : ∀ i < L, ∀ j < L, t i = t j → t (i+1) = t (j+1) ∧ exp i = exp j) :
    L+1 ≤ D*g L := by
  let p := g L
  have hp : p.Prime := pr L le_rfl
  have cop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h =>
    odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  let s (i : ℕ) : Fin D × Fin p := (t i, ⟨g i % p,Nat.mod_lt _ hp.pos⟩)
  have bound := no_repeat (L := L) s (by
    intro i hi j hj eq
    obtain ⟨ht, he⟩ := det i hi j hj (congrArg Prod.fst eq)
    have hr : g i ≡ g j [MOD p] := congrArg (fun a : Fin D × Fin p => a.2.val) eq
    have h := hr.add_left 1
    rw [edge i hi,edge j hj,he] at h
    exact Prod.ext ht (Fin.ext ((Nat.ModEq.cancel_left_of_coprime (cop.pow_right _) h)))) (by
    intro i hi eq
    have h := congrArg (fun a : Fin D × Fin p => a.2.val) eq
    change g i % p = p % p at h
    rw [Nat.mod_self] at h
    have dv := Nat.dvd_of_mod_eq_zero h
    have same := (Nat.prime_dvd_prime_iff_eq hp (pr i hi.le)).mp dv
    exact (anti i hi).ne same)
  simpa [p] using bound



/-- A bounded nondecreasing rank may change only finitely often. Within a constant-rank
interval the bound G controls the first value in terms of the last. -/
lemma bound {L C K B : ℕ} (q w G : ℕ → ℕ) (monoG : Monotone G) (extG : ∀ x, x ≤ G x)
    (kpos : 0 < K) (finalv : q L ≤ B) (cap : ∀ i ≤ L, w i ≤ C)
    (rank : ∀ i < L, w i ≤ w (i+1)) (edge : ∀ i < L, q i ≤ K*q (i+1))
    (seg : ∀ i j : ℕ, i ≤ j → j ≤ L → (∀ h, i ≤ h → h ≤ j → w h = w i) → q i ≤ G (q j)) :
    q 0 ≤ (fun x => G (K*x))^[C+1] B := by
  classical
  let F (x : ℕ) := G (K*x)
  have grow (x : ℕ) : x ≤ F x := (Nat.le_mul_of_pos_left x kpos).trans (extG _)
  have monot (i j : ℕ) (ij : i ≤ j) (jl : j ≤ L) : w i ≤ w j := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ij
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (ih (by omega) (by omega)).trans (rank _ (by omega))
  have base (n : ℕ) : B ≤ F^[n] B := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (grow _)
  have sufficient (n : ℕ) (i : ℕ) (hi : i ≤ L) (hn : C-w i < n) : q i ≤ F^[n] B := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      let Z := (Finset.Icc i L).filter fun j => w j = w i
      have ie : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hi⟩,rfl⟩
      let j := Z.max' ⟨i,ie⟩
      have je : j ∈ Z := Z.max'_mem _
      have range := Finset.mem_Icc.mp (Finset.mem_filter.mp je).1
      have we := (Finset.mem_filter.mp je).2
      have before := seg i j range.1 range.2 (by
        intro h il jl
        exact le_antisymm ((monot h j jl range.2).trans we.le) (monot i h il (jl.trans range.2)))
      rw [Function.iterate_succ_apply']
      apply before.trans
      apply monoG
      by_cases last : j=L
      · exact last ▸ (finalv.trans ((base n).trans (Nat.le_mul_of_pos_left _ kpos)))
      · have jl : j < L := by omega
        have inc : w i < w (j+1) := by
          have he := rank j jl
          by_contra! h
          have nj : j+1 ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,by omega⟩
          have := Z.le_max' _ nj
          change j+1 ≤ j at this
          omega
        have next := ih (j+1) (by omega) (by have := cap (j+1) (by omega); omega)
        exact (edge j jl).trans (Nat.mul_le_mul_left _ next)
  exact sufficient (C+1) 0 (by omega) (by omega)

/-- A prime path with bounded odd complement is bounded even when the complement grows on some edges. -/
lemma bounded_path {L C : ℕ} (g D t v h : ℕ → ℕ) (cp : 0 < C)
    (prime : ∀ i ≤ L, (g i).Prime ∧ g i ≠ 2)
    (cap : ∀ i ≤ L, 0 < D i ∧ D i ≤ C ∧ t i ≤ C)
    (leaf : g L ≤ 2*C*C)
    (edge : ∀ i < L, 1+g i = 2^(v i)*h i*g (i+1) ∧
      0 < v i ∧ 0 < h i ∧ D (i+1) = D i*h i ∧
      t (i+1) = ordCompl[2] (t i + D i) ∧ v i = (t i + D i).factorization 2 ∧
      2^(v i) ≤ 2*C) : g 0 ≤ (fun C : ℕ => let K := 2*C*C; (fun x : ℕ => K^((C+1)*(K*x))*(K*x))^[C+1] K) C := by
  let K := 2*C*C
  have kp : 0 < K := by dsimp [K]; positivity
  let envelope (c k x : ℕ) := k^((c+1)*x)*x
  have monoG : Monotone (envelope C K) := by
    intro a b ab
    exact Nat.mul_le_mul (Nat.pow_le_pow_right kp (Nat.mul_le_mul_left _ ab)) ab
  have extG (x) : x ≤ envelope C K x :=
    Nat.le_mul_of_pos_left _ (pow_pos kp _)
  have scale (i) (hi : i < L) : g i ≤ K*g (i+1) := by
    obtain ⟨eq,_,hp,dr,_,_,two⟩ := edge i hi
    have cb := cap (i+1) (by omega)
    have dp := (cap i hi.le).1
    have hle : h i ≤ C := (Nat.le_mul_of_pos_left _ dp).trans (dr ▸ cb.2.1)
    have up := Nat.mul_le_mul_right (g (i+1)) (Nat.mul_le_mul two hle)
    change g i ≤ 2*C*C*g (i+1)
    omega
  have shrink (j) (hj : j < L) : g (j+1) < g j := by
    obtain ⟨eq,vp,hp,_⟩ := edge j hj
    have two : 2 ≤ 2^(v j) := Nat.pow_le_pow_right (by decide : 0 < 2) vp
    have gtwo := (prime (j+1) (by omega)).1.two_le
    have mul := Nat.mul_le_mul_right (g (j+1)) (two.trans (Nat.le_mul_of_pos_right _ hp))
    omega
  refine bound g D (envelope C K) monoG extG kp leaf
    (fun i hi => (cap i hi).2.1) ?_ scale ?_
  · intro r hr
    obtain ⟨_,_,hp,eq,_⟩ := edge r hr
    rw [eq]
    exact Nat.le_mul_of_pos_right _ hp
  · intro i j ij jl const
    let n := j-i
    let q (k : ℕ) := g (i+k)
    let s (k : ℕ) : Fin (C+1) := ⟨t (i+k)%(C+1),Nat.mod_lt _ (by omega)⟩
    have sid (k) (hk : k ≤ n) : (s k).val = t (i+k) := by
      have := (cap (i+k) (by dsimp [n] at hk; omega)).2.2
      exact Nat.mod_eq_of_lt (by omega)
    have transedge (k) (hk : k < n) : 1+q k = 2^(v (i+k))*q (k+1) := by
      have h₀ : i+k < j := by dsimp [n] at hk; omega
      obtain ⟨eq,_,_,de,_⟩ := edge (i+k) (by omega)
      have d₁ := const (i+k) (by omega) (by omega)
      have d₂ := const (i+k+1) (by omega) (by omega)
      have dp := (cap i (ij.trans jl)).1
      rw [d₁,d₂] at de
      have one : h (i+k) = 1 := Nat.eq_of_mul_eq_mul_left dp (by simpa using de.symm : D i*h (i+k) = D i*1)
      simpa only [q, ← Nat.add_assoc, one, Nat.mul_one] using eq
    have dec (k) (hk : k < n) : q n < q k := by
      have aux (l) (hl : k+l < n) : q (k+l+1) < q k := by
        induction l with
        | zero => exact shrink (i+k) (by dsimp [n] at hk; omega)
        | succ l ih =>
          exact (shrink (i+(k+l+1)) (by dsimp [n] at hl; omega)).trans (ih (by omega))
      simpa only [show k+(n-k-1)+1=n by omega] using aux (n-k-1) (by omega)
    have state_step (k) (hk : k < n) := edge (i+k) (by dsimp [n] at hk; omega)
    have dt (k) (hk : k < n) : D (i+k) = D i := const _ (by omega) (by dsimp [n] at hk; omega)
    have len := prime_chain q s (fun k hk => (prime (i+k) (by dsimp [n] at hk; omega)).1)
      (prime (i+n) (by dsimp [n]; omega)).2 dec (fun k => v (i+k)) transedge (by
        intro k hk l hl e
        have eq : t (i+k) = t (i+l) := by simpa only [sid k hk.le,sid l hl.le] using congrArg Fin.val e
        obtain ⟨_,_,_,_,ta,va,_⟩ := state_step k hk
        obtain ⟨_,_,_,_,tb,vb,_⟩ := state_step l hl
        refine ⟨Fin.ext ?_,?_⟩
        · rw [sid _ (by omega),sid _ (by omega)]
          change t (i+k+1) = t (i+l+1)
          rw [ta,tb,eq,dt k hk,dt l hl]
        · rw [va,vb,eq,dt k hk,dt l hl])
    have grow (k) (hk : k ≤ n) : g i ≤ K^k*q k := by
      induction k with
      | zero => simpa [q]
      | succ k ih =>
        rw [pow_succ,Nat.mul_assoc]
        exact (ih (by omega)).trans (Nat.mul_le_mul_left _ (scale (i+k) (by dsimp [n] at hk; omega)))
    have qq : q n = g j := by dsimp [q,n]; rw [Nat.add_sub_of_le ij]
    have gg := grow n le_rfl
    rw [qq] at gg len
    exact gg.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right kp (by omega : n ≤ (C+1)*g j)))




lemma descend {X : Type*} (q : X → ℕ) (E : X → X → Prop) (K : ℕ)
    (step : ∀ x, K < q x → ∃ y, q y < q x ∧ E x y) (x : X) :
    ∃ L : ℕ, ∃ s : ℕ → X, s 0 = x ∧ q (s L) ≤ K ∧ ∀ i < L, E (s i) (s (i+1)) := by
  generalize eq : q x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases stop : q x ≤ K
    · exact ⟨0,fun _ => x,rfl,stop,by omega⟩
    obtain ⟨y,lt,edge⟩ := step x (by omega)
    obtain ⟨L,s,h0,hl,hs⟩ := ih (q y) (by omega) y rfl
    let path : ℕ → X | 0 => x | i+1 => s i
    refine ⟨L+1,path,rfl,hl,?_⟩
    intro i hi
    cases i with
    | zero => simpa [path,h0] using edge
    | succ i => exact hs i (by omega)

/-- From any represented large prime either its shift is bounded, or we extend its representation
to a smaller prime while retaining the cumulative odd factor. -/
lemma advance {T : Finset ℕ} {B a k d q D t e : ℕ} (hB : 3 ≤ B) (dp : 0 < d)
    (prime : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ ¬x ∣ d)
    (bal : (2^a+1)*(∏ z ∈ T,(1+z)) = 2^k*d*∏ z ∈ T,z)
    (branches : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, B < p → B < r → p ∣ 1+q → r ∣ 1+q → p=r)
    (hq : q ∈ T) (bq : B < q) (ho : Odd D) (tp : 0 < t) (td : t ≤ D)
    (rep : D*q = 2^e+t) (cl : (∀ r ∈ T, B < r → ¬r ∣ D)) (dv : D ∣ (2^a+1)*(∏ z ∈ T.filter (q < ·), (1+z))) :
    let C := d*(B+1)^(B+1)
    let v := (1+q).factorization 2
    D ≤ C ∧ (2*C*C < q → ∃ p h t', p ∈ T ∧ B < p ∧ p < q ∧
      Odd (D*h) ∧ 0 < t' ∧ t' ≤ D*h ∧ (D*h)*p = 2^(e-v)+t' ∧
      (∀ r ∈ T, B < r → ¬r ∣ D*h) ∧ D*h ∣ (2^a+1)*(∏ z ∈ T.filter (p < ·), (1+z)) ∧
      1+q = 2^v*h*p ∧ 0 < v ∧ 0 < h ∧
      t' = ordCompl[2] (t+D) ∧ v = (t+D).factorization 2 ∧ 2^v ≤ 2*C) := by
  let C := d*(B+1)^(B+1)
  let v := (1+q).factorization 2
  let w := ordCompl[2](1+q)
  have full : D ∣ 2^k*d*∏ z ∈ T,z := by
    rw [←bal]
    exact dv.trans (Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)))
  have dc := bounded_clean ho (fun z hz => (prime _ hz).1) cl dp full
  refine ⟨dc,?_⟩
  intro high
  change 2*C*C < q at high
  have split : 2^v*w = 1+q := Nat.ordProj_mul_ordCompl_eq_self _ _
  have two : 2 ∣ 1+q := by
    obtain ⟨j,hj⟩ := (prime q hq).1.odd_of_ne_two (prime q hq).2.1
    omega
  have vp : 0 < v := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+q ≠ 0)).mp two
  have wo : Odd w := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega : 1+q ≠ 0))
  have wq : w ∣ 1+q := Nat.ordCompl_dvd _ _
  have wz := wq.trans ((dvd_prod_of_mem (fun x => 1+x) hq).trans (dvd_mul_left (∏ z ∈ T, (1+z)) (2^a+1)))
  obtain ⟨t',tpos,tle,teq,tf,nxt⟩ := offset_step ho wo tp td (by omega : 3 < q) vp rep split.symm
  have twop : 2^v ≤ 2*C := by
    have h := Nat.le_of_dvd (by omega : 0<t+D) (show 2^v ∣ t+D from ⟨t',teq⟩)
    change D ≤ C at dc
    omega
  have ex : ∃ p ∈ T, B < p ∧ p ∣ w := by
    by_contra! nh
    have wc : w ≤ C := bounded_clean wo (fun z hz => (prime _ hz).1) nh dp (bal ▸ wz)
    have le := Nat.mul_le_mul twop wc
    omega
  obtain ⟨p,pm,bp,pw⟩ := ex
  have pq := pw.trans wq
  have pp := (prime _ pm).1
  have lt : p < q := by
    have h := (pp.odd_of_ne_two (prime _ pm).2.1).coprime_two_left.mul_dvd_of_dvd_of_dvd two pq
    have := Nat.le_of_dvd (by omega : 0 < 1+q) h
    omega
  obtain ⟨h,wh⟩ := pw
  have oh := (Nat.odd_mul.mp (wh ▸ wo)).2
  have hp := oh.pos
  have cleanh := strip wh wz (no_square prime pm bal)
    (fun r hr br rd => (branches q hq p pm r hr bp br pq (rd.trans wq)).symm)
  refine ⟨p,h,t',pm,bp,lt,ho.mul oh,tpos,tle.trans (Nat.le_mul_of_pos_right _ hp),?_,?_,?_,?_,vp,hp,?_,tf.symm,twop⟩
  · calc
      D*h*p = D*w := by rw [wh]; ring
      _ = _ := nxt
  · intro r hr br dr
    exact ((prime _ hr).1.dvd_mul.mp dr).elim (cl r hr br) (cleanh r hr br)
  · have hq' := (show h ∣ w from wh ▸ dvd_mul_left _ _).trans wq
    apply (Nat.mul_dvd_mul dv hq').trans
    rw [Nat.mul_assoc, Nat.mul_comm ((∏ z ∈ T.filter (q < ·), (1+z))) (1+q)]
    exact Nat.mul_dvd_mul_left _ (past_extend lt hq)
  · change 1+q = 2^v*h*p
    calc
      1+q = 2^v*w := split.symm
      _ = _ := by rw [wh]; ring
  · rw [tf,teq,Nat.mul_div_cancel_left _ (by positivity)]

/-- Under the two branching bounds every support prime is uniformly bounded. -/
lemma support {T : Finset ℕ} {B a k d : ℕ} (ha : 0 < a) (hB : 3 ≤ B) (dp : 0 < d)
    (prime : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ ¬x ∣ d)
    (bal : (2^a+1)*(∏ z ∈ T,(1+z)) = 2^k*d*∏ z ∈ T,z)
    (roots : ∀ p ∈ T, ∀ r ∈ T, B < p → B < r → p ∣ 2^a+1 → r ∣ 2^a+1 → p=r)
    (branches : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, B < p → B < r → p ∣ 1+q → r ∣ 1+q → p=r)
    {p : ℕ} (pm : p ∈ T) : p ≤ max B ((fun C : ℕ => let K := 2*C*C; (fun x : ℕ => K^((C+1)*(K*x))*(K*x))^[C+1] K) (d*(B+1)^(B+1))) := by
  classical
  by_cases small : p ≤ B
  · exact small.trans (le_max_left ..)
  apply le_trans ?_ (le_max_right ..)
  let C := d*(B+1)^(B+1)
  let Good (x : ℕ × ℕ × ℕ × ℕ) : Prop :=
    let (q,D,t,e) := x
    q ∈ T ∧ B < q ∧ Odd D ∧ 0 < t ∧ t ≤ D ∧ D*q = 2^e+t ∧ (∀ r ∈ T, B < r → ¬r ∣ D) ∧ D ∣ (2^a+1)*(∏ z ∈ T.filter (q < ·), (1+z))
  let S := {x // Good x}
  let q (x : S) := x.1.1
  let D (x : S) := x.1.2.1
  let t (x : S) := x.1.2.2.1
  let v (x : S) := (1+q x).factorization 2
  let E (x y : S) : Prop := ∃ h : ℕ, 1+q x = 2^(v x)*h*q y ∧
    0 < v x ∧ 0 < h ∧ D y = D x*h ∧ t y = ordCompl[2] (t x+D x) ∧
    v x = (t x+D x).factorization 2 ∧ 2^(v x) ≤ 2*C
  have facts (x : S) := advance hB dp prime bal branches x.2.1 x.2.2.1
    x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
    x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2
  have step (x : S) (big : 2*C*C < q x) : ∃ y : S, q y < q x ∧ E x y := by
    obtain ⟨r,h,u,rm,br,lt,odd,up,ud,rep,cl,div,eq,vp,hp,ue,ve,le⟩ := (facts x).2 big
    let y : S := ⟨(r,D x*h,u,x.1.2.2.2-v x),rm,br,odd,up,ud,rep,cl,div⟩
    exact ⟨y,lt,h,eq,vp,hp,rfl,ue,ve,le⟩
  obtain ⟨D₀,t₀,e₀,odd,tp,td,rep,cl,div⟩ := visit ha hB prime bal roots branches pm (by omega)
  let start : S := ⟨(p,D₀,t₀,e₀),pm,by omega,odd,tp,td,rep,cl,div⟩
  obtain ⟨L,s,init,leaf,edges⟩ := descend q E (2*C*C) step start
  let mult (i : ℕ) := if hi : i < L then (edges i hi).choose else 1
  have endBound := bounded_path (L := L) (fun i => q (s i)) (fun i => D (s i))
    (fun i => t (s i)) (fun i => v (s i)) mult (show 0 < C by dsimp [C]; positivity)
    (fun i _ => ⟨(prime _ (s i).2.1).1,(prime _ (s i).2.1).2.1⟩)
    (fun i _ => ⟨(s i).2.2.2.1.pos,(facts (s i)).1, (s i).2.2.2.2.2.1 |>.trans (facts (s i)).1⟩)
    leaf (fun i hi => by simpa only [mult,dif_pos hi] using (edges i hi).choose_spec)
  simpa only [init] using endBound

/-- A uniform bound for the distinct support primes also bounds the seed exponent. -/
lemma seed_cap {T : Finset ℕ} {a k d M : ℕ} (ha : 0 < a) (dp : 0 < d)
    (prime : ∀ x ∈ T, x.Prime) (size : ∀ x ∈ T, x ≤ M)
    (bal : (2^a+1)*(∏ z ∈ T,(1+z)) = 2^k*d*∏ z ∈ T,z) :
    a ≤ d*(M+1)^(M+1) := by
  have odd : Odd (2^a+1) := by
    have dv : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    exact Nat.odd_iff.mpr (by omega)
  have dv : 2^a+1 ∣ 2^k*d*∏ z ∈ T,z := bal ▸ dvd_mul_right _ _
  have cap := bounded_clean (B := M) odd prime (by intro r hr br; have := size r hr; omega) dp dv
  exact (Nat.lt_two_pow_self (n := a)).le.trans (by omega)

/-- Bound the smaller of two distinct seed primes in the canonical support. -/
def H1 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2^k → 2^k < 2*d → d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2^k*(∏ q ∈ A,q) = d*(∏ q ∈ A,(q+1))) →
    ∃ B : ℕ, ∀ a : ℕ, let u := 2^a+1
      let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
      let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
      let T := step^[a] (P u)
      max 5 k ≤ a → a%24 ≠ 12 → u.Coprime d → Squarefree u →
      u*(∏ z ∈ T,(1+z)) = 2^(a+1-k)*d*(∏ z ∈ T,z) →
      ∀ p ∈ T, ∀ r ∈ T, p ≠ r → p ∣ u → r ∣ u → min p r ≤ B

/-- Bound the smaller of two distinct support primes in one shifted factor. -/
def H2 : Prop :=
  ∀ d k : ℕ, Odd d → 1 < d → d < 2^k → 2^k < 2*d → d.primeFactors.card = 1 →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2^k*(∏ q ∈ A,q) = d*(∏ q ∈ A,(q+1))) →
    ∃ B : ℕ, ∀ a : ℕ, let u := 2^a+1
      let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
      let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
      let T := step^[a] (P u)
      max 5 k ≤ a → a%24 ≠ 12 → u.Coprime d → Squarefree u →
      u*(∏ z ∈ T,(1+z)) = 2^(a+1-k)*d*(∏ z ∈ T,z) →
      ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, p ≠ r → p ∣ 1+q → r ∣ 1+q → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2.H1 := by
  intro seeds shifts d k odd gt dlo dhi card irr
  obtain ⟨R,root⟩ := seeds d k odd gt dlo dhi card irr
  obtain ⟨Q,branch⟩ := shifts d k odd gt dlo dhi card irr
  let B := max 3 (max R Q)
  let C := d*(B+1)^(B+1)
  let M := max B ((fun C : ℕ => let K := 2*C*C; (fun x : ℕ => K^((C+1)*(K*x))*(K*x))^[C+1] K) C)
  refine (Set.finite_le_nat (d*(M+1)^(M+1))).subset ?_
  intro a model
  obtain ⟨ha,h24,hcop,hsq,bal⟩ := model
  let P := fun x : ℕ => x.primeFactors.filter (fun q => q ≠ 2 ∧ ¬q ∣ d)
  let step := fun F : Finset ℕ => F ∪ F.biUnion (fun z => P (1+z))
  let T := step^[a] (P (2^a+1))
  have primeP (s p : ℕ) (mem : p ∈ P s) : p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp mem).1,(mem_filter.mp mem).2⟩
  have primes (n : ℕ) : ∀ p ∈ step^[n] (P (2^a+1)), p.Prime ∧ p ≠ 2 ∧ ¬p ∣ d := by
    induction n with
    | zero => exact primeP _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro p hp
      rcases mem_union.mp hp with old | newp
      · exact ih p old
      · obtain ⟨z,_,hz⟩ := mem_biUnion.mp newp
        exact primeP _ _ hz
  have b3 : 3 ≤ B := le_max_left ..
  have bR : R ≤ B := (le_max_left ..).trans (le_max_right ..)
  have bQ : Q ≤ B := (le_max_right ..).trans (le_max_right ..)
  have dp : 0 < d := by omega
  have ap : 0 < a := by have five : 5 ≤ max 5 k := le_max_left ..; omega
  apply seed_cap (T := T) (k := a+1-k) ap dp (fun x hx => (primes a x hx).1) _ bal
  intro p pm
  apply support ap b3 dp (primes a) bal _ _ pm
  · intro p hp r hr bp br pd rd
    by_contra ne
    have small := root a ha h24 hcop hsq bal p hp r hr ne pd rd
    omega
  · intro q hq p hp r hr bp br pd rd
    by_contra ne
    have small := branch a ha h24 hcop hsq bal q hq p hp r hr ne pd rd
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R2_H1_R2
