import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1

/-!
Separate positive upper density among ordinary integer centers from the
effect of restricting those centers to M(t+1)-1. The comparison hypothesis
may discard any fixed initial prime band, depending on the progression and
on the requested relative error. It has no positive-density assumption.

For a finite set of primes and prescribed digit depths, the count in a full
period factors by the Chinese remainder theorem. At p and depth d, exactly
(k+1)*((p+1)/2)^d residues of the progression modulo p^(d+1) fail. The k+1
shifts have disjoint units digits. A missed carry forces every one of the
next d digits into the lower half. Increasing the depths gives an exception
set bounded by (T+C)/L at every T, for any positive integer L. This restores
the discarded band without any uniformity requirement on its endpoint.

Both the positive upper density and its comparison with the progression
for unbounded primes remain open.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R2

open Finset
open scoped Function Classical

private theorem prodMod {S : Finset ℕ} {v : ℕ → ℕ} (co : Set.Pairwise S (Nat.Coprime on v))
    {a b : ℕ} (h : ∀ p∈S, a ≡ b [MOD v p]) : a ≡ b [MOD ∏ p∈S,v p] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert p S hp ih =>
    rw [prod_insert hp, ← Nat.modEq_and_modEq_iff_modEq_mul]
    · exact ⟨h p (mem_insert_self _ _),ih (co.mono (fun _ hx => mem_insert_of_mem hx))
        (fun i hi => h i (mem_insert_of_mem hi))⟩
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact co (mem_insert_self _ _) (mem_insert_of_mem hq) (fun eq => hp (eq ▸ hq))

private theorem residueClasses (S : Finset ℕ) (v : ℕ → ℕ) (R : ℕ → Finset ℕ)
    (pos : ∀ p∈S, v p ≠ 0) (cop : Set.Pairwise S (Nat.Coprime on v))
    (bound : ∀ p∈S, R p ⊆ range (v p)) :
    ((range (∏ p∈S,v p)).filter (fun x => ∀ p∈S, x % v p ∈ R p)).card = ∏p∈S,(R p).card := by
  classical
  rw [← card_pi]
  apply card_bij (fun x _ p _ => x % v p)
  · intro x hx
    exact mem_pi.mpr (mem_filter.mp hx).2
  · intro a ha b hb eq
    apply Nat.ModEq.eq_of_lt_of_lt (prodMod cop (fun p hp => congrFun (congrFun eq p) hp))
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
  · intro f hf
    let g := fun p => if hp : p∈S then f p hp else 0
    let x := Nat.chineseRemainderOfFinset g v S pos cop
    have rem (p : ℕ) (hp : p∈S) : x.val % v p = f p hp := by
      have m : x.val % v p = g p % v p := x.property p hp
      rw [m,show g p=f p hp by simp [g,hp],Nat.mod_eq_of_lt (mem_range.mp (bound p hp (mem_pi.mp hf p hp)))]
    refine ⟨x.val,mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainderOfFinset_lt_prod g v pos cop),
      fun p hp => (rem p hp).symm ▸ mem_pi.mp hf p hp⟩,?_⟩
    funext p hp
    exact rem p hp

private theorem affineCount {M Q : ℕ} (mp : 0<M) (qp : 0<Q) (cop : Q.Coprime M)
    (A : Finset ℕ) (sub : A ⊆ range Q) :
    ((range Q).filter (fun t => (M*(t+1)-1)%Q∈A)).card = A.card := by
  classical
  let f := fun t : ℕ => (M*(t+1)-1)%Q
  have inj : Set.InjOn f (range Q) := by
    intro x hx y hy equal
    have h : M*(x+1)-1 ≡ M*(y+1)-1 [MOD Q] := equal
    have x1 : 0<M*(x+1) := by positivity
    have y1 : 0<M*(y+1) := by positivity
    have plus := h.add_right 1
    rw [Nat.sub_add_cancel x1,Nat.sub_add_cancel y1] at plus
    exact ((Nat.ModEq.cancel_left_of_coprime cop plus).add_right_cancel' 1).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have perm : (range Q).image f = range Q := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨t,_,rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ qp)
    · rw [card_image_of_injOn inj]
  apply card_nbij f
  · intro a ha; exact (mem_filter.mp ha).2
  · exact inj.mono (fun _ h => (mem_filter.mp h).1)
  · intro r hr
    have ri := sub hr
    rw [←perm] at ri
    obtain ⟨t,ht,eq⟩ := mem_image.mp ri
    have ft : f t∈A := eq.symm ▸ hr
    exact ⟨t,mem_filter.mpr ⟨ht,ft⟩,eq⟩

private theorem rareDigit {p : ℕ} (hp : 3≤p) (J : ℕ) : ∃ d : ℕ, J*((p+1)/2)^d ≤ p^d := by
  let h := (p+1)/2
  have hl : h<p := by dsimp [h]; omega
  have hp0 : 0<h := by dsimp [h]; omega
  have hr : (1:ℚ)<(p:ℚ)/h := (one_lt_div (by exact_mod_cast hp0)).mpr (by exact_mod_cast hl)
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (J:ℚ) hr
  rw [div_pow,lt_div_iff₀ (pow_pos (by exact_mod_cast hp0 : (0:ℚ)<h) _)] at hd
  exact ⟨d,by exact_mod_cast hd.le⟩

private theorem unionProduct (S : Finset ℕ) (v b : ℕ→ℕ) {J : ℕ} (j1 : 0<J)
    (small : ∀ p∈S, J*b p≤v p) :
    J*(∏p∈S,v p) ≤ J*(∏p∈S,(v p-b p)) + S.card*(∏p∈S,v p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S pn ih =>
    have one := small p (mem_insert_self _ _)
    have each : b p≤v p := (Nat.le_mul_of_pos_left _ j1).trans one
    have eq := Nat.sub_add_cancel each
    have prev :=  ih (fun q h => small q (mem_insert_of_mem h))
    let V := ∏q∈S,v q
    let G := ∏q∈S,(v q-b q)
    let a := v p-b p
    change a+b p=v p at eq
    change J*V≤J*G+S.card*V at prev
    rw [prod_insert pn,prod_insert pn,card_insert_of_notMem pn]
    change J*(v p*V)≤J*(a*G)+(S.card+1)*(v p*V)
    have r1 := Nat.mul_le_mul_left a prev
    have r2 := Nat.mul_le_mul_right V one
    have r3 := Nat.mul_le_mul_left (S.card*V) (Nat.sub_le (v p) (b p))
    change S.card*V*a≤S.card*V*v p at r3
    calc
      J*(v p*V) = a*(J*V) + (J*b p)*V := by
        conv_lhs => rw [← eq]
        ring
      _ ≤ a*(J*G+S.card*V) + v p*V := Nat.add_le_add r1 r2
      _ ≤ J*(a*G)+(S.card+1)*(v p*V) := by nlinarith only [r3]

private theorem repeatCount {Q H : ℕ} (qp : 0<Q) (A : Finset ℕ) (sub : A⊆range Q) :
    ((range (H*Q)).filter (fun t => t%Q∈A)).card=H*A.card := by
  conv_rhs => rw [←card_range H,←card_product]
  apply card_bij (fun x _ => (x/Q,x%Q))
  · intro x h
    obtain ⟨hx,ha⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul qp).mpr (mem_range.mp hx)),ha⟩
  · intro x _ y _ eq
    exact Nat.ext_div_mod (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  · rintro ⟨n,r⟩ h
    obtain ⟨nh,rh⟩ := mem_product.mp h
    have np := mem_range.mp nh
    have rp := mem_range.mp (sub rh)
    have lim := Nat.mul_le_mul_right Q (show n+1≤H from np)
    rw [Nat.add_mul,Nat.one_mul] at lim
    have d : (n*Q+r)/Q=n := by rw [Nat.mul_comm n Q,Nat.mul_add_div qp,Nat.div_eq_of_lt rp,Nat.add_zero]
    have m : (n*Q+r)%Q=r := Nat.mul_add_mod_of_lt rp
    exact ⟨n*Q+r,mem_filter.mpr ⟨mem_range.mpr (by omega),m.symm ▸ rh⟩,Prod.ext d m⟩

private theorem finiteBound {M k : ℕ} (mk : k+1<M) (S : Finset ℕ)
    (pr : ∀ p∈S, p.Prime ∧ 2<p ∧ k<p ∧ p.Coprime M) (L : ℕ) (lp : 0<L) :
    ∃ C : ℕ, ∀ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧ L*E.card ≤ T+C ∧
      ∀ t<T, t∉E → ∀ p∈S, ∀ i≤k, p ∣ M*(t+1)-1-i →
        ∃ j, 1≤j ∧ p^j≤2*((M*(t+1)-1-i)/p%p^j) := by
  classical
  let packed (p : ℕ) (S : Finset ℕ) (h : ℕ) : Finset ℕ :=
    (S ×ˢ range h).image (fun v => p*v.1+v.2)
  let box (p h d : ℕ) : Finset ℕ :=
    Nat.rec {0} (fun _ s => packed p s h) d
  have boxNext (p h d : ℕ) : box p h (d+1)=packed p (box p h d) h := rfl
  let missed (p d x : ℕ) : Prop := ∀ j, 1≤j → j≤d → 2*(x%p^j)<p^j
  obtain ⟨pass,pass_spec⟩ : ∃ P : ℕ→ℕ→ℕ→ℕ→Prop, ∀ p k d x,
      P p k d x ↔ x%p>k ∨ ∃ j, 1≤j ∧ j≤d ∧ p^j≤2*((x/p)%p^j) :=
    ⟨fun p k d x => x%p>k ∨ ∃ j, 1≤j ∧ j≤d ∧ p^j≤2*((x/p)%p^j),fun _ _ _ _ => Iff.rfl⟩
  have packed_mem {p h x : ℕ} {S : Finset ℕ} (pp : 0<p) (hh : h≤p) :
      x∈packed p S h ↔ x/p ∈ S ∧ x%p<h := by
    constructor
    · intro h0
      obtain ⟨⟨v,y⟩,hy,rfl⟩ := mem_image.mp h0
      obtain ⟨hv,hy⟩ := mem_product.mp hy
      have yl := mem_range.mp hy
      have yp := lt_of_lt_of_le yl hh
      simpa [Nat.mod_eq_of_lt yp, Nat.mul_add_mod_of_lt yp, Nat.mul_add_div pp, Nat.div_eq_of_lt yp] using And.intro hv yl
    · intro ⟨hv,hy⟩
      exact mem_image.mpr ⟨(x/p,x%p),mem_product.mpr ⟨hv,mem_range.mpr hy⟩,Nat.div_add_mod x p⟩
  have packed_card {p h : ℕ} (S : Finset ℕ) (pp : 0<p) (hh : h≤p) :
      (packed p S h).card=S.card*h := by
    classical
    dsimp only [packed]
    rw [card_image_of_injOn,card_product,card_range]
    intro v hv w hw eq
    have y := (mem_range.mp (mem_product.mp hv).2).trans_le hh
    have z := (mem_range.mp (mem_product.mp hw).2).trans_le hh
    apply Prod.ext
    · have div := congrArg (fun x : ℕ => x/p) eq
      simpa [Nat.mul_add_div pp, Nat.div_eq_of_lt y,Nat.div_eq_of_lt z] using div
    · have rem := congrArg (fun x : ℕ => x%p) eq
      simpa [Nat.mod_eq_of_lt y,Nat.mod_eq_of_lt z,Nat.mul_add_mod_of_lt y,Nat.mul_add_mod_of_lt z] using rem
  have dropDigit {p r a m : ℕ} (hd : 2*r<p) :
      2 * (p * a + r) < p * m ↔ 2 * a < m := by
    rw [show 2*(p*a+r)=p*(2*a)+2*r by ring]
    constructor
    · intro h
      by_contra! bad
      have := Nat.mul_le_mul_left p bad
      omega
    · intro h
      have bound := Nat.mul_le_mul_left p (show 2*a+1 ≤ m from h)
      rw [Nat.mul_add,Nat.mul_one] at bound
      omega
  have low_succ {p x d : ℕ} (hp : 0<p) :
      missed p (d+1) x ↔ 2*(x%p)<p ∧ missed p d (x/p) := by
    have dec (j : ℕ) : x % p^(j+1) = p*((x/p)%p^j) + x%p := by
      rw [pow_succ', ← Nat.mod_mul_right_div_self]
      have qr := Nat.div_add_mod (x%(p*p^j)) p
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p (p^j))] at qr
      exact qr.symm
    constructor
    · intro m
      have digit : 2*(x%p)<p := by simpa using m 1 (by omega) (by omega)
      refine ⟨digit,?_⟩
      intro j hj hd
      have s := m (j+1) (by omega) (by omega)
      rw [dec j,pow_succ' p j] at s
      exact (dropDigit digit).mp s
    · rintro ⟨digit,tail⟩ j hj hd
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero => simpa using digit
        | succ j =>
          have tailj := tail (j+1) (by omega) (by omega)
          rw [dec (j+1),pow_succ' p (j+1)]
          exact (dropDigit digit).mpr tailj
  have box_mem {p x : ℕ} (hp : 0<p) (d : ℕ) :
      x∈box p ((p+1)/2) d ↔ x<p^d ∧ missed p d x := by
    induction d generalizing x with
    | zero => simp [box,missed]; omega
    | succ d ih =>
      rw [boxNext,packed_mem hp (by omega),ih,low_succ hp]
      rw [pow_succ, Nat.div_lt_iff_lt_mul hp]
      constructor
      · rintro ⟨⟨bound,tail⟩,digit⟩
        exact ⟨bound,by omega,tail⟩
      · rintro ⟨bound,digit,tail⟩
        exact ⟨⟨bound,tail⟩,by omega⟩
  have box_card {p : ℕ} (hp : 0<p) (d : ℕ) :
      (box p ((p+1)/2) d).card=((p+1)/2)^d := by
    induction d with
    | zero => simp [box]
    | succ d ih => rw [boxNext,packed_card _ hp (by omega),ih,pow_succ]
  have band_mem {p k d x : ℕ} (hp : 0<p) (hk : k<p) :
      x∈packed p (box p ((p+1)/2) d) (k+1) ↔
        x<p^(d+1) ∧ x%p≤k ∧ missed p d (x/p) := by
    rw [packed_mem hp (by omega),box_mem hp,pow_succ]
    rw [Nat.div_lt_iff_lt_mul hp]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨a,by omega,b⟩, fun ⟨a,b,c⟩ => ⟨⟨a,c⟩,by omega⟩⟩
  have band_card {p k : ℕ} (hp : 0<p) (hk : k<p) (d : ℕ) :
      (packed p (box p ((p+1)/2) d) (k+1)).card = (k+1)*((p+1)/2)^d := by
    rw [packed_card _ hp (by omega),box_card hp,Nat.mul_comm]
  have classTest {p k d x : ℕ} (hp : 0<p) (hk : k<p) :
      x%p^(d+1) ∈ range (p^(d+1)) \ packed p (box p ((p+1)/2) d) (k+1) ↔ pass p k d x := by
    have ltq := Nat.mod_lt x (pow_pos hp (d+1))
    have div : p ∣ p^(d+1) := dvd_pow_self p (by omega)
    have quot : x%p^(d+1)/p=x/p%p^d := by rw [pow_succ',Nat.mod_mul_right_div_self]
    have periodic : missed p d (x/p%p^d) ↔ missed p d (x/p) := by
      dsimp only [missed]
      constructor <;> intro h j hj hd <;> simpa [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hd)] using h j hj hd
    rw [mem_sdiff,mem_range,band_mem hp hk,quot,Nat.mod_mod_of_dvd _ div,periodic]
    simp only [ltq,true_and]
    rw [pass_spec]; dsimp only [missed]
    by_cases small : x%p ≤ k
    · simp only [small,true_and,not_lt_of_ge small,false_or]
      push Not
      rfl
    · simp [small,lt_of_not_ge small]
  have fullPeriod (M k : ℕ) (S : Finset ℕ) (D : ℕ → ℕ) (mp : 0<M)
      (pr : ∀ p∈S, p.Prime ∧ k<p ∧ p.Coprime M) :
      let Q := ∏p∈S,p^(D p+1)
      ((range Q).filter (fun t => ∀ p∈S, pass p k (D p) (M*(t+1)-1))).card =
        ∏p∈S,(p^(D p+1)-(k+1)*((p+1)/2)^(D p)) := by
    classical
    let v := fun p => p^(D p+1)
    let Q := ∏p∈S,v p
    let R := fun p => range (v p) \ packed p (box p ((p+1)/2) (D p)) (k+1)
    let A := (range Q).filter (fun n => ∀p∈S,n%v p∈R p)
    have vp (p) (h : p∈S) : 0<v p := pow_pos (pr p h).1.pos _
    have qp : 0<Q := Finset.prod_pos vp
    have cop : Q.Coprime M := Nat.coprime_prod_left_iff.mpr fun p hp => (pr p hp).2.2.pow_left _
    have pair : Set.Pairwise S (Nat.Coprime on v) := fun p hp q hq ne =>
      Nat.coprime_pow_primes _ _ (pr p hp).1 (pr q hq).1 ne
    have ac := affineCount mp qp cop A (Finset.filter_subset _ _)
    have rc := residueClasses S v R (fun p hp => (vp p hp).ne') pair (fun p _ => Finset.sdiff_subset)
    have ae : ((range Q).filter (fun t => ∀p∈S, pass p k (D p) (M*(t+1)-1))) =
        (range Q).filter (fun t => (M*(t+1)-1)%Q∈A) := by
      apply filter_congr
      intro t _
      change (∀p∈S, pass p k (D p) (M*(t+1)-1)) ↔ _∈(range Q).filter _
      rw [mem_filter,mem_range]
      simp only [Nat.mod_lt _ qp,true_and]
      apply forall_congr'; intro p; apply forall_congr'; intro hp
      rw [Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem v hp)]
      exact (classTest (pr p hp).1.pos (pr p hp).2.1).symm
    change ((range Q).filter _).card=_
    rw [ae,ac]
    change ((range (∏p∈S,v p)).filter _).card=_
    rw [rc]
    apply prod_congr rfl
    intro p h
    have hp := (pr p h).1.pos
    have hk := (pr p h).2.1
    have sub : packed p (box p ((p+1)/2) (D p)) (k+1) ⊆ range (v p) :=
      fun x hx => mem_range.mpr ((band_mem hp hk).mp hx).1
    exact (card_sdiff_of_subset sub).trans (by rw [card_range,band_card hp hk])
  have originalTest {p k d n : ℕ} (hp : 0<p) (hk : k<p) (hn : k≤n) :
      pass p k d n ↔ ∀ i≤k, p∣n-i → ∃ j, 1≤j ∧ j≤d ∧ p^j≤2*((n-i)/p%p^j) := by
    rw [pass_spec]
    constructor
    · intro ok i hi h
      obtain ⟨c,eq⟩ := h
      have ie : i<p := by omega
      have shape : n=p*c+i := by omega
      have mod : n%p=i := by simp [shape,Nat.mod_eq_of_lt ie]
      have div : n/p=c := by rw [shape,Nat.mul_add_div hp,Nat.div_eq_of_lt ie,Nat.add_zero]
      rw [eq,Nat.mul_div_cancel_left _ hp]
      rcases ok with bad|good
      · exact (not_lt_of_ge hi (mod ▸ bad)).elim
      · simpa [div] using good
    · intro good
      by_cases small : n%p≤k
      · have eq := Nat.div_add_mod n p
        have sd : n-n%p=p*(n/p) := by omega
        obtain ⟨j,hj,hd,gt⟩ := good (n%p) small ⟨n/p,sd⟩
        refine Or.inr ⟨j,hj,hd,?_⟩
        simpa [sd,Nat.mul_div_cancel_left _ hp] using gt
      · exact Or.inl (by omega)
  have densePeriod {M k : ℕ} (mp : 0<M) (S : Finset ℕ)
      (pr : ∀ p∈S, p.Prime ∧ 2<p ∧ k<p ∧ p.Coprime M) (L : ℕ) (lp : 0<L) :
      ∃ D : ℕ→ℕ, let Q := ∏p∈S,p^(D p+1)
      let G := ((range Q).filter (fun t => ∀p∈S,pass p k (D p) (M*(t+1)-1))).card
      L*(Q-G)≤Q := by
    classical
    let J := L*(S.card+1)
    have jp : 0<J := Nat.mul_pos lp (Nat.succ_pos _)
    have rd (p : ℕ) : ∃ d : ℕ, p∈S → J*(k+1)*((p+1)/2)^d ≤ p^d := by
      by_cases h:p∈S
      · obtain ⟨d,hd⟩ := rareDigit (pr p h).2.1 (J*(k+1))
        exact ⟨d,fun _ => hd⟩
      · exact ⟨0,fun e => (h e).elim⟩
    choose D rate using rd
    let v := fun p => p^(D p+1)
    let b := fun p => (k+1)*((p+1)/2)^(D p)
    let Q := ∏p∈S,v p
    let G := ∏p∈S,(v p-b p)
    have small (p : ℕ) (h : p∈S) : J*b p≤v p := by
      have rat := rate p h
      have inc := Nat.pow_le_pow_right (pr p h).1.pos (Nat.le_succ (D p))
      exact (by simpa [b,Nat.mul_assoc] using rat.trans inc)
    have h := unionProduct S v b jp small
    change J*Q≤J*G+S.card*Q at h
    have relax := Nat.mul_le_mul_right Q (Nat.le_succ S.card)
    have exp : (S.card+1)*(L*Q) ≤ (S.card+1)*(L*G+Q) := by
      calc
        _ = J*Q := by dsimp [J]; ring
        _ ≤ J*G+S.card*Q := h
        _ ≤ J*G+(S.card+1)*Q := Nat.add_le_add_left relax _
        _ = _ := by dsimp [J]; ring
    have reduced := Nat.le_of_mul_le_mul_left exp (Nat.succ_pos S.card)
    refine ⟨D,?_⟩
    dsimp only
    rw [fullPeriod M k S D mp (fun p h => ⟨(pr p h).1,(pr p h).2.2⟩)]
    change L*(Q-G)≤Q
    rw [Nat.mul_sub]
    omega
  have mp : 0<M := by omega
  obtain ⟨D,rate⟩ := densePeriod mp S pr L lp
  let Q := ∏p∈S, p^(D p+1)
  let G := (range Q).filter (fun t => ∀p∈S,pass p k (D p) (M*(t+1)-1))
  let A := range Q \ G
  have qp : 0<Q := Finset.prod_pos (fun p h => pow_pos (pr p h).1.pos _)
  have bound : L*A.card≤Q := by
    rw [show A.card=Q-G.card by rw [show A=range Q \ G from rfl,
      card_sdiff_of_subset (Finset.filter_subset _ _),card_range]]
    exact rate
  refine ⟨Q,fun T => ?_⟩
  let E := (range T).filter (fun t => t%Q∈A)
  have complete := repeatCount (H:=T/Q+1) qp A Finset.sdiff_subset
  have sub : E ⊆ (range ((T/Q+1)*Q)).filter (fun t => t%Q∈A) := by
    intro t h
    obtain ⟨ht,ha⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp ht).trans_le ?_),ha⟩
    have eq := Nat.div_add_mod T Q
    rw [Nat.mul_comm Q (T/Q)] at eq
    rw [Nat.add_mul,Nat.one_mul]
    have := Nat.mod_lt T qp
    omega
  have ec := (card_le_card sub).trans_eq complete
  have est : L*E.card≤T+Q := by
    calc
      _ ≤ L*((T/Q+1)*A.card) := Nat.mul_le_mul_left _ ec
      _ = (T/Q+1)*(L*A.card) := by ring
      _ ≤ (T/Q+1)*Q := Nat.mul_le_mul_left _ bound
      _ ≤ T+Q := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self T Q) Q
  refine ⟨E,filter_subset _ _,est,?_⟩
  intro t ht he p hp i hi hd
  have a : t%Q∉A := fun h => he (mem_filter.mpr ⟨mem_range.mpr ht,h⟩)
  have g : t%Q∈G := by
    by_contra ng
    exact a (mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt t qp),ng⟩)
  have pass0 := (mem_filter.mp g).2 p hp
  have pp := (pr p hp).1.pos
  have kp := (pr p hp).2.2.1
  have v : p^(D p+1) ∣ Q := Finset.dvd_prod_of_mem (fun p => p^(D p+1)) hp
  have coord : t%Q ≡ t [MOD p^(D p+1)] := (Nat.mod_modEq t Q).of_dvd v
  have sh (x : ℕ) : M*(x+1)-1 = M*x+(M-1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  have congr : M*(t%Q+1)-1 ≡ M*(t+1)-1 [MOD p^(D p+1)] := by
    rw [sh,sh]
    exact (coord.mul_left M).add_right (M-1)
  have same := (classTest (d:=D p) pp kp).mpr pass0
  change (M*(t%Q+1)-1)%p^(D p+1)=(M*(t+1)-1)%p^(D p+1) at congr
  rw [congr] at same
  have nt : k≤M*(t+1)-1 := by
    have lim : M≤M*(t+1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    omega
  obtain ⟨j,hj,_,digit⟩ := (originalTest pp kp nt).mp ((classTest pp kp).mp same) i hi hd
  exact ⟨j,hj,digit⟩

private theorem strip_budget {M T B k K : ℕ}
    (b : B=16*K*(k+1)) (bt : B≤T) (size : B^2*M≤T) :
    16*K*((k+1)*(T/B+Nat.sqrt (M*T)+1)) ≤ 3*T := by
  have rs := Nat.sqrt_le' (M*T)
  have cap : (B*Nat.sqrt (M*T))^2 ≤ T^2 := by
    calc
      _ = B^2 * (Nat.sqrt (M*T))^2 := mul_pow .. 
      _ ≤ B^2*(M*T) := Nat.mul_le_mul_left _ rs
      _ = B^2*M*T := by ring
      _ ≤ T^2 := by simpa [sq] using Nat.mul_le_mul_right T size
  have root : B*Nat.sqrt (M*T) ≤ T := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp cap
  have div := Nat.mul_div_le T B
  calc
    _ = B*(T/B)+B*Nat.sqrt (M*T)+B := by rw [b]; ring
    _ ≤ _ := by omega

private theorem discard_budget {T P G E W K : ℕ} (tp : 0<T)
    (population : T≤K*P) (cover : P≤G+E) (few : 8*K*E≤2*T) (small : 16*K*W≤3*T) :
    W<G := by
  by_contra! fail
  have h := population.trans (Nat.mul_le_mul_left K (cover.trans (Nat.add_le_add_right fail E)))
  rw [Nat.mul_add] at h
  rw [Nat.mul_assoc] at few small
  omega

/-- The cofactor-carry windows have positive upper density among ordinary integers. -/
def H1 : Prop := ∀ k : ℕ, ∃ A : ℕ, 0<A ∧ ∀ N : ℕ, ∃ X ≥ N,
    let ok := fun (n C : ℕ) => ∀ p : ℕ, p.Prime → C<p → ∀ i≤k, p∣n-i →
      ∃ j : ℕ, 1≤j ∧ p^j≤2*((n-i)/p%p^j)
    X ≤ A*((range X).filter (fun n => ok n (2*k+2))).card

/-- Sampling an affine progression retains a bounded fraction of the ambient
count, up to arbitrary relative error. A fixed band can depend on the modulus
and the accuracy. This comparison makes sense even if the ambient count is sparse. -/
def H2 : Prop := ∀ k : ℕ, ∃ D : ℕ, 0<D ∧ ∀ M : ℕ, k+1<M → ∀ L : ℕ, 0<L →
    ∃ Y N : ℕ, ∀ T ≥ N,
    let ok := fun (n C : ℕ) => ∀ p : ℕ, p.Prime → C<p → ∀ i≤k, p∣n-i →
      ∃ j : ℕ, 1≤j ∧ p^j≤2*((n-i)/p%p^j)
    L*((range (M*T)).filter (fun n => ok n (2*k+2))).card ≤
      D*M*L*((range T).filter (fun t => ok (M*(t+1)-1) Y)).card + M*T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro ambient compare k
  obtain ⟨A,ap,supply⟩ := ambient k
  obtain ⟨D,dp,relative⟩ := compare k
  let L := 4*A
  let K := D*L
  let B := 16*K*(k+1)
  have lp : 0<L := by dsimp [L]; positivity
  have kp : 0<K := Nat.mul_pos dp lp
  have bp : 2*k+2≤B := by
    have h : 2≤16*K := by omega
    simpa [B,Nat.mul_add] using Nat.mul_le_mul_right (k+1) h
  refine ⟨B,bp,?_⟩
  intro M mk smooth
  have mp : 0<M := by omega
  obtain ⟨Y,Z,control⟩ := relative M mk L lp
  let S := (Ioc B Y).filter Nat.Prime
  have goodp : ∀ p∈S,p.Prime ∧ 2<p ∧ k<p ∧ p.Coprime M := by
    intro p h
    obtain ⟨interval,pp⟩ := mem_filter.mp h
    have lo := (mem_Ioc.mp interval).1
    exact ⟨pp,by omega,by omega,pp.coprime_iff_not_dvd.mpr (fun d => (not_lt_of_ge (smooth p pp d)) lo)⟩
  obtain ⟨C,remove⟩ := finiteBound mk S goodp (8*K) (by positivity)
  let need := Z+C+B^2*M+B+1
  obtain ⟨X,start,supX⟩ := supply (need*M)
  let T := X/M+1
  have needpos : 0<need := by dsimp [need]; omega
  have mX : M≤X := (Nat.le_mul_of_pos_left M needpos).trans start
  have st : need≤T := by
    have hd := (Nat.le_div_iff_mul_le mp).mpr start
    dsimp [T]; omega
  have tp : 0<T := by dsimp [T]; omega
  have zt : Z≤T := by dsimp [need] at st; omega
  let ok := fun (n C : ℕ) => ∀ p : ℕ, p.Prime → C<p → ∀ i≤k, p∣n-i →
    ∃ j : ℕ, 1≤j ∧ p^j≤2*((n-i)/p%p^j)
  let F := fun X : ℕ => (range X).filter (fun n => ok n (2*k+2))
  let P := (range T).filter (fun t => ok (M*(t+1)-1) Y)
  have mlow : X≤M*T := by
    have eq := Nat.div_add_mod X M
    have rm := Nat.mod_lt X mp
    dsimp [T]; rw [Nat.mul_add,Nat.mul_one]; omega
  have mhigh : M*T≤2*X := by
    have quo := Nat.mul_div_le X M
    dsimp [T]; rw [Nat.mul_add,Nat.mul_one]; omega
  have fs : F X ⊆ F (M*T) := filter_subset_filter _ (range_mono mlow)
  have scat : X≤A*(F X).card := supX
  have pop0 := scat.trans (Nat.mul_le_mul_left A (card_le_card fs))
  have compact : 2*(M*T)≤L*(F (M*T)).card := by
    dsimp [L]; nlinarith only [mhigh,pop0]
  have cmp : L*(F (M*T)).card≤D*M*L*P.card+M*T := control T zt
  have pop : T≤K*P.card := by
    apply Nat.le_of_mul_le_mul_left (c:=M) _ mp
    have mid : M*T≤D*M*L*P.card := by omega
    calc M*T ≤ D*M*L*P.card := mid
         _ = M*(K*P.card) := by dsimp [K]; ring
  obtain ⟨E,_,ce,finite⟩ := remove T
  let G := P \ E
  have gr : G ⊆ range T := fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).1
  have cg : P.card≤G.card+E.card := by
    have split := card_sdiff_add_card_inter P E
    have ci := card_le_card (inter_subset_right (s₁:=P) (s₂:=E))
    change P.card≤(P \ E).card+E.card
    omega
  have cl : 8*K*E.card≤2*T := ce.trans (by dsimp [need] at st; omega)
  have budget := strip_budget (M:=M) (T:=T) (k:=k) (show B=16*K*(k+1) from rfl)
    (by dsimp [need] at st; omega) (by dsimp [need] at st; omega)
  have many := discard_budget tp pop cg cl budget
  obtain ⟨_,hcard⟩ := show G.card≤T ∧ (range T \ G).card=T-G.card from
    ⟨(card_le_card gr).trans_eq (card_range T),by rw [card_sdiff_of_subset gr,card_range]⟩
  refine ⟨T,range T \ G,sdiff_subset,by rw [hcard]; omega,?_⟩
  intro t ht avoid p pp lo i hi hd
  have gt : t∈G := by
    by_contra no
    exact avoid (mem_sdiff.mpr ⟨mem_range.mpr ht,no⟩)
  obtain ⟨pt,et⟩ := mem_sdiff.mp gt
  by_cases large : Y<p
  · exact (mem_filter.mp pt).2 p pp large i hi hd
  · exact finite t ht et p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,by omega⟩,pp⟩) i hi hd

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1_H2_R2
