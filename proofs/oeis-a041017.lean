import OMAStatements.S_oeis_a041017
namespace OMA.S_oeis_a041017
private def mid (n : ℤ) := 2*Int.sqrt (3*n^2)+1

private lemma sqrt_bounds (n : ℤ) :
    0 ≤ Int.sqrt (3*n^2) ∧ Int.sqrt (3*n^2)^2 ≤ 3*n^2 ∧
    3*n^2 < (Int.sqrt (3*n^2)+1)^2 := by
  have h : 0 ≤ 3*n^2 := by positivity
  let a := (3*n^2).toNat
  have ha : (a:ℤ)=3*n^2 := Int.toNat_of_nonneg h
  rw [← ha,Int.sqrt_natCast]
  exact ⟨by positivity,by exact_mod_cast Nat.sqrt_le' a,by exact_mod_cast Nat.lt_succ_sqrt' a⟩

private lemma mid_lower (n : ℤ) (_hn : 0<n) : 3*n ≤ mid n := by
  obtain ⟨hf,_,hu⟩ := sqrt_bounds n
  unfold mid
  by_contra! h
  have hh : 2*(Int.sqrt (3*n^2)+1) ≤ 3*n := by omega
  have := mul_self_le_mul_self (by omega : 0 ≤ 2*(Int.sqrt (3*n^2)+1)) hh
  nlinarith [sq_nonneg n]

private lemma identity (n : ℤ) : 4*gap n = 2*mid n - |(mid n)^2-12*n^2+1| := by
  unfold gap mid
  simp only [min_def]
  split_ifs <;> first | (rw [abs_of_nonneg (by nlinarith)]; ring) | (rw [abs_of_nonpos (by nlinarith)]; ring)

private lemma candidate {p q : ℤ} (hq : 0<q) (hp : 3*q≤p)
    (ho : p%2=1) (hn : p^2-12*q^2= -3 ∨ p^2-12*q^2=1) :
    mid q=p ∧ 2*gap q=p-1 := by
  obtain ⟨hf,hl,hu⟩ := sqrt_bounds q
  let f := Int.sqrt (3*q^2)
  have he : mid q=p := by
    unfold mid
    by_contra hc
    have hh : 2*f+1 < p ∨ p < 2*f+1 := by dsimp [f]; omega
    rcases hh with h|h
    · have e : 2*(f+1) ≤ p-1 := by omega
      have := mul_self_le_mul_self (by dsimp [f]; omega : 0 ≤ 2*(f+1)) e
      dsimp [f] at *
      rcases hn with H|H <;> nlinarith
    · have e : p+1 ≤ 2*f := by omega
      have := mul_self_le_mul_self (by omega : 0 ≤ p+1) e
      dsimp [f] at *
      rcases hn with H|H <;> nlinarith
  have idn := identity q
  rw [he] at idn
  rcases hn with h|h <;> rw [h] at idn <;> norm_num at idn <;> exact ⟨he,by omega⟩

private lemma invariants (i : ℕ) : let (q,r) := denPair i
    0<q ∧ 2*q≤r ∧ 6*r≤13*q ∧ q^2+6*q*r-3*r^2=1 ∧
    (3*r-3*q)%2=1 ∧ (3*r+q)%2=1 ∧ (i:ℤ)<q := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨q,r,h⟩ : ∃ q r, denPair i=(q,r) := ⟨_,_,rfl⟩
    rw [h] at ih
    simp only [denPair,h, Nat.cast_succ]
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := ih
    exact ⟨by omega,by omega,by omega,by nlinarith only [h4],by omega,by omega,by omega⟩

private lemma det_cut {n q p P D r : ℤ} (hn : 3≤n) (hq : 0<q) (hqn : q≤n)
    (hp : 3*n≤p) (hP : 3*q≤P) (hD : P^2-12*q^2=D) (hsmall : |D| *n≤7*q)
    (hr : r=q*p-P*n) (hw : q*|p^2-12*n^2+1| ≤ 2*(r+n)) : |r| ≤ 1 := by
  have hnp : 0≤n := by omega
  have hsum : 6*q*n ≤ q*p+P*n := by
    have := mul_le_mul_of_nonneg_left hp hq.le
    have := mul_le_mul_of_nonneg_right hP hnp
    linarith
  have hs : 0 ≤ q*p+P*n := by nlinarith [mul_nonneg hq.le hnp]
  have he : r*(q*p+P*n)=q*q*(p^2-12*n^2+1)-q*q-D*n*n := by
    rw [hr,←hD]; ring
  have hh : |r| *(q*p+P*n) ≤ q*(q*|p^2-12*n^2+1|)+q*q+|D| *n*n := by
    calc |r| *(q*p+P*n) = |r*(q*p+P*n)| := by rw [abs_mul,abs_of_nonneg hs]
         _ = _ := congrArg abs he
         _ ≤ |q*q*(p^2-12*n^2+1)-q*q|+|D*n*n| := abs_sub _ _
         _ ≤ (|q*q*(p^2-12*n^2+1)|+|q*q|)+|D*n*n| := by gcongr; exact abs_sub _ _
         _ = _ := by simp only [abs_mul,abs_of_nonneg hq.le,abs_of_nonneg hnp]; ring
  have H1 := mul_le_mul_of_nonneg_left hsum (abs_nonneg r)
  have H2 := mul_le_mul_of_nonneg_left hw hq.le
  have H3 := mul_le_mul_of_nonneg_right hsmall hnp
  have H4 := mul_le_mul_of_nonneg_left hqn hq.le
  have H5 := mul_le_mul_of_nonneg_left (le_abs_self r) hq.le
  have H : q*(|r| *(6*n-2))≤q*(10*n) := by linarith only [hh,H1,H2,H3,H4,H5]
  have hh' := (mul_le_mul_iff_right₀ hq).mp H
  by_contra! hc
  have := mul_le_mul_of_nonneg_right (show 2≤|r| by omega) (by omega : 0≤6*n-2)
  linarith

/-- A competitor lies on one of three adjacent determinant lines. -/
private lemma coordinates {n q R p P S e : ℤ} (hd : q*S-P*R=e)
    (he : e=1 ∨ e= -1) (cut : |q*p-P*n|≤1) :
    ∃ a b : ℤ, -1≤b ∧ b≤1 ∧ p=a*P+b*S ∧ n=a*q+b*R := by
  let a := e*(S*n-R*p)
  let b := e*(q*p-P*n)
  have ee : e*e=1 := by rcases he with H|H <;> rw [H] <;> decide
  refine ⟨a,b,?_,?_,?_,?_⟩
  · dsimp [b]; rcases he with h|h <;> rw [h] <;> rw [abs_le] at cut <;> omega
  · dsimp [b]; rcases he with h|h <;> rw [h] <;> rw [abs_le] at cut <;> omega
  · dsimp [a,b]; linear_combination -e*p*hd-p*ee
  · dsimp [a,b]; linear_combination -e*n*hd-n*ee

private lemma local_even {q R n a b : ℤ}
    (qpos : 0<q) (ratio : 2*q≤R) (ratio' : 6*R≤13*q)
    (hn : q≤n) (hn' : n<R) (hb : -1≤b ∧ b≤1) (rep : n=a*q+b*R)
    (hw : q*|(-3)*a^2-6*a*b+b^2+1| < 2*(b+n)) : False := by
  have ar : -3≤a ∧ a≤5 := by
    have B : -R ≤ b*R ∧ b*R ≤ R := by
      constructor <;> nlinarith [mul_nonneg (by omega : 0≤b+1) (by omega : 0≤R),mul_nonneg (by omega : 0≤1-b) (by omega : 0≤R)]
    have A : q*(-3) ≤ q*a ∧ q*a ≤ q*5 := by constructor <;> linarith
    exact ⟨(mul_le_mul_iff_right₀ qpos).mp A.1,(mul_le_mul_iff_right₀ qpos).mp A.2⟩
  obtain ⟨l,u⟩ := hb
  obtain ⟨v,w⟩ := ar
  interval_cases b <;> interval_cases a <;> norm_num at rep hw <;> omega

private lemma local_odd {q R n a b : ℤ}
    (qpos : 0<q) (ratio : 6*q≤R) (ratio' : 2*R≤13*q)
    (hn : q≤n) (hn' : n<R) (hb : -1≤b ∧ b≤1) (rep : n=a*q+b*R)
    (par : (a+b)%2=1) (hw : q*|a^2+6*a*b-3*b^2+1| < 2*(-b+n)) : False := by
  have ar : -7≤a ∧ a≤13 := by
    have B : -R ≤ b*R ∧ b*R ≤ R := by
      constructor <;> nlinarith [mul_nonneg (by omega : 0≤b+1) (by omega : 0≤R),mul_nonneg (by omega : 0≤1-b) (by omega : 0≤R)]
    have A : q*(-7) ≤ q*a ∧ q*a ≤ q*13 := by constructor <;> linarith
    exact ⟨(mul_le_mul_iff_right₀ qpos).mp A.1,(mul_le_mul_iff_right₀ qpos).mp A.2⟩
  obtain ⟨l,u⟩ := hb
  obtain ⟨v,w⟩ := ar
  interval_cases b <;> interval_cases a <;> norm_num at rep hw par <;> omega

private lemma interval {q R P S D E F e : ℤ}
    (qpos : 0<q) (base : q=1 → R=2) (pbound : 3*q≤P)
    (cop : q*S-P*R=e) (eps : e=1 ∨ e= -1)
    (pn : P^2-12*q^2=D) (ps : P*S-12*q*R=E) (sn : S^2-12*R^2=F)
    (dp : D= -3 ∨ D=1) (po : P%2=1) (so : S%2=1)
    (small : |D| *R≤7*q)
    (finish : ∀ n a b : ℤ, q≤n → n<R → -1≤b ∧ b≤1 → n=a*q+b*R →
      (a+b)%2=1 → q*|D*a^2+2*E*a*b+F*b^2+1| < 2*(b*e+n) → False) :
    ∀ n : ℤ, q≤n → n<R → gap n*q ≤ gap q*n := by
  intro n hn hR
  by_contra! win
  by_cases ht : n<3
  · have h : n=q := by by_contra! H; have := base (by omega); omega
    subst n; omega
  let p := mid n
  obtain ⟨_,cg⟩ := candidate qpos pbound po (by omega)
  have H := identity n
  change 4*gap n=2*p-|p^2-12*n^2+1| at H
  let z := q*p-P*n
  have win' : q*|p^2-12*n^2+1| < 2*(z+n) := by
    dsimp [z]
    linear_combination 4*win - 2*n*cg + q*H
  have sm : |D| * n≤7*q := by
    exact (mul_le_mul_of_nonneg_left hR.le (abs_nonneg D)).trans small
  have cut := det_cut (by omega) qpos hn (mid_lower n (by omega)) pbound pn sm rfl win'.le
  obtain ⟨a,b,bl,bu,pa,na⟩ := coordinates cop eps cut
  change p=a*P+b*S at pa
  have norm : p^2-12*n^2=D*a^2+2*E*a*b+F*b^2 := by
    rw [pa,na]; linear_combination a^2*pn+2*a*b*ps+b^2*sn
  have parity : (a+b)%2=1 := by
    have h : p%2=1 := by dsimp [p,mid]; omega
    rw [pa,Int.add_emod,Int.mul_emod a,Int.mul_emod b,po,so] at h
    simpa [Int.add_emod] using h
  have ze : z=b*e := by dsimp [z]; rw [pa,na]; linear_combination b*cop
  rw [norm,ze] at win'
  exact finish n a b hn hR ⟨bl,bu⟩ na parity win'

private lemma block_facts (i : ℕ) : let (q,r) := denPair i; let u:=q+6*r
    (∀ n : ℤ, q≤n → n<r → gap n*q≤gap q*n) ∧
    (∀ n : ℤ, r≤n → n<u → gap n*r≤gap r*n) ∧
    gap q*r<gap r*q ∧ gap r*u<gap u*r ∧ 2*gap q=3*r-3*q-1 := by
  obtain ⟨q,r,hd⟩ : ∃ q r, denPair i=(q,r) := ⟨_,_,rfl⟩
  have inv := invariants i
  rw [hd] at inv
  obtain ⟨qpos,ratio,ratio',pell,ao,bo,_⟩ := inv
  rw [hd]
  dsimp only
  let P:=3*r-3*q
  let S:=3*r+q
  let U:=P+6*S
  let u:=q+6*r
  have nP : P^2-12*q^2= -3 := by dsimp [P]; linear_combination -3*pell
  have nS : S^2-12*r^2=1 := by dsimp [S]; linear_combination pell
  have cross : P*S-12*q*r= -3 := by dsimp [P,S]; linear_combination -3*pell
  have eps : q*S-P*r=1 := by dsimp [P,S]; linear_combination pell
  have nu : U^2-12*u^2= -3 := by dsimp [U,u]; linear_combination nP+12*cross+36*nS
  have cross' : S*U-12*r*u=3 := by dsimp [U,u]; linear_combination cross+6*nS
  have eps' : r*U-S*u= -1 := by dsimp [U,u]; linear_combination -eps
  have pu : U%2=1 := by dsimp [U,P,S]; omega
  have pq := (candidate (p:=P) qpos (by dsimp [P]; omega) ao (Or.inl nP)).2
  have sr := (candidate (p:=S) (by omega) (by dsimp [S]; omega) bo (Or.inr nS)).2
  have uu := (candidate (p:=U) (by dsimp [u]; omega) (by dsimp [U,u,P,S]; omega) pu (Or.inl nu)).2
  refine ⟨?_,?_,?_,?_,pq⟩
  · apply interval (P:=P) (S:=S) qpos (by omega) (by dsimp [P]; omega) eps
      (Or.inl rfl) nP cross nS (Or.inl rfl) ao bo (by norm_num; omega)
    intro n a b hn hr hb rep _ h
    apply local_even qpos ratio ratio' hn hr hb rep
    convert h using 1 <;> ring_nf
  · apply interval (P:=S) (S:=U) (by omega) (by omega) (by dsimp [S]; omega) eps'
      (Or.inr rfl) nS cross' nu (Or.inr rfl) bo pu (by norm_num; dsimp [u]; omega)
    intro n a b hn hr hb rep par h
    apply local_odd (by omega) (by dsimp [u]; omega) (by dsimp [u]; omega) hn hr hb rep par
    convert h using 1 <;> ring_nf
  · have h : 2*(gap r*q-gap q*r)=1+r-q := by linear_combination q*sr-r*pq+eps
    omega
  · have h : 2*(gap u*r-gap r*u)= -1+u-r := by linear_combination r*uu-u*sr+eps'
    dsimp [u] at h ⊢
    omega

private lemma lift_record {q r : ℤ} (recq : record q) (qr : q<r)
    (front : ∀ n : ℤ, q≤n → n<r → gap n*q≤gap q*n)
    (raise : gap q*r<gap r*q) : record r := by
  obtain ⟨qp,recq⟩ := recq
  refine ⟨by omega,?_⟩
  intro j hj h
  have f : gap j*q≤gap q*j := by
    by_cases hh : j<q
    · exact (recq j hj hh).le
    · exact front j (by omega) h
  have F := mul_le_mul_of_nonneg_right f (by omega : 0≤r)
  have G := mul_lt_mul_of_pos_right raise hj
  apply (mul_lt_mul_iff_left₀ qp).mp
  linarith only [F,G]

private lemma endpoints (i : ℕ) : record (denPair i).1 ∧ record (denPair i).2 := by
  have gen : ∀ j : ℕ, record (denPair j).1 → record (denPair j).2 ∧ record (denPair (j+1)).1 := by
    intro j recq
    obtain ⟨q,r,hd⟩ : ∃ q r, denPair j=(q,r) := ⟨_,_,rfl⟩
    have inv := invariants j
    have F := block_facts j
    rw [hd] at inv F recq
    obtain ⟨qp,qr,_⟩ := inv
    obtain ⟨f,g,h,k,_⟩ := F
    have recr := lift_record recq (by dsimp; omega) f h
    simpa only [denPair,hd] using And.intro recr (lift_record recr (by omega) g k)
  induction i with
  | zero =>
    have h : record (denPair 0).1 := ⟨by decide,by intro j hj H; change j<1 at H; omega⟩
    exact ⟨h,(gen 0 h).1⟩
  | succ i ih =>
    have h := (gen i ih.1).2
    exact ⟨h,(gen (i+1) h).1⟩

private lemma classify (n : ℤ) : record n ↔ ∃ i : ℕ, n=(denPair i).1 ∨ n=(denPair i).2 := by
  constructor
  · intro H
    have step : ∀ i : ℕ, n<(denPair i).1 → ∃ j : ℕ, n=(denPair j).1 ∨ n=(denPair j).2 := by
      intro i
      induction i with
      | zero =>
        intro L; change n<1 at L; have := H.1; omega
      | succ i ih =>
        obtain ⟨q,r,hd⟩ : ∃ q r, denPair i=(q,r) := ⟨_,_,rfl⟩
        rw [hd] at ih
        simp only [denPair,hd]
        intro hn
        by_cases hq : n<q
        · exact ih hq
        have F := block_facts i
        have inv := invariants i
        rw [hd] at inv F
        obtain ⟨qp,rp,_⟩ := inv
        obtain ⟨f,g,_⟩ := F
        by_cases hr : n<r
        · refine ⟨i,Or.inl ?_⟩
          rw [hd]
          by_contra! ne
          have := H.2 q qp (by dsimp at ne; omega)
          have := f n (by omega) hr
          omega
        · refine ⟨i,Or.inr ?_⟩
          rw [hd]
          by_contra! ne
          have := H.2 r (by omega) (by dsimp at ne; omega)
          have := g n (by omega) hn
          omega
    have inv := invariants n.toNat
    obtain ⟨q,r,hd⟩ : ∃ q r, denPair n.toNat=(q,r) := ⟨_,_,rfl⟩
    rw [hd] at inv
    apply step n.toNat
    rw [hd]
    have := inv.2.2.2.2.2.2
    dsimp; omega
  · rintro ⟨i,h|h⟩ <;> rw [h]
    · exact (endpoints i).1
    · exact (endpoints i).2

private lemma upperBound (n : ℤ) (hn : 0<n) : (gap n:ℝ)/n ≤ Real.sqrt 3 := by
  have sq := sqrt_bounds n
  let f:=Int.sqrt (3*n^2)
  have eg : (3*n^2-f^2)+((f+1)^2-3*n^2)=2*f+1 := by ring
  have g : gap n≤f := by
    change min (3*n^2-f^2) ((f+1)^2-3*n^2)≤f
    omega
  have gf : (gap n:ℝ)≤f := by exact_mod_cast g
  have hsq : (f:ℝ)^2≤3*(n:ℝ)^2 := by exact_mod_cast sq.2.1
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  apply (div_le_iff₀ npos).2
  apply gf.trans
  apply (sq_le_sq₀ (by exact_mod_cast sq.1) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  exact hsq

private lemma limit : IsLUB {x : ℝ | ∃ n : ℤ, 0<n ∧ x=(gap n:ℝ)/n} (Real.sqrt 3) := by
  constructor
  · rintro x ⟨n,hn,rfl⟩
    exact upperBound n hn
  · intro b H
    by_contra! h
    have pos : 0<Real.sqrt 3-b := by linarith
    obtain ⟨i,hi⟩ := exists_nat_gt (1/(Real.sqrt 3-b))
    obtain ⟨q,r,hd⟩ : ∃ q r, denPair i=(q,r) := ⟨_,_,rfl⟩
    have inv := invariants i
    have F := block_facts i
    rw [hd] at inv F
    obtain ⟨qp,rr,_,pell,_,_,iq⟩ := inv
    obtain ⟨_,_,_,_,gapq⟩ := F
    let P:=3*r-3*q
    have sg : 2*gap q=P-1 := gapq
    have hP : P^2-12*q^2= -3 := by dsimp [P]; linear_combination -3*pell
    have ppos : 3≤P := by dsimp [P]; omega
    have hs : 12*q^2≤(P+1)^2 := by nlinarith
    have hs' : 12*(q:ℝ)^2≤((P:ℝ)+1)^2 := by exact_mod_cast hs
    have qp' : (0:ℝ)<q := by exact_mod_cast qp
    have pp' : (3:ℝ)≤P := by exact_mod_cast ppos
    have root : 2*Real.sqrt 3*q≤(P:ℝ)+1 := by
      apply (sq_le_sq₀ (by positivity) (by linarith)).mp
      rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
      nlinarith only [hs']
    have gq : (gap q:ℝ)/q≤b := H ⟨q,qp,rfl⟩
    have gq' := (div_le_iff₀ qp').1 gq
    have gs : 2*(gap q:ℝ)=(P:ℝ)-1 := by exact_mod_cast sg
    have big : 1/(Real.sqrt 3-b)<(q:ℝ) := hi.trans (by exact_mod_cast iq)
    have := (div_lt_iff₀ pos).1 big
    linarith


private lemma partials : ∀ i : ℕ, ⌊complete (2*i+1)⌋=2 ∧ ⌊complete (2*i+2)⌋=6 := by
  let x:=Real.sqrt 12
  have xs : x^2=12 := Real.sq_sqrt (by norm_num)
  have xp : 0≤x := Real.sqrt_nonneg _
  have lo : 3<x := by nlinarith
  have hi : x<4 := by nlinarith
  have f0 : ⌊x⌋=3 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith,by norm_num; linarith⟩
  have f1 : ⌊(x+3)/3⌋=2 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith,by norm_num; linarith⟩
  have f2 : ⌊x+3⌋=6 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith,by norm_num; linarith⟩
  have step1 : 1/Int.fract x=(x+3)/3 := by
    rw [Int.fract,f0]
    apply (div_eq_iff (by norm_num; linarith)).2
    push_cast; nlinarith
  have step2 : 1/Int.fract ((x+3)/3)=x+3 := by
    rw [Int.fract,f1]
    apply (div_eq_iff (by norm_num; linarith)).2
    push_cast; nlinarith
  have step3 : 1/Int.fract (x+3)=(x+3)/3 := by
    rw [Int.fract,f2,show x+3-(6:ℤ)=x-3 by push_cast; ring]
    simpa [Int.fract,f0] using step1
  have period : ∀ i : ℕ, complete (2*i+1)=(x+3)/3 ∧ complete (2*i+2)=x+3 := by
    intro i
    induction i with
    | zero =>
      have h : complete 1=(x+3)/3 := step1
      exact ⟨h,by change 1/Int.fract (complete 1)=_; rw [h,step2]⟩
    | succ i ih =>
      have h : complete (2*(i+1)+1)=(x+3)/3 := by
        rw [show 2*(i+1)+1=(2*i+2)+1 by omega,complete,ih.2,step3]
      exact ⟨h,by change 1/Int.fract (complete (2*(i+1)+1))=_; rw [h,step2]⟩
  intro i
  rw [(period i).1,(period i).2]
  exact ⟨f1,f2⟩

private lemma continued (i : ℕ) : (cfDen (2*i),cfDen (2*i+1))=denPair i := by
  induction i with
  | zero =>
    change ((1:ℤ),⌊complete 1⌋)=(1,2)
    rw [(partials 0).1]
  | succ i ih =>
    rw [show 2*(i+1)=2*i+2 by omega]
    have u : cfDen (2*i+2)= 6*cfDen (2*i+1)+cfDen (2*i) := by rw [cfDen,(partials i).2]
    have v : cfDen (2*i+2+1)=2*cfDen (2*i+2)+cfDen (2*i+1) := by
      change ⌊complete ((2*i+1)+2)⌋ * cfDen (2*i+2)+cfDen (2*i+1)=_
      rw [show (2*i+1)+2=2*(i+1)+1 by omega,(partials (i+1)).1]
    rw [v,u,denPair,←ih]; congr 1 <;> ring

theorem result : Statement := by
  refine ⟨?_,limit⟩
  intro n
  rw [classify]
  constructor
  · rintro ⟨i,h|h⟩
    · exact ⟨2*i,by simpa only [← continued i] using h⟩
    · exact ⟨2*i+1,by simpa only [← continued i] using h⟩
  · rintro ⟨i,h⟩
    refine ⟨i/2,?_⟩
    rw [← continued]
    by_cases he : i%2=0
    · exact Or.inl (by dsimp; rwa [show 2*(i/2)=i by omega])
    · exact Or.inr (by dsimp; rwa [show 2*(i/2)+1=i by omega])

end OMA.S_oeis_a041017
theorem OMA.solution : type_of% @OMA.S_oeis_a041017.main := OMA.S_oeis_a041017.result
