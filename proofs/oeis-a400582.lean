import OMAStatements.S_oeis_a400582
open scoped BigOperators
open OMA.S_oeis_a400582 (D a RCInvariant Avoids2413 IsIntervalWindow RCSimple)
namespace A400582Proof
open scoped Classical
open Finset
open PowerSeries (coeff constantCoeff coeff_C coeff_C_mul coeff_X coeff_X_pow coeff_map coeff_mk coeff_mul coeff_one coeff_succ_X_mul coeff_zero_X_mul coeff_zero_eq_constantCoeff constantCoeff_C constantCoeff_X constantCoeff_mk isUnit_iff_constantCoeff map_X)
open Polynomial (aeval aeval_C aeval_X aeval_monomial derivative derivative_mul eval eval_X eval_finsetSum eval_pow induction_on')
abbrev PS := PowerSeries
abbrev PQ := Polynomial ℚ
noncomputable abbrev PX : PQ := Polynomial.X
noncomputable abbrev PC : ℚ →+* PQ := Polynomial.C
noncomputable abbrev SX {R : Type*} [Semiring R] : PowerSeries R := PowerSeries.X
noncomputable abbrev SC {R : Type*} [Semiring R] : R →+* PowerSeries R := PowerSeries.C
abbrev Pm := Equiv.Perm
abbrev FI {α β : Sort*} := @Function.Injective α β
abbrev AD (n : ℕ) := Finset.HasAntidiagonal.antidiagonal n
lemma mf {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α} : a ∈ s.filter p ↔ a ∈ s ∧ p a := mem_filter
lemma mu {α : Type*} [Fintype α] (a : α) : a ∈ (univ : Finset α) := mem_univ a
lemma ta (p : Prop) : (True ∧ p) = p := true_and p
lemma fe {n : ℕ} {a b : Fin n} (h : a.val = b.val) : a = b := Fin.ext h
lemma mr {n m : ℕ} : n ∈ range m ↔ n < m := mem_range
lemma ms {α : Type*} {β : α → Type*} {s : Finset α} {t : ∀ a, Finset (β a)} {p : Σ a, β a} : p ∈ s.sigma t ↔ p.1 ∈ s ∧ p.2 ∈ t p.1 := mem_sigma
lemma cz {R : Type*} [Semiring R] : ⇑(coeff (R := R) 0) = ⇑(constantCoeff (R := R)) := coeff_zero_eq_constantCoeff
lemma cg {α β : Type*} [AddCommMonoid β] {s t : Finset α} {f g : α → β} (h : s = t) (hfg : ∀ x ∈ t, f x = g x) : ∑ x ∈ s, f x = ∑ x ∈ t, g x := sum_congr h hfg
lemma sz {α β : Type*} [AddCommMonoid β] {s : Finset α} {f : α → β} (h : ∀ x ∈ s, f x = 0) : ∑ x ∈ s, f x = 0 := sum_eq_zero h
lemma a5 {n:ℕ} {p:ℕ × ℕ} :
    p ∈ AD n ↔ p.1+p.2=n :=
  Finset.HasAntidiagonal.mem_antidiagonal
noncomputable def bj (Y:PS ℚ) :
    PS (PQ) →+* PS ℚ where
  toFun F:=PowerSeries.mk fun n =>
    ∑ k ∈ range (n+1),
      coeff (n - k) (aeval Y (coeff k F))
  map_one':=by
    ext n;simp only [coeff_mk,coeff_one];by_cases hn:n=0
    · subst hn;simp
    · rw [if_neg hn]
      refine sz fun k _ => ?_
      by_cases h0:k=0
      · subst h0;simp [hn]
      · simp [h0]
  map_mul' F G:=by
    ext n;simp only [coeff_mk,coeff_mul]
    have h3 :
        ∑ k ∈ range (n+1),
          coeff (n - k)
            (aeval Y (∑ p ∈ AD k,
              coeff p.1 F*coeff p.2 G)) =
        ∑ k ∈ range (n+1),∑ p ∈ AD k,
          ∑ q ∈ AD (n - k),
            coeff q.1 (aeval Y (coeff p.1 F)) *
            coeff q.2 (aeval Y (coeff p.2 G)):=by
      refine cg rfl fun k _ => ?_
      rw [map_sum,map_sum];refine cg rfl fun p _ => ?_
      rw [map_mul,coeff_mul]
    rw [h3]
    have h4 :
        ∑ p ∈ AD n,
          (∑ i ∈ range (p.1+1),
            coeff (p.1 - i) (aeval Y (coeff i F))) *
          (∑ j ∈ range (p.2+1),
            coeff (p.2 - j) (aeval Y (coeff j G))) =
        ∑ p ∈ AD n,
          ∑ i ∈ range (p.1+1),∑ j ∈ range (p.2+1),
            coeff (p.1 - i) (aeval Y (coeff i F)) *
            coeff (p.2 - j) (aeval Y (coeff j G)):=by
      refine cg rfl fun p _ => ?_
      rw [sum_mul];refine cg rfl fun i _ => ?_
      rw [mul_sum]
    rw [h4];rw [sum_sigma',sum_sigma',sum_sigma',sum_sigma']
    refine sum_bij
      (fun x _ => ⟨⟨(x.1.2.1+x.2.1,x.1.2.2+x.2.2),x.1.2.1⟩,x.1.2.2⟩)
      ?_ ?_ ?_ ?_
    · intro x hx
      simp only [ms,mr,a5] at hx ⊢;rcases hx with ⟨⟨hk,hp⟩,hq⟩;exact ⟨⟨by omega,by omega⟩,by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [ms,mr,a5] at hx₁ hx₂;rcases x₁ with ⟨⟨k₁,⟨i₁,j₁⟩⟩,⟨a₁,b₁⟩⟩;rcases x₂ with ⟨⟨k₂,⟨i₂,j₂⟩⟩,⟨a₂,b₂⟩⟩;simp only [Sigma.mk.inj_iff,Prod.mk.injEq,heq_eq_eq] at heq hx₁ hx₂;rcases heq with ⟨⟨⟨h1,h2⟩,rfl⟩,rfl⟩;have ha:a₁=a₂:=by omega
      have hb:b₁=b₂:=by omega
      have hk:k₁=k₂:=by omega
      subst ha;subst hb;subst hk;rfl
    · intro y hy
      simp only [ms,mr,a5] at hy;rcases y with ⟨⟨⟨u,v⟩,i⟩,j⟩;simp only at hy;rcases hy with ⟨⟨huv,hi⟩,hj⟩;refine ⟨⟨⟨i+j,(i,j)⟩,(u - i,v - j)⟩,?_,?_⟩
      · simp only [ms,mr,a5]
        exact ⟨⟨by omega,trivial⟩,by omega⟩
      · simp only [Sigma.mk.inj_iff,Prod.mk.injEq,heq_eq_eq]
        exact ⟨⟨⟨by omega,by omega⟩,trivial⟩,trivial⟩
    · intro x _
      simp only [add_tsub_cancel_left]
  map_zero':=by
    ext n;simp
  map_add' F G:=by
    ext n;simp only [coeff_mk,map_add,sum_add_distrib]
lemma i7 (Y:PS ℚ) : bj Y SX=SX:=by
  ext n
  simp only [bj,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,coeff_mk,
    coeff_X]
  by_cases hn:n=1
  · subst hn
    simp [sum_range_succ]
  · rw [if_neg hn]
    refine sz fun k hk => ?_
    by_cases h0:k=1
    · subst h0
      have h1:n - 1 ≠ 0:=by
        rw [mr] at hk;omega
      simp [h1]
    · simp [h0]
lemma mv (Y:PS ℚ) (p:PQ) :
    bj Y (SC p)=aeval Y p:=by
  ext n
  simp only [bj,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,coeff_mk,
    coeff_C]
  rw [sum_eq_single 0]
  · simp
  · intro k _ hk;simp [hk]
  · intro h;simp at h
lemma lw (Y:PS ℚ) (f:PS ℚ) :
    bj Y (PowerSeries.map PC f)=f:=by
  ext n
  simp only [bj,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,coeff_mk,
    coeff_map,aeval_C,Algebra.algebraMap_eq_smul_one]
  rw [sum_eq_single n]
  · simp
  · intro k hk hkn
    rw [mr] at hk;have h0:n - k ≠ 0:=by omega
    simp [coeff_one,h0]
  · intro h;simp at h
noncomputable def ce (F:PS (PQ)) : PS (PQ) :=
  PowerSeries.mk fun n=>derivative (coeff n F)
lemma m6 (F G : PS (PQ)) :
    ce (F+G)=ce F+ce G:=by
  ext n;simp [ce]
lemma mc (F G : PS (PQ)) :
    ce (F - G)=ce F - ce G:=by
  ext n;simp [ce]
lemma m9 (F G : PS (PQ)) :
    ce (F*G)=ce F*G+F*ce G:=by
  ext n
  simp only [ce,coeff_mk,coeff_mul,map_add,map_sum,
    derivative_mul,sum_add_distrib]
lemma mm (p:PQ) :
    ce (SC p)=SC (derivative p):=by
  ext n;by_cases hn:n=0
  · subst hn;simp [ce]
  · simp only [ce,coeff_mk,coeff_C,if_neg hn,map_zero]
lemma mn : ce (SX:PS (PQ))=0:=by
  ext n;by_cases hn:n=1
  · subst hn;simp [ce]
  · simp only [ce,coeff_mk,coeff_X,if_neg hn,map_zero]
lemma lu (f:PS ℚ) :
    ce (PowerSeries.map PC f)=0:=by
  ext n;simp [ce,coeff_map]
noncomputable def b6 (f:PS ℚ) : PS ℚ :=
  PowerSeries.mk fun n=>((n+1 : ℕ) : ℚ)*coeff (n+1) f
lemma ib (f:PS ℚ) (n:ℕ) :
    coeff n (b6 f)=((n+1 : ℕ) : ℚ)*coeff (n+1) f:=by
  simp [b6]
lemma me (f g : PS ℚ) : b6 (f+g)=b6 f+b6 g:=by
  ext n;simp [b6,mul_add]
lemma lz (c:ℚ) (f:PS ℚ) : b6 (c • f)=c • b6 f:=by
  ext n;simp [b6];ring
lemma l3 : b6 (1:PS ℚ)=0:=by
  ext n;simp [b6,coeff_one]
lemma ks : b6 (SX:PS ℚ)=1:=by
  ext n;by_cases hn:n=0
  · subst hn;simp [b6]
  · simp [b6,coeff_X,coeff_one,hn]
lemma h7 (f g : PS ℚ) : b6 (f*g)=b6 f*g+f*b6 g:=by
  ext n;simp only [b6,coeff_mk,map_add,coeff_mul];rw [mul_sum]
  have h1 :
      ∑ p ∈ AD (n+1),
        ((n+1 : ℕ) : ℚ)*(coeff p.1 f*coeff p.2 g) =
      (∑ p ∈ AD (n+1),
        ((p.1 : ℕ) : ℚ)*coeff p.1 f*coeff p.2 g) +
      (∑ p ∈ AD (n+1),
        coeff p.1 f*(((p.2 : ℕ) : ℚ)*coeff p.2 g)):=by
    rw [← sum_add_distrib];refine cg rfl fun p hp => ?_
    rw [a5] at hp
    have h3:((n+1 : ℕ) : ℚ)=(p.1 : ℚ)+(p.2 : ℚ):=by
      exact_mod_cast hp.symm
    rw [h3];ring
  rw [h1];congr 1
  · refine sum_bij_ne_zero (fun p _ _ => (p.1 - 1,p.2)) ?_ ?_ ?_ ?_
    · intro p hp hne
      rw [a5] at hp ⊢;have h4:p.1 ≠ 0:=by intro h0;simp [h0] at hne
      omega
    · intro p₁ hp₁ hne₁ p₂ hp₂ hne₂ heq
      rw [a5] at hp₁ hp₂;have h5:p₁.1 ≠ 0:=by intro h0;simp [h0] at hne₁
      have h6:p₂.1 ≠ 0:=by intro h0;simp [h0] at hne₂
      simp only [Prod.mk.injEq] at heq;ext <;> omega
    · intro q hq hne
      rw [a5] at hq;refine ⟨(q.1+1,q.2),?_,?_,?_⟩
      · rw [a5];omega
      · intro h0;exact hne (by simpa using h0)
      · simp
    · intro p _ hne
      have h4:p.1 ≠ 0:=by intro h0;simp [h0] at hne
      have : p.1 - 1+1=p.1:=by omega
      simp [this]
  · refine sum_bij_ne_zero (fun p _ _ => (p.1,p.2 - 1)) ?_ ?_ ?_ ?_
    · intro p hp hne
      rw [a5] at hp ⊢;have ha:p.2 ≠ 0:=by intro h0;simp [h0] at hne
      omega
    · intro p₁ hp₁ hne₁ p₂ hp₂ hne₂ heq
      rw [a5] at hp₁ hp₂;have h5:p₁.2 ≠ 0:=by intro h0;simp [h0] at hne₁
      have h6:p₂.2 ≠ 0:=by intro h0;simp [h0] at hne₂
      simp only [Prod.mk.injEq] at heq;ext <;> omega
    · intro q hq hne
      rw [a5] at hq;refine ⟨(q.1,q.2+1),?_,?_,?_⟩
      · rw [a5];omega
      · intro h0;exact hne (by simpa using h0)
      · simp
    · intro p _ hne
      have ha:p.2 ≠ 0:=by intro h0;simp [h0] at hne
      have : p.2 - 1+1=p.2:=by omega
      simp [this]
lemma kw (f:PS ℚ) (k:ℕ) :
    b6 (f ^ k)=(k:ℚ) • (f ^ (k - 1)*b6 f):=by
  induction k with
  | zero=>simp [l3]
  | succ k ih =>
    rw [pow_succ,h7,ih];cases k with
    | zero=>simp
    | succ k =>
      have h1:(k+1 : ℕ) - 1=k:=rfl;have h2:(k+2 : ℕ) - 1=k+1:=rfl;rw [h1,h2]
      have h3:(((k+1 : ℕ) : ℚ) • (f ^ k*b6 f))*f =
          ((k+1 : ℕ) : ℚ) • (f ^ (k+1)*b6 f):=by
        rw [smul_mul_assoc];congr 1;ring
      rw [h3];ext n;simp only [map_add,map_smul,smul_eq_mul,Nat.cast_add,Nat.cast_one];ring
noncomputable def bd (a:ℕ → ℚ) (G:PS ℚ) : PS ℚ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ range (n+1),a k*coeff n (G ^ k)
lemma el {G:PS ℚ} (h1:constantCoeff G=0)
    {k n : ℕ} (h2:n < k) : coeff n (G ^ k)=0:=by
  induction k generalizing n with
  | zero=>omega
  | succ k ih =>
    rw [pow_succ,coeff_mul];refine sz fun p hp => ?_
    rw [a5] at hp;by_cases h0:p.2=0
    · rw [h0,cz,h1,mul_zero]
    · have : p.1 < k:=by omega
      rw [ih this,zero_mul]
lemma l9 {G:PS ℚ} (h0:constantCoeff G=0) (n:ℕ) :
    coeff n (G ^ n)=(coeff 1 G) ^ n:=by
  induction n with
  | zero=>simp
  | succ n ih =>
    rw [pow_succ,pow_succ,coeff_mul];rw [sum_eq_single (n,1)]
    · rw [ih]
    · intro p hp hne
      rw [a5] at hp;by_cases h1:p.2=0
      · rw [h1,cz,h0,mul_zero]
      · have h2:p.1 < n:=by
          by_contra h;have : p.1=n ∧ p.2=1:=by omega
          exact hne (Prod.ext this.1 this.2)
        rw [el h0 h2,zero_mul]
    · intro h;exfalso;apply h;rw [a5]
lemma fg {a:ℕ → ℚ} {G:PS ℚ}
    (h0:constantCoeff G=0) (n M : ℕ) (h1:n ≤ M) :
    coeff n (bd a G) =
      ∑ k ∈ range (M+1),a k*coeff n (G ^ k):=by
  simp only [bd,coeff_mk];refine sum_subset (range_mono (Nat.succ_le_succ h1)) ?_
  intro k _ hk;rw [mr] at hk;rw [el h0 (by omega),mul_zero]
lemma j7 (a b : ℕ → ℚ) (G:PS ℚ) :
    bd (fun k=>a k+b k) G=bd a G+bd b G:=by
  ext n;simp [bd,add_mul,sum_add_distrib]
lemma g6 (a b : ℕ → ℚ) {G:PS ℚ} (h0:constantCoeff G=0) :
    bd (fun n=>∑ p ∈ AD n,a p.1*b p.2) G =
      bd a G*bd b G:=by
  ext n;rw [bd,coeff_mk];simp only [coeff_mul]
  have hR :
      ∑ p ∈ AD n,
        coeff p.1 (bd a G)*coeff p.2 (bd b G) =
      ∑ p ∈ AD n,
        (∑ i ∈ range (n+1),a i*coeff p.1 (G ^ i)) *
        (∑ j ∈ range (n+1),b j*coeff p.2 (G ^ j)):=by
    refine cg rfl fun p hp => ?_
    rw [a5] at hp;rw [fg h0 p.1 n (by omega),fg h0 p.2 n (by omega)]
  rw [hR]
  trans (∑ i ∈ range (n+1),∑ j ∈ range (n+1),
      (a i*b j)*coeff n (G ^ (i+j)))
  · have h1 :
        ∑ k ∈ range (n+1),
          (∑ p ∈ AD k,a p.1*b p.2) *
            coeff n (G ^ k) =
        ∑ k ∈ range (n+1),∑ p ∈ AD k,
          (a p.1*b p.2)*coeff n (G ^ (p.1+p.2)):=by
      refine cg rfl fun k _ => ?_
      rw [sum_mul];refine cg rfl fun p hp => ?_
      rw [a5] at hp;rw [hp]
    rw [h1,sum_sigma',← sum_product'];refine sum_bij_ne_zero (fun x _ _ => (x.2.1,x.2.2)) ?_ ?_ ?_ ?_
    · intro x hx _
      simp only [ms,mr,a5] at hx;simp only [mem_product,mr];omega
    · intro x₁ hx₁ _ x₂ hx₂ _ heq
      simp only [ms,mr,a5] at hx₁ hx₂;simp only [Prod.mk.injEq] at heq;rcases x₁ with ⟨k₁,⟨i₁,j₁⟩⟩;rcases x₂ with ⟨k₂,⟨i₂,j₂⟩⟩;simp only at heq hx₁ hx₂;have : k₁=k₂:=by omega
      subst this;rcases heq with ⟨rfl,rfl⟩;rfl
    · intro p hp hne
      simp only [mem_product,mr] at hp
      have h4:p.1+p.2 ≤ n:=by
        by_contra hgt;apply hne;rw [el h0 (by omega),mul_zero]
      refine ⟨⟨p.1+p.2,p⟩,?_,hne,rfl⟩
      simp only [ms,mr,a5];exact ⟨by omega,trivial⟩
    · intro _ _ _;rfl
  · have h2 :
        ∑ i ∈ range (n+1),∑ j ∈ range (n+1),
          (a i*b j)*coeff n (G ^ (i+j)) =
        ∑ i ∈ range (n+1),∑ j ∈ range (n+1),
          ∑ p ∈ AD n,
            (a i*coeff p.1 (G ^ i))*(b j*coeff p.2 (G ^ j)):=by
      refine cg rfl fun i _ => cg rfl fun j _ => ?_
      rw [pow_add,coeff_mul,mul_sum];refine cg rfl fun p _ => by ring
    rw [h2];rw [sum_comm]
    have h3 :
        ∑ j ∈ range (n+1),∑ i ∈ range (n+1),
          ∑ p ∈ AD n,
            (a i*coeff p.1 (G ^ i))*(b j*coeff p.2 (G ^ j)) =
        ∑ p ∈ AD n,
          ∑ i ∈ range (n+1),∑ j ∈ range (n+1),
            (a i*coeff p.1 (G ^ i))*(b j*coeff p.2 (G ^ j)):=by
      trans (∑ j ∈ range (n+1),∑ p ∈ AD n,
        ∑ i ∈ range (n+1),
          (a i*coeff p.1 (G ^ i))*(b j*coeff p.2 (G ^ j)))
      · refine cg rfl fun _ _ => sum_comm
      · rw [sum_comm]
        refine cg rfl fun _ _ => sum_comm
    rw [h3];refine cg rfl fun p _ => ?_
    rw [sum_mul];refine cg rfl fun i _ => ?_
    rw [mul_sum]
lemma kq {a b : ℕ → ℚ} {G:PS ℚ}
    (h3:constantCoeff G=0) (h4:coeff 1 G ≠ 0)
    (h5:bd a G=bd b G) : ∀ n,a n=b n:=by
  intro n;induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1:=congrArg (coeff n) h5;simp only [bd,coeff_mk,sum_range_succ] at h1
    have h2 :
        ∑ k ∈ range n,a k*coeff n (G ^ k) =
        ∑ k ∈ range n,b k*coeff n (G ^ k):=by
      refine cg rfl fun k hk => ?_
      rw [mr] at hk;rw [ih k hk]
    rw [h2] at h1
    have h0:a n*coeff n (G ^ n)=b n*coeff n (G ^ n) :=
      add_left_cancel h1
    rw [l9 h3 n] at h0;exact mul_right_cancel₀ (pow_ne_zero n h4) h0
lemma l4 {u v : PS ℚ} (h6:u*v=1) {m:ℕ} (hm:1 ≤ m) :
    coeff m (v ^ (m+1)*b6 (SX*u))=0:=by
  have ha:b6 u*v+u*b6 v=0:=by
    rw [← h7,h6,l3]
  have hb:b6 (v ^ m)=(m:ℚ) • (v ^ (m - 1)*b6 v):=kw v m
  have hd:(m:ℚ) • (v ^ (m+1)*b6 (SX*u)) =
      (m:ℚ) • (v ^ m) - SX*b6 (v ^ m):=by
    rw [h7,ks,one_mul,hb]
    have h1:v ^ (m+1)*u=v ^ m:=by
      rw [pow_succ,mul_assoc,mul_comm v u,h6,mul_one]
    have h2:v ^ (m+1)*b6 u = -(v ^ (m - 1)*b6 v):=by
      have he:m+1=(m - 1)+2:=by omega
      have hf:v*v * b6 u = -b6 v:=by
        have hc:v*(b6 u*v+u*b6 v)=0:=by rw [ha,mul_zero]
        have h0:v*v * b6 u+(u*v)*b6 v=0:=by
          calc v*v * b6 u+(u*v)*b6 v
              = v*(b6 u*v+u*b6 v):=by ring
            _ = 0:=hc
        rw [h6,one_mul] at h0;exact eq_neg_of_add_eq_zero_left h0
      rw [he,pow_add,pow_two,mul_assoc,hf];ring
    have h3:v ^ (m+1)*(u+SX*b6 u) =
        v ^ m - SX*(v ^ (m - 1)*b6 v):=by
      rw [mul_add,h1,show v ^ (m+1)*(SX*b6 u) =
        SX*(v ^ (m+1)*b6 u) by ring,h2]
      ring
    rw [h3,mul_smul_comm,smul_sub]
  have h4:=congrArg (coeff m) hd;simp only [map_smul,smul_eq_mul,map_sub] at h4;have h5:(m:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr (by omega)
  have hX:coeff m (SX*b6 (v ^ m)) =
      (m:ℚ)*coeff m (v ^ m):=by
    cases m with
    | zero=>omega
    | succ k =>
      rw [coeff_succ_X_mul,ib]
  rw [hX,sub_self] at h4;exact (mul_eq_zero.mp h4).resolve_left h5
def dp : ℕ → ℕ
  | 0=>1
  | n+1 =>
    (∑ i : Fin (n+1),dp i.1*dp (n - i.1)) +
    (match n with
      | 0=>0
      | m+1 =>
        ∑ i : Fin (m+1),∑ j : Fin (m+1 - i.1),
          dp i.1*dp j.1*dp (m - i.1 - j.1))
lemma mj : dp 0=1:=by simp [dp]
lemma mh (n:ℕ) :
    dp (n+1) =
      (∑ i ∈ range (n+1),dp i*dp (n - i)) +
      (if n=0 then 0 else
        ∑ i ∈ range n,∑ j ∈ range (n - i),
          dp i*dp j*dp (n - 1 - i - j)):=by
  conv_lhs=>unfold dp
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun i=>dp i*dp (n - i))]
  · cases n with
    | zero=>simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel]
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        ∑ j : Fin (m+1 - i),dp i*dp j.1*dp (m - i - j.1))]
      refine cg rfl fun i _ => ?_
      rw [Fin.sum_univ_eq_sum_range (fun j=>dp i*dp j*dp (m - i - j))]
noncomputable def bf : PS ℚ :=
  PowerSeries.mk fun n=>match n with
    | 0=>0
    | k+1=>(dp k : ℚ)
lemma ky : constantCoeff bf=0:=by
  simp [bf]
lemma d0 (k:ℕ) : coeff (k+1) bf=(dp k : ℚ):=by
  simp [bf]
lemma m4 : bf=SX+bf ^ 2+bf ^ 3:=by
  ext n;cases n with
  | zero =>
    simp [bf,pow_two,pow_three]
  | succ k =>
    cases k with
    | zero =>
      simp [bf,mj,pow_two,pow_three,coeff_mul,coeff_X,
        Finset.Nat.antidiagonal_succ]
    | succ m =>
      simp only [map_add,d0,coeff_X];rw [if_neg (by omega),zero_add,mh]
      push_cast
      congr 1
      · symm
        rw [pow_two,coeff_mul];refine sum_bij_ne_zero (fun p _ _ => p.1 - 1) ?_ ?_ ?_ ?_
        · intro p hp hne
          rw [a5] at hp;rw [mr];have h4:p.1 ≠ 0:=by intro h0;simp [h0,bf] at hne
          have h6:p.2 ≠ 0:=by intro h0;simp [h0,bf] at hne
          omega
        · intro p₁ hp₁ hne₁ p₂ hp₂ hne₂ heq
          rw [a5] at hp₁ hp₂;have h1:p₁.1 ≠ 0:=by intro h0;simp [h0,bf] at hne₁
          have h2:p₂.1 ≠ 0:=by intro h0;simp [h0,bf] at hne₂
          ext <;> omega
        · intro i hi hne
          rw [mr] at hi;refine ⟨(i+1,m - i+1),?_,?_,by simp⟩
          · rw [a5];omega
          · intro h0;apply hne;simpa [d0] using h0
        · intro p hp hne
          rw [a5] at hp;have h4:p.1 ≠ 0:=by intro h0;simp [h0,bf] at hne
          have h6:p.2 ≠ 0:=by intro h0;simp [h0,bf] at hne
          have h1:p.1=(p.1 - 1)+1:=by omega
          have h2:p.2=(m - (p.1 - 1))+1:=by omega
          conv_lhs=>rw [h1,h2]
          simp [d0]
      · symm
        rw [pow_three,coeff_mul];by_cases hm:m=0
        · subst hm
          rw [if_pos rfl];refine sz fun p hp => ?_
          rw [a5] at hp;by_cases h4:p.1=0
          · simp [h4,bf]
          · have h6:p.2 ≤ 1:=by omega
            have h5:coeff p.2 (bf*bf)=0:=by
              rw [coeff_mul];refine sz fun q hq => ?_
              rw [a5] at hq;have : q.1=0 ∨ q.2=0:=by omega
              rcases this with h | h <;> simp [h,bf]
            rw [h5,mul_zero]
        · rw [if_neg hm]
          have h3 :
              ∑ p ∈ AD (m+2),
                coeff p.1 bf*coeff p.2 (bf*bf) =
              ∑ p ∈ AD (m+2),
                ∑ q ∈ AD p.2,
                  coeff p.1 bf*coeff q.1 bf *
                  coeff q.2 bf:=by
            refine cg rfl fun p _ => ?_
            rw [coeff_mul,mul_sum];refine cg rfl fun q _ => by ring
          rw [h3,sum_sigma',sum_sigma'];refine sum_bij_ne_zero (fun x _ _ => ⟨x.1.1 - 1,x.2.1 - 1⟩) ?_ ?_ ?_ ?_
          · intro x hx hne
            simp only [ms,a5] at hx;have h1:x.1.1 ≠ 0:=by intro h0;simp [h0,bf] at hne
            have h2:x.2.1 ≠ 0:=by intro h0;simp [h0,bf] at hne
            have he:x.2.2 ≠ 0:=by intro h0;simp [h0,bf] at hne
            simp only [ms,mr];omega
          · intro x₁ hx₁ hne₁ x₂ hx₂ hne₂ heq
            simp only [ms,a5] at hx₁ hx₂;have hf:x₁.1.1 ≠ 0:=by intro h0;simp [h0,bf] at hne₁
            have hg:x₁.2.1 ≠ 0:=by intro h0;simp [h0,bf] at hne₁
            have hh:x₂.1.1 ≠ 0:=by intro h0;simp [h0,bf] at hne₂
            have hj:x₂.2.1 ≠ 0:=by intro h0;simp [h0,bf] at hne₂
            simp only [Sigma.mk.inj_iff,heq_eq_eq] at heq;rcases x₁ with ⟨⟨a₁,d₁⟩,⟨b₁,c₁⟩⟩;rcases x₂ with ⟨⟨a₂,d₂⟩,⟨b₂,c₂⟩⟩;simp only at hx₁ hx₂ heq hf hg hh hj;have ha:a₁=a₂:=by omega
            have hb:b₁=b₂:=by omega
            have hd:d₁=d₂:=by omega
            have hc:c₁=c₂:=by omega
            subst ha;subst hb;subst hd;subst hc;rfl
          · intro y hy hne
            simp only [ms,mr] at hy
            refine ⟨⟨(y.1+1,(y.2+1)+((m - 1 - y.1 - y.2)+1)),
              (y.2+1,(m - 1 - y.1 - y.2)+1)⟩,?_,?_,?_⟩
            · simp only [ms,a5]
              exact ⟨by omega,trivial⟩
            · intro h0;exact hne (by simpa [d0] using h0)
            · simp
          · intro x hx hne
            simp only [ms,a5] at hx;have h1:x.1.1 ≠ 0:=by intro h0;simp [h0,bf] at hne
            have h2:x.2.1 ≠ 0:=by intro h0;simp [h0,bf] at hne
            have he:x.2.2 ≠ 0:=by intro h0;simp [h0,bf] at hne
            have e1:x.1.1=(x.1.1 - 1)+1:=by omega
            have e2:x.2.1=(x.2.1 - 1)+1:=by omega
            have e3:x.2.2=(m - 1 - (x.1.1 - 1) - (x.2.1 - 1))+1:=by omega
            conv_lhs=>rw [e1,e2,e3]
            simp [d0]
noncomputable def cq : PS ℚ :=
  PowerSeries.mk fun k=>(Nat.fib (k+1) : ℚ)
lemma k4 :
    (1 - SX - SX ^ 2 : PS ℚ)*cq=1:=by
  ext n;rw [sub_mul,sub_mul,one_mul,map_sub,map_sub];cases n with
  | zero =>
    simp [cq,coeff_one,pow_two]
  | succ k =>
    cases k with
    | zero =>
      simp [cq,coeff_one,pow_two,coeff_mul,
        Finset.Nat.antidiagonal_succ]
    | succ m =>
      have h0:coeff (m+2) (SX ^ 2*cq) =
          coeff m cq:=by
        rw [pow_two,mul_assoc,coeff_succ_X_mul,coeff_succ_X_mul]
      rw [coeff_succ_X_mul,h0,coeff_one,if_neg (by omega)];simp only [cq,coeff_mk,Nat.fib_add_two]
      push_cast;ring
lemma kx (n:ℕ) :
    coeff n (cq ^ (n+1)) =
      ∑ m ∈ range (n+1),
        ((Nat.choose (n+m) n*Nat.choose m (n - m) : ℕ) : ℚ):=by
  let G:PS ℚ:=SX+SX ^ 2;have hb:constantCoeff G=0:=by simp [G,pow_two]
  have h4:(1 - G)*bd (fun _ => 1) G=1:=by
    have h1:bd (fun k=>if k=0 then (1:ℚ) else if k=1 then -1 else 0) G=1 - G:=by
      ext k;simp only [bd,coeff_mk,map_sub];cases k with
      | zero=>simp [G]
      | succ m =>
        rw [← add_sum_erase _ _ (mr.mpr (by omega : 0 < m+2))]
        have h5 :
            ∑ x ∈ (range (m+2)).erase 0,
              (if x=0 then (1:ℚ) else if x=1 then -1 else 0)*coeff (m+1) (G ^ x) =
            - coeff (m+1) G:=by
          rw [sum_eq_single 1]
          · simp
          · intro x hx hx1
            simp only [mem_erase,mr] at hx;simp [hx.1,hx1]
          · intro h1;exfalso;apply h1
            simp only [mem_erase,mr];exact ⟨by omega,by omega⟩
        rw [h5];simp
    rw [← h1,← g6 _ _ hb];ext k;simp only [bd,coeff_mk];cases k with
    | zero=>simp
    | succ m =>
      rw [coeff_one,if_neg (by omega)];refine sz fun r _ => ?_
      by_cases he:r=0
      · subst he;simp
      · have h6 :
            ∑ p ∈ AD r,
              (if p.1=0 then (1:ℚ) else if p.1=1 then -1 else 0)*1=0:=by
          rw [← add_sum_erase _ _ (a5 (p:=(0,r)).mpr (zero_add r))]
          have h2 :
              ∑ p ∈ (AD r).erase (0,r),
                (if p.1=0 then (1:ℚ) else if p.1=1 then -1 else 0)*(1:ℚ) = -1:=by
            rw [sum_eq_single (1,r - 1)]
            · simp
            · intro p hp hp1
              simp only [mem_erase,a5] at hp;have h0:p.1 ≠ 0:=by intro h;apply hp.1;ext;exact h;omega
              have hf:p.1 ≠ 1:=by intro h;apply hp1;ext;exact h;omega
              simp [h0,hf]
            · intro h;exfalso;apply h
              simp only [mem_erase,a5];exact ⟨by intro heq;simp at heq,by omega⟩
          rw [h2];simp
        rw [h6,zero_mul]
  have h3:cq=bd (fun _ => 1) G:=by
    have hg:(1 - SX - SX ^ 2 : PS ℚ)=1 - G:=by
      simp [G,sub_sub]
    have hA:(1 - G)*cq=1:=by rw [← hg];exact k4
    calc cq = 1*cq:=(one_mul _).symm
      _ = ((1 - G)*bd (fun _ => 1) G)*cq:=by rw [h4]
      _ = bd (fun _ => 1) G*((1 - G)*cq):=by ring
      _ = bd (fun _ => 1) G:=by rw [hA,mul_one]
  have hc:∀ r : ℕ,cq ^ (r+1)=bd (fun m=>(Nat.choose (r+m) r : ℚ)) G:=by
    intro r;induction r with
    | zero=>simpa using h3
    | succ r ih =>
      rw [pow_succ,ih,h3,← g6 _ _ hb];congr 1;funext m
      have hd:∑ i ∈ range (m+1),Nat.choose (r+i) r =
          Nat.choose (r+1 + m) (r+1):=by
        induction m with
        | zero=>simp
        | succ m ihm =>
          rw [sum_range_succ,ihm];have h1:r+1 + (m+1)=(r+1 + m)+1:=by omega
          have h2:r+(m+1)=r+1 + m:=by omega
          rw [h1,Nat.choose_succ_succ,h2,add_comm]
      rw [← hd]
      push_cast
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => (Nat.choose (r+i) r : ℚ)*1)];simp
  rw [hc n,bd,coeff_mk];refine cg rfl fun m hm => ?_
  have ha:coeff n (G ^ m)=(Nat.choose m (n - m) : ℚ):=by
    have hh:G ^ m=SX ^ m*(SX+1) ^ m:=by
      have : G=SX*(SX+1):=by simp [G,mul_add,pow_two];ring
      rw [this,mul_pow]
    rw [hh]
    have h1:∀ k : ℕ,coeff k ((SX+1 : PS ℚ) ^ m) =
        (Nat.choose m k : ℚ):=by
      intro k;rw [add_pow];simp only [one_pow,mul_one,map_sum]
      trans (∑ i ∈ range (m+1),
          (Nat.choose m i : ℚ)*(if k=i then (1:ℚ) else 0))
      · refine cg rfl fun i _ => ?_
        have hC:SX ^ i*((Nat.choose m i : ℕ) : PS ℚ) =
            SC (Nat.choose m i : ℚ)*SX ^ i:=by
          rw [mul_comm];simp
        rw [hC,coeff_C_mul,coeff_X_pow]
      · by_cases hk:k ≤ m
        · rw [sum_eq_single k]
          · simp
          · intro i _ hik;simp [Ne.symm hik]
          · intro h;exfalso;apply h;rw [mr];omega
        · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
          refine sz fun i hi => ?_
          rw [mr] at hi;have : k ≠ i:=by omega
          simp [this]
    have hj:∀ (f:PS ℚ) (m n : ℕ),
        m ≤ n → coeff n (SX ^ m*f)=coeff (n - m) f:=by
      intro f m;induction m with
      | zero=>intro n _;simp
      | succ m ih =>
        intro n hmn;cases n with
        | zero=>omega
        | succ n =>
          rw [pow_succ',mul_assoc,coeff_succ_X_mul,ih n (by omega)];simp
    rw [mr] at hm;rw [hj _ m n (by omega),h1]
  rw [ha]
  push_cast;rfl
theorem jj (n:ℕ) : dp n=D n:=by
  let u:PS ℚ:=1 - SX - SX ^ 2;let f:PS ℚ:=SX*u;have hd:constantCoeff f=0:=by simp [f]
  have hf:u*cq=1:=k4
  have hc:bd (fun k=>coeff k bf) f=SX:=by
    let W:=bd (fun k=>coeff k bf) f
    have hb:constantCoeff W=0:=by
      simp [W,bd,ky]
    have hn:W=f+W ^ 2+W ^ 3:=by
      have hB:=m4
      have hs:bd (fun k=>coeff k (bf ^ 2)) f=W ^ 2:=by
        rw [pow_two,pow_two]
        have:=g6 (fun k=>coeff k bf)
          (fun k=>coeff k bf) hd
        simpa only [coeff_mul] using this
      have hC:bd (fun k=>coeff k (bf ^ 3)) f=W ^ 3:=by
        rw [show bf ^ 3=bf ^ 2*bf by ring,show W ^ 3=W ^ 2*W by ring]
        have:=g6 (fun k=>coeff k (bf ^ 2))
          (fun k=>coeff k bf) hd
        rw [← hs];simpa only [coeff_mul] using this
      have hu:bd (fun k=>coeff k (SX:PS ℚ)) f=f:=by
        ext k;simp only [bd,coeff_mk,coeff_X];cases k with
        | zero=>simp [hd]
        | succ m =>
          rw [sum_eq_single 1]
          · simp
          · intro r _ hr;simp [hr]
          · intro h;exfalso;apply h;rw [mr];omega
      calc W = bd (fun k=>coeff k (SX+bf ^ 2+bf ^ 3)) f:=by
              rw [← hB]
        _ = bd (fun k=>coeff k SX +
              coeff k (bf ^ 2)+coeff k (bf ^ 3)) f:=by
              simp only [map_add]
        _ = bd (fun k=>coeff k SX) f +
            bd (fun k=>coeff k (bf ^ 2)) f +
            bd (fun k=>coeff k (bf ^ 3)) f:=by
              rw [j7,j7]
        _ = f+W ^ 2+W ^ 3:=by rw [hu,hs,hC]
    have hv:(SX:PS ℚ)=f+SX ^ 2+SX ^ 3:=by
      simp only [f,u];ring
    ext k;induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero=>simpa [cz] using hb
      | succ m =>
        have h1:=congrArg (coeff (m+1)) hn;have h2:=congrArg (coeff (m+1)) hv
        have hD:coeff (m+1) (W ^ 2) =
            coeff (m+1) ((SX:PS ℚ) ^ 2):=by
          rw [pow_two,pow_two,coeff_mul,coeff_mul];refine cg rfl fun p hp => ?_
          rw [a5] at hp;by_cases hg:p.1=0
          · rw [hg,cz,hb,zero_mul];simp
          · by_cases hh:p.2=0
            · rw [hh,cz,hb,mul_zero];simp
            · rw [ih p.1 (by omega),ih p.2 (by omega)]
        have hE:coeff (m+1) (W ^ 3) =
            coeff (m+1) ((SX:PS ℚ) ^ 3):=by
          rw [pow_three,pow_three,coeff_mul,coeff_mul];refine cg rfl fun p hp => ?_
          rw [a5] at hp;by_cases hg:p.1=0
          · rw [hg,cz,hb,zero_mul];simp
          · by_cases hh:p.2=0
            · have hF:coeff 0 (W*W)=0:=by
                rw [cz,map_mul,hb,zero_mul]
              have hG:coeff 0 ((SX:PS ℚ)*SX)=0:=by
                simp
              rw [hh,hF,hG,mul_zero,mul_zero]
            · rw [ih p.1 (by omega)]
              congr 1;rw [coeff_mul,coeff_mul];refine cg rfl fun q hq => ?_
              rw [a5] at hq;rw [ih q.1 (by omega),ih q.2 (by omega)]
        simp only [map_add] at h1 h2;rw [h1,h2,hD,hE]
  have hi:∀ j ≤ n+1,
      coeff j (∑ k ∈ range (n+2),
        (coeff k bf) • (f ^ k))=coeff j SX:=by
    intro j hj;rw [← hc,fg hd j (n+1) hj];simp [map_sum]
  have h4:∀ j ≤ n,
      coeff j (b6 (∑ k ∈ range (n+2),
        (coeff k bf) • (f ^ k)))=coeff j (1:PS ℚ):=by
    intro j hj;rw [ib,hi (j+1) (by omega),← ib,ks]
  have h3 :
      coeff n (cq ^ (n+1) *
        b6 (∑ k ∈ range (n+2),(coeff k bf) • (f ^ k))) =
      coeff n (cq ^ (n+1)):=by
    have hw :
        coeff n (cq ^ (n+1) *
          b6 (∑ k ∈ range (n+2),(coeff k bf) • (f ^ k))) =
        coeff n (cq ^ (n+1)*(1:PS ℚ)):=by
      rw [coeff_mul,coeff_mul];refine cg rfl fun p hp => ?_
      rw [a5] at hp;rw [h4 p.2 (by omega)]
    simpa only [mul_one] using hw
  have h5 :
      b6 (∑ k ∈ range (n+2),(coeff k bf) • (f ^ k)) =
      ∑ k ∈ range (n+2),
        ((k:ℚ)*coeff k bf) • (f ^ (k - 1)*b6 f):=by
    have hm:∀ (S:Finset ℕ) (g:ℕ → PS ℚ),
        b6 (∑ k ∈ S,g k)=∑ k ∈ S,b6 (g k):=by
      intro S g
      classical
      induction S using Finset.induction with
      | empty=>ext m;simp [b6]
      | insert a s ha ih=>rw [sum_insert ha,me,ih,sum_insert ha]
    rw [hm];refine cg rfl fun k _ => ?_
    rw [lz,kw,smul_smul,mul_comm]
  rw [h5,mul_sum,map_sum] at h3
  have h6:∀ k ∈ range (n+2),
      coeff n (cq ^ (n+1) *
        (((k:ℚ)*coeff k bf) • (f ^ (k - 1)*b6 f))) =
      if k=n+1 then ((n+1 : ℕ) : ℚ)*(dp n : ℚ) else 0:=by
    intro k hk;rw [mr] at hk;rw [mul_smul_comm,map_smul,smul_eq_mul];cases k with
    | zero=>simp
    | succ r =>
      have hr:r ≤ n:=by omega
      simp only [Nat.add_sub_cancel]
      have he:cq ^ (n+1)*(f ^ r*b6 f) =
          SX ^ r*(cq ^ (n - r+1)*b6 f):=by
        have hx:n+1=(n - r+1)+r:=by omega
        have hH:f ^ r=SX ^ r*u ^ r:=mul_pow SX u r;rw [hx,pow_add,hH]
        have hy:cq ^ r*u ^ r=1:=by
          rw [← mul_pow,mul_comm cq u,hf,one_pow]
        calc cq ^ (n - r+1)*cq ^ r*(SX ^ r*u ^ r*b6 f)
            = SX ^ r*(cq ^ r*u ^ r)*(cq ^ (n - r+1)*b6 f):=by ring
          _ = SX ^ r*(cq ^ (n - r+1)*b6 f):=by rw [hy,mul_one]
      rw [he]
      have hI:∀ (g:PS ℚ) (r n : ℕ),r ≤ n →
          coeff n (SX ^ r*g)=coeff (n - r) g:=by
        intro g r;induction r with
        | zero=>intro n _;simp
        | succ r ih =>
          intro n ht;cases n with
          | zero=>omega
          | succ n =>
            rw [pow_succ',mul_assoc,coeff_succ_X_mul,ih n (by omega)];simp
      rw [hI _ r n hr];by_cases ht:r=n
      · subst ht
        simp only [Nat.sub_self,zero_add,pow_one,↓reduceIte,d0]
        have h0:coeff 0 (cq*b6 f)=1:=by
          simp only [f,h7,ks,one_mul,mul_add,cz,
            map_add,map_mul,constantCoeff_X,zero_mul,mul_zero,add_zero]
          have : constantCoeff (cq*u)=1:=by
            rw [mul_comm,hf];simp
          simpa using this
        rw [h0,mul_one]
      · have hz:1 ≤ n - r:=by omega
        rw [if_neg (by omega),l4 hf hz,mul_zero]
  rw [cg rfl h6,sum_ite_eq'] at h3;rw [if_pos (mr.mpr (by omega))] at h3;rw [kx] at h3
  have hA:(n+1)*dp n =
      ∑ m ∈ range (n+1),Nat.choose (n+m) n*Nat.choose m (n - m):=by
    exact_mod_cast h3
  rw [D,← hA,Nat.mul_div_cancel_left _ (Nat.succ_pos n)]
lemma iw (n:ℕ) :
    coeff n ((1+bf) ^ 2)=(a n : ℚ):=by
  have h3:(1+bf) ^ 2=1+(2:ℚ) • bf+bf ^ 2:=by
    rw [pow_two,pow_two,two_smul];ring
  rw [h3];cases n with
  | zero =>
    simp [a,bf,pow_two]
  | succ m =>
    simp only [a,Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel,
      map_add,map_smul,smul_eq_mul,coeff_one,d0,zero_add]
    rw [jj m]
    push_cast
    congr 1;rw [pow_two,coeff_mul];cases m with
    | zero =>
      simp [bf,Finset.Nat.antidiagonal_succ]
    | succ r =>
      simp only [Nat.add_sub_cancel];refine sum_bij_ne_zero (fun p _ _ => p.1 - 1) ?_ ?_ ?_ ?_
      · intro p hp hne
        rw [a5] at hp;rw [mr];have h4:p.1 ≠ 0:=by intro h0;simp [h0,bf] at hne
        have h5:p.2 ≠ 0:=by intro h0;simp [h0,bf] at hne
        omega
      · intro p₁ hp₁ hne₁ p₂ hp₂ hne₂ heq
        rw [a5] at hp₁ hp₂;have h1:p₁.1 ≠ 0:=by intro h0;simp [h0,bf] at hne₁
        have h2:p₂.1 ≠ 0:=by intro h0;simp [h0,bf] at hne₂
        ext <;> omega
      · intro k hk hne
        rw [mr] at hk;refine ⟨(k+1,r - k+1),?_,?_,by simp⟩
        · rw [a5];omega
        · intro h0;apply hne
          simpa [d0,jj] using h0
      · intro p hp hne
        rw [a5] at hp;have h4:p.1 ≠ 0:=by intro h0;simp [h0,bf] at hne
        have h5:p.2 ≠ 0:=by intro h0;simp [h0,bf] at hne
        have e1:p.1=(p.1 - 1)+1:=by omega
        have e2:p.2=(r - (p.1 - 1))+1:=by omega
        conv_lhs=>rw [e1,e2]
        simp [d0,jj]
noncomputable def dg {m:ℕ} (f:Fin m → ℕ) (i:Fin m) : ℕ :=
  (univ.filter (fun j : Fin m=>f j < f i)).card
lemma lh {m:ℕ} (f:Fin m → ℕ) (i:Fin m) : dg f i < m:=by
  unfold dg
  calc (univ.filter (fun j : Fin m=>f j < f i)).card
      < (univ:Finset (Fin m)).card:=by
        refine card_lt_card ?_
        rw [ssubset_iff_subset_ne];refine ⟨filter_subset _ _,?_⟩
        intro h
        have hi:i ∈ univ.filter (fun j : Fin m=>f j < f i):=by
          rw [h];exact mu i
        simp at hi
    _ = m:=by simp
lemma f8 {m:ℕ} {f:Fin m → ℕ} (_hf:FI f) (i j : Fin m) :
    dg f i < dg f j ↔ f i < f j:=by
  constructor
  · intro h
    by_contra hle;have h2:f j ≤ f i:=Nat.le_of_not_lt hle
    have h0:univ.filter (fun k : Fin m=>f k < f j) ⊆
        univ.filter (fun k : Fin m=>f k < f i):=by
      intro k hk;simp only [mf,mu,ta] at hk ⊢;omega
    have h1:=card_le_card h0
    unfold dg at h;omega
  · intro hlt
    unfold dg
    refine card_lt_card ?_
    rw [ssubset_iff_subset_ne];refine ⟨?_,?_⟩
    · intro k hk
      simp only [mf,mu,ta] at hk ⊢;omega
    · intro heq
      have hi:i ∈ univ.filter (fun k : Fin m=>f k < f j):=by
        simp [hlt]
      rw [← heq] at hi;simp at hi
lemma kk {m:ℕ} {f:Fin m → ℕ} (hf:FI f) :
    FI (fun i : Fin m=>(⟨dg f i,lh f i⟩ : Fin m)):=by
  intro i j heq;have h0:dg f i=dg f j:=congrArg Fin.val heq;rcases lt_trichotomy (f i) (f j) with h | h | h
  · have:=(f8 hf i j).mpr h;omega
  · exact hf h
  · have:=(f8 hf j i).mpr h;omega
noncomputable def dn {m:ℕ} (f:Fin m → ℕ) (hf:FI f) : Pm (Fin m) :=
  Equiv.ofBijective (fun i=>⟨dg f i,lh f i⟩)
    (Finite.injective_iff_bijective.mp (kk hf))
lemma cj {m:ℕ} {f:Fin m → ℕ} (hf:FI f) (i j : Fin m) :
    dn f hf i < dn f hf j ↔ f i < f j:=by
  change dg f i < dg f j ↔ f i < f j;exact f8 hf i j
lemma fu {m:ℕ} (τ:Pm (Fin m)) (i:Fin m) :
    dg (fun j=>(τ j).val) i=(τ i).val:=by
  unfold dg
  have h1:(univ.filter (fun j : Fin m=>(τ j).val < (τ i).val)) =
      (univ.filter (fun x : Fin m=>x.val < (τ i).val)).map τ.symm.toEmbedding:=by
    ext j
    simp only [mf,mu,ta,mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro h
      exact ⟨τ j,h,by simp⟩
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
  rw [h1,card_map]
  have h0:(univ.filter (fun x : Fin m=>x.val < (τ i).val)).card =
      (range (τ i).val).card:=by
    refine card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx;simp only [mf,mu,ta] at hx
      exact mr.mpr hx
    · intro x₁ _ x₂ _ h;exact fe h
    · intro k hk
      rw [mr] at hk;exact ⟨⟨k,by omega⟩,by simp only [mf,mu,ta];exact hk,rfl⟩
  rw [h0,card_range]
lemma da {m:ℕ} (τ:Pm (Fin m)) {f:Fin m → ℕ}
    (hf:FI f) (h0 : ∀ i j : Fin m,τ i < τ j ↔ f i < f j) :
    τ=dn f hf:=by
  ext i;change (τ i).val=dg f i;rw [← fu τ i]
  unfold dg
  congr 1;ext j;simp only [mf,mu,ta];exact h0 j i
lemma d6 {N m : ℕ} {σ:Pm (Fin N)} (hσ:Avoids2413 σ)
    {e:Fin m → Fin N} (he:StrictMono e) :
    Avoids2413 (dn (fun i=>(σ (e i)).val)
      (fun _i _j h=>he.injective (σ.injective (fe h)))):=by
  rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩
  have hf:FI (fun i=>(σ (e i)).val) :=
    fun i j h=>he.injective (σ.injective (fe h))
  rw [cj hf] at hrp hps hsq;exact hσ ⟨e p,e q,e r,e s,he hpq,he hqr,he hrs,hrp,hps,hsq⟩
def be {m:ℕ} (α:Pm (Fin m)) : Pm (Fin m) :=
  Fin.revPerm.trans (α.trans Fin.revPerm)
lemma ch {m:ℕ} (α:Pm (Fin m)) (i:Fin m) :
    be α i=Fin.rev (α (Fin.rev i)):=rfl
lemma fr {m:ℕ} (α:Pm (Fin m)) : be (be α)=α:=by
  ext i;simp [be]
lemma e6 {m:ℕ} {α:Pm (Fin m)} (hα:Avoids2413 α) :
    Avoids2413 (be α):=by
  rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩;simp only [ch] at hrp hps hsq;have h1:Fin.rev s < Fin.rev r:=Fin.rev_lt_rev.mpr hrs;have h2:Fin.rev r < Fin.rev q:=Fin.rev_lt_rev.mpr hqr;have h3:Fin.rev q < Fin.rev p:=Fin.rev_lt_rev.mpr hpq;have v1 : α (Fin.rev q) < α (Fin.rev s):=Fin.rev_lt_rev.mp hsq;have v2 : α (Fin.rev s) < α (Fin.rev p):=Fin.rev_lt_rev.mp hps;have v3 : α (Fin.rev p) < α (Fin.rev r):=Fin.rev_lt_rev.mp hrp;exact hα ⟨Fin.rev s,Fin.rev r,Fin.rev q,Fin.rev p,h1,h2,h3,v1,v2,v3⟩
lemma gd {N m : ℕ} {σ:Pm (Fin N)} (h2:RCInvariant σ)
    {e:Fin (2*m) → Fin N} (he:StrictMono e)
    (h0 : ∀ i : Fin (2*m),e (Fin.rev i)=Fin.rev (e i)) :
    RCInvariant (dn (fun i=>(σ (e i)).val)
      (fun _i _j h=>he.injective (σ.injective (fe h)))):=by
  have hf:FI (fun i=>(σ (e i)).val) :=
    fun i j h=>he.injective (σ.injective (fe h))
  let τ:=dn (fun i=>(σ (e i)).val) hf
  have h1:be τ=τ:=by
    refine da (be τ) hf fun i j => ?_
    simp only [ch,Fin.rev_lt_rev,τ];rw [cj hf,h0,h0,h2,h2];exact Fin.rev_lt_rev
  intro i;have:=congrArg (fun π=>π (Fin.rev i)) h1;simpa [ch] using this.symm
noncomputable def ab (n:ℕ) : Finset (Pm (Fin n)) :=
  univ.filter (fun σ=>Avoids2413 σ)
noncomputable def cw (n:ℕ) : Finset (Pm (Fin (2*n))) :=
  univ.filter (fun σ=>RCInvariant σ ∧ Avoids2413 σ)
noncomputable def iu (n:ℕ) : Finset (Pm (Fin (2*n))) :=
  univ.filter (fun σ=>RCInvariant σ ∧ RCSimple n σ ∧ Avoids2413 σ)
noncomputable def c2 : PS ℚ :=
  PowerSeries.mk fun n=>if n=0 then 0 else ((ab n).card : ℚ)
noncomputable def fa : PS ℚ :=
  PowerSeries.mk fun n=>((cw n).card : ℚ)
lemma cd : constantCoeff c2=0:=by
  simp [c2]
lemma gs : coeff 1 c2=1:=by
  simp only [c2,coeff_mk,one_ne_zero,↓reduceIte]
  have h0:(ab 1).card=1:=by
    have : ab 1=univ:=by
      ext σ;simp only [ab,mf,mu,ta,iff_true];rintro ⟨p,q,_,_,hpq,_⟩;omega
    rw [this];simp
  rw [h0];norm_num
lemma f4 {N:ℕ} (σ:Pm (Fin N)) {i j : ℕ} (h5:i ≤ j) (hj:j < N) :
    IsIntervalWindow σ i j ↔
      ∃ lo : ℕ,∀ k : Fin N,(i ≤ k.val ∧ k.val ≤ j) ↔ (lo ≤ (σ k).val ∧ (σ k).val ≤ lo+(j - i)):=by
  constructor
  · rintro ⟨lo,hlo⟩
    refine ⟨lo,fun k=>⟨fun ⟨hi,hkj⟩=>hlo k hi hkj,?_⟩⟩
    let S:Finset (Fin N):=univ.filter (fun x : Fin N=>i ≤ x.val ∧ x.val ≤ j);let T:Finset (Fin N):=univ.filter (fun x : Fin N=>lo ≤ (σ x).val ∧ (σ x).val ≤ lo+(j - i))
    have h0:S ⊆ T:=by
      intro x hx;simp only [S,T,mf,mu,ta] at hx ⊢;exact hlo x hx.1 hx.2
    have h2:S.card=j - i+1:=by
      have : S.card=(Icc i j).card:=by
        refine card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx;simp only [S,mf,mu,ta] at hx
          exact mem_Icc.mpr hx
        · intro x₁ _ x₂ _ h;exact fe h
        · intro m hm;rw [mem_Icc] at hm
          exact ⟨⟨m,by omega⟩,by simp [S,hm],rfl⟩
      rw [this,Nat.card_Icc];omega
    have h3:T.card ≤ j - i+1:=by
      have h1:∀ x ∈ T,(σ x).val ∈ Icc lo (lo+(j - i)):=by
        intro x hx;simp only [T,mf,mu,ta] at hx;exact mem_Icc.mpr hx
      calc T.card ≤ (Icc lo (lo+(j - i))).card :=
            card_le_card_of_injOn (fun x=>(σ x).val) h1
              (fun x₁ _ x₂ _ h=>σ.injective (fe h))
        _ = j - i+1:=by rw [Nat.card_Icc];omega
    have h4:S=T:=eq_of_subset_of_card_le h0 (by omega);intro hkT;have : k ∈ S:=by rw [h4];simpa [T] using hkT
    simpa [S] using this
  · rintro ⟨lo,hlo⟩
    exact ⟨lo,fun k hi hkj=>(hlo k).mp ⟨hi,hkj⟩⟩
lemma e4 {N:ℕ} (σ:Pm (Fin N)) {i:ℕ} (hi:i < N) :
    IsIntervalWindow σ i i:=by
  refine ⟨(σ ⟨i,hi⟩).val,fun k h1 h2 => ?_⟩
  have hk:k=⟨i,hi⟩:=fe (by dsimp;omega);subst hk;simp
noncomputable def bw {n:ℕ} (σ:Pm (Fin (2*n))) (i:ℕ) (hi:i < n) : ℕ :=
  ((univ.filter (fun j : Fin n=>i ≤ j.val ∧ IsIntervalWindow σ i j.val)).max'
    ⟨⟨i,hi⟩,by simp [e4 σ (by omega : i < 2*n)]⟩).val
lemma ep {n:ℕ} (σ:Pm (Fin (2*n))) (i:ℕ) (hi:i < n) :
    i ≤ bw σ i hi:=by
  unfold bw
  have h0:=max'_mem (univ.filter (fun j : Fin n=>i ≤ j.val ∧ IsIntervalWindow σ i j.val))
    ⟨⟨i,hi⟩,by simp [e4 σ (by omega : i < 2*n)]⟩
  simp only [mf,mu,ta] at h0;exact h0.1
lemma fy {n:ℕ} (σ:Pm (Fin (2*n))) (i:ℕ) (hi:i < n) :
    bw σ i hi < n:=by
  unfold bw
  exact Fin.isLt _
lemma ft {n:ℕ} (σ:Pm (Fin (2*n))) (i:ℕ) (hi:i < n) :
    IsIntervalWindow σ i (bw σ i hi):=by
  unfold bw
  have h0:=max'_mem (univ.filter (fun j : Fin n=>i ≤ j.val ∧ IsIntervalWindow σ i j.val))
    ⟨⟨i,hi⟩,by simp [e4 σ (by omega : i < 2*n)]⟩
  simp only [mf,mu,ta] at h0;exact h0.2
lemma fq {n:ℕ} (σ:Pm (Fin (2*n))) {i j : ℕ}
    (hi:i < n) (hj:j < n) (h0:i ≤ j) (hw:IsIntervalWindow σ i j) :
    j ≤ bw σ i hi:=by
  unfold bw
  exact le_max' (univ.filter (fun r : Fin n=>i ≤ r.val ∧ IsIntervalWindow σ i r.val))
    ⟨j,hj⟩ (by simp [h0,hw])
noncomputable def bc {n:ℕ} (σ:Pm (Fin (2*n))) (i:ℕ) : List ℕ :=
  if hi : i < n then
    let j:=bw σ i hi
    (j - i+1) :: bc σ (j+1)
  else
    []
termination_by n - i
decreasing_by
  have:=ep σ i hi;omega
lemma k7 {n:ℕ} (σ:Pm (Fin (2*n))) (i:ℕ) (hi:i ≤ n) :
    (bc σ i).sum=n - i:=by
  induction hn : n - i using Nat.strong_induction_on generalizing i with
  | h d ih =>
    unfold bc
    split_ifs with hlt
    · simp only [List.sum_cons]
      have h1:=ep σ i hlt;have h0:=fy σ i hlt;rw [ih (n - (bw σ i hlt+1)) (by omega) (bw σ i hlt+1) (by omega) rfl];omega
    · simp;omega
lemma jk {n:ℕ} (σ:Pm (Fin (2*n))) (i:ℕ) :
    ∀ x ∈ bc σ i,1 ≤ x:=by
  induction hn : n - i using Nat.strong_induction_on generalizing i with
  | h d ih =>
    unfold bc
    split_ifs with hlt
    · intro x hx
      simp only [List.mem_cons] at hx;rcases hx with rfl | hx
      · omega
      · have h0:=ep σ i hlt
        exact ih (n - (bw σ i hlt+1)) (by omega) (bw σ i hlt+1) rfl x hx
    · intro x hx;simp at hx
def a0 {m:ℕ} (c:Fin m → ℕ) (r:Fin m) : ℕ :=
  ∑ j ∈ univ.filter (fun j : Fin m=>j < r),c j
lemma aa {m:ℕ} (c:Fin m → ℕ) (r:Fin m) :
    a0 c r+c r ≤ ∑ j : Fin m,c j:=by
  unfold a0
  have h1:insert r (univ.filter (fun j : Fin m=>j < r)) ⊆ univ :=
    subset_univ _
  have h0:r ∉ univ.filter (fun j : Fin m=>j < r):=by simp
  calc (∑ j ∈ univ.filter (fun j : Fin m=>j < r),c j)+c r
      = ∑ j ∈ insert r (univ.filter (fun j : Fin m=>j < r)),c j:=by
          rw [sum_insert h0,add_comm]
    _ ≤ ∑ j : Fin m,c j:=sum_le_sum_of_subset h1
lemma ao {m:ℕ} (c:Fin m → ℕ) {r₁ r₂ : Fin m} (h:r₁ < r₂) :
    a0 c r₁+c r₁ ≤ a0 c r₂:=by
  unfold a0
  have h1:insert r₁ (univ.filter (fun j : Fin m=>j < r₁)) ⊆
      univ.filter (fun j : Fin m=>j < r₂):=by
    intro j hj;simp only [mem_insert,mf,mu,ta] at hj ⊢;rcases hj with rfl | hj
    · exact h
    · exact lt_trans hj h
  have h0:r₁ ∉ univ.filter (fun j : Fin m=>j < r₁):=by simp
  calc (∑ j ∈ univ.filter (fun j : Fin m=>j < r₁),c j)+c r₁
      = ∑ j ∈ insert r₁ (univ.filter (fun j : Fin m=>j < r₁)),c j:=by
          rw [sum_insert h0,add_comm]
    _ ≤ ∑ j ∈ univ.filter (fun j : Fin m=>j < r₂),c j :=
        sum_le_sum_of_subset h1
lemma cn {m:ℕ} (c:Fin m → ℕ) {x:ℕ} (hx:x < ∑ j : Fin m,c j) :
    ∃! r : Fin m,a0 c r ≤ x ∧ x < a0 c r+c r:=by
  have hb:∃ r : Fin m,a0 c r ≤ x ∧ x < a0 c r+c r:=by
    have ha:(univ.filter (fun r : Fin m=>a0 c r ≤ x)).Nonempty:=by
      have hm:0 < m:=by
        by_contra h0;push Not at h0;have hc:m=0:=by omega
        subst hc;simp at hx
      refine ⟨⟨0,hm⟩,mf.mpr ⟨mu _,?_⟩⟩
      unfold a0
      have : univ.filter (fun j : Fin m=>j < ⟨0,hm⟩)=∅:=by
        ext j;simp only [mf,mu,ta,notMem_empty,
          iff_false,not_lt,Fin.le_def];exact Nat.zero_le j.val
      rw [this];simp
    let r:=(univ.filter (fun r : Fin m=>a0 c r ≤ x)).max' ha;have h2:=max'_mem _ ha;simp only [mf,mu,ta] at h2;refine ⟨r,h2,?_⟩
    by_contra hge
    push Not at hge
    by_cases h5:r.val+1 < m
    · let r':Fin m:=⟨r.val+1,h5⟩
      have h6:a0 c r'=a0 c r+c r:=by
        unfold a0
        have h3:univ.filter (fun j : Fin m=>j < r') =
            insert r (univ.filter (fun j : Fin m=>j < r)):=by
          ext j
          simp only [mf,mu,ta,mem_insert,
            Fin.lt_def,Fin.ext_iff,r']
          omega
        have h1:r ∉ univ.filter (fun j : Fin m=>j < r):=by simp
        rw [h3,sum_insert h1,add_comm]
      have h4:r' ∈ univ.filter (fun j : Fin m=>a0 c j ≤ x):=by
        simp only [mf,mu,ta,h6];exact hge
      have hd:=le_max' _ r' h4;have : r'.val ≤ r.val:=hd;simp only [r'] at this;omega
    ·
      have he:a0 c r+c r=∑ j : Fin m,c j:=by
        unfold a0
        have h3:insert r (univ.filter (fun j : Fin m=>j < r))=univ:=by
          ext j
          simp only [mem_insert,mf,mu,ta,iff_true,
            Fin.ext_iff,Fin.lt_def]
          have:=j.isLt;have:=r.isLt;omega
        have h1:r ∉ univ.filter (fun j : Fin m=>j < r):=by simp
        conv_rhs=>rw [← h3,sum_insert h1,add_comm]
      omega
  rcases hb with ⟨r,hr⟩;refine ⟨r,hr,fun r' hr' => ?_⟩
  rcases lt_trichotomy r' r with hlt | heq | hgt
  · have:=ao c hlt;omega
  · exact heq
  · have:=ao c hgt;omega
noncomputable def aj {m N : ℕ} (c:Fin m → ℕ) (h0 : ∑ j : Fin m,c j=N) (x:Fin N) : Fin m :=
  (cn c (by rw [h0];exact x.isLt)).choose
lemma a9 {m N : ℕ} (c:Fin m → ℕ) (h0 : ∑ j : Fin m,c j=N) (x:Fin N) :
    a0 c (aj c h0 x) ≤ x.val ∧
    x.val < a0 c (aj c h0 x)+c (aj c h0 x) :=
  (cn c (by rw [h0];exact x.isLt)).choose_spec.1
lemma d7 {m N : ℕ} (c:Fin m → ℕ) (h0 : ∑ j : Fin m,c j=N) (x:Fin N)
    {r:Fin m} (h1:a0 c r ≤ x.val) (h2:x.val < a0 c r+c r) :
    aj c h0 x=r :=
  ((cn c (by rw [h0];exact x.isLt)).choose_spec.2 r ⟨h1,h2⟩).symm
def a4 {k:ℕ} (c:Fin k → ℕ) (r:Fin (2*k)) : ℕ :=
  if h : r.val < k then c ⟨r.val,h⟩ else c ⟨2*k - 1 - r.val,by omega⟩
lemma ew {k:ℕ} (c:Fin k → ℕ) (r:Fin (2*k)) :
    a4 c (Fin.rev r)=a4 c r:=by
  unfold a4
  simp only [Fin.val_rev];by_cases hr:r.val < k
  · have h1:¬ (2*k - (r.val+1) < k):=by omega
    rw [dif_neg h1,dif_pos hr];congr 1;ext;dsimp;omega
  · have h1:2*k - (r.val+1) < k:=by omega
    rw [dif_pos h1,dif_neg hr];congr 1;ext;dsimp;omega
lemma dh {k:ℕ} (c:Fin k → ℕ) :
    ∑ r : Fin (2*k),a4 c r=2*∑ j : Fin k,c j:=by
  have h0:∑ r : Fin (2*k),a4 c r =
      (∑ r ∈ univ.filter (fun r : Fin (2*k)=>r.val < k),a4 c r) +
      (∑ r ∈ univ.filter (fun r : Fin (2*k)=>¬ r.val < k),a4 c r):=by
    rw [sum_filter_add_sum_filter_not]
  rw [h0]
  conv_rhs=>rw [two_mul]
  congr 1
  · refine sum_bij (fun r hr=>⟨r.val,(mf.mp hr).2⟩) ?_ ?_ ?_ ?_
    · intro _ _;exact mu _
    · intro r₁ _ r₂ _ h;exact fe (Fin.mk.inj h)
    · intro j _;exact ⟨⟨j.val,by omega⟩,by simp [j.isLt],rfl⟩
    · intro r hr;simp only [mf,mu,ta] at hr
      simp [a4,hr]
  · refine sum_bij (fun r hr=>⟨2*k - 1 - r.val,by
      have h:=(mf.mp hr).2;have:=r.isLt;omega⟩) ?_ ?_ ?_ ?_
    · intro _ _;exact mu _
    · intro r₁ hr₁ r₂ hr₂ h
      have h1:=(mf.mp hr₁).2;have h2:=(mf.mp hr₂).2;have hv:=congrArg Fin.val h;dsimp at hv;have:=r₁.isLt;have:=r₂.isLt;exact fe (by omega)
    · intro j _
      refine ⟨⟨2*k - 1 - j.val,by omega⟩,?_,?_⟩
      · simp only [mf,mu,ta];omega
      · ext;dsimp;omega
    · intro r hr
      simp only [mf,mu,ta] at hr;simp [a4,hr]
lemma ek {k:ℕ} (c:Fin k → ℕ) (r:Fin (2*k)) :
    a0 (a4 c) r+a4 c r+a0 (a4 c) (Fin.rev r)=2*∑ j : Fin k,c j:=by
  rw [← dh c]
  have h0:a0 (a4 c) (Fin.rev r) =
      ∑ j ∈ univ.filter (fun j : Fin (2*k)=>r < j),a4 c j:=by
    unfold a0
    refine sum_bij (fun j _ => Fin.rev j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [mf,mu,ta] at hj ⊢;exact Fin.rev_lt_rev.mp (by simpa using hj)
    · intro j₁ _ j₂ _ h;exact Fin.rev_injective h
    · intro j hj
      simp only [mf,mu,ta] at hj;exact ⟨Fin.rev j,by simp [Fin.rev_lt_rev,hj],Fin.rev_rev j⟩
    · intro j _;exact (ew c j).symm
  rw [h0]
  unfold a0
  have h1:(∑ j ∈ univ.filter (fun j : Fin (2*k)=>j < r),a4 c j)+a4 c r =
      ∑ j ∈ univ.filter (fun j : Fin (2*k)=>j ≤ r),a4 c j:=by
    have h2:univ.filter (fun j : Fin (2*k)=>j ≤ r) =
        insert r (univ.filter (fun j : Fin (2*k)=>j < r)):=by
      ext j;simp only [mf,mu,ta,mem_insert];exact le_iff_eq_or_lt
    have h4:r ∉ univ.filter (fun j : Fin (2*k)=>j < r):=by simp
    rw [h2,sum_insert h4,add_comm]
  rw [h1]
  have h3:(univ.filter (fun j : Fin (2*k)=>r < j)) =
      univ.filter (fun j : Fin (2*k)=>¬ j ≤ r):=by
    ext j;simp [not_le]
  rw [h3,sum_filter_add_sum_filter_not]
def c5 {k:ℕ} (c:Fin k → ℕ)
    (α:(r : Fin k) → Pm (Fin (c r)))
    (r:Fin (2*k)) (j:ℕ) (hj:j < a4 c r) : ℕ :=
  if h : r.val < k then
    (α ⟨r.val,h⟩ ⟨j,by simpa [a4,h] using hj⟩).val
  else
    (be (α ⟨2*k - 1 - r.val,by omega⟩) ⟨j,by simpa [a4,h] using hj⟩).val
lemma gg {k:ℕ} (c:Fin k → ℕ)
    (α:(r : Fin k) → Pm (Fin (c r)))
    (r:Fin (2*k)) (j:ℕ) (hj:j < a4 c r) :
    c5 c α r j hj < a4 c r:=by
  unfold c5
  split_ifs with h
  · have:=(α ⟨r.val,h⟩ ⟨j,by simpa [a4,h] using hj⟩).isLt
    simp [a4,h,this]
  · have:=(be (α ⟨2*k - 1 - r.val,by omega⟩) ⟨j,by simpa [a4,h] using hj⟩).isLt
    simp [a4,h,this]
lemma kz {k:ℕ} (c:Fin k → ℕ)
    (α:(r : Fin k) → Pm (Fin (c r)))
    (r:Fin (2*k)) {j₁ j₂ : ℕ} (hj₁:j₁ < a4 c r) (hj₂:j₂ < a4 c r)
    (h1:c5 c α r j₁ hj₁=c5 c α r j₂ hj₂) : j₁=j₂:=by
  unfold c5 at h1
  split_ifs at h1 with h
  · have h0:=(α ⟨r.val,h⟩).injective (fe h1)
    exact congrArg Fin.val h0
  · have h0:=(be (α ⟨2*k - 1 - r.val,by omega⟩)).injective (fe h1)
    exact congrArg Fin.val h0
noncomputable def g8 {n k : ℕ} (τ:Pm (Fin (2*k)))
    (c:Fin k → ℕ) (h4 : ∑ j : Fin k,c j=n)
    (α:(r : Fin k) → Pm (Fin (c r))) (x:Fin (2*n)) : Fin (2*n) :=
  let h0:∑ r : Fin (2*k),a4 c r=2*n:=by rw [dh,h4]
  let r:=aj (a4 c) h0 x
  have hr:a0 (a4 c) r ≤ x.val ∧ x.val < a0 (a4 c) r+a4 c r :=
    a9 (a4 c) h0 x
  let j:=x.val - a0 (a4 c) r;have hj:j < a4 c r:=by dsimp only [j];omega
  ⟨a0 (fun v=>a4 c (τ.symm v)) (τ r)+c5 c α r j hj,by
    have hV:∑ v : Fin (2*k),a4 c (τ.symm v)=2*n:=by
      have:=Equiv.sum_comp τ.symm (a4 c);simpa [h0] using this
    have h1:=aa (fun v=>a4 c (τ.symm v)) (τ r);have h2:a4 c (τ.symm (τ r))=a4 c r:=by simp
    have h3:=gg c α r j hj;omega⟩
lemma ee {n k : ℕ} (τ:Pm (Fin (2*k)))
    (c:Fin k → ℕ) (h1 : ∑ j : Fin k,c j=n)
    (α:(r : Fin k) → Pm (Fin (c r)))
    (r:Fin (2*k)) (j:ℕ) (hj:j < a4 c r)
    (hx:a0 (a4 c) r+j < 2*n) :
    (g8 τ c h1 α ⟨a0 (a4 c) r+j,hx⟩).val =
      a0 (fun v=>a4 c (τ.symm v)) (τ r)+c5 c α r j hj:=by
  dsimp only [g8];have h0:∑ i : Fin (2*k),a4 c i=2*n:=by rw [dh,h1]
  have h2:aj (a4 c) h0 ⟨a0 (a4 c) r+j,hx⟩=r :=
    d7 (a4 c) h0 ⟨a0 (a4 c) r+j,hx⟩ (by dsimp;omega) (by dsimp;omega)
  have h3:∀ (r':Fin (2*k)) (h5:r'=r)
      (pf:a0 (a4 c) r+j - a0 (a4 c) r' < a4 c r'),
      a0 (fun v=>a4 c (τ.symm v)) (τ r') +
        c5 c α r' (a0 (a4 c) r+j - a0 (a4 c) r') pf =
      a0 (fun v=>a4 c (τ.symm v)) (τ r)+c5 c α r j hj:=by
    rintro r' rfl pf;congr 1;have h4:a0 (a4 c) r'+j - a0 (a4 c) r'=j:=by omega
    simp only [h4]
  exact h3 _ h2 _
lemma ir {n k : ℕ} (τ:Pm (Fin (2*k)))
    (c:Fin k → ℕ) (h5 : ∑ j : Fin k,c j=n)
    (α:(r : Fin k) → Pm (Fin (c r))) :
    FI (g8 τ c h5 α):=by
  intro x₁ x₂ heq;have h3:=congrArg Fin.val heq;have h0:∑ r : Fin (2*k),a4 c r=2*n:=by rw [dh,h5]
  set r₁:=aj (a4 c) h0 x₁;set r₂:=aj (a4 c) h0 x₂
  have hr₁:a0 (a4 c) r₁ ≤ x₁.val ∧ x₁.val < a0 (a4 c) r₁+a4 c r₁ :=
    a9 (a4 c) h0 x₁
  have hr₂:a0 (a4 c) r₂ ≤ x₂.val ∧ x₂.val < a0 (a4 c) r₂+a4 c r₂ :=
    a9 (a4 c) h0 x₂
  set j₁:=x₁.val - a0 (a4 c) r₁;set j₂:=x₂.val - a0 (a4 c) r₂;have hj₁:j₁ < a4 c r₁:=by omega
  have hj₂:j₂ < a4 c r₂:=by omega
  have hx₁:x₁=⟨a0 (a4 c) r₁+j₁,by omega⟩:=fe (by show x₁.val=a0 (a4 c) r₁+j₁;omega);have hx₂:x₂=⟨a0 (a4 c) r₂+j₂,by omega⟩:=fe (by show x₂.val=a0 (a4 c) r₂+j₂;omega)
  rw [hx₁,ee τ c h5 α r₁ j₁ hj₁,
      hx₂,ee τ c h5 α r₂ j₂ hj₂] at h3
  set V:Fin (2*k) → ℕ:=fun v=>a4 c (τ.symm v);have hv₁:=gg c α r₁ j₁ hj₁;have hv₂:=gg c α r₂ j₂ hj₂
  have hτeq:τ r₁=τ r₂:=by
    rcases lt_trichotomy (τ r₁) (τ r₂) with hlt | heq' | hgt
    · have hc:=ao V hlt
      have he:V (τ r₁)=a4 c r₁:=by simp [V]
      change a0 V (τ r₁)+c5 c α r₁ j₁ hj₁=a0 V (τ r₂)+c5 c α r₂ j₂ hj₂ at h3;omega
    · exact heq'
    · have hc:=ao V hgt
      have hf:V (τ r₂)=a4 c r₂:=by simp [V]
      change a0 V (τ r₁)+c5 c α r₁ j₁ hj₁=a0 V (τ r₂)+c5 c α r₂ j₂ hj₂ at h3;omega
  have h4:r₁=r₂:=τ.injective hτeq
  have h6:c5 c α r₁ j₁ hj₁=c5 c α r₁ j₂ (by rw [h4];exact hj₂):=by
    have hb:∀ (r':Fin (2*k)) (hd:r'=r₁) (pf:j₂ < a4 c r'),
        a0 V (τ r')+c5 c α r' j₂ pf =
        a0 V (τ r₁)+c5 c α r₁ j₂ (by rw [← hd];exact pf):=by
      rintro _ rfl pf;rfl
    change a0 V (τ r₁)+c5 c α r₁ j₁ hj₁=a0 V (τ r₂)+c5 c α r₂ j₂ hj₂ at h3;rw [hb r₂ h4.symm hj₂] at h3;omega
  have ha:=kz c α r₁ hj₁ _ h6
  exact fe (by
    have h1:x₁.val=a0 (a4 c) r₁+j₁:=by omega
    have h2:x₂.val=a0 (a4 c) r₂+j₂:=by omega
    rw [h1,h2,h4,ha])
noncomputable def ca {n k : ℕ} (τ:Pm (Fin (2*k)))
    (c:Fin k → ℕ) (h0 : ∑ j : Fin k,c j=n)
    (α:(r : Fin k) → Pm (Fin (c r))) : Pm (Fin (2*n)) :=
  Equiv.ofBijective (g8 τ c h0 α)
    (Finite.injective_iff_bijective.mp (ir τ c h0 α))
lemma bz {n k : ℕ} (τ:Pm (Fin (2*k)))
    (c:Fin k → ℕ) (h0 : ∑ j : Fin k,c j=n)
    (α:(r : Fin k) → Pm (Fin (c r)))
    (r:Fin (2*k)) (j:ℕ) (hj:j < a4 c r)
    (hx:a0 (a4 c) r+j < 2*n) :
    (ca τ c h0 α ⟨a0 (a4 c) r+j,hx⟩).val =
      a0 (fun v=>a4 c (τ.symm v)) (τ r) +
        (if h : r.val < k then
          (α ⟨r.val,h⟩ ⟨j,by simpa [a4,h] using hj⟩).val
        else
          (be (α ⟨2*k - 1 - r.val,by omega⟩)
            ⟨j,by simpa [a4,h] using hj⟩).val) :=
  ee τ c h0 α r j hj hx
lemma g2 {n k : ℕ} {τ:Pm (Fin (2*k))} (hk:RCInvariant τ)
    (c:Fin k → ℕ) (h4 : ∑ j : Fin k,c j=n)
    (α:(r : Fin k) → Pm (Fin (c r))) :
    RCInvariant (ca τ c h4 α):=by
  intro x;let C:=a4 c;have h5:∑ j : Fin (2*k),C j=2*n:=by rw [dh,h4]
  set r:=aj C h5 x;have hr:a0 C r ≤ x.val ∧ x.val < a0 C r+C r:=a9 C h5 x;set j:=x.val - a0 C r;have hj:j < C r:=by omega
  have hf:x=⟨a0 C r+j,by omega⟩:=fe (by show x.val=a0 C r+j;omega)
  have hv:a0 C r+C r+a0 C (Fin.rev r)=2*n:=by
    simpa [C,h4] using ek c r
  have hc:Fin.rev x=⟨a0 C (Fin.rev r)+(C r - 1 - j),by omega⟩:=by
    ext;show (Fin.rev x).val=a0 C (Fin.rev r)+(C r - 1 - j)
    rw [Fin.val_rev];omega
  have hp:C r - 1 - j < C (Fin.rev r):=by
    change C r - 1 - j < a4 c (Fin.rev r);rw [ew];change C r - 1 - j < C r;omega
  let V:=fun v : Fin (2*k)=>C (τ.symm v)
  have hd:∀ v : Fin (2*k),V (Fin.rev v)=V v:=by
    intro v
    have hτsym:τ.symm (Fin.rev v)=Fin.rev (τ.symm v):=by
      apply τ.injective;rw [Equiv.apply_symm_apply,hk,Equiv.apply_symm_apply]
    simp only [V,hτsym,C,ew]
  have h6:∀ v : Fin (2*k),a0 V v+V v+a0 V (Fin.rev v)=2*n:=by
    intro v
    have hg:∑ u : Fin (2*k),V u=2*n:=by
      have:=Equiv.sum_comp τ.symm C;simpa [V,h5] using this
    rw [← hg]
    have hh:a0 V (Fin.rev v) =
        ∑ u ∈ univ.filter (fun u : Fin (2*k)=>v < u),V u:=by
      unfold a0
      refine sum_bij (fun u _ => Fin.rev u) ?_ ?_ ?_ ?_
      · intro u hu;simp only [mf,mu,ta] at hu ⊢
        exact Fin.rev_lt_rev.mp (by simpa using hu)
      · intro u₁ _ u₂ _ h;exact Fin.rev_injective h
      · intro u hu;simp only [mf,mu,ta] at hu
        exact ⟨Fin.rev u,by simp [Fin.rev_lt_rev,hu],Fin.rev_rev u⟩
      · intro u _;exact (hd u).symm
    rw [hh];unfold a0
    have h1:(∑ u ∈ univ.filter (fun u : Fin (2*k)=>u < v),V u)+V v =
        ∑ u ∈ univ.filter (fun u : Fin (2*k)=>u ≤ v),V u:=by
      have hm:univ.filter (fun u : Fin (2*k)=>u ≤ v) =
          insert v (univ.filter (fun u : Fin (2*k)=>u < v)):=by
        ext u;simp only [mf,mu,ta,mem_insert];exact le_iff_eq_or_lt
      have hq:v ∉ univ.filter (fun u : Fin (2*k)=>u < v):=by simp
      rw [hm,sum_insert hq,add_comm]
    rw [h1]
    have hn:univ.filter (fun u : Fin (2*k)=>v < u) =
        univ.filter (fun u : Fin (2*k)=>¬ u ≤ v):=by ext u;simp [not_le]
    rw [hn,sum_filter_add_sum_filter_not]
  ext
  rw [hc,bz τ c h4 α (Fin.rev r) (C r - 1 - j) hp]
  conv_rhs=>rw [hf,Fin.val_rev,bz τ c h4 α r j hj]
  rw [hk r];have hs:=h6 (τ r);have hVτr:V (τ r)=C r:=by simp [V]
  rw [hVτr] at hs;by_cases h0:r.val < k
  · have h2:¬ (Fin.rev r).val < k:=by simp [Fin.val_rev];omega
    rw [dif_neg h2,dif_pos h0]
    have ha:(⟨2*k - 1 - (Fin.rev r).val,by simp [Fin.val_rev];omega⟩ : Fin k)=⟨r.val,h0⟩:=by
      ext;simp [Fin.val_rev];omega
    have ht:C r=c ⟨r.val,h0⟩:=by simp [C,a4,h0]
    have h3:∀ (i:Fin k) (hi:i=⟨r.val,h0⟩) (pf:C r - 1 - j < c i),
        (be (α i) ⟨C r - 1 - j,pf⟩).val =
          C r - 1 - (α ⟨r.val,h0⟩ ⟨j,by omega⟩).val:=by
      rintro _ rfl pf;simp only [ch,Fin.val_rev]
      have hb:Fin.rev (⟨C r - 1 - j,pf⟩ : Fin (c ⟨r.val,h0⟩))=⟨j,by omega⟩:=by
        ext;simp [Fin.val_rev];omega
      rw [hb];have he:=(α ⟨r.val,h0⟩ ⟨j,by omega⟩).isLt;omega
    rw [h3 _ ha _];have he:=(α ⟨r.val,h0⟩ ⟨j,by omega⟩).isLt;change a0 V (τ r).rev + _ = 2*n - (a0 V (τ r) + _ + 1);omega
  · have h2:(Fin.rev r).val < k:=by simp [Fin.val_rev];omega
    rw [dif_pos h2,dif_neg h0]
    have ha:(⟨(Fin.rev r).val,h2⟩ : Fin k)=⟨2*k - 1 - r.val,by omega⟩:=by
      ext;simp [Fin.val_rev];omega
    have ht:C r=c ⟨2*k - 1 - r.val,by omega⟩:=by simp [C,a4,h0]
    have h3:∀ (i:Fin k) (hi:i=⟨2*k - 1 - r.val,by omega⟩) (pf:C r - 1 - j < c i),
        (α i ⟨C r - 1 - j,pf⟩).val =
          C r - 1 - (be (α ⟨2*k - 1 - r.val,by omega⟩) ⟨j,by omega⟩).val:=by
      rintro _ rfl pf;simp only [ch,Fin.val_rev]
      have hb:Fin.rev (⟨j,by omega⟩ : Fin (c ⟨2*k - 1 - r.val,by omega⟩)) =
          ⟨C r - 1 - j,pf⟩:=by
        ext;simp [Fin.val_rev];omega
      rw [hb];have he:=(α ⟨2*k - 1 - r.val,by omega⟩ ⟨C r - 1 - j,pf⟩).isLt;omega
    rw [h3 _ ha _];have he:=(be (α ⟨2*k - 1 - r.val,by omega⟩) ⟨j,by omega⟩).isLt;change a0 V (τ r).rev + _ = 2*n - (a0 V (τ r) + _ + 1);omega
lemma jb {n k : ℕ} {τ:Pm (Fin (2*k))} (hτ:Avoids2413 τ)
    (c:Fin k → ℕ) (hs : ∑ j : Fin k,c j=n)
    (α:(r : Fin k) → Pm (Fin (c r))) (hα : ∀ r,Avoids2413 (α r)) :
    Avoids2413 (ca τ c hs α):=by
  let C:=a4 c;let V:=fun v : Fin (2*k)=>C (τ.symm v);have hc:∑ j : Fin (2*k),C j=2*n:=by rw [dh,hs]
  let σ:=ca τ c hs α
  have h0:∀ x : Fin (2*n),∃ (r:Fin (2*k)) (j:ℕ) (hj:j < C r),
      x.val=a0 C r+j ∧
      (σ x).val=a0 V (τ r) +
        (if h : r.val < k then (α ⟨r.val,h⟩ ⟨j,by simpa [C,a4,h] using hj⟩).val
         else (be (α ⟨2*k - 1 - r.val,by omega⟩) ⟨j,by simpa [C,a4,h] using hj⟩).val):=by
    intro x;set r:=aj C hc x;have hr:a0 C r ≤ x.val ∧ x.val < a0 C r+C r:=a9 C hc x;refine ⟨r,x.val - a0 C r,by omega,by omega,?_⟩
    have hC:x=⟨a0 C r+(x.val - a0 C r),by omega⟩ :=
      fe (by show x.val=a0 C r+(x.val - a0 C r);omega)
    conv_lhs=>rw [hC]
    exact bz τ c hs α r (x.val - a0 C r)
      (by change x.val - a0 C r < C r;omega)
      (by change a0 C r+(x.val - a0 C r) < 2*n;omega)
  have h4:∀ {r₁ r₂ : Fin (2*k)} {x₁ x₂ : Fin (2*n)},
      a0 C r₁ ≤ x₁.val → x₁.val < a0 C r₁+C r₁ →
      a0 C r₂ ≤ x₂.val → x₂.val < a0 C r₂+C r₂ →
      σ x₁ < σ x₂ → τ r₁ ≤ τ r₂:=by
    intro r₁ r₂ x₁ x₂ h1a h1b h2a h2b hlt;rcases h0 x₁ with ⟨r₁',j₁,hj₁,hx₁,hv₁⟩;rcases h0 x₂ with ⟨r₂',j₂,hj₂,hx₂,hv₂⟩
    have hr₁:r₁'=r₁:=(cn C (by rw [hc];exact x₁.isLt)).unique
      ⟨by omega,by omega⟩ ⟨h1a,h1b⟩
    have hr₂:r₂'=r₂:=(cn C (by rw [hc];exact x₂.isLt)).unique
      ⟨by omega,by omega⟩ ⟨h2a,h2b⟩
    subst r₁';subst r₂';by_contra hgt;have hltτ:τ r₂ < τ r₁:=lt_of_not_ge hgt;have hE:=ao V hltτ;have hH:V (τ r₂)=C r₂:=by simp [V]
    have hF:(σ x₂).val < a0 V (τ r₂)+C r₂:=by
      rw [hv₂];split_ifs with h
      · have:=(α ⟨r₂.val,h⟩ ⟨j₂,by simpa [C,a4,h] using hj₂⟩).isLt
        have : C r₂=c ⟨r₂.val,h⟩:=by simp [C,a4,h]
        omega
      · have:=(be (α ⟨2*k - 1 - r₂.val,by omega⟩) ⟨j₂,by simpa [C,a4,h] using hj₂⟩).isLt
        have : C r₂=c ⟨2*k - 1 - r₂.val,by omega⟩:=by simp [C,a4,h]
        omega
    have hG:a0 V (τ r₁) ≤ (σ x₁).val:=by rw [hv₁];omega
    have hσlt:(σ x₁).val < (σ x₂).val:=hlt;omega
  have h5:∀ {r₁ r₂ : Fin (2*k)} {x₁ x₂ : Fin (2*n)},
      a0 C r₁ ≤ x₁.val → x₁.val < a0 C r₁+C r₁ →
      a0 C r₂ ≤ x₂.val → x₂.val < a0 C r₂+C r₂ →
      x₁ < x₂ → r₁ ≤ r₂:=by
    intro r₁ r₂ x₁ x₂ h1a h1b h2a h2b hlt;by_contra hgt;have hE:=ao C (lt_of_not_ge hgt);have : x₁.val < x₂.val:=hlt;omega
  rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩;rcases h0 p with ⟨bp,jp,hjp,hpx,hpv⟩;rcases h0 q with ⟨bq,jq,hjq,hqx,hqv⟩;rcases h0 r with ⟨br,jr,hjr,hrx,hrv⟩;rcases h0 s with ⟨bs,js,hjs,hsx,hsv⟩;have hd:bp ≤ bq:=h5 (by omega) (by omega) (by omega) (by omega) hpq;have ha:bq ≤ br:=h5 (by omega) (by omega) (by omega) (by omega) hqr;have hi:br ≤ bs:=h5 (by omega) (by omega) (by omega) (by omega) hrs;have hk:τ br ≤ τ bp:=h4 (by omega) (by omega) (by omega) (by omega) hrp;have he:τ bp ≤ τ bs:=h4 (by omega) (by omega) (by omega) (by omega) hps;have hm:τ bs ≤ τ bq:=h4 (by omega) (by omega) (by omega) (by omega) hsq;by_cases hf:bp=bs
  ·
    have h1:bq=bp:=le_antisymm (le_trans ha (hf ▸ hi)) hd;have h2:br=bp:=le_antisymm (hf ▸ hi) (le_trans hd ha);have h3:bs=bp:=hf.symm;subst bq;subst br;subst bs;have hw:jp < jq:=by have : p.val < q.val:=hpq;omega
    have hx:jq < jr:=by have : q.val < r.val:=hqr;omega
    have hy:jr < js:=by have : r.val < s.val:=hrs;omega
    have hn:(σ r).val < (σ p).val:=hrp;have hp:(σ p).val < (σ s).val:=hps;have hq:(σ s).val < (σ q).val:=hsq;rw [hrv,hpv] at hn;rw [hpv,hsv] at hp;rw [hsv,hqv] at hq;by_cases h6:bp.val < k
    · simp only [h6,↓reduceDIte] at hn hp hq
      exact hα ⟨bp.val,h6⟩ ⟨⟨jp,by simpa [C,a4,h6] using hjp⟩,
        ⟨jq,by simpa [C,a4,h6] using hjq⟩,
        ⟨jr,by simpa [C,a4,h6] using hjr⟩,
        ⟨js,by simpa [C,a4,h6] using hjs⟩,
        hw,hx,hy,by omega,by omega,by omega⟩
    · simp only [h6,↓reduceDIte] at hn hp hq
      exact e6 (hα ⟨2*k - 1 - bp.val,by omega⟩)
        ⟨⟨jp,by simpa [C,a4,h6] using hjp⟩,
         ⟨jq,by simpa [C,a4,h6] using hjq⟩,
         ⟨jr,by simpa [C,a4,h6] using hjr⟩,
         ⟨js,by simpa [C,a4,h6] using hjs⟩,
         hw,hx,hy,by omega,by omega,by omega⟩
  ·
    have hb:bp ≠ bq:=by
      intro heq;rw [← heq] at hm;have : τ bp=τ bs:=le_antisymm he hm;exact hf (τ.injective this)
    have hg:bq ≠ br:=by
      intro heq;rw [← heq] at hk;have h1:τ bq=τ bp:=le_antisymm hk (le_trans he hm);exact hb (τ.injective h1).symm
    have hh:br ≠ bs:=by
      intro heq;rw [← heq] at he;have : τ br=τ bp:=le_antisymm hk he;have hD:br=bp:=τ.injective this;exact hb (le_antisymm hd (hD ▸ ha))
    have hz:bp < bq:=lt_of_le_of_ne hd hb;have hA:bq < br:=lt_of_le_of_ne ha hg;have hB:br < bs:=lt_of_le_of_ne hi hh;have ht:τ br < τ bp:=lt_of_le_of_ne hk (fun h=>hg (le_antisymm ha (τ.injective h ▸ hd)));have hu:τ bp < τ bs:=lt_of_le_of_ne he (fun h=>hf (τ.injective h));have hv:τ bs < τ bq:=lt_of_le_of_ne hm (fun h=>hh (le_antisymm hi (τ.injective h ▸ ha)));exact hτ ⟨bp,bq,br,bs,hz,hA,hB,ht,hu,hv⟩
lemma j5 {n k : ℕ} {τ:Pm (Fin (2*k))} (hC:RCSimple k τ)
    (c:Fin k → ℕ) (hc : ∀ r,1 ≤ c r) (ha : ∑ j : Fin k,c j=n)
    (α:(r : Fin k) → Pm (Fin (c r)))
    (r:Fin k) :
    bw (ca τ c ha α) (a0 (a4 c) ⟨r.val,by omega⟩) (by
      have h1:a0 (a4 c) ⟨r.val,by omega⟩+c r ≤ n:=by
        have h5:a0 c r+c r ≤ ∑ j : Fin k,c j:=aa c r
        have hE:a0 (a4 c) ⟨r.val,by omega⟩=a0 c r:=by
          unfold a0
          refine sum_bij (fun j hj=>⟨j.val,by
            have:=(mf.mp hj).2;exact lt_trans this r.isLt⟩) ?_ ?_ ?_ ?_
          · intro j hj;simp only [mf,mu,ta] at hj ⊢;exact hj
          · intro j₁ _ j₂ _ h;exact fe (Fin.mk.inj h)
          · intro j hj;simp only [mf,mu,ta] at hj
            exact ⟨⟨j.val,by omega⟩,by simp only [mf,mu,ta,Fin.lt_def];exact hj,rfl⟩
          · intro j hj;simp only [mf,mu,ta] at hj
            have ht:j.val < k:=lt_trans hj r.isLt;simp [a4,ht]
        omega
      have:=hc r;omega) =
    a0 (a4 c) ⟨r.val,by omega⟩+c r - 1:=by
  let C:=a4 c;let V:=fun v : Fin (2*k)=>C (τ.symm v);let σ:=ca τ c ha α;have hi:∑ j : Fin (2*k),C j=2*n:=by rw [dh,ha]
  let r':Fin (2*k):=⟨r.val,by omega⟩;have hV:C r'=c r:=by simp [C,a4,r',r.isLt]
  have hE:a0 C r'=a0 c r:=by
    unfold a0
    refine sum_bij (fun j hj=>⟨j.val,by
      have:=(mf.mp hj).2;exact lt_trans this r.isLt⟩) ?_ ?_ ?_ ?_
    · intro j hj;simp only [mf,mu,ta] at hj ⊢;exact hj
    · intro j₁ _ j₂ _ h;exact fe (Fin.mk.inj h)
    · intro j hj;simp only [mf,mu,ta] at hj
      exact ⟨⟨j.val,by omega⟩,by simp only [mf,mu,ta,Fin.lt_def];exact hj,rfl⟩
    · intro j hj;simp only [mf,mu,ta] at hj
      have ht:j.val < k:=lt_trans hj r.isLt;simp [C,a4,ht]
  have hb:a0 C r' < n:=by
    have:=aa c r;have:=hc r;omega
  have hA:a0 C r'+c r - 1 < n:=by
    have:=aa c r;have:=hc r;omega
  have he:IsIntervalWindow σ (a0 C r') (a0 C r'+c r - 1):=by
    refine ⟨a0 V (τ r'),fun x h1 h2 => ?_⟩
    have hj:x.val - a0 C r' < C r':=by have:=hc r;omega
    have hB:x=⟨a0 C r'+(x.val - a0 C r'),by omega⟩ :=
      fe (by show x.val=a0 C r'+(x.val - a0 C r');omega)
    have hx:x.val - a0 C r' < c ⟨r'.val,r.isLt⟩:=by
      change x.val - a0 C r' < c r;omega
    have hσx:(σ x).val=a0 V (τ r') +
        (α ⟨r'.val,r.isLt⟩ ⟨x.val - a0 C r',hx⟩).val:=by
      conv_lhs=>rw [hB]
      have h:=bz τ c ha α r' (x.val - a0 C r') hj
        (by change a0 C r'+(x.val - a0 C r') < 2*n;omega)
      rw [dif_pos r.isLt] at h;exact h
    rw [hσx];have h5:=(α ⟨r'.val,r.isLt⟩ ⟨x.val - a0 C r',hx⟩).isLt;have v2:c ⟨r'.val,r.isLt⟩=c r:=rfl;have:=hc r;omega
  have hL:=fq σ hb hA (by have:=hc r;omega) he;refine le_antisymm ?_ hL
  by_contra hgt
  push Not at hgt
  set j:=bw σ (a0 C r') hb;have hW:j < n:=fy σ (a0 C r') hb;have hS:a0 C r' ≤ j:=ep σ (a0 C r') hb;have hf:IsIntervalWindow σ (a0 C r') j:=ft σ (a0 C r') hb;set q:=aj C hi ⟨j,by omega⟩;have hq:a0 C q ≤ j ∧ j < a0 C q+C q:=a9 C hi ⟨j,by omega⟩
  have hD:r' < q:=by
    by_contra hle'
    push Not at hle'
    rcases eq_or_lt_of_le hle' with heq | hlt'
    · rw [heq] at hq
      have hX:a0 C r'+c r - 1 < j:=hgt;omega
    · have:=ao C hlt';omega
  have hM:q.val < k:=by
    by_contra hge;have hT:k ≤ q.val:=Nat.le_of_not_lt hge
    have hI:n ≤ a0 C q:=by
      rw [← ha]
      unfold a0
      calc ∑ i : Fin k,c i
          = ∑ u ∈ univ.filter (fun u : Fin (2*k)=>u.val < k),C u:=by
            refine sum_bij (fun i _ => ⟨i.val,by omega⟩) ?_ ?_ ?_ ?_
            · intro i _;simp [i.isLt]
            · intro i₁ _ i₂ _ h;exact fe (Fin.mk.inj h)
            · intro u hu;simp only [mf,mu,ta] at hu
              exact ⟨⟨u.val,hu⟩,mu _,rfl⟩
            · intro i _;simp [C,a4]
        _ ≤ ∑ u ∈ univ.filter (fun u : Fin (2*k)=>u < q),C u:=by
            refine sum_le_sum_of_subset ?_
            intro u hu;simp only [mf,mu,ta] at hu ⊢;exact Fin.lt_def.mpr (by omega)
    omega
  rw [f4 σ (by omega) (by omega)] at hf;rcases hf with ⟨lo,hlo⟩;let Sτ:Finset (Fin (2*k)):=(univ.filter (fun u : Fin (2*k)=>r' ≤ u ∧ u ≤ q)).image τ;have hSτ_ne:Sτ.Nonempty:=⟨τ r',mem_image.mpr ⟨r',by simp [le_of_lt hD],rfl⟩⟩;let h3:=Sτ.min' hSτ_ne;let h4:=Sτ.max' hSτ_ne
  have hτ_intv:∀ v : Fin (2*k),h3 ≤ v → v ≤ h4 → v ∈ Sτ:=by
    intro v hv1 hv2;rcases mem_image.mp (min'_mem Sτ hSτ_ne) with ⟨u₁,hu₁,hτu₁⟩;rcases mem_image.mp (max'_mem Sτ hSτ_ne) with ⟨u₂,hu₂,hτu₂⟩;simp only [mf,mu,ta] at hu₁ hu₂;by_cases hk:v=h3
    · subst hk;exact min'_mem Sτ hSτ_ne
    by_cases hn:v=h4
    · subst hn;exact max'_mem Sτ hSτ_ne
    have hF:h3 < v:=lt_of_le_of_ne hv1 (Ne.symm hk);have hG:v < h4:=lt_of_le_of_ne hv2 hn
    have hd:∀ u : Fin (2*k),1 ≤ C u:=by
      intro u;simp only [C,a4];split_ifs with h <;> exact hc _
    have h6:∀ u : Fin (2*k),r' ≤ u → u ≤ q →
        a0 C r' ≤ a0 C u ∧ a0 C u ≤ j:=by
      intro u hu1 hu2;refine ⟨?_,?_⟩
      · rcases eq_or_lt_of_le hu1 with rfl | h5
        · exact le_refl _
        · have:=ao C h5;omega
      · rcases eq_or_lt_of_le hu2 with rfl | h5
        · exact hq.1
        · have:=ao C h5;omega
    let x₁:Fin (2*n):=⟨a0 C u₁,by have:=h6 u₁ hu₁.1 hu₁.2;omega⟩;let x₂:Fin (2*n):=⟨a0 C u₂,by have:=h6 u₂ hu₂.1 hu₂.2;omega⟩;let w:=τ.symm v
    let xw:Fin (2*n):=⟨a0 C w,by
      have:=aa C w;have:=hd w;omega⟩
    have hσ_val:∀ u : Fin (2*k),(hg:a0 C u < 2*n) →
        a0 V (τ u) ≤ (σ ⟨a0 C u,hg⟩).val ∧
        (σ ⟨a0 C u,hg⟩).val < a0 V (τ u)+C u:=by
      intro u hg;have h0:0 < C u:=hd u;have:=bz τ c ha α u 0 h0 (by simpa using hg);simp only [add_zero] at this;rw [show σ ⟨a0 C u,hg⟩=ca τ c ha α ⟨a0 C u,hg⟩ from rfl,this];change a0 V (τ u) ≤ a0 V (τ u) + _ ∧ a0 V (τ u) + _ < a0 V (τ u)+C u;refine ⟨Nat.le_add_right _ _,?_⟩
      split_ifs with h
      · have h5:=(α ⟨u.val,h⟩ ⟨0,by simpa [C,a4,h] using h0⟩).isLt
        have hN:C u=c ⟨u.val,h⟩:=by simp [C,a4,h]
        omega
      · have h5:=(be (α ⟨2*k - 1 - u.val,by omega⟩)
          ⟨0,by simpa [C,a4,h] using h0⟩).isLt
        have hN:C u=c ⟨2*k - 1 - u.val,by omega⟩:=by simp [C,a4,h]
        omega
    have h1:a0 V h3 ≤ (σ x₁).val ∧ (σ x₁).val < a0 V h3+C u₁:=by
      have:=hσ_val u₁ (by have:=h6 u₁ hu₁.1 hu₁.2;omega);rw [hτu₁] at this;exact this
    have h2:a0 V h4 ≤ (σ x₂).val ∧ (σ x₂).val < a0 V h4+C u₂:=by
      have:=hσ_val u₂ (by have:=h6 u₂ hu₂.1 hu₂.2;omega);rw [hτu₂] at this;exact this
    have hτw:τ w=v:=Equiv.apply_symm_apply τ v
    have hw:a0 V v ≤ (σ xw).val ∧ (σ xw).val < a0 V v+C w:=by
      have:=hσ_val w (by have:=aa C w;have:=hd w;omega);rw [hτw] at this;exact this
    have hY:a0 V h3+V h3 ≤ a0 V v:=ao V hF;have hZ:a0 V v+V v ≤ a0 V h4:=ao V hG;have v3:V h3=C u₁:=by show V (Sτ.min' hSτ_ne)=C u₁;rw [← hτu₁];simp [V]
    have v4:V v=C w:=by rw [← hτw];simp [V]
    have v0:=(hlo x₁).mp (h6 u₁ hu₁.1 hu₁.2);have v1:=(hlo x₂).mp (h6 u₂ hu₂.1 hu₂.2);have hH:lo ≤ (σ xw).val ∧ (σ xw).val ≤ lo+(j - a0 C r'):=by omega
    have hp:=(hlo xw).mpr hH
    have hO:r' ≤ w:=by
      by_contra h5;push Not at h5;have:=ao C h5;have:=hd w;dsimp [xw] at hp;omega
    have hP:w ≤ q:=by
      by_contra h5;push Not at h5;have:=ao C h5;dsimp [xw] at hp;omega
    exact mem_image.mpr ⟨w,by simp [hO,hP],hτw⟩
  have hQ:Sτ.card=q.val - r'.val+1:=by
    rw [card_image_of_injective _ τ.injective]
    have : (univ.filter (fun u : Fin (2*k)=>r' ≤ u ∧ u ≤ q)).card =
        (Icc r'.val q.val).card:=by
      refine card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu;simp only [mf,mu,ta] at hu
        exact mem_Icc.mpr ⟨hu.1,hu.2⟩
      · intro u₁ _ u₂ _ h;exact fe h
      · intro m hm;rw [mem_Icc] at hm
        exact ⟨⟨m,by omega⟩,by simp only [mf,mu,ta,Fin.le_def];exact hm,rfl⟩
    rw [this,Nat.card_Icc];omega
  have hR:Sτ.card=h4.val - h3.val+1:=by
    have : Sτ.card=(Icc h3.val h4.val).card:=by
      refine card_bij (fun v _ => v.val) ?_ ?_ ?_
      · intro v hv
        exact mem_Icc.mpr ⟨min'_le Sτ v hv,le_max' Sτ v hv⟩
      · intro v₁ _ v₂ _ h;exact fe h
      · intro m hm;rw [mem_Icc] at hm
        have hr:m < 2*k:=lt_of_le_of_lt hm.2 h4.isLt;exact ⟨⟨m,hr⟩,hτ_intv ⟨m,hr⟩ hm.1 hm.2,rfl⟩
    have hy:h3.val ≤ h4.val:=min'_le Sτ h4 (max'_mem Sτ hSτ_ne);rw [this,Nat.card_Icc];omega
  have hz:h3.val ≤ h4.val:=min'_le Sτ h4 (max'_mem Sτ hSτ_ne);have hU:h4.val=h3.val+(q.val - r'.val):=by omega
  have hs:IsIntervalWindow τ r'.val q.val:=by
    refine ⟨h3.val,fun u h1 h2 => ?_⟩
    have hh:τ u ∈ Sτ:=mem_image.mpr
      ⟨u,by simp only [mf,mu,ta,Fin.le_def];exact ⟨h1,h2⟩,rfl⟩
    have hJ:h3.val ≤ (τ u).val:=min'_le Sτ (τ u) hh;have hK:(τ u).val ≤ h4.val:=le_max' Sτ (τ u) hh;omega
  exact hC r'.val q.val hD hM hs
lemma fk {n k : ℕ} {τ:Pm (Fin (2*k))} (hb:RCSimple k τ)
    (c:Fin k → ℕ) (hc : ∀ r,1 ≤ c r) (h2 : ∑ j : Fin k,c j=n)
    (α:(r : Fin k) → Pm (Fin (c r))) :
    ∀ t : ℕ,(ht:t ≤ k) →
      bc (ca τ c h2 α)
        (if h : t < k then a0 (a4 c) ⟨t,by omega⟩ else n) =
      ((List.finRange k).drop t).map c:=by
  intro t ht;induction hrem : k - t using Nat.strong_induction_on generalizing t with
  | h d ih =>
    by_cases h3:t < k
    · rw [dif_pos h3]
      let r:Fin k:=⟨t,h3⟩
      have hd:a0 (a4 c) ⟨t,by omega⟩=a0 c r:=by
        unfold a0
        refine sum_bij (fun j hj=>⟨j.val,by
          have:=(mf.mp hj).2;exact lt_trans this r.isLt⟩) ?_ ?_ ?_ ?_
        · intro j hj;simp only [mf,mu,ta] at hj ⊢;exact hj
        · intro j₁ _ j₂ _ h;exact fe (Fin.mk.inj h)
        · intro j hj;simp only [mf,mu,ta] at hj
          exact ⟨⟨j.val,by omega⟩,by simp only [mf,mu,ta,Fin.lt_def];exact hj,rfl⟩
        · intro j hj;simp only [mf,mu,ta] at hj
          have hg:j.val < k:=lt_trans hj r.isLt;simp [a4,hg]
      have h5:a0 (a4 c) ⟨t,by omega⟩ < n:=by
        have:=aa c r;have:=hc r;omega
      unfold bc
      rw [dif_pos h5];have he:=j5 hb c hc h2 α r;dsimp only;rw [he]
      have hf:a0 (a4 c) ⟨t,by omega⟩+c r - 1 -
          a0 (a4 c) ⟨t,by omega⟩+1=c r:=by have:=hc r;omega
      rw [hf]
      have h6:a0 (a4 c) ⟨t,by omega⟩+c r - 1+1 =
          if h : t+1 < k then a0 (a4 c) ⟨t+1,by omega⟩ else n:=by
        have h1:a0 (a4 c) ⟨t,by omega⟩+c r - 1+1=a0 c r+c r:=by
          have:=hc r;omega
        rw [h1];split_ifs with h1'
        · symm
          unfold a0
          have h0:univ.filter (fun j : Fin (2*k)=>j < ⟨t+1,by omega⟩) =
              insert ⟨t,by omega⟩ (univ.filter (fun j : Fin (2*k)=>j < ⟨t,by omega⟩)):=by
            ext j;simp only [mf,mu,ta,mem_insert,
              Fin.lt_def,Fin.ext_iff];omega
          have h4:(⟨t,by omega⟩ : Fin (2*k)) ∉
              univ.filter (fun j : Fin (2*k)=>j < ⟨t,by omega⟩):=by simp
          rw [h0,sum_insert h4,add_comm];have hh:a4 c ⟨t,by omega⟩=c r:=by simp [a4,h3,r]
          rw [hh];exact congrArg (· + c r) hd
        ·
          have hk:t+1=k:=by omega
          rw [← h2]
          unfold a0
          have h0:insert r (univ.filter (fun j : Fin k=>j < r))=univ:=by
            ext j;simp only [mem_insert,mf,mu,ta,
              iff_true,Fin.ext_iff,Fin.lt_def,r];have:=j.isLt;omega
          have h4:r ∉ univ.filter (fun j : Fin k=>j < r):=by simp
          conv_rhs=>rw [← h0,sum_insert h4,add_comm]
      rw [h6,ih (k - (t+1)) (by omega) (t+1) (by omega) rfl]
      have ha:(List.finRange k).drop t=r :: (List.finRange k).drop (t+1):=by
        rw [List.drop_eq_getElem_cons (by simp [h3])];simp [r]
      rw [ha,List.map_cons]
    · have hi:t=k:=by omega
      subst t;rw [dif_neg (lt_irrefl k)]
      unfold bc
      rw [dif_neg (lt_irrefl n)];simp
lemma l8 {n:ℕ} {σ:Pm (Fin (2*n))} (hσ:σ ∈ cw n) :
    ∃ (k:ℕ) (c:Fin k → ℕ) (_hc : ∀ r,1 ≤ c r) (h6 : ∑ r,c r=n)
      (τ:Pm (Fin (2*k))) (_hτ:τ ∈ iu k)
      (α:(r : Fin k) → Pm (Fin (c r))) (_hα : ∀ r,α r ∈ ab (c r)),
      ca τ c h6 α=σ:=by
  simp only [cw,mf,mu,ta] at hσ;rcases hσ with ⟨hRC,hAv⟩;let L:=bc σ 0;let k:=L.length;let c:Fin k → ℕ:=fun r=>L[r.val]
  have hc:∀ r : Fin k,1 ≤ c r:=fun r =>
    jk σ 0 L[r.val] (List.getElem_mem r.isLt)
  have h6:∑ r : Fin k,c r=n:=by
    have h1:∑ r : Fin k,c r=L.sum:=by
      simp [c,k,Fin.sum_univ_getElem]
    rw [h1];simpa [L] using k7 σ 0 (Nat.zero_le n)
  have hq:∀ i : ℕ,(hi:i ≤ n) → ∀ (t:ℕ) (ht:t < (bc σ i).length),
      let hB:=i+((bc σ i).take t).sum;let len:=(bc σ i)[t]
      ∃ (vc:hB < n),hB+len - 1 < n ∧
        bw σ hB vc=hB+len - 1:=by
    intro i hi;induction hrem : n - i using Nat.strong_induction_on generalizing i with
    | h d ih =>
      intro t ht;by_cases h3:i < n
      · have hL:bc σ i=(bw σ i h3 - i+1) ::
            bc σ (bw σ i h3+1):=by
          conv_lhs=>unfold bc
          rw [dif_pos h3]
        cases t with
        | zero =>
          have vj:=ep σ i h3;have vn:=fy σ i h3
          have v3:(bc σ i)[0]=bw σ i h3 - i+1:=by
            simp [hL]
          simp only [List.take_zero,List.sum_nil,add_zero,v3];exact ⟨h3,by omega,by omega⟩
        | succ t' =>
          have vj:=ep σ i h3;have vn:=fy σ i h3
          have vF:t' < (bc σ (bw σ i h3+1)).length:=by
            rw [hL,List.length_cons] at ht;omega
          have v4:=ih (n - (bw σ i h3+1)) (by omega)
            (bw σ i h3+1) (by omega) rfl t' vF
          have vd:i+((bc σ i).take (t'+1)).sum =
              (bw σ i h3+1)+((bc σ (bw σ i h3+1)).take t').sum:=by
            rw [hL,List.take_succ_cons,List.sum_cons];omega
          have vo:(bc σ i)[t'+1] =
              (bc σ (bw σ i h3+1))[t']:=by
            simp [hL]
          dsimp only at v4 ⊢;rw [vd,vo];exact v4
      · have hL:bc σ i=[]:=by unfold bc;rw [dif_neg h3]
        simp [hL] at ht
  let C:=a4 c;have ha:∑ r : Fin (2*k),C r=2*n:=by rw [dh,h6]
  have hd:∀ r : Fin k,a0 c r=(L.take r.val).sum:=by
    intro r
    unfold a0
    have h1:(L.take r.val).sum=∑ j : Fin r.val,L[j.val]:=by
      rw [← Fin.sum_univ_getElem (L.take r.val)];have v3:(L.take r.val).length=r.val:=by simp [k]
      refine sum_bij (fun j _ => ⟨j.val,by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _;exact mu _
      · intro j₁ _ j₂ _ h;exact fe (Fin.mk.inj h)
      · intro j _;exact ⟨⟨j.val,by omega⟩,mu _,rfl⟩
      · intro j _;simp
    rw [h1];refine sum_bij (fun j hj=>⟨j.val,(mf.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _;exact mu _
    · intro j₁ _ j₂ _ h;exact fe (Fin.mk.inj h)
    · intro j _;exact ⟨⟨j.val,lt_trans j.isLt r.isLt⟩,
        by simp only [mf,mu,ta,Fin.lt_def];exact j.isLt,rfl⟩
    · intro j _;rfl
  have h4:∀ r : Fin k,a0 C ⟨r.val,by omega⟩=a0 c r:=by
    intro r;unfold a0
    refine sum_bij (fun j hj=>⟨j.val,lt_trans (mf.mp hj).2 r.isLt⟩)
      ?_ ?_ ?_ ?_
    · intro j hj;simp only [mf,mu,ta] at hj ⊢;exact hj
    · intro j₁ _ j₂ _ h;exact fe (Fin.mk.inj h)
    · intro j hj;simp only [mf,mu,ta] at hj
      exact ⟨⟨j.val,by omega⟩,by simp only [mf,mu,ta,Fin.lt_def];exact hj,rfl⟩
    · intro j hj;simp only [mf,mu,ta] at hj
      have : j.val < k:=lt_trans hj r.isLt;simp [C,a4,this]
  have hQ:∀ r : Fin (2*k),
      IsIntervalWindow σ (a0 C r) (a0 C r+C r - 1):=by
    intro r;by_cases hr:r.val < k
    · let r0:Fin k:=⟨r.val,hr⟩
      have v5:C r=c r0:=by simp [C,a4,hr,r0]
      have vG:a0 C r=a0 c r0:=h4 r0;rcases hq 0 (Nat.zero_le n) r.val hr with ⟨hb1,_,hb2⟩;rw [vG,v5];have hD:=ft σ _ hb1;rw [hb2,zero_add,← hd r0] at hD;exact hD
    ·
      let r':=Fin.rev r;have hV:r'.val < k:=by simp [r',Fin.val_rev];omega
      let r0:Fin k:=⟨r'.val,hV⟩
      have v5:C r=c r0:=by
        change a4 c r=c r0;rw [← ew c r,show r.rev=r' from rfl];simp [a4,hV,r0]
      rcases hq 0 (Nat.zero_le n) r'.val hV with ⟨hb1,_,hb2⟩
      have vH:IsIntervalWindow σ (a0 C r') (a0 C r'+C r' - 1):=by
        rw [h4 r0,show C r'=c r0 by simp [C,a4,hV,r0]];have hD:=ft σ _ hb1;rw [hb2,zero_add,← hd r0] at hD;exact hD
      rcases vH with ⟨lo',hlo'⟩
      have vp:a0 C r+C r+a0 C r'=2*n:=by
        simpa [C,h6,r'] using ek c r
      have h0:1 ≤ C r:=by rw [v5];exact hc r0
      have vq:C r'=C r:=ew c r
      have vA:lo'+(C r - 1) < 2*n:=by
        have hT:(univ.filter (fun x : Fin (2*n) =>
            a0 C r' ≤ x.val ∧ x.val ≤ a0 C r'+C r' - 1)).card ≤
            (Ico lo' (2*n)).card:=by
          refine card_le_card_of_injOn (fun x=>(σ x).val) ?_
            (fun x₁ _ x₂ _ h=>σ.injective (fe h))
          intro x hx;simp only [mem_coe,mf,mu,ta] at hx;rw [mem_coe,mem_Ico];exact ⟨(hlo' x hx.1 hx.2).1,(σ x).isLt⟩
        have v6:(univ.filter (fun x : Fin (2*n) =>
            a0 C r' ≤ x.val ∧ x.val ≤ a0 C r'+C r' - 1)).card=C r:=by
          have : (univ.filter (fun x : Fin (2*n) =>
              a0 C r' ≤ x.val ∧ x.val ≤ a0 C r'+C r' - 1)).card =
              (Icc (a0 C r') (a0 C r'+C r' - 1)).card:=by
            refine card_bij (fun x _ => x.val) ?_ ?_ ?_
            · intro x hx;simp only [mf,mu,ta] at hx
              exact mem_Icc.mpr hx
            · intro x₁ _ x₂ _ h;exact fe h
            · intro m hm;rw [mem_Icc] at hm
              exact ⟨⟨m,by omega⟩,by simp [hm],rfl⟩
          rw [this,Nat.card_Icc];omega
        rw [v6,Nat.card_Ico] at hT;omega
      refine ⟨2*n - 1 - (lo'+(C r - 1)),fun x h1 h2 => ?_⟩
      have vI:=hlo' (Fin.rev x) (by simp [Fin.val_rev];omega) (by simp [Fin.val_rev];omega);rw [hRC x,Fin.val_rev] at vI;have h3:=(σ x).isLt;omega
  have h0:∀ r : Fin (2*k),1 ≤ C r:=by
    intro r;simp only [C,a4];split_ifs with h <;> exact hc _
  let rep:Fin (2*k) → Fin (2*n):=fun r =>
    ⟨a0 C r,by have:=aa C r;have:=h0 r;omega⟩
  have hA:StrictMono rep:=by
    intro r₁ r₂ h;show a0 C r₁ < a0 C r₂;have:=ao C h;have:=h0 r₁;omega
  have hE:FI (fun r : Fin (2*k)=>(σ (rep r)).val) :=
    fun r₁ r₂ h=>hA.injective (σ.injective (fe h))
  let τ:Pm (Fin (2*k)):=dn (fun r=>(σ (rep r)).val) hE
  have hs:∀ r : Fin (2*k),
      ∃ lo : ℕ,∀ x : Fin (2*n),
        (a0 C r ≤ x.val ∧ x.val ≤ a0 C r+C r - 1) ↔
        (lo ≤ (σ x).val ∧ (σ x).val ≤ lo+(C r - 1)):=by
    intro r;have h:=hQ r
    rw [f4 σ (by have:=h0 r;omega)
      (by have:=aa C r;have:=h0 r;omega)] at h
    rcases h with ⟨lo,hlo⟩
    exact ⟨lo,fun x=>by
      have : a0 C r+C r - 1 - a0 C r=C r - 1:=by have:=h0 r;omega
      rw [← this];exact hlo x⟩
  have hf:∀ {r₁ r₂ : Fin (2*k)} {x₁ x₂ : Fin (2*n)},
      a0 C r₁ ≤ x₁.val → x₁.val ≤ a0 C r₁+C r₁ - 1 →
      a0 C r₂ ≤ x₂.val → x₂.val ≤ a0 C r₂+C r₂ - 1 →
      τ r₁ < τ r₂ → (σ x₁).val < (σ x₂).val:=by
    intro r₁ r₂ x₁ x₂ h1a h1b h2a h2b h3;rw [show τ r₁ < τ r₂ ↔ (σ (rep r₁)).val < (σ (rep r₂)).val from cj hE r₁ r₂] at h3;rcases hs r₁ with ⟨lo₁,hlo₁⟩;rcases hs r₂ with ⟨lo₂,hlo₂⟩;have u1:=(hlo₁ (rep r₁)).mp ⟨le_refl _,by dsimp [rep];have:=h0 r₁;omega⟩;have u2:=(hlo₂ (rep r₂)).mp ⟨le_refl _,by dsimp [rep];have:=h0 r₂;omega⟩;have u8:=(hlo₁ x₁).mp ⟨h1a,h1b⟩;have u9:=(hlo₂ x₂).mp ⟨h2a,h2b⟩
    have hC:lo₁+(C r₁ - 1) < lo₂:=by
      by_contra hk
      push Not at hk
      have hR:r₁ ≠ r₂:=by intro heq;subst heq;omega
      let v:=max lo₁ lo₂
      have hJ:v < 2*n:=by
        have vr:=(σ (rep r₂)).isLt;simp only [v];omega
      let y:Fin (2*n):=σ.symm ⟨v,hJ⟩;have hσy:(σ y).val=v:=by simp [y]
      have vJ:a0 C r₁ ≤ y.val ∧ y.val ≤ a0 C r₁+C r₁ - 1 :=
        (hlo₁ y).mpr (by rw [hσy];simp only [v];omega)
      have vK:a0 C r₂ ≤ y.val ∧ y.val ≤ a0 C r₂+C r₂ - 1 :=
        (hlo₂ y).mpr (by rw [hσy];simp only [v];omega)
      exact hR ((cn C (by rw [ha];exact y.isLt)).unique
        ⟨vJ.1,by have:=h0 r₁;omega⟩ ⟨vK.1,by have:=h0 r₂;omega⟩)
    omega
  let V:=fun v : Fin (2*k)=>C (τ.symm v)
  have h5:∀ r : Fin (2*k),∀ x : Fin (2*n),
      (a0 C r ≤ x.val ∧ x.val ≤ a0 C r+C r - 1) →
      a0 V (τ r) ≤ (σ x).val ∧ (σ x).val ≤ a0 V (τ r)+(C r - 1):=by
    intro r x hx;rcases hs r with ⟨lo,hlo⟩
    have hF:lo=a0 V (τ r):=by
      have h1:lo=(univ.filter (fun y : Fin (2*n)=>(σ y).val < lo)).card:=by
        have vL:lo ≤ 2*n:=by
          have:=((hlo x).mp hx).1;omega
        have : (univ.filter (fun y : Fin (2*n)=>(σ y).val < lo)).card =
            (range lo).card:=by
          refine card_bij (fun y _ => (σ y).val) ?_ ?_ ?_
          · intro y hy;simp only [mf,mu,ta] at hy
            exact mr.mpr hy
          · intro y₁ _ y₂ _ h;exact σ.injective (fe h)
          · intro v hv;rw [mr] at hv
            exact ⟨σ.symm ⟨v,by omega⟩,by simp [hv],by simp⟩
        rw [this,card_range]
      rw [h1]
      have ve:(univ.filter (fun y : Fin (2*n)=>(σ y).val < lo)).card =
          ∑ u ∈ univ.filter (fun u : Fin (2*k)=>τ u < τ r),C u:=by
        have hG:univ.filter (fun y : Fin (2*n)=>(σ y).val < lo) =
            (univ.filter (fun u : Fin (2*k)=>τ u < τ r)).biUnion
              (fun u=>univ.filter (fun y : Fin (2*n) =>
                a0 C u ≤ y.val ∧ y.val < a0 C u+C u)):=by
          ext y;simp only [mf,mu,ta,mem_biUnion];constructor
          · intro h3
            set u:=aj C ha y;have hu:a0 C u ≤ y.val ∧ y.val < a0 C u+C u:=a9 C ha y;refine ⟨u,?_,hu⟩
            by_contra hk
            push Not at hk
            rcases eq_or_lt_of_le hk with heq | hlt'
            · have vM:r=u:=τ.injective heq
              rw [← vM] at hu;have vN:=(hlo y).mp ⟨hu.1,by have:=h0 r;omega⟩;omega
            · have:=hf hx.1 hx.2 hu.1 (by have:=h0 u;omega) hlt'
              have hW:=(hlo x).mp hx;omega
          · rintro ⟨u,hτu,hyu⟩
            have ua:=hf hyu.1 (by have:=h0 u;omega) hx.1 hx.2 hτu
            have u3:¬ (lo ≤ (σ y).val ∧ (σ y).val ≤ lo+(C r - 1)):=by
              intro hm;have vO:=(hlo y).mpr hm
              have hK:u=r:=(cn C (by rw [ha];exact y.isLt)).unique
                hyu ⟨vO.1,by have:=h0 r;omega⟩
              subst hK;exact lt_irrefl _ hτu
            have hW:=(hlo x).mp hx;omega
        rw [hG,card_biUnion]
        · refine cg rfl fun u _ => ?_
          have : (univ.filter (fun y : Fin (2*n) =>
              a0 C u ≤ y.val ∧ y.val < a0 C u+C u)).card =
              (Ico (a0 C u) (a0 C u+C u)).card:=by
            refine card_bij (fun y _ => y.val) ?_ ?_ ?_
            · intro y hy;simp only [mf,mu,ta] at hy
              exact mem_Ico.mpr hy
            · intro y₁ _ y₂ _ h;exact fe h
            · intro m hm;rw [mem_Ico] at hm
              have:=aa C u;exact ⟨⟨m,by omega⟩,by simp [hm],rfl⟩
          rw [this,Nat.card_Ico];omega
        · intro u₁ _ u₂ _ hR
          exact disjoint_left.mpr fun y hy₁ hy₂=>by
            simp only [mf,mu,ta] at hy₁ hy₂;exact hR ((cn C (by rw [ha];exact y.isLt)).unique hy₁ hy₂)
      rw [ve];unfold a0;refine sum_bij (fun u _ => τ u) ?_ ?_ ?_ ?_
      · intro u hu;simp only [mf,mu,ta] at hu ⊢;exact hu
      · intro u₁ _ u₂ _ h;exact τ.injective h
      · intro v hv;simp only [mf,mu,ta] at hv
        exact ⟨τ.symm v,by simp [hv],by simp⟩
      · intro u _;simp [V]
    rw [← hF];exact (hlo x).mp hx
  have hτ_Av:Avoids2413 τ:=d6 hAv hA
  have hτ_RC:RCInvariant τ:=by
    have vP:be τ=τ:=by
      refine da (be τ) hE fun r₁ r₂ => ?_
      simp only [ch,Fin.rev_lt_rev]
      have hb:∀ r : Fin (2*k),
          a0 C (Fin.rev r) ≤ (Fin.rev (rep r)).val ∧
          (Fin.rev (rep r)).val ≤ a0 C (Fin.rev r)+C (Fin.rev r) - 1:=by
        intro r
        have vQ:a0 C r+C r+a0 C (Fin.rev r)=2*n:=by
          simpa [C,h6] using ek c r
        have vq:C (Fin.rev r)=C r:=ew c r;have:=h0 r;have hY:(rep r).val=a0 C r:=rfl;rw [Fin.val_rev,hY];omega
      constructor
      · intro h3
        have hU:=hf (hb r₂).1 (hb r₂).2 (hb r₁).1 (hb r₁).2 h3;rw [hRC (rep r₂),hRC (rep r₁),Fin.val_rev,Fin.val_rev] at hU;have:=(σ (rep r₁)).isLt;have:=(σ (rep r₂)).isLt;omega
      · intro h3
        by_contra hk
        push Not at hk
        rcases eq_or_lt_of_le hk with heq | hlt'
        · have : r₁=r₂:=Fin.rev_injective (τ.injective heq)
          subst this;exact lt_irrefl _ h3
        · have hU:=hf (hb r₁).1 (hb r₁).2 (hb r₂).1 (hb r₂).2 hlt'
          rw [hRC (rep r₁),hRC (rep r₂),Fin.val_rev,Fin.val_rev] at hU;have:=(σ (rep r₁)).isLt;have:=(σ (rep r₂)).isLt;omega
    intro r;have:=congrArg (fun π=>π (Fin.rev r)) vP;simpa [ch] using this.symm
  have hτ_Simp:RCSimple k τ:=by
    intro i j hij hjk ⟨lo_τ,hlo_τ⟩;let ri:Fin (2*k):=⟨i,by omega⟩;let rj:Fin (2*k):=⟨j,by omega⟩;have hF:=(f4 τ (le_of_lt hij) (by omega)).mp ⟨lo_τ,hlo_τ⟩;rcases hF with ⟨lo',hlo'⟩
    have hZ:lo'+(j - i) < 2*k:=by
      have:=((hlo' ri).mp ⟨le_refl _,le_of_lt hij⟩);by_contra hk
      have hT:(univ.filter (fun u : Fin (2*k)=>i ≤ u.val ∧ u.val ≤ j)).card ≤
          (Ico lo' (2*k)).card:=by
        refine card_le_card_of_injOn (fun u=>(τ u).val) ?_
          (fun u₁ _ u₂ _ h=>τ.injective (fe h))
        intro u hu;simp only [mem_coe,mf,mu,ta] at hu;rw [mem_coe,mem_Ico];exact ⟨((hlo' u).mp hu).1,(τ u).isLt⟩
      have v6:(univ.filter (fun u : Fin (2*k)=>i ≤ u.val ∧ u.val ≤ j)).card=j - i+1:=by
        have : (univ.filter (fun u : Fin (2*k)=>i ≤ u.val ∧ u.val ≤ j)).card =
            (Icc i j).card:=by
          refine card_bij (fun u _ => u.val) ?_ ?_ ?_
          · intro u hu;simp only [mf,mu,ta] at hu
            exact mem_Icc.mpr hu
          · intro u₁ _ u₂ _ h;exact fe h
          · intro m hm;rw [mem_Icc] at hm
            exact ⟨⟨m,by omega⟩,by simp [hm],rfl⟩
        rw [this,Nat.card_Icc];omega
      rw [v6,Nat.card_Ico] at hT;omega
    let vlo:Fin (2*k):=⟨lo',by omega⟩;let vhi:Fin (2*k):=⟨lo'+(j - i),hZ⟩
    have vB:a0 C rj+C rj - a0 C ri =
        a0 V vhi+V vhi - a0 V vlo:=by
      have vR:a0 C rj+C rj - a0 C ri =
          ∑ u ∈ univ.filter (fun u : Fin (2*k)=>i ≤ u.val ∧ u.val ≤ j),C u:=by
        have hC:Disjoint (univ.filter (fun u : Fin (2*k)=>u.val < i))
            (univ.filter (fun u : Fin (2*k)=>i ≤ u.val ∧ u.val ≤ j)):=by
          rw [disjoint_left];intro u h1 h2;simp only [mf,mu,ta] at h1 h2;omega
        have hH:univ.filter (fun u : Fin (2*k)=>u.val < i) ∪
            univ.filter (fun u : Fin (2*k)=>i ≤ u.val ∧ u.val ≤ j) =
            univ.filter (fun u : Fin (2*k)=>u.val ≤ j):=by
          ext u;simp only [mem_union,mf,mu,ta];omega
        have hz:∑ u ∈ univ.filter (fun u : Fin (2*k)=>u.val ≤ j),C u =
            a0 C rj+C rj:=by
          unfold a0
          have hG:univ.filter (fun u : Fin (2*k)=>u.val ≤ j) =
              insert rj (univ.filter (fun u : Fin (2*k)=>u < rj)):=by
            ext u;simp only [mf,mu,ta,mem_insert,
              Fin.lt_def,Fin.ext_iff,rj];omega
          have v7:rj ∉ univ.filter (fun u : Fin (2*k)=>u < rj):=by simp
          rw [hG,sum_insert v7,add_comm]
        have h1:=sum_union hC (f:=C);rw [hH,hz] at h1;have vS:∑ u ∈ univ.filter (fun u : Fin (2*k)=>u.val < i),C u=a0 C ri:=rfl;rw [vS] at h1;omega
      have vT:a0 V vhi+V vhi - a0 V vlo =
          ∑ v ∈ univ.filter (fun v : Fin (2*k)=>lo' ≤ v.val ∧ v.val ≤ lo'+(j - i)),V v:=by
        have hC:Disjoint (univ.filter (fun v : Fin (2*k)=>v.val < lo'))
            (univ.filter (fun v : Fin (2*k)=>lo' ≤ v.val ∧ v.val ≤ lo'+(j - i))):=by
          rw [disjoint_left];intro v h1 h2;simp only [mf,mu,ta] at h1 h2;omega
        have hH:univ.filter (fun v : Fin (2*k)=>v.val < lo') ∪
            univ.filter (fun v : Fin (2*k)=>lo' ≤ v.val ∧ v.val ≤ lo'+(j - i)) =
            univ.filter (fun v : Fin (2*k)=>v.val ≤ lo'+(j - i)):=by
          ext v;simp only [mem_union,mf,mu,ta];omega
        have hz:∑ v ∈ univ.filter (fun v : Fin (2*k)=>v.val ≤ lo'+(j - i)),V v =
            a0 V vhi+V vhi:=by
          unfold a0
          have hG:univ.filter (fun v : Fin (2*k)=>v.val ≤ lo'+(j - i)) =
              insert vhi (univ.filter (fun v : Fin (2*k)=>v < vhi)):=by
            ext v;simp only [mf,mu,ta,mem_insert,
              Fin.lt_def,Fin.ext_iff,vhi];omega
          have v7:vhi ∉ univ.filter (fun v : Fin (2*k)=>v < vhi):=by simp
          rw [hG,sum_insert v7,add_comm]
        have h1:=sum_union hC (f:=V);rw [hH,hz] at h1;have vs:∑ v ∈ univ.filter (fun v : Fin (2*k)=>v.val < lo'),V v=a0 V vlo:=rfl;rw [vs] at h1;omega
      rw [vR,vT];refine sum_bij (fun u _ => τ u) ?_ ?_ ?_ ?_
      · intro u hu;simp only [mf,mu,ta] at hu ⊢
        exact (hlo' u).mp hu
      · intro u₁ _ u₂ _ h;exact τ.injective h
      · intro v hv;simp only [mf,mu,ta] at hv
        refine ⟨τ.symm v,?_,by simp⟩
        simp only [mf,mu,ta];exact (hlo' (τ.symm v)).mpr (by simpa using hv)
      · intro u _;simp [V]
    have vt:IsIntervalWindow σ (a0 C ri) (a0 C rj+C rj - 1):=by
      refine ⟨a0 V vlo,fun x h1 h2 => ?_⟩
      set u:=aj C ha x;have hu:a0 C u ≤ x.val ∧ x.val < a0 C u+C u:=a9 C ha x
      have vU:i ≤ u.val:=by
        by_contra h3;push Not at h3;have:=ao C (show u < ri from h3);omega
      have vV:u.val ≤ j:=by
        by_contra hgt;push Not at hgt;have:=ao C (show rj < u from hgt);have:=h0 rj;omega
      have hτu:=(hlo' u).mp ⟨vU,vV⟩;have vW:=h5 u x ⟨hu.1,by have:=h0 u;omega⟩
      have hk:a0 V vlo ≤ a0 V (τ u):=by
        rcases eq_or_lt_of_le (show vlo ≤ τ u from hτu.1) with heq | h3
        · rw [heq]
        · have:=ao V h3;omega
      have vj:a0 V (τ u)+C u ≤ a0 V vhi+V vhi:=by
        have vk:V (τ u)=C u:=by simp [V]
        rcases eq_or_lt_of_le (show τ u ≤ vhi from hτu.2) with heq | h3
        · rw [heq,← vk,heq]
        · have:=ao V h3;omega
      have vu:=h0 u;have vv:=h0 rj;have vX:=ao C (show ri < rj from hij);have vw:=h0 ri;have vl:1 ≤ V vhi:=h0 (τ.symm vhi)
      have u4:a0 V vlo ≤ a0 V vhi:=by
        rcases eq_or_lt_of_le (show vlo ≤ vhi from by simp [Fin.le_def,vlo,vhi]) with heq | h3
        · rw [heq]
        · have:=ao V h3;omega
      omega
    let r0:Fin k:=⟨i,by omega⟩;let rj0:Fin k:=⟨j,hjk⟩;rcases hq 0 (Nat.zero_le n) i (by change i < k;omega) with ⟨hb1,_,hb2⟩;have vf:a0 C ri=a0 c r0:=h4 r0;have u5:a0 C rj=a0 c rj0:=h4 rj0;have ub:C rj=c rj0:=by simp [C,a4,rj,rj0,hjk]
    have uc:C ri=c r0:=by simp [C,a4,ri,r0,(by omega : i < k)]
    have hg:0+((bc σ 0).take i).sum=a0 C ri:=by
      rw [zero_add,vf];exact (hd r0).symm
    have v0:a0 C rj+C rj - 1 < n:=by
      have:=aa c rj0;have:=hc rj0;omega
    have vm:=ao C (show ri < rj from hij);have vC:=h0 rj;have vD:=h0 ri
    have hI:=fq σ hb1 v0
      (by rw [hg];omega) (by rw [hg];exact vt)
    rw [hb2,hg] at hI;change a0 C rj+C rj - 1 ≤ a0 C ri+c r0 - 1 at hI;omega
  let α:(r:Fin k) → Pm (Fin (c r)):=fun r =>
    let r':Fin (2*k):=⟨r.val,by omega⟩;have v8:C r'=c r:=by simp [C,a4,r',r.isLt]
    have v9:a0 C r'=a0 c r:=h4 r
    let e:Fin (c r) → Fin (2*n):=fun j =>
      ⟨a0 C r'+j.val,by
        have:=aa c r;have:=j.isLt;omega⟩
    have he:StrictMono e:=fun j₁ j₂ h=>by show a0 C r'+j₁.val < a0 C r'+j₂.val;exact Nat.add_lt_add_left h _
    dn (fun j=>(σ (e j)).val) (fun j₁ j₂ h=>he.injective (σ.injective (fe h)))
  have hα_Av:∀ r : Fin k,α r ∈ ab (c r):=by
    intro r;simp only [ab,mf,mu,ta];exact d6 hAv (fun j₁ j₂ h=>Nat.add_lt_add_left h _)
  refine ⟨k,c,hc,h6,τ,by simp [iu,hτ_RC,hτ_Simp,hτ_Av],α,hα_Av,?_⟩
  ext x;set r:=aj C ha x;have hr:a0 C r ≤ x.val ∧ x.val < a0 C r+C r:=a9 C ha x;set j:=x.val - a0 C r;have hj:j < C r:=by omega
  have hM:x=⟨a0 C r+j,by omega⟩:=fe (by show x.val=a0 C r+j;omega)
  conv_lhs=>rw [hM]
  rw [bz τ c h6 α r j hj];have hW:=h5 r x ⟨hr.1,by have:=h0 r;omega⟩
  have hn:∀ (r0:Fin k) (j0:ℕ) (hX:j0 < c r0),
      let r':Fin (2*k):=⟨r0.val,by omega⟩;have v8:C r'=c r0:=by simp [C,a4,r',r0.isLt]
      have v9:a0 C r'=a0 c r0:=h4 r0
      have hh:a0 C r'+j0 < 2*n:=by
        have:=aa c r0;omega
      (σ ⟨a0 C r'+j0,hh⟩).val =
        a0 V (τ r')+(α r0 ⟨j0,hX⟩).val:=by
    intro r0 j0 hX;dsimp only;let r':Fin (2*k):=⟨r0.val,by omega⟩;have v8:C r'=c r0:=by simp [C,a4,r',r0.isLt]
    have v9:a0 C r'=a0 c r0:=h4 r0;have hh:a0 C r'+j0 < 2*n:=by have:=aa c r0;omega
    have vg:(α r0 ⟨j0,hX⟩).val =
        (σ ⟨a0 C r'+j0,hh⟩).val - a0 V (τ r'):=by
      have va:=h5 r' ⟨a0 C r'+j0,hh⟩ ⟨by dsimp;omega,by dsimp;omega⟩
      have vx:(univ.filter (fun t : Fin (c r0) =>
          (σ ⟨a0 C r'+t.val,by have:=aa c r0;have:=t.isLt;omega⟩).val <
          (σ ⟨a0 C r'+j0,hh⟩).val)).card =
          (Ico (a0 V (τ r')) (σ ⟨a0 C r'+j0,hh⟩).val).card:=by
        refine card_bij
          (fun t _ => (σ ⟨a0 C r'+t.val,by have:=aa c r0;have:=t.isLt;omega⟩).val)
          ?_ ?_ ?_
        · intro t ht
          simp only [mf,mu,ta] at ht;rw [mem_Ico]
          have vh:=h5 r'
            ⟨a0 C r'+t.val,by have:=aa c r0;have:=t.isLt;omega⟩
            ⟨by dsimp;omega,by dsimp;have:=t.isLt;omega⟩
          exact ⟨vh.1,ht⟩
        · intro t₁ _ t₂ _ heq
          have vy:=σ.injective (fe heq);have vz:=congrArg Fin.val vy;dsimp at vz;exact fe (by omega)
        · intro v hv
          rw [mem_Ico] at hv;have hJ:v < 2*n:=lt_trans hv.2 (σ _).isLt;let y:=σ.symm ⟨v,hJ⟩
          have vY:a0 C r' ≤ y.val ∧ y.val ≤ a0 C r'+C r' - 1:=by
            set u:=aj C ha y;have hu:a0 C u ≤ y.val ∧ y.val < a0 C u+C u:=a9 C ha y
            have hK:u=r':=by
              by_contra hR;have hσy:(σ y).val=v:=by simp [y]
              rcases lt_or_gt_of_ne (fun h=>hR (τ.injective h)) with h3 | hgt
              · have:=h5 u y ⟨hu.1,by have:=h0 u;omega⟩
                have vm:=ao V h3;have vk:V (τ u)=C u:=by simp [V]
                omega
              · have:=h5 u y ⟨hu.1,by have:=h0 u;omega⟩
                have vm:=ao V hgt;have ud:V (τ r')=C r':=by simp [V]
                omega
            rw [hK] at hu;exact ⟨hu.1,by have:=h0 r';omega⟩
          refine ⟨⟨y.val - a0 C r',by omega⟩,?_,?_⟩
          · simp only [mf,mu,ta]
            have hN:(⟨a0 C r'+(y.val - a0 C r'),by
                have:=aa c r0;omega⟩ : Fin (2*n))=y :=
              fe (by show a0 C r'+(y.val - a0 C r')=y.val;omega)
            rw [hN];simp [y,hv.2]
          · have hN:(⟨a0 C r'+(y.val - a0 C r'),by
                have:=aa c r0;omega⟩ : Fin (2*n))=y :=
              fe (by show a0 C r'+(y.val - a0 C r')=y.val;omega)
            rw [hN];simp [y]
      change (univ.filter (fun t : Fin (c r0) =>
          (σ ⟨a0 C r'+t.val,by have:=aa c r0;have:=t.isLt;omega⟩).val <
          (σ ⟨a0 C r'+j0,hh⟩).val)).card =
        (σ ⟨a0 C r'+j0,hh⟩).val - a0 V (τ r')
      rw [vx,Nat.card_Ico]
    have va:=h5 r' ⟨a0 C r'+j0,hh⟩ ⟨by dsimp;omega,by dsimp;omega⟩;change (σ ⟨a0 C r'+j0,hh⟩).val=a0 V (τ r')+(α r0 ⟨j0,hX⟩).val;rw [vg];omega
  by_cases hS:r.val < k
  · rw [dif_pos hS]
    have hO:=hn ⟨r.val,hS⟩ j (by simpa [C,a4,hS] using hj);have hP:(⟨r.val,by omega⟩ : Fin (2*k))=r:=fe rfl;rw [hM];simpa [hP] using hO.symm
  ·
    rw [dif_neg hS];have v1:=g2 hτ_RC c h6 α
    have u6:a0 C r+C r+a0 C (Fin.rev r)=2*n:=by
      simpa [C,h6] using ek c r
    have v2:(ca τ c h6 α (Fin.rev x)).val=(σ (Fin.rev x)).val:=by
      have vb:Fin.rev x=⟨a0 C (Fin.rev r)+(C r - 1 - j),by omega⟩:=by
        ext;show (Fin.rev x).val=a0 C (Fin.rev r)+(C r - 1 - j)
        rw [Fin.val_rev];omega
      have hp:(Fin.rev r).val < k:=by simp [Fin.val_rev];omega
      have vZ:C r - 1 - j < C (Fin.rev r):=by
        change C r - 1 - j < a4 c (Fin.rev r);rw [ew];change C r - 1 - j < C r;omega
      have vE:C (Fin.rev r)=c ⟨(Fin.rev r).val,hp⟩:=by
        change a4 c (Fin.rev r) = _;unfold a4;rw [dif_pos hp]
      rw [vb,bz τ c h6 α (Fin.rev r) (C r - 1 - j) vZ,dif_pos hp];have hO:=hn ⟨(Fin.rev r).val,hp⟩ (C r - 1 - j) (by omega);have hP:(⟨(Fin.rev r).val,by omega⟩ : Fin (2*k))=Fin.rev r:=fe rfl;dsimp only at hO
      have u0:(⟨a0 C (Fin.rev r)+(C r - 1 - j),by omega⟩ : Fin (2*n)) =
          ⟨a0 C ⟨(Fin.rev r).val,by omega⟩+(C r - 1 - j),
            by rw [hP];omega⟩ :=
        fe (by show a0 C (Fin.rev r)+(C r - 1 - j)=a0 C ⟨(Fin.rev r).val,by omega⟩+(C r - 1 - j);rw [hP])
      rw [u0,hO]
    have h1:=congrArg Fin.val (v1 x);have h2:=congrArg Fin.val (hRC x);rw [v2,h2] at h1;simp only [Fin.val_rev] at h1;have u7:=(ca τ c h6 α x).isLt;have vr:=(σ x).isLt;have vi:(ca τ c h6 α x).val=(σ x).val:=by omega
    rw [← vi,hM,bz τ c h6 α r j hj,dif_neg hS]
lemma ji {n:ℕ}
    {k₁ k₂ : ℕ} {c₁:Fin k₁ → ℕ} {c₂:Fin k₂ → ℕ}
    (hc₁ : ∀ r,1 ≤ c₁ r) (hsum₁ : ∑ r,c₁ r=n)
    (hc₂ : ∀ r,1 ≤ c₂ r) (hsum₂ : ∑ r,c₂ r=n)
    {τ₁:Pm (Fin (2*k₁))} (hSimp₁:RCSimple k₁ τ₁)
    {τ₂:Pm (Fin (2*k₂))} (hSimp₂:RCSimple k₂ τ₂)
    {α₁:(r : Fin k₁) → Pm (Fin (c₁ r))}
    {α₂:(r : Fin k₂) → Pm (Fin (c₂ r))}
    (hd:ca τ₁ c₁ hsum₁ α₁=ca τ₂ c₂ hsum₂ α₂) :
    ∃ (hk:k₁=k₂),
      (∀ r : Fin k₁,c₁ r=c₂ ⟨r.val,hk ▸ r.isLt⟩) ∧
      (∀ r : Fin (2*k₁),(τ₁ r).val=(τ₂ ⟨r.val,by omega⟩).val) ∧
      (∀ (r:Fin k₁) (j:ℕ) (hj₁:j < c₁ r) (hj₂:j < c₂ ⟨r.val,hk ▸ r.isLt⟩),
        (α₁ r ⟨j,hj₁⟩).val=(α₂ ⟨r.val,hk ▸ r.isLt⟩ ⟨j,hj₂⟩).val):=by
  have hn:=fk hSimp₁ c₁ hc₁ hsum₁ α₁ 0 (Nat.zero_le k₁);have hr:=fk hSimp₂ c₂ hc₂ hsum₂ α₂ 0 (Nat.zero_le k₂)
  have hs:(if h : 0 < k₁ then a0 (a4 c₁) ⟨0,by omega⟩ else n) =
      (if h : 0 < k₂ then a0 (a4 c₂) ⟨0,by omega⟩ else n):=by
    by_cases h1:0 < k₁ <;> by_cases h2:0 < k₂
    · rw [dif_pos h1,dif_pos h2]
      have hz:∀ {m:ℕ} (f:Fin m → ℕ) (hm:0 < m),a0 f ⟨0,hm⟩=0:=by
        intro m f hm;unfold a0
        have : univ.filter (fun j : Fin m=>j < ⟨0,hm⟩)=∅:=by
          ext j;simp only [mf,mu,ta,notMem_empty,
            iff_false,not_lt,Fin.le_def];exact Nat.zero_le j.val
        rw [this];simp
      rw [hz,hz]
    · have ht:k₂=0:=by omega
      subst ht;simp at hsum₂;subst hsum₂;have:=hc₁ ⟨0,h1⟩
      have ha:c₁ ⟨0,h1⟩ ≤ ∑ r : Fin k₁,c₁ r :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mu _)
      omega
    · have hu:k₁=0:=by omega
      subst hu;simp at hsum₁;subst hsum₁;have:=hc₂ ⟨0,h2⟩
      have ha:c₂ ⟨0,h2⟩ ≤ ∑ r : Fin k₂,c₂ r :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mu _)
      omega
    · rw [dif_neg h1,dif_neg h2]
  rw [hd,hs] at hn
  have h4:(List.finRange k₁).map c₁=(List.finRange k₂).map c₂:=by
    simpa [List.drop_zero] using hn.symm.trans hr
  have hk:k₁=k₂:=by
    have:=congrArg List.length h4;simpa using this
  subst hk
  have he:c₁=c₂:=by
    funext r;have:=congrArg (fun l=>l[r.val]?) h4;simpa using this
  subst he
  have hτ_eq:τ₁=τ₂:=by
    let C:=a4 c₁;have hg:∑ r : Fin (2*k₁),C r=2*n:=by rw [dh,hsum₁]
    have h3:∀ r : Fin (2*k₁),1 ≤ C r:=fun r=>by
      simp only [C,a4];split_ifs <;> exact hc₁ _
    let f:Fin (2*k₁) → ℕ:=fun r =>
      (ca τ₁ c₁ hsum₁ α₁ ⟨a0 C r,by have:=aa C r;have:=h3 r;omega⟩).val
    have hf:FI f:=by
      intro r₁ r₂ h;have hq:=(ca τ₁ c₁ hsum₁ α₁).injective (fe h);have h6:=congrArg Fin.val hq;dsimp at h6;rcases lt_trichotomy r₁ r₂ with h5 | heq' | hgt
      · have:=ao C h5;have:=h3 r₁;omega
      · exact heq'
      · have:=ao C hgt;have:=h3 r₂;omega
    have hb:∀ (τ:Pm (Fin (2*k₁))) (α:(r : Fin k₁) → Pm (Fin (c₁ r)))
        (r₁ r₂ : Fin (2*k₁)),
        τ r₁ < τ r₂ ↔
          (ca τ c₁ hsum₁ α ⟨a0 C r₁,by have:=aa C r₁;have:=h3 r₁;omega⟩).val <
          (ca τ c₁ hsum₁ α ⟨a0 C r₂,by have:=aa C r₂;have:=h3 r₂;omega⟩).val:=by
      intro τ α r₁ r₂;let V:=fun v : Fin (2*k₁)=>C (τ.symm v)
      have hv:∀ r : Fin (2*k₁),
          a0 V (τ r) ≤ (ca τ c₁ hsum₁ α ⟨a0 C r,by have:=aa C r;have:=h3 r;omega⟩).val ∧
          (ca τ c₁ hsum₁ α ⟨a0 C r,by have:=aa C r;have:=h3 r;omega⟩).val <
            a0 V (τ r)+C r:=by
        intro r;have h0:0 < C r:=h3 r
        have h:=bz τ c₁ hsum₁ α r 0 h0
          (by have:=aa C r;change a0 C r+0 < 2*n;omega)
        simp only [add_zero] at h;rw [h];change a0 V (τ r) ≤ a0 V (τ r) + _ ∧ a0 V (τ r) + _ < a0 V (τ r)+C r;refine ⟨Nat.le_add_right _ _,?_⟩
        split_ifs with hrk
        · have h5:=(α ⟨r.val,hrk⟩ ⟨0,by simpa [C,a4,hrk] using h0⟩).isLt
          have : C r=c₁ ⟨r.val,hrk⟩:=by simp [C,a4,hrk]
          omega
        · have h5:=(be (α ⟨2*k₁ - 1 - r.val,by omega⟩)
            ⟨0,by simpa [C,a4,hrk] using h0⟩).isLt
          have : C r=c₁ ⟨2*k₁ - 1 - r.val,by omega⟩:=by simp [C,a4,hrk]
          omega
      have h1:=hv r₁;have h2:=hv r₂;constructor
      · intro h5
        have hw:=ao V h5;have hy:V (τ r₁)=C r₁:=by simp [V]
        omega
      · intro h5
        by_contra ha;push Not at ha;rcases eq_or_lt_of_le ha with heq' | hlt'
        · have : r₁=r₂:=τ.injective heq'.symm;subst this;omega
        · have hw:=ao V hlt'
          have hA:V (τ r₂)=C r₂:=by simp [V]
          omega
    exact (da τ₁ hf (hb τ₁ α₁)).trans
      (da τ₂ hf (fun r₁ r₂=>by rw [hb τ₂ α₂ r₁ r₂,← hd])).symm
  subst hτ_eq;refine ⟨rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro r j hj₁ hj₂;let r':Fin (2*k₁):=⟨r.val,by omega⟩;have hg:∑ i : Fin (2*k₁),a4 c₁ i=2*n:=by rw [dh,hsum₁]
  have hp:j < a4 c₁ r':=by simpa [a4,r',r.isLt] using hj₁
  have hx:a0 (a4 c₁) r'+j < 2*n:=by
    have:=aa (a4 c₁) r';omega
  have h6:=congrArg (fun π=>(π ⟨a0 (a4 c₁) r'+j,hx⟩).val) hd
  rw [bz τ₁ c₁ hsum₁ α₁ r' j hp hx,
      bz τ₁ c₁ hsum₁ α₂ r' j hp hx,dif_pos r.isLt,dif_pos r.isLt] at h6
  have h1:∀ (i:Fin k₁) (hi:i=r) (pf:j < c₁ i),
      (α₁ i ⟨j,pf⟩).val=(α₁ r ⟨j,hj₁⟩).val:=by rintro _ rfl _;rfl
  have h2:∀ (i:Fin k₁) (hi:i=r) (pf:j < c₁ i),
      (α₂ i ⟨j,pf⟩).val=(α₂ r ⟨j,hj₂⟩).val:=by rintro _ rfl _;rfl
  have hc:(⟨r'.val,r.isLt⟩ : Fin k₁)=r:=fe rfl;rw [h1 _ hc _,h2 _ hc _] at h6
  have hh:(α₂ ⟨r.val,r.isLt⟩ ⟨j,hj₂⟩).val=(α₂ r ⟨j,hj₂⟩).val :=
    h2 ⟨r.val,r.isLt⟩ (fe rfl) hj₂
  rw [hh];omega
lemma kf (k n : ℕ) :
    coeff n (c2 ^ k) =
      ∑ c ∈ (univ:Finset (Fin k → Fin (n+1))).filter
        (fun c=>(∀ r,1 ≤ (c r).val) ∧ ∑ r,(c r).val=n),
        ∏ r : Fin k,((ab (c r).val).card : ℚ):=by
  induction k generalizing n with
  | zero =>
    by_cases hn:n=0
    · subst hn
      simp only [pow_zero,coeff_one,↓reduceIte]
      have h1:(univ.filter (fun c : Fin 0 → Fin 1 =>
          (∀ r : Fin 0,1 ≤ (c r).val) ∧ ∑ r : Fin 0,(c r).val=0))=univ:=by
        ext c;simp
      rw [h1];simp
    · simp only [pow_zero,coeff_one,if_neg hn]
      symm;refine sz fun c hc => ?_
      simp only [mf,mu,ta,univ_eq_empty,
        sum_empty] at hc
      omega
  | succ k ih =>
    rw [pow_succ,coeff_mul]
    have hL :
        ∑ p ∈ AD n,
          coeff p.1 (c2 ^ k)*coeff p.2 c2 =
        ∑ p ∈ AD n,
          (∑ c ∈ (univ:Finset (Fin k → Fin (p.1+1))).filter
            (fun c=>(∀ r,1 ≤ (c r).val) ∧ ∑ r,(c r).val=p.1),
            (∏ r : Fin k,((ab (c r).val).card : ℚ))*coeff p.2 c2):=by
      refine cg rfl fun p _ => ?_
      rw [ih p.1,sum_mul]
    rw [hL,sum_sigma']
    refine sum_bij_ne_zero
      (fun x hx _ => fun r : Fin (k+1) =>
        if h : r.val < k then
          (⟨(x.2 ⟨r.val,h⟩).val,by
            simp only [ms,a5,mf,mu,ta] at hx;have:=(x.2 ⟨r.val,h⟩).isLt;omega⟩ : Fin (n+1))
        else
          (⟨x.1.2,by
            simp only [ms,a5] at hx;omega⟩ : Fin (n+1)))
      ?_ ?_ ?_ ?_
    · intro x hx hne
      simp only [ms,a5,mf,mu,ta] at hx ⊢;have h5:x.1.2 ≠ 0:=by intro h0;simp [h0,c2] at hne
      refine ⟨fun r => ?_,?_⟩
      · split_ifs with h
        · exact hx.2.1 ⟨r.val,h⟩
        · dsimp only;omega
      · rw [Fin.sum_univ_castSucc]
        have h1:∑ i : Fin k,(if h : (i.castSucc).val < k then
              (⟨(x.2 ⟨(i.castSucc).val,h⟩).val,by have:=(x.2 ⟨(i.castSucc).val,h⟩).isLt;omega⟩ : Fin (n+1))
            else ⟨x.1.2,by omega⟩).val=∑ i : Fin k,(x.2 i).val:=by
          refine cg rfl fun i _ => ?_
          simp only [Fin.val_castSucc,i.isLt,↓reduceDIte]
        have h2:(if h : (Fin.last k).val < k then
              (⟨(x.2 ⟨(Fin.last k).val,h⟩).val,by have:=(x.2 ⟨(Fin.last k).val,h⟩).isLt;omega⟩ : Fin (n+1))
            else ⟨x.1.2,by omega⟩).val=x.1.2:=by
          simp only [Fin.val_last,lt_irrefl,↓reduceDIte]
        rw [h1,h2,hx.2.2];exact hx.1
    · intro x₁ hx₁ hne₁ x₂ hx₂ hne₂ heq
      simp only [ms,a5,mf,mu,ta] at hx₁ hx₂;have h4:=congrArg (fun f=>(f (Fin.last k)).val) heq;simp only [Fin.val_last,lt_irrefl,↓reduceDIte] at h4;have h6:x₁.1.1=x₂.1.1:=by omega
      have hp:x₁.1=x₂.1:=Prod.ext h6 h4;rcases x₁ with ⟨⟨u₁,v₁⟩,c₁⟩;rcases x₂ with ⟨⟨u₂,v₂⟩,c₂⟩;simp only [Prod.mk.injEq] at hp;rcases hp with ⟨rfl,rfl⟩;congr 1;funext r;have hr:=congrArg (fun f=>(f r.castSucc).val) heq;simp only [Fin.val_castSucc,r.isLt,↓reduceDIte] at hr;exact fe hr
    · intro c hc hne
      simp only [mf,mu,ta] at hc
      have h3:(∑ r : Fin k,(c r.castSucc).val)+(c (Fin.last k)).val=n:=by
        rw [← Fin.sum_univ_castSucc (fun r : Fin (k+1)=>(c r).val)];exact hc.2
      let u:=∑ r : Fin k,(c r.castSucc).val;let v:=(c (Fin.last k)).val;have ha:1 ≤ v:=hc.1 (Fin.last k)
      let c':Fin k → Fin (u+1):=fun r=>⟨(c r.castSucc).val,by
        have : (c r.castSucc).val ≤ u :=
          single_le_sum (f:=fun r : Fin k=>(c r.castSucc).val)
            (fun _ _ => Nat.zero_le _) (mu r)
        omega⟩
      refine ⟨⟨(u,v),c'⟩,?_,?_,?_⟩
      · simp only [ms,a5,mf,mu,ta]
        exact ⟨h3,fun r=>hc.1 r.castSucc,rfl⟩
      · intro h0;apply hne
        rw [Fin.prod_univ_castSucc (fun r : Fin (k+1)=>((ab (c r).val).card : ℚ))];have hb:v ≠ 0:=by omega
        simpa [c2,hb,v,c'] using h0
      · funext r
        by_cases h:r.val < k
        · rw [dif_pos h];ext;dsimp only [c'];congr 1
        · rw [dif_neg h];ext;dsimp only [v]
          have hr:r=Fin.last k:=fe (by have:=r.isLt;simp;omega);rw [hr]
    · intro x hx hne
      have h5:x.1.2 ≠ 0:=by intro h0;simp [h0,c2] at hne
      rw [Fin.prod_univ_castSucc (fun r : Fin (k+1) => _)];refine congrArg₂ (· * ·) ?_ ?_
      · refine prod_congr rfl fun i _ => ?_
        dsimp only;rw [dif_pos (by simp [i.isLt])];simp
      · dsimp only;rw [dif_neg (by simp)];simp [c2,h5]
theorem ip :
    fa=bd (fun k=>((iu k).card : ℚ)) c2:=by
  ext n;simp only [fa,bd,coeff_mk]
  have h4 :
      ∑ k ∈ range (n+1),((iu k).card : ℚ)*coeff n (c2 ^ k) =
      ((∑ k ∈ range (n+1),
        (iu k).card *
          ∑ c ∈ (univ:Finset (Fin k → Fin (n+1))).filter
            (fun c=>(∀ r,1 ≤ (c r).val) ∧ ∑ r,(c r).val=n),
            ∏ r : Fin k,(ab (c r).val).card : ℕ) : ℚ):=by
    push_cast
    refine cg rfl fun k _ => ?_
    rw [kf]
  rw [h4];congr 1
  let Comp (k:ℕ):=(univ:Finset (Fin k → Fin (n+1))).filter
    (fun c=>(∀ r,1 ≤ (c r).val) ∧ ∑ r,(c r).val=n)
  let Dom := Σ (k:Fin (n+1)) (c:Comp k.val),
    { τ : Pm (Fin (2*k.val)) // τ ∈ iu k.val } ×
    ((r:Fin k.val) → { α : Pm (Fin (c.val r).val) // α ∈ ab (c.val r).val })
  have h0:Fintype.card Dom =
      ∑ k ∈ range (n+1),
        (iu k).card*∑ c ∈ Comp k,∏ r : Fin k,(ab (c r).val).card:=by
    simp only [Dom,Fintype.card_sigma,Fintype.card_prod,Fintype.card_pi,Fintype.card_coe]
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      ∑ c : Comp k,(iu k).card*∏ r : Fin k,(ab (c.val r).val).card)]
    refine cg rfl fun k _ => ?_
    rw [← mul_sum];congr 1;exact sum_coe_sort (Comp k) (fun c=>∏ r : Fin k,(ab (c r).val).card)
  rw [← h0]
  let toF:Dom → { σ : Pm (Fin (2*n)) // σ ∈ cw n }:=fun d =>
    let k:=d.1.val;let c:=fun r : Fin k=>(d.2.1.val r).val;have hc:=(mf.mp d.2.1.property).2;let τ:=d.2.2.1.val;have hτ:=d.2.2.1.property;let α:=fun r : Fin k=>(d.2.2.2 r).val;have hα:=fun r=>(d.2.2.2 r).property
    ⟨ca τ c hc.2 α,by
      simp only [iu,mf,mu,ta] at hτ;simp only [cw,mf,mu,ta]
      exact ⟨g2 hτ.1 c hc.2 α,
        jb hτ.2.2 c hc.2 α (fun r=>by
          have:=hα r;simp only [ab,mf,mu,ta] at this;exact this)⟩⟩
  have h5:Function.Bijective toF:=by
    constructor
    · intro d₁ d₂ heq
      have h6:(toF d₁).val=(toF d₂).val:=congrArg Subtype.val heq;have hτ₁:=(mf.mp d₁.2.2.1.property).2;have hτ₂:=(mf.mp d₂.2.2.1.property).2;have hc₁:=(mf.mp d₁.2.1.property).2;have hc₂:=(mf.mp d₂.2.1.property).2
      rcases ji hc₁.1 hc₁.2 hc₂.1 hc₂.2 hτ₁.2.1 hτ₂.2.1 h6 with
        ⟨hk,hceq,hτeq,hαeq⟩
      rcases d₁ with ⟨⟨k₁,hk₁⟩,⟨c₁,hc₁p⟩,⟨τ₁,hτ₁p⟩,α₁⟩;rcases d₂ with ⟨⟨k₂,hk₂⟩,⟨c₂,hc₂p⟩,⟨τ₂,hτ₂p⟩,α₂⟩;dsimp only at hk hceq hτeq hαeq;subst hk;have h2:c₁=c₂:=funext fun r=>fe (hceq r);subst h2;have hτ_eq:τ₁=τ₂:=by ext r;exact hτeq r
      subst hτ_eq;have hα_eq : α₁=α₂:=funext fun r=>Subtype.ext (by ext j;exact hαeq r j.val j.isLt j.isLt);subst hα_eq;rfl
    · rintro ⟨σ,hσ⟩
      rcases l8 hσ with ⟨k,c,hc,hsum,τ,hτ,α,hα,hinf⟩
      have ha:k ≤ n:=by
        calc k = ∑ _r : Fin k,1:=by simp
          _ ≤ ∑ r : Fin k,c r:=sum_le_sum (fun r _ => hc r)
          _ = n:=hsum
      let h1:Fin k → Fin (n+1):=fun r=>⟨c r,by
        have : c r ≤ n:=by
          calc c r ≤ ∑ j : Fin k,c j :=
                single_le_sum (fun _ _ => Nat.zero_le _) (mu r)
            _ = n:=hsum
        omega⟩
      have h3:h1 ∈ Comp k:=by
        simp only [Comp,mf,mu,ta];exact ⟨hc,hsum⟩
      refine ⟨⟨⟨k,by omega⟩,⟨h1,h3⟩,⟨τ,hτ⟩,fun r=>⟨α r,hα r⟩⟩,?_⟩
      exact Subtype.ext hinf
  rw [← Fintype.card_coe (cw n)];exact (Fintype.card_of_bijective h5).symm
def an {N:ℕ} (σ:Pm (Fin N)) (g:ℕ) : Prop :=
  ∃ p q r : Fin N,p < q ∧ q < r ∧ σ r < σ p ∧ (σ p).val < g ∧ g ≤ (σ q).val
lemma dy {N:ℕ} (σ:Pm (Fin N)) : ¬ an σ 0:=by
  rintro ⟨_,_,_,_,_,_,hp,_⟩;omega
lemma dx {N:ℕ} (σ:Pm (Fin N)) : ¬ an σ N:=by
  rintro ⟨_,q,_,_,_,_,_,hq⟩;have:=(σ q).isLt;omega
noncomputable def ap {N:ℕ} (σ:Pm (Fin N)) : Finset ℕ :=
  (range (N+1)).filter (fun g=>¬ an σ g)
noncomputable def ad {N:ℕ} (σ:Pm (Fin N)) : ℕ :=
  (ap σ).card
lemma i8 {N:ℕ} (σ:Pm (Fin N)) : 0 ∈ ap σ:=by
  simp [ap,dy]
lemma g0 {N:ℕ} (σ:Pm (Fin N)) : N ∈ ap σ:=by
  simp [ap,dx]
lemma mo (σ:Pm (Fin 0)) : ad σ=1:=by
  unfold ad ap
  have : (range 1).filter (fun g=>¬ an σ g)={0}:=by
    ext g;simp only [mf,mr,mem_singleton];constructor
    · intro h;omega
    · rintro rfl;exact ⟨by omega,dy σ⟩
  rw [this];simp
lemma ld {N:ℕ} (σ:Pm (Fin N)) : 1 ≤ ad σ:=by
  have : 0 < (ap σ).card:=card_pos.mpr ⟨0,i8 σ⟩;exact this
def ey {a b : ℕ} (α:Pm (Fin a)) (β:Pm (Fin b))
    (i:Fin (a+b)) : Fin (a+b) :=
  if h : i.val < a then
    ⟨(α ⟨i.val,h⟩).val,by have:=(α ⟨i.val,h⟩).isLt;omega⟩
  else
    ⟨a+(β ⟨i.val - a,by omega⟩).val,by have:=(β ⟨i.val - a,by omega⟩).isLt;omega⟩
lemma j3 {a b : ℕ} (α:Pm (Fin a)) (β:Pm (Fin b)) :
    FI (ey α β):=by
  intro i₁ i₂ heq;have hv:=congrArg Fin.val heq
  unfold ey at hv
  split_ifs at hv with h1 h2 h2
  · have:=α.injective (fe hv)
    exact fe (Fin.mk.inj this)
  · have:=(α ⟨i₁.val,h1⟩).isLt;dsimp at hv;omega
  · have:=(α ⟨i₂.val,h2⟩).isLt;dsimp at hv;omega
  · have h4:(β ⟨i₁.val - a,by omega⟩).val=(β ⟨i₂.val - a,by omega⟩).val:=by dsimp at hv;omega
    have h0:=β.injective (fe h4);have h3:=congrArg Fin.val h0;dsimp at h3;exact fe (by omega)
noncomputable def al {a b : ℕ} (α:Pm (Fin a)) (β:Pm (Fin b)) :
    Pm (Fin (a+b)) :=
  Equiv.ofBijective (ey α β) (Finite.injective_iff_bijective.mp (j3 α β))
lemma ag {a b : ℕ} (α:Pm (Fin a)) (β:Pm (Fin b))
    (i:Fin (a+b)) (hi:i.val < a) :
    (al α β i).val=(α ⟨i.val,hi⟩).val:=by
  change (ey α β i).val = _
  unfold ey;rw [dif_pos hi]
lemma aq {a b : ℕ} (α:Pm (Fin a)) (β:Pm (Fin b))
    (i:Fin (a+b)) (hi:a ≤ i.val) :
    (al α β i).val=a+(β ⟨i.val - a,by omega⟩).val:=by
  change (ey α β i).val = _
  unfold ey;rw [dif_neg (by omega)]
lemma ei {a b : ℕ} {α:Pm (Fin a)} {β:Pm (Fin b)}
    (hα:Avoids2413 α) (hβ:Avoids2413 β) : Avoids2413 (al α β):=by
  rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩
  have h0:∀ x : Fin (a+b),x.val < a → (al α β x).val < a:=fun x hx=>by
    rw [ag α β x hx];exact (α _).isLt
  have h4:∀ x : Fin (a+b),a ≤ x.val → a ≤ (al α β x).val:=fun x hx=>by
    rw [aq α β x hx];omega
  by_cases hs:s.val < a
  · have hp:p.val < a:=lt_trans (lt_trans hpq hqr) (lt_trans hrs hs)
    have hq:q.val < a:=lt_trans hqr (lt_trans hrs hs);have hr:r.val < a:=lt_trans hrs hs;have h1:(al α β r).val < (al α β p).val:=hrp;have h2:(al α β p).val < (al α β s).val:=hps;have h3:(al α β s).val < (al α β q).val:=hsq;rw [ag α β r hr,ag α β p hp] at h1;rw [ag α β p hp,ag α β s hs] at h2;rw [ag α β s hs,ag α β q hq] at h3;exact hα ⟨⟨p.val,hp⟩,⟨q.val,hq⟩,⟨r.val,hr⟩,⟨s.val,hs⟩,hpq,hqr,hrs,h1,h2,h3⟩
  · by_cases hp:a ≤ p.val
    · have hq:a ≤ q.val:=le_trans hp (le_of_lt hpq)
      have hr:a ≤ r.val:=le_trans hq (le_of_lt hqr);have h5:a ≤ s.val:=le_trans hr (le_of_lt hrs);have h1:(al α β r).val < (al α β p).val:=hrp;have h2:(al α β p).val < (al α β s).val:=hps;have h3:(al α β s).val < (al α β q).val:=hsq;rw [aq α β r hr,aq α β p hp] at h1;rw [aq α β p hp,aq α β s h5] at h2;rw [aq α β s h5,aq α β q hq] at h3
      exact hβ ⟨⟨p.val - a,by omega⟩,⟨q.val - a,by omega⟩,⟨r.val - a,by omega⟩,
        ⟨s.val - a,by omega⟩,by show p.val - a < q.val - a;have : p.val < q.val:=hpq;omega,
        by show q.val - a < r.val - a;have : q.val < r.val:=hqr;omega,
        by show r.val - a < s.val - a;have : r.val < s.val:=hrs;omega,
        by show (β _).val < (β _).val;omega,by show (β _).val < (β _).val;omega,
        by show (β _).val < (β _).val;omega⟩
    ·
      have ha:p.val < a:=by omega
      have h5:a ≤ s.val:=by omega
      have hσp:=h0 p ha;have hσs:=h4 s h5
      have hb:a ≤ q.val:=by
        by_contra hlt;have:=h0 q (by omega);have : (al α β s).val < (al α β q).val:=hsq;omega
      have h6:a ≤ r.val:=by have : q.val < r.val:=hqr;omega
      have hσr:=h4 r h6;have : (al α β r).val < (al α β p).val:=hrp;omega
def ev {a b : ℕ} (α:Pm (Fin a)) (β:Pm (Fin b))
    (i:Fin (a+b)) : Fin (a+b) :=
  if h : i.val < a then
    ⟨b+(α ⟨i.val,h⟩).val,by have:=(α ⟨i.val,h⟩).isLt;omega⟩
  else
    ⟨(β ⟨i.val - a,by omega⟩).val,by have:=(β ⟨i.val - a,by omega⟩).isLt;omega⟩
lemma iz {a b : ℕ} (α:Pm (Fin a)) (β:Pm (Fin b)) :
    FI (ev α β):=by
  intro i₁ i₂ heq;have hv:=congrArg Fin.val heq
  unfold ev at hv
  split_ifs at hv with h1 h2 h2
  · have h4:(α ⟨i₁.val,h1⟩).val=(α ⟨i₂.val,h2⟩).val:=by dsimp at hv;omega
    exact fe (Fin.mk.inj (α.injective (fe h4)))
  · have:=(β ⟨i₂.val - a,by omega⟩).isLt;dsimp at hv;omega
  · have:=(β ⟨i₁.val - a,by omega⟩).isLt;dsimp at hv;omega
  · have h0:=β.injective (fe hv)
    have h3:=congrArg Fin.val h0;dsimp at h3;exact fe (by omega)
noncomputable def az {a b : ℕ} (α:Pm (Fin a)) (β:Pm (Fin b)) :
    Pm (Fin (a+b)) :=
  Equiv.ofBijective (ev α β) (Finite.injective_iff_bijective.mp (iz α β))
lemma b5 {a b : ℕ} (α:Pm (Fin a)) (β:Pm (Fin b))
    (i:Fin (a+b)) (hi:i.val < a) :
    (az α β i).val=b+(α ⟨i.val,hi⟩).val:=by
  change (ev α β i).val = _
  unfold ev;rw [dif_pos hi]
lemma b0 {a b : ℕ} (α:Pm (Fin a)) (β:Pm (Fin b))
    (i:Fin (a+b)) (hi:a ≤ i.val) :
    (az α β i).val=(β ⟨i.val - a,by omega⟩).val:=by
  change (ev α β i).val = _
  unfold ev;rw [dif_neg (by omega)]
lemma fb {a b : ℕ} {α:Pm (Fin a)} {β:Pm (Fin b)}
    (hα:Avoids2413 α) (hβ:Avoids2413 β) : Avoids2413 (az α β):=by
  rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩
  have h0:∀ x : Fin (a+b),x.val < a → b ≤ (az α β x).val:=fun x hx=>by
    rw [b5 α β x hx];omega
  have h4:∀ x : Fin (a+b),a ≤ x.val → (az α β x).val < b:=fun x hx=>by
    rw [b0 α β x hx];exact (β _).isLt
  by_cases hs:s.val < a
  · have hp:p.val < a:=lt_trans (lt_trans hpq hqr) (lt_trans hrs hs)
    have hq:q.val < a:=lt_trans hqr (lt_trans hrs hs);have hr:r.val < a:=lt_trans hrs hs;have h1:(az α β r).val < (az α β p).val:=hrp;have h2:(az α β p).val < (az α β s).val:=hps;have h3:(az α β s).val < (az α β q).val:=hsq;rw [b5 α β r hr,b5 α β p hp] at h1;rw [b5 α β p hp,b5 α β s hs] at h2;rw [b5 α β s hs,b5 α β q hq] at h3
    exact hα ⟨⟨p.val,hp⟩,⟨q.val,hq⟩,⟨r.val,hr⟩,⟨s.val,hs⟩,hpq,hqr,hrs,
      by show (α _).val < (α _).val;omega,by show (α _).val < (α _).val;omega,
      by show (α _).val < (α _).val;omega⟩
  · by_cases hp:a ≤ p.val
    · have hq:a ≤ q.val:=le_trans hp (le_of_lt hpq)
      have hr:a ≤ r.val:=le_trans hq (le_of_lt hqr);have h5:a ≤ s.val:=le_trans hr (le_of_lt hrs);have h1:(az α β r).val < (az α β p).val:=hrp;have h2:(az α β p).val < (az α β s).val:=hps;have h3:(az α β s).val < (az α β q).val:=hsq;rw [b0 α β r hr,b0 α β p hp] at h1;rw [b0 α β p hp,b0 α β s h5] at h2;rw [b0 α β s h5,b0 α β q hq] at h3
      exact hβ ⟨⟨p.val - a,by omega⟩,⟨q.val - a,by omega⟩,⟨r.val - a,by omega⟩,
        ⟨s.val - a,by omega⟩,by show p.val - a < q.val - a;have : p.val < q.val:=hpq;omega,
        by show q.val - a < r.val - a;have : q.val < r.val:=hqr;omega,
        by show r.val - a < s.val - a;have : r.val < s.val:=hrs;omega,h1,h2,h3⟩
    ·
      have:=h0 p (by omega);have:=h4 s (by omega);have : (az α β p).val < (az α β s).val:=hps;omega
def g3 {N:ℕ} (σ:Pm (Fin N)) (k:ℕ) : Prop :=
  0 < k ∧ k < N ∧ ∀ i : Fin N,i.val < k → (σ i).val < k
def cu {N:ℕ} (σ:Pm (Fin N)) : Prop :=
  ∀ k : ℕ,¬ g3 σ k
def cv {N:ℕ} (σ:Pm (Fin N)) (k:ℕ) : Prop :=
  0 < k ∧ k < N ∧ ∀ i : Fin N,i.val < k → N - k ≤ (σ i).val
def b3 {N:ℕ} (σ:Pm (Fin N)) : Prop :=
  ∀ k : ℕ,¬ cv σ k
lemma dr {N:ℕ} (σ:Pm (Fin N)) {k:ℕ} (hk:k ≤ N)
    (h : ∀ i : Fin N,i.val < k → (σ i).val < k) :
    ∀ i : Fin N,i.val < k ↔ (σ i).val < k:=by
  let S:=univ.filter (fun i : Fin N=>i.val < k);let T:=univ.filter (fun i : Fin N=>(σ i).val < k)
  have h0:S ⊆ T:=fun i hi=>by
    simp only [S,T,mf,mu,ta] at hi ⊢;exact h i hi
  have h1:S.card=k:=by
    have : S.card=(range k).card:=by
      refine card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi;simp only [S,mf,mu,ta] at hi
        exact mr.mpr hi
      · intro _ _ _ _ heq;exact fe heq
      · intro m hm;rw [mr] at hm
        exact ⟨⟨m,by omega⟩,by simp [S,hm],rfl⟩
    rw [this,card_range]
  have h2:T.card=k:=by
    have : T.card=(range k).card:=by
      refine card_bij (fun i _ => (σ i).val) ?_ ?_ ?_
      · intro i hi;simp only [T,mf,mu,ta] at hi
        exact mr.mpr hi
      · intro _ _ _ _ heq;exact σ.injective (fe heq)
      · intro m hm;rw [mr] at hm
        exact ⟨σ.symm ⟨m,by omega⟩,by simp [T,hm],by simp⟩
    rw [this,card_range]
  have h3:S=T:=eq_of_subset_of_card_le h0 (by omega);intro i;have : i ∈ S ↔ i ∈ T:=by rw [h3]
  simpa [S,T] using this
lemma de {N:ℕ} (σ:Pm (Fin N)) {k:ℕ} (hk:k ≤ N)
    (h : ∀ i : Fin N,i.val < k → N - k ≤ (σ i).val) :
    ∀ i : Fin N,i.val < k ↔ N - k ≤ (σ i).val:=by
  let S:=univ.filter (fun i : Fin N=>i.val < k);let T:=univ.filter (fun i : Fin N=>N - k ≤ (σ i).val)
  have h0:S ⊆ T:=fun i hi=>by
    simp only [S,T,mf,mu,ta] at hi ⊢;exact h i hi
  have h1:S.card=k:=by
    have : S.card=(range k).card:=by
      refine card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi;simp only [S,mf,mu,ta] at hi
        exact mr.mpr hi
      · intro _ _ _ _ heq;exact fe heq
      · intro m hm;rw [mr] at hm
        exact ⟨⟨m,by omega⟩,by simp [S,hm],rfl⟩
    rw [this,card_range]
  have h2:T.card=k:=by
    have : T.card=(Ico (N - k) N).card:=by
      refine card_bij (fun i _ => (σ i).val) ?_ ?_ ?_
      · intro i hi;simp only [T,mf,mu,ta] at hi
        exact mem_Ico.mpr ⟨hi,(σ i).isLt⟩
      · intro _ _ _ _ heq;exact σ.injective (fe heq)
      · intro m hm;rw [mem_Ico] at hm
        exact ⟨σ.symm ⟨m,hm.2⟩,
          (by simp only [T,mf,mu,ta,Equiv.apply_symm_apply];exact hm.1),
          by simp⟩
    rw [this,Nat.card_Ico];omega
  have h3:S=T:=eq_of_subset_of_card_le h0 (by omega);intro i;have : i ∈ S ↔ i ∈ T:=by rw [h3]
  simpa [S,T] using this
lemma ix {a:ℕ} {α:Pm (Fin a)} (h3:b3 α)
    {h:ℕ} (hb:0 < h) (hc:h < a) :
    ∃ p q : Fin a,p < q ∧ (α p).val < h ∧ h ≤ (α q).val:=by
  by_contra hno
  push Not at hno
  let k:=a - h;have h4:0 < k:=by omega
  have h5:k < a:=by omega
  have h0:∀ i : Fin a,i.val < k → a - k ≤ (α i).val:=by
    intro i hi;by_contra hlt;have hαi:(α i).val < h:=by omega
    have h1:∀ j : Fin a,i.val ≤ j.val → (α j).val < h:=by
      intro j hj;rcases eq_or_lt_of_le hj with heq | hlt'
      · have : j=i:=fe heq.symm;subst this;exact hαi
      · exact hno i j hlt' hαi
    have h6:(univ.filter (fun j : Fin a=>h ≤ (α j).val)).card=k:=by
      have : (univ.filter (fun j : Fin a=>h ≤ (α j).val)).card=(Ico h a).card:=by
        refine card_bij (fun j _ => (α j).val) ?_ ?_ ?_
        · intro j hj;simp only [mf,mu,ta] at hj
          exact mem_Ico.mpr ⟨hj,(α j).isLt⟩
        · intro _ _ _ _ heq;exact α.injective (fe heq)
        · intro m hm;rw [mem_Ico] at hm
          exact ⟨α.symm ⟨m,hm.2⟩,
            (by simp only [mf,mu,ta,Equiv.apply_symm_apply];exact hm.1),
            by simp⟩
      rw [this,Nat.card_Ico]
    have h2:univ.filter (fun j : Fin a=>h ≤ (α j).val) ⊆
        univ.filter (fun j : Fin a=>j.val < i.val):=by
      intro j hj;simp only [mf,mu,ta] at hj ⊢;by_contra hge;have:=h1 j (by omega);omega
    have ha:(univ.filter (fun j : Fin a=>j.val < i.val)).card=i.val:=by
      have : (univ.filter (fun j : Fin a=>j.val < i.val)).card=(range i.val).card:=by
        refine card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj;simp only [mf,mu,ta] at hj
          exact mr.mpr hj
        · intro _ _ _ _ heq;exact fe heq
        · intro m hm;rw [mr] at hm
          exact ⟨⟨m,by omega⟩,by simp only [mf,mu,ta];exact hm,rfl⟩
      rw [this,card_range]
    have:=card_le_card h2;omega
  exact h3 k ⟨h4,h5,h0⟩
lemma ln {a b : ℕ} (α:Pm (Fin a)) (β:Pm (Fin b)) :
    ad (al α β)+1=ad α+ad β:=by
  have h4:∀ g ≤ a,an (al α β) g ↔ an α g:=by
    intro g hg;constructor
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      have h6:p.val < a:=by
        by_contra hge;have:=aq α β p (by omega);omega
      have ha:r.val < a:=by
        by_contra hge;have:=aq α β r (by omega);have : (al α β r).val < (al α β p).val:=hrp;omega
      have hb:q.val < a:=by have : q.val < r.val:=hqr;omega
      have h1:(al α β r).val < (al α β p).val:=hrp;rw [ag α β r ha,ag α β p h6] at h1;rw [ag α β p h6] at hp;rw [ag α β q hb] at hq;exact ⟨⟨p.val,h6⟩,⟨q.val,hb⟩,⟨r.val,ha⟩,hpq,hqr,h1,hp,hq⟩
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      refine ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,⟨r.val,by omega⟩,hpq,hqr,?_,?_,?_⟩
      · show (al α β ⟨r.val,by omega⟩).val < (al α β ⟨p.val,by omega⟩).val
        rw [ag α β _ r.isLt,ag α β _ p.isLt];exact hrp
      · rw [ag α β _ p.isLt];exact hp
      · rw [ag α β _ q.isLt];exact hq
  have h5:∀ g,a ≤ g → (an (al α β) g ↔ an β (g - a)):=by
    intro g hg;constructor
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      have hf:a ≤ q.val:=by
        by_contra hlt;have h1:=ag α β q (by omega);have:=(α ⟨q.val,by omega⟩).isLt;omega
      have hd:a ≤ r.val:=by have : q.val < r.val:=hqr;omega
      have he:a ≤ p.val:=by
        by_contra hlt;have h1:=ag α β p (by omega);have h2:=aq α β r hd;have h3:(al α β r).val < (al α β p).val:=hrp;have:=(α ⟨p.val,by omega⟩).isLt;omega
      have h1:(al α β r).val < (al α β p).val:=hrp;rw [aq α β r hd,aq α β p he] at h1;rw [aq α β p he] at hp;rw [aq α β q hf] at hq
      exact ⟨⟨p.val - a,by omega⟩,⟨q.val - a,by omega⟩,⟨r.val - a,by omega⟩,
        by show p.val - a < q.val - a;have : p.val < q.val:=hpq;omega,
        by show q.val - a < r.val - a;have : q.val < r.val:=hqr;omega,
        by show (β _).val < (β _).val;omega,by omega,by omega⟩
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      refine ⟨⟨a+p.val,by omega⟩,⟨a+q.val,by omega⟩,⟨a+r.val,by omega⟩,
        by show a+p.val < a+q.val;have : p.val < q.val:=hpq;omega,
        by show a+q.val < a+r.val;have : q.val < r.val:=hqr;omega,?_,?_,?_⟩
      · show (al α β ⟨a+r.val,by omega⟩).val < (al α β ⟨a+p.val,by omega⟩).val
        rw [aq α β _ (by dsimp;omega),aq α β _ (by dsimp;omega)];simp only [add_tsub_cancel_left,Fin.eta];have : (β r).val < (β p).val:=hrp;omega
      · rw [aq α β _ (by dsimp;omega)];simp only [add_tsub_cancel_left,Fin.eta];omega
      · rw [aq α β _ (by dsimp;omega)];simp only [add_tsub_cancel_left,Fin.eta];omega
  have hh:ap (al α β)=ap α ∪ ((ap β).erase 0).image (fun h=>a+h):=by
    ext g
    simp only [ap,mem_union,mf,mr,
      mem_image,mem_erase]
    constructor
    · rintro ⟨hg,hnc⟩
      by_cases hj:g ≤ a
      · exact Or.inl ⟨by omega,fun hc=>hnc ((h4 g hj).mpr hc)⟩
      · refine Or.inr ⟨g - a,⟨by omega,by omega,fun hc=>hnc ((h5 g (by omega)).mpr hc)⟩,by omega⟩
    · rintro (⟨hg,hnc⟩ | ⟨h,⟨h0,hlt,hnc⟩,rfl⟩)
      · exact ⟨by omega,fun hc=>hnc ((h4 g (by omega)).mp hc)⟩
      · refine ⟨by omega,fun hc=>hnc ?_⟩
        have:=(h5 (a+h) (by omega)).mp hc;simpa using this
  have hi:Disjoint (ap α) (((ap β).erase 0).image (fun h=>a+h)):=by
    rw [disjoint_left];intro g hg1 hg2;simp only [ap,mf,mr,mem_image,mem_erase] at hg1 hg2;rcases hg2 with ⟨h,⟨h0,_,_⟩,rfl⟩;omega
  unfold ad
  rw [hh,card_union_of_disjoint hi,
    card_image_of_injective _ (fun _ _ heq=>by omega),
    card_erase_of_mem (i8 β)]
  have:=ld β
  unfold ad at this
  omega
lemma jd {a b : ℕ} (ha:1 ≤ a) (hb:1 ≤ b)
    {α:Pm (Fin a)} (he:b3 α) (β:Pm (Fin b)) :
    ad (az α β)=ad β+1:=by
  have h0:∀ g ≤ b,an (az α β) g ↔ an β g:=by
    intro g hg;constructor
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      have h2:a ≤ p.val:=by
        by_contra hlt;have:=b5 α β p (by omega);omega
      have h4:a ≤ q.val:=le_trans h2 (le_of_lt hpq);have h5:a ≤ r.val:=le_trans h4 (le_of_lt hqr);have h1:(az α β r).val < (az α β p).val:=hrp;rw [b0 α β r h5,b0 α β p h2] at h1;rw [b0 α β p h2] at hp;rw [b0 α β q h4] at hq
      exact ⟨⟨p.val - a,by omega⟩,⟨q.val - a,by omega⟩,⟨r.val - a,by omega⟩,
        by show p.val - a < q.val - a;have : p.val < q.val:=hpq;omega,
        by show q.val - a < r.val - a;have : q.val < r.val:=hqr;omega,h1,hp,hq⟩
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      refine ⟨⟨a+p.val,by omega⟩,⟨a+q.val,by omega⟩,⟨a+r.val,by omega⟩,
        by show a+p.val < a+q.val;have : p.val < q.val:=hpq;omega,
        by show a+q.val < a+r.val;have : q.val < r.val:=hqr;omega,?_,?_,?_⟩
      · show (az α β ⟨a+r.val,by omega⟩).val < (az α β ⟨a+p.val,by omega⟩).val
        rw [b0 α β _ (by dsimp;omega),b0 α β _ (by dsimp;omega)];simpa using hrp
      · rw [b0 α β _ (by dsimp;omega)];simpa using hp
      · rw [b0 α β _ (by dsimp;omega)];simpa using hq
  have h3:∀ g,b < g → g < a+b → an (az α β) g:=by
    intro g hg1 hg2
    rcases ix he (show 0 < g - b by omega) (show g - b < a by omega) with
      ⟨p,q,hpq,hp,hq⟩
    let r:Fin (a+b):=⟨a,by omega⟩;refine ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,r,hpq,by show q.val < a;exact q.isLt,?_,?_,?_⟩
    · show (az α β r).val < (az α β ⟨p.val,by omega⟩).val
      rw [b0 α β r (by dsimp [r];omega),b5 α β _ p.isLt];have:=(β ⟨0,by omega⟩).isLt;simp only [r,Nat.sub_self];omega
    · rw [b5 α β _ p.isLt];simp only [Fin.eta];omega
    · rw [b5 α β _ q.isLt];simp only [Fin.eta];omega
  have h6:ap (az α β)=insert (a+b) (ap β):=by
    ext g;simp only [ap,mem_insert,mf,mr];constructor
    · rintro ⟨hg,hnc⟩
      by_cases hd:g=a+b
      · exact Or.inl hd
      · by_cases hf:g ≤ b
        · exact Or.inr ⟨by omega,fun hc=>hnc ((h0 g hf).mpr hc)⟩
        · exact absurd (h3 g (by omega) (by omega)) hnc
    · rintro (rfl | ⟨hg,hnc⟩)
      · exact ⟨by omega,dx (az α β)⟩
      · exact ⟨by omega,fun hc=>hnc ((h0 g (by omega)).mp hc)⟩
  have hh:a+b ∉ ap β:=by
    simp only [ap,mf,mr];omega
  unfold ad
  rw [h6,card_insert_of_notMem hh]
lemma kh {a:ℕ} (α:Pm (Fin a)) (β:Pm (Fin 0)) :
    ad (az α β)=ad α:=by
  have h0:az α β=α:=by
    ext i;have hi:i.val < a:=by simp
    rw [b5 α β i hi];simp
  rw [h0]
noncomputable def f3 (n:ℕ) : Finset (Pm (Fin n)) :=
  (ab n).filter cu
noncomputable def ax (n:ℕ) : Finset (Pm (Fin n)) :=
  (ab n).filter b3
noncomputable def Cy : PS (PQ) :=
  SC PX
noncomputable def a8 (f:PS ℚ) : PS (PQ) :=
  PowerSeries.map PC f
lemma f2 (Y:PS ℚ) : bj Y Cy=Y:=by
  unfold Cy;rw [mv];simp
lemma e5 (Y:PS ℚ) (f:PS ℚ) : bj Y (a8 f)=f :=
  lw Y f
lemma mi : ce Cy=1:=by
  unfold Cy;rw [mm];simp
lemma lk (f:PS ℚ) : ce (a8 f)=0 :=
  lu f
lemma mg (f g : PS ℚ) : a8 (f - g)=a8 f - a8 g:=map_sub _ f g
lemma mb (f g : PS ℚ) : a8 (f*g)=a8 f*a8 g:=map_mul _ f g
lemma md : a8 1=1:=map_one _
lemma mq : a8 SX=SX:=map_X _
noncomputable def ai : PS (PQ) :=
  PowerSeries.mk fun n=>∑ σ ∈ ab n,PX ^ (ad σ)
noncomputable def dk : PS (PQ) :=
  PowerSeries.mk fun n=>if n=0 then 0 else ∑ σ ∈ f3 n,PX ^ (ad σ)
noncomputable def bb : PS (PQ) :=
  PowerSeries.mk fun n=>if n=0 then 0 else ∑ σ ∈ ax n,PX ^ (ad σ)
noncomputable def G1 : PS ℚ:=1+c2
noncomputable def cl : PS ℚ :=
  PowerSeries.mk fun n=>if n=0 then 0 else ((ax n).card : ℚ)
lemma eg (F:PS (PQ)) (n:ℕ) :
    coeff n (bj 1 F)=eval 1 (coeff n F):=by
  simp only [bj,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,coeff_mk]
  have h0:∀ p : PQ,aeval (1:PS ℚ) p=SC (eval 1 p):=by
    intro p;induction p using Polynomial.induction_on' with
    | add p q hp hq=>simp [hp,hq]
    | monomial k c=>simp
  rw [sum_eq_single n]
  · rw [h0];simp
  · intro k hk hkn
    rw [mr] at hk;have h1:n - k ≠ 0:=by omega
    rw [h0,coeff_C,if_neg h1]
  · intro h;simp at h
lemma fd : bj 1 ai=G1:=by
  ext n;rw [eg]
  simp only [ai,G1,c2,map_add,coeff_mk,coeff_one,
    eval_finsetSum,eval_pow,eval_X,one_pow,
    sum_const,nsmul_eq_mul,mul_one]
  by_cases hn:n=0
  · subst hn
    have h0:(ab 0).card=1:=by
      have : ab 0=univ:=by
        ext σ;simp only [ab,mf,mu,ta,iff_true];rintro ⟨p,_⟩;exact Fin.elim0 p
      rw [this];simp
    simp [h0]
  · simp [hn]
lemma g7 : bj 1 bb=cl:=by
  ext n;rw [eg];by_cases hn:n=0
  · subst hn;simp [bb,cl]
  · simp [bb,cl,hn,eval_finsetSum]
lemma c9 : coeff 0 ai=PX:=by
  simp only [ai,coeff_mk]
  have h1:ab 0=univ:=by
    ext σ;simp only [ab,mf,mu,ta,iff_true];rintro ⟨p,_⟩;exact Fin.elim0 p
  rw [h1]
  have h0:(univ:Finset (Pm (Fin 0)))={1}:=by
    ext σ;simp [Equiv.ext_iff]
  rw [h0,sum_singleton,mo,pow_one]
lemma m3 : Cy*ai=Cy ^ 2+dk*ai:=by
  refine PowerSeries.ext fun n => ?_
  by_cases hn:n=0
  · subst hn
    simp only [Cy,dk,map_add,cz,map_mul,map_pow,
      constantCoeff_C,constantCoeff_mk,↓reduceIte,zero_mul,add_zero]
    rw [← cz,c9];ring
  ·
    have hL:coeff n (Cy*ai) =
        ∑ σ ∈ ab n,PX ^ (ad σ+1):=by
      simp only [Cy,coeff_C_mul,ai,coeff_mk,mul_sum];refine cg rfl fun σ _ => by ring
    have hs:coeff n (Cy ^ 2)=0:=by
      rw [sq];simp only [Cy,coeff_C_mul,coeff_C,if_neg hn,mul_zero]
    rw [map_add,hs,zero_add,hL,coeff_mul]
    have hR :
        ∑ p ∈ AD n,
          coeff p.1 dk*coeff p.2 ai =
        ∑ p ∈ (AD n).filter (fun p=>1 ≤ p.1),
          ∑ x ∈ (f3 p.1) ×ˢ (ab p.2),
            PX ^ (ad x.1+ad x.2):=by
      rw [← sum_filter_add_sum_filter_not (AD n) (fun p=>1 ≤ p.1)]
      have hh:∑ p ∈ (AD n).filter (fun p=>¬ 1 ≤ p.1),
          coeff p.1 dk*coeff p.2 ai=0:=by
        refine sz fun p hp => ?_
        simp only [mf] at hp;have hd:p.1=0:=by omega
        simp [hd,dk]
      rw [hh,add_zero];refine cg rfl fun p hp => ?_
      simp only [mf] at hp;have hd:p.1 ≠ 0:=by omega
      simp only [dk,ai,coeff_mk,if_neg hd];rw [sum_product,sum_mul];refine cg rfl fun α _ => ?_
      rw [mul_sum];exact cg rfl fun β _ => (pow_add _ _ _).symm
    rw [hR,sum_sigma']
    symm
    refine sum_bij
      (fun (x:(p : ℕ × ℕ) × (Pm (Fin p.1) × Pm (Fin p.2))) hx =>
        let he:x.1.1+x.1.2=n :=
          a5.mp ((mf (p:=fun p : ℕ × ℕ=>1 ≤ p.1)).mp (ms.mp hx).1).1
        (Equiv.cast (congrArg Fin he)).symm.trans ((al x.2.1 x.2.2).trans (Equiv.cast (congrArg Fin he))))
      ?_ ?_ ?_ ?_
    · intro x hx
      simp only [ms,mf,a5,mem_product,
        f3,ab,mu,ta] at hx ⊢
      rcases x with ⟨⟨a,b⟩,⟨α,β⟩⟩;dsimp only at hx ⊢;rcases hx with ⟨⟨h4,_⟩,⟨⟨hαAv,_⟩,hβAv⟩⟩;subst h4;simpa using ei hαAv hβAv
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [ms,mf,a5,mem_product,
        f3,ab,mu,ta] at hx₁ hx₂
      rcases x₁ with ⟨⟨a₁,b₁⟩,⟨α₁,β₁⟩⟩;rcases x₂ with ⟨⟨a₂,b₂⟩,⟨α₂,β₂⟩⟩;dsimp only at hx₁ hx₂ heq;rcases hx₁ with ⟨⟨h1,ha1⟩,⟨⟨_,hInd1⟩,_⟩⟩;rcases hx₂ with ⟨⟨h2,ha2⟩,⟨⟨_,hInd2⟩,_⟩⟩
      have hj:a₁=a₂:=by
        by_contra hc;rcases lt_or_gt_of_ne hc with hlt | hgt
        ·
          refine hInd2 a₁ ⟨by omega,hlt,fun i hi => ?_⟩
          have h5:=congrArg (fun π=>(π ⟨i.val,by omega⟩).val) heq
          have hf:((Equiv.cast (congrArg Fin h1)).symm.trans ((al α₁ β₁).trans
              (Equiv.cast (congrArg Fin h1))) ⟨i.val,by omega⟩).val=(α₁ ⟨i.val,hi⟩).val:=by
            subst h1;simpa using ag α₁ β₁ ⟨i.val,by omega⟩ hi
          have hg:((Equiv.cast (congrArg Fin h2)).symm.trans ((al α₂ β₂).trans
              (Equiv.cast (congrArg Fin h2))) ⟨i.val,by omega⟩).val=(α₂ i).val:=by
            subst h2;simpa using ag α₂ β₂ ⟨i.val,by omega⟩ i.isLt
          rw [hf,hg] at h5;have:=(α₁ ⟨i.val,hi⟩).isLt;omega
        · refine hInd1 a₂ ⟨by omega,hgt,fun i hi => ?_⟩
          have h5:=congrArg (fun π=>(π ⟨i.val,by omega⟩).val) heq
          have hf:((Equiv.cast (congrArg Fin h1)).symm.trans ((al α₁ β₁).trans
              (Equiv.cast (congrArg Fin h1))) ⟨i.val,by omega⟩).val=(α₁ i).val:=by
            subst h1;simpa using ag α₁ β₁ ⟨i.val,by omega⟩ i.isLt
          have hg:((Equiv.cast (congrArg Fin h2)).symm.trans ((al α₂ β₂).trans
              (Equiv.cast (congrArg Fin h2))) ⟨i.val,by omega⟩).val=(α₂ ⟨i.val,hi⟩).val:=by
            subst h2;simpa using ag α₂ β₂ ⟨i.val,by omega⟩ hi
          rw [hf,hg] at h5;have:=(α₂ ⟨i.val,hi⟩).isLt;omega
      have hk:b₁=b₂:=by omega
      subst hj;subst hk;subst h1;simp only [Equiv.cast_refl,Equiv.refl_symm,Equiv.refl_trans,Equiv.trans_refl] at heq
      have hα_eq : α₁=α₂:=by
        ext i;have h:=congrArg (fun π=>(π ⟨i.val,by omega⟩).val) heq;rw [ag α₁ β₁ _ i.isLt,ag α₂ β₂ _ i.isLt] at h;exact h
      have hβ_eq : β₁=β₂:=by
        ext j;have h:=congrArg (fun π=>(π ⟨a₁+j.val,by omega⟩).val) heq;rw [aq α₁ β₁ _ (by dsimp;omega),aq α₂ β₂ _ (by dsimp;omega)] at h;have hu:(⟨a₁+j.val - a₁,by omega⟩ : Fin b₁)=j:=fe (by dsimp;omega);rw [hu] at h;omega
      subst hα_eq;subst hβ_eq;rfl
    · intro σ hσ
      simp only [ab,mf,mu,ta] at hσ;let Cuts:=(Icc 1 n).filter (fun k=>∀ i : Fin n,i.val < k → (σ i).val < k);have hc:Cuts.Nonempty:=⟨n,by simp only [Cuts,mf,mem_Icc];exact ⟨⟨by omega,le_refl _⟩,fun i _ => (σ i).isLt⟩⟩;set a:=Cuts.min' hc;have h6:a ∈ Cuts:=min'_mem Cuts hc;simp only [Cuts,mf,mem_Icc] at h6;rcases h6 with ⟨⟨ha1,han⟩,ha_cut⟩;have h0:=dr σ han ha_cut;set b:=n - a;have h4:a+b=n:=by omega
      let αFwd:Fin a → Fin a:=fun i=>⟨(σ ⟨i.val,by omega⟩).val,ha_cut ⟨i.val,by omega⟩ i.isLt⟩
      have hαInj:FI αFwd:=fun i₁ i₂ h=>by
        have hv:(αFwd i₁).val=(αFwd i₂).val:=congrArg Fin.val h;change (σ ⟨i₁.val,by omega⟩).val=(σ ⟨i₂.val,by omega⟩).val at hv;have hb:(⟨i₁.val,by omega⟩ : Fin n)=⟨i₂.val,by omega⟩:=σ.injective (fe hv);exact fe (Fin.mk.inj hb)
      let α:Pm (Fin a):=Equiv.ofBijective αFwd (Finite.injective_iff_bijective.mp hαInj)
      let βFwd:Fin b → Fin b:=fun j=>⟨(σ ⟨a+j.val,by omega⟩).val - a,by
        have:=(σ ⟨a+j.val,by omega⟩).isLt;have:=j.isLt;omega⟩
      have hβInj:FI βFwd:=fun j₁ j₂ h=>by
        have hv:(σ ⟨a+j₁.val,by omega⟩).val - a=(σ ⟨a+j₂.val,by omega⟩).val - a:=congrArg Fin.val h
        have hw:a ≤ (σ ⟨a+j₁.val,by omega⟩).val:=by
          by_contra hlt;have:=(h0 ⟨a+j₁.val,by omega⟩).mpr (by omega);dsimp at this;omega
        have hy:a ≤ (σ ⟨a+j₂.val,by omega⟩).val:=by
          by_contra hlt;have:=(h0 ⟨a+j₂.val,by omega⟩).mpr (by omega);dsimp at this;omega
        have hb:(⟨a+j₁.val,by omega⟩ : Fin n)=⟨a+j₂.val,by omega⟩:=σ.injective (fe (by omega));have h5:=Fin.mk.inj hb;exact fe (by omega)
      let β:Pm (Fin b):=Equiv.ofBijective βFwd (Finite.injective_iff_bijective.mp hβInj)
      have hαAv:Avoids2413 α:=by
        rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩
        exact hσ ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,⟨r.val,by omega⟩,⟨s.val,by omega⟩,
          hpq,hqr,hrs,hrp,hps,hsq⟩
      have hβAv:Avoids2413 β:=by
        rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩
        have ha:∀ j : Fin b,a ≤ (σ ⟨a+j.val,by omega⟩).val:=fun j=>by
          by_contra hlt;have:=(h0 ⟨a+j.val,by omega⟩).mpr (by omega);dsimp at this;omega
        have h1:(σ ⟨a+r.val,by omega⟩).val - a < (σ ⟨a+p.val,by omega⟩).val - a:=hrp;have h2:(σ ⟨a+p.val,by omega⟩).val - a < (σ ⟨a+s.val,by omega⟩).val - a:=hps;have h3:(σ ⟨a+s.val,by omega⟩).val - a < (σ ⟨a+q.val,by omega⟩).val - a:=hsq;have:=ha p;have:=ha q;have:=ha r;have:=ha s
        exact hσ ⟨⟨a+p.val,by omega⟩,⟨a+q.val,by omega⟩,⟨a+r.val,by omega⟩,⟨a+s.val,by omega⟩,
          by show a+p.val < a+q.val;have : p.val < q.val:=hpq;omega,
          by show a+q.val < a+r.val;have : q.val < r.val:=hqr;omega,
          by show a+r.val < a+s.val;have : r.val < s.val:=hrs;omega,
          by show (σ _).val < (σ _).val;omega,by show (σ _).val < (σ _).val;omega,
          by show (σ _).val < (σ _).val;omega⟩
      have hαInd:cu α:=by
        intro c ⟨hc1,hc2,hcut⟩
        have hq:c ∈ Cuts:=by
          simp only [Cuts,mf,mem_Icc];refine ⟨⟨by omega,by omega⟩,fun i hi => ?_⟩
          exact hcut ⟨i.val,by omega⟩ hi
        have:=min'_le Cuts c hq;omega
      refine ⟨⟨(a,b),(α,β)⟩,?_,?_⟩
      · simp only [ms,mf,a5,mem_product,
          f3,ab,mu,ta]
        exact ⟨⟨h4,ha1⟩,⟨⟨hαAv,hαInd⟩,hβAv⟩⟩
      · ext i
        have hr:∀ (m:ℕ) (hm:m=n) (π:Pm (Fin m)) (x:Fin n),
            (((Equiv.cast (congrArg Fin hm)).symm.trans (π.trans (Equiv.cast (congrArg Fin hm)))) x).val =
              (π ⟨x.val,by omega⟩).val:=by rintro _ rfl π x;rfl
        rw [hr (a+b) h4 (al α β) i];by_cases hi:i.val < a
        · rw [ag α β ⟨i.val,by omega⟩ hi];rfl
        · rw [aq α β ⟨i.val,by omega⟩ (by dsimp;omega)]
          have ha:a ≤ (σ i).val:=by
            by_contra hlt;have:=(h0 i).mpr (by omega);omega
          change a+((σ ⟨a+(i.val - a),by omega⟩).val - a)=(σ i).val;have ht:(⟨a+(i.val - a),by omega⟩ : Fin n)=i:=fe (by dsimp;omega);rw [ht];omega
    · intro x hx
      simp only [ms,mf,a5] at hx;rcases x with ⟨⟨a,b⟩,⟨α,β⟩⟩;dsimp only at hx ⊢;rcases hx with ⟨⟨h4,_⟩,_⟩;subst h4;simp only [Equiv.cast_refl,Equiv.refl_symm,Equiv.refl_trans,Equiv.trans_refl];rw [ln α β]
lemma hl : ai - Cy=bb+Cy*a8 cl*(ai - Cy):=by
  refine PowerSeries.ext fun n => ?_
  by_cases hn:n=0
  · subst hn
    have hb:coeff 0 (ai - Cy)=0:=by
      rw [map_sub,c9];simp [Cy]
    have hB:coeff 0 bb=0:=by simp [bb]
    have hC:coeff 0 (Cy*a8 cl*(ai - Cy))=0:=by
      rw [cz,map_mul,← cz,hb,mul_zero]
    rw [hb,map_add,hB,hC,add_zero]
  · have hL:coeff n (ai - Cy) =
        ∑ σ ∈ ab n,PX ^ (ad σ):=by
      simp only [map_sub,ai,Cy,coeff_mk,coeff_C,if_neg hn,sub_zero]
    rw [hL,map_add]
    have hD:coeff n (Cy*a8 cl*(ai - Cy)) =
        ∑ p ∈ (AD n).filter (fun p=>1 ≤ p.1 ∧ 1 ≤ p.2),
          ∑ x ∈ (ax p.1) ×ˢ (ab p.2),
            PX ^ (ad x.2+1):=by
      rw [mul_assoc];change coeff n (SC PX*(a8 cl*(ai - Cy))) = _;rw [coeff_C_mul,coeff_mul,mul_sum];rw [← sum_filter_add_sum_filter_not (AD n) (fun p=>1 ≤ p.1 ∧ 1 ≤ p.2)]
      have hh:∑ p ∈ (AD n).filter (fun p=>¬ (1 ≤ p.1 ∧ 1 ≤ p.2)),
          PX*(coeff p.1 (a8 cl)*coeff p.2 (ai - Cy))=0:=by
        refine sz fun p hp => ?_
        simp only [mf] at hp;by_cases h1:p.1=0
        · simp [h1,a8,cl]
        · have h2:p.2=0:=by omega
          have hb:coeff 0 (ai - Cy)=0:=by
            rw [map_sub,c9];simp [Cy]
          rw [h2,hb,mul_zero,mul_zero]
      rw [hh,add_zero];refine cg rfl fun p hp => ?_
      simp only [mf] at hp;have hE:p.1 ≠ 0:=by omega
      have hF:p.2 ≠ 0:=by omega
      simp only [a8,cl,coeff_map,coeff_mk,if_neg hE,
        map_sub,ai,Cy,coeff_C,if_neg hF,sub_zero,map_natCast]
      rw [sum_product];simp only [sum_const,nsmul_eq_mul,mul_sum];rw [← mul_sum,mul_sum];refine cg rfl fun β _ => by ring
    have hG:coeff n bb =
        ∑ p ∈ (AD n).filter (fun p=>1 ≤ p.1 ∧ p.2=0),
          ∑ x ∈ (ax p.1) ×ˢ (ab p.2),
            PX ^ (ad x.1):=by
      simp only [bb,coeff_mk,if_neg hn]
      have hj:(AD n).filter (fun p=>1 ≤ p.1 ∧ p.2=0)={(n,0)}:=by
        ext p;simp only [mf,a5,mem_singleton,Prod.ext_iff];omega
      rw [hj,sum_singleton,sum_product]
      have hz:ab 0={1}:=by
        ext σ;simp only [ab,mf,mu,ta,mem_singleton];constructor
        · intro _;ext i;exact Fin.elim0 i
        · rintro rfl ⟨p,_⟩;exact Fin.elim0 p
      rw [hz];simp
    rw [hG,hD]
    have hk :
        (∑ p ∈ (AD n).filter (fun p=>1 ≤ p.1 ∧ p.2=0),
          ∑ x ∈ (ax p.1) ×ˢ (ab p.2),PX ^ (ad x.1)) +
        (∑ p ∈ (AD n).filter (fun p=>1 ≤ p.1 ∧ 1 ≤ p.2),
          ∑ x ∈ (ax p.1) ×ˢ (ab p.2),PX ^ (ad x.2+1)) =
        ∑ p ∈ (AD n).filter (fun p=>1 ≤ p.1),
          ∑ x ∈ (ax p.1) ×ˢ (ab p.2),
            PX ^ (if p.2=0 then ad x.1 else ad x.2+1):=by
      have hq:Disjoint
          ((AD n).filter (fun p=>1 ≤ p.1 ∧ p.2=0))
          ((AD n).filter (fun p=>1 ≤ p.1 ∧ 1 ≤ p.2)):=by
        rw [disjoint_left];intro p h1 h2;simp only [mf] at h1 h2;omega
      have hd :
          (AD n).filter (fun p=>1 ≤ p.1 ∧ p.2=0) ∪
          (AD n).filter (fun p=>1 ≤ p.1 ∧ 1 ≤ p.2) =
          (AD n).filter (fun p=>1 ≤ p.1):=by
        ext ⟨a,b⟩;simp only [mem_union,mf,a5];omega
      rw [← hd,sum_union hq];congr 1
      · refine cg rfl fun p hp => ?_
        simp only [mf] at hp;simp [hp.2.2]
      · refine cg rfl fun p hp => ?_
        simp only [mf] at hp;have hA:p.2 ≠ 0:=by omega
        simp [hA]
    rw [hk,sum_sigma']
    symm
    refine sum_bij
      (fun (x:(p : ℕ × ℕ) × (Pm (Fin p.1) × Pm (Fin p.2))) hx =>
        let he:x.1.1+x.1.2=n :=
          a5.mp ((mf (p:=fun p : ℕ × ℕ=>1 ≤ p.1)).mp (ms.mp hx).1).1
        (Equiv.cast (congrArg Fin he)).symm.trans ((az x.2.1 x.2.2).trans (Equiv.cast (congrArg Fin he))))
      ?_ ?_ ?_ ?_
    · intro x hx
      simp only [ms,mf,a5,mem_product,
        ax,ab,mu,ta] at hx ⊢
      rcases x with ⟨⟨a,b⟩,⟨α,β⟩⟩;dsimp only at hx ⊢;rcases hx with ⟨⟨h4,_⟩,⟨⟨hαAv,_⟩,hβAv⟩⟩;subst h4;simpa using fb hαAv hβAv
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [ms,mf,a5,mem_product,
        ax,ab,mu,ta] at hx₁ hx₂
      rcases x₁ with ⟨⟨a₁,b₁⟩,⟨α₁,β₁⟩⟩;rcases x₂ with ⟨⟨a₂,b₂⟩,⟨α₂,β₂⟩⟩;dsimp only at hx₁ hx₂ heq;rcases hx₁ with ⟨⟨h1,ha1⟩,⟨⟨_,hInd1⟩,_⟩⟩;rcases hx₂ with ⟨⟨h2,ha2⟩,⟨⟨_,hInd2⟩,_⟩⟩
      have hr:a₁=a₂:=by
        by_contra hc;rcases lt_or_gt_of_ne hc with hlt | hgt
        · refine hInd2 a₁ ⟨by omega,hlt,fun i hi => ?_⟩
          have h5:=congrArg (fun π=>(π ⟨i.val,by omega⟩).val) heq
          have hf:((Equiv.cast (congrArg Fin h1)).symm.trans ((az α₁ β₁).trans
              (Equiv.cast (congrArg Fin h1))) ⟨i.val,by omega⟩).val=b₁+(α₁ ⟨i.val,hi⟩).val:=by
            subst h1;simpa using b5 α₁ β₁ ⟨i.val,by omega⟩ hi
          have hg:((Equiv.cast (congrArg Fin h2)).symm.trans ((az α₂ β₂).trans
              (Equiv.cast (congrArg Fin h2))) ⟨i.val,by omega⟩).val=b₂+(α₂ i).val:=by
            subst h2;simpa using b5 α₂ β₂ ⟨i.val,by omega⟩ i.isLt
          rw [hf,hg] at h5;omega
        · refine hInd1 a₂ ⟨by omega,hgt,fun i hi => ?_⟩
          have h5:=congrArg (fun π=>(π ⟨i.val,by omega⟩).val) heq
          have hf:((Equiv.cast (congrArg Fin h1)).symm.trans ((az α₁ β₁).trans
              (Equiv.cast (congrArg Fin h1))) ⟨i.val,by omega⟩).val=b₁+(α₁ i).val:=by
            subst h1;simpa using b5 α₁ β₁ ⟨i.val,by omega⟩ i.isLt
          have hg:((Equiv.cast (congrArg Fin h2)).symm.trans ((az α₂ β₂).trans
              (Equiv.cast (congrArg Fin h2))) ⟨i.val,by omega⟩).val=b₂+(α₂ ⟨i.val,hi⟩).val:=by
            subst h2;simpa using b5 α₂ β₂ ⟨i.val,by omega⟩ hi
          rw [hf,hg] at h5;omega
      have hs:b₁=b₂:=by omega
      subst hr;subst hs;subst h1;simp only [Equiv.cast_refl,Equiv.refl_symm,Equiv.refl_trans,Equiv.trans_refl] at heq
      have hα_eq : α₁=α₂:=by
        ext i;have h:=congrArg (fun π=>(π ⟨i.val,by omega⟩).val) heq;rw [b5 α₁ β₁ _ i.isLt,b5 α₂ β₂ _ i.isLt] at h;simp only [Fin.eta] at h;omega
      have hβ_eq : β₁=β₂:=by
        ext j;have h:=congrArg (fun π=>(π ⟨a₁+j.val,by omega⟩).val) heq;rw [b0 α₁ β₁ _ (by dsimp;omega),b0 α₂ β₂ _ (by dsimp;omega)] at h;simpa using h
      subst hα_eq;subst hβ_eq;rfl
    · intro σ hσ
      simp only [ab,mf,mu,ta] at hσ;let SCuts:=(Icc 1 n).filter (fun k=>∀ i : Fin n,i.val < k → n - k ≤ (σ i).val);have hc:SCuts.Nonempty:=⟨n,by simp only [SCuts,mf,mem_Icc];exact ⟨⟨by omega,le_refl _⟩,fun _ _ => by omega⟩⟩;set a:=SCuts.min' hc;have h6:a ∈ SCuts:=min'_mem SCuts hc;simp only [SCuts,mf,mem_Icc] at h6;rcases h6 with ⟨⟨ha1,han⟩,ha_cut⟩;have ht:=de σ han ha_cut;set b:=n - a;have h4:a+b=n:=by omega
      let αFwd:Fin a → Fin a:=fun i=>⟨(σ ⟨i.val,by omega⟩).val - b,by
        have:=(σ ⟨i.val,by omega⟩).isLt;omega⟩
      have hαInj:FI αFwd:=fun i₁ i₂ h=>by
        have hv:(σ ⟨i₁.val,by omega⟩).val - b=(σ ⟨i₂.val,by omega⟩).val - b:=congrArg Fin.val h;have h1:=ha_cut ⟨i₁.val,by omega⟩ i₁.isLt;have h2:=ha_cut ⟨i₂.val,by omega⟩ i₂.isLt;have ha:(⟨i₁.val,by omega⟩ : Fin n)=⟨i₂.val,by omega⟩:=σ.injective (fe (by omega));exact fe (Fin.mk.inj ha)
      let α:Pm (Fin a):=Equiv.ofBijective αFwd (Finite.injective_iff_bijective.mp hαInj)
      let βFwd:Fin b → Fin b:=fun j=>⟨(σ ⟨a+j.val,by omega⟩).val,by
        by_contra hge;have:=(ht ⟨a+j.val,by omega⟩).mpr (by omega);dsimp at this;omega⟩
      have hβInj:FI βFwd:=fun j₁ j₂ h=>by
        have hv:(βFwd j₁).val=(βFwd j₂).val:=congrArg Fin.val h;change (σ ⟨a+j₁.val,by omega⟩).val=(σ ⟨a+j₂.val,by omega⟩).val at hv;have ha:(⟨a+j₁.val,by omega⟩ : Fin n)=⟨a+j₂.val,by omega⟩:=σ.injective (fe hv);have h5:=Fin.mk.inj ha;exact fe (by omega)
      let β:Pm (Fin b):=Equiv.ofBijective βFwd (Finite.injective_iff_bijective.mp hβInj)
      have hαAv:Avoids2413 α:=by
        rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩;have h1:(σ ⟨r.val,by omega⟩).val - b < (σ ⟨p.val,by omega⟩).val - b:=hrp;have h2:(σ ⟨p.val,by omega⟩).val - b < (σ ⟨s.val,by omega⟩).val - b:=hps;have h3:(σ ⟨s.val,by omega⟩).val - b < (σ ⟨q.val,by omega⟩).val - b:=hsq;have:=ha_cut ⟨p.val,by omega⟩ p.isLt;have:=ha_cut ⟨q.val,by omega⟩ q.isLt;have:=ha_cut ⟨r.val,by omega⟩ r.isLt;have:=ha_cut ⟨s.val,by omega⟩ s.isLt
        exact hσ ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,⟨r.val,by omega⟩,⟨s.val,by omega⟩,
          hpq,hqr,hrs,by show (σ _).val < (σ _).val;omega,
          by show (σ _).val < (σ _).val;omega,by show (σ _).val < (σ _).val;omega⟩
      have hβAv:Avoids2413 β:=by
        rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩
        exact hσ ⟨⟨a+p.val,by omega⟩,⟨a+q.val,by omega⟩,⟨a+r.val,by omega⟩,⟨a+s.val,by omega⟩,
          by show a+p.val < a+q.val;have : p.val < q.val:=hpq;omega,
          by show a+q.val < a+r.val;have : q.val < r.val:=hqr;omega,
          by show a+r.val < a+s.val;have : r.val < s.val:=hrs;omega,hrp,hps,hsq⟩
      have hαInd:b3 α:=by
        intro c ⟨hc1,hc2,hcut⟩
        have hu:c ∈ SCuts:=by
          simp only [SCuts,mf,mem_Icc];refine ⟨⟨by omega,by omega⟩,fun i hi => ?_⟩
          have h1:=hcut ⟨i.val,by omega⟩ hi;have h2:=ha_cut i (by omega);change a - c ≤ (σ ⟨i.val,by omega⟩).val - b at h1;have h0:(⟨i.val,by omega⟩ : Fin n)=i:=fe rfl;rw [h0] at h1;omega
        have:=min'_le SCuts c hu;omega
      refine ⟨⟨(a,b),(α,β)⟩,?_,?_⟩
      · simp only [ms,mf,a5,mem_product,
          ax,ab,mu,ta]
        exact ⟨⟨h4,ha1⟩,⟨⟨hαAv,hαInd⟩,hβAv⟩⟩
      · ext i
        have hw:∀ (m:ℕ) (hm:m=n) (π:Pm (Fin m)) (x:Fin n),
            (((Equiv.cast (congrArg Fin hm)).symm.trans (π.trans (Equiv.cast (congrArg Fin hm)))) x).val =
              (π ⟨x.val,by omega⟩).val:=by rintro _ rfl π x;rfl
        rw [hw (a+b) h4 (az α β) i];by_cases hi:i.val < a
        · rw [b5 α β ⟨i.val,by omega⟩ hi]
          have h1:=ha_cut i hi;change b+((σ ⟨i.val,by omega⟩).val - b)=(σ i).val;have h0:(⟨i.val,by omega⟩ : Fin n)=i:=fe rfl;rw [h0];omega
        · rw [b0 α β ⟨i.val,by omega⟩ (by dsimp;omega)]
          change (σ ⟨a+(i.val - a),by omega⟩).val=(σ i).val;have h0:(⟨a+(i.val - a),by omega⟩ : Fin n)=i:=fe (by dsimp;omega);rw [h0]
    · intro x hx
      simp only [ms,mf,a5,mem_product,
        ax] at hx
      rcases x with ⟨⟨a,b⟩,⟨α,β⟩⟩;dsimp only at hx ⊢;rcases hx with ⟨⟨h4,ha1⟩,⟨⟨_,hInd⟩,_⟩⟩;subst h4;simp only [Equiv.cast_refl,Equiv.refl_symm,Equiv.refl_trans,Equiv.trans_refl];by_cases hy:b=0
      · subst hy;simp [kh]
      · simp only [if_neg hy]
        rw [jd ha1 (by omega) hInd β]
lemma jo : bb=(ai - Cy)*(1 - Cy*a8 cl):=by
  have h:=hl;linear_combination -h
lemma lm : cl*G1=G1 - 1:=by
  have h:=congrArg (bj 1) hl
  simp only [map_sub,map_add,map_mul,fd,f2,g7,
    e5,one_mul] at h
  linear_combination -h
lemma dz {R:Type*} [CommSemiring R] (f:PS R) (c d : ℕ) :
    coeff d (f ^ c) =
      ∑ m ∈ (univ:Finset (Fin c → Fin (d+1))).filter (fun m=>∑ r,(m r).val=d),
        ∏ r : Fin c,coeff (m r).val f:=by
  induction c generalizing d with
  | zero =>
    by_cases hd:d=0
    · subst hd
      simp only [pow_zero,coeff_one,↓reduceIte]
      have h1:(univ:Finset (Fin 0 → Fin 1)).filter (fun m=>∑ r : Fin 0,(m r).val=0) =
          univ:=by ext m;simp
      rw [h1];simp
    · simp only [pow_zero,coeff_one,if_neg hd]
      symm;refine sz fun m hm => ?_
      simp only [mf,mu,ta,univ_eq_empty,sum_empty] at hm;omega
  | succ c ih =>
    rw [pow_succ,coeff_mul]
    have hL :
        ∑ p ∈ AD d,
          coeff p.1 (f ^ c)*coeff p.2 f =
        ∑ p ∈ AD d,
          ∑ m ∈ (univ:Finset (Fin c → Fin (p.1+1))).filter (fun m=>∑ r,(m r).val=p.1),
            (∏ r : Fin c,coeff (m r).val f)*coeff p.2 f:=by
      refine cg rfl fun p _ => by rw [ih p.1,sum_mul]
    rw [hL,sum_sigma']
    refine sum_bij
      (fun (x:(p : ℕ × ℕ) × (Fin c → Fin (p.1+1))) hx=>fun r : Fin (c+1) =>
        if h : r.val < c then
          (⟨(x.2 ⟨r.val,h⟩).val,by
            have h1:=a5.mp (ms.mp hx).1;have:=(x.2 ⟨r.val,h⟩).isLt;omega⟩ : Fin (d+1))
        else
          (⟨x.1.2,by
            have h1:=a5.mp (ms.mp hx).1;omega⟩ : Fin (d+1)))
      ?_ ?_ ?_ ?_
    · intro x hx
      simp only [ms,a5,mf,mu,ta] at hx ⊢;rw [Fin.sum_univ_castSucc]
      have h1:∑ i : Fin c,(if h : (i.castSucc).val < c then
            (⟨(x.2 ⟨(i.castSucc).val,h⟩).val,by have:=(x.2 ⟨(i.castSucc).val,h⟩).isLt;omega⟩ : Fin (d+1))
          else ⟨x.1.2,by omega⟩).val=∑ i : Fin c,(x.2 i).val:=by
        refine cg rfl fun i _ => ?_
        simp only [Fin.val_castSucc,i.isLt,↓reduceDIte]
      have h2:(if h : (Fin.last c).val < c then
            (⟨(x.2 ⟨(Fin.last c).val,h⟩).val,by have:=(x.2 ⟨(Fin.last c).val,h⟩).isLt;omega⟩ : Fin (d+1))
          else ⟨x.1.2,by omega⟩).val=x.1.2:=by
        simp only [Fin.val_last,lt_irrefl,↓reduceDIte]
      rw [h1,h2,hx.2];exact hx.1
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [ms,a5,mf,mu,ta] at hx₁ hx₂;have h0:=congrArg (fun g=>(g (Fin.last c)).val) heq;simp only [Fin.val_last,lt_irrefl,↓reduceDIte] at h0;have h4:x₁.1.1=x₂.1.1:=by omega
      rcases x₁ with ⟨⟨u₁,v₁⟩,m₁⟩;rcases x₂ with ⟨⟨u₂,v₂⟩,m₂⟩;dsimp only at h4 h0;subst h4;subst h0;congr 1;funext r;have hr:=congrArg (fun g=>(g r.castSucc).val) heq;simp only [Fin.val_castSucc,r.isLt,↓reduceDIte] at hr;exact fe hr
    · intro m hm
      simp only [mf,mu,ta] at hm
      have h3:(∑ r : Fin c,(m r.castSucc).val)+(m (Fin.last c)).val=d:=by
        rw [← Fin.sum_univ_castSucc (fun r : Fin (c+1)=>(m r).val)];exact hm
      let u:=∑ r : Fin c,(m r.castSucc).val;let v:=(m (Fin.last c)).val
      let m':Fin c → Fin (u+1):=fun r=>⟨(m r.castSucc).val,by
        have : (m r.castSucc).val ≤ u :=
          single_le_sum (f:=fun r : Fin c=>(m r.castSucc).val)
            (fun _ _ => Nat.zero_le _) (mu r)
        omega⟩
      refine ⟨⟨(u,v),m'⟩,?_,?_⟩
      · simp only [ms,a5,mf,mu,ta]
        exact ⟨h3,rfl⟩
      · funext r
        by_cases h:r.val < c
        · rw [dif_pos h];ext;rfl
        · rw [dif_neg h];ext;dsimp only [v]
          have hr:r=Fin.last c:=fe (by have:=r.isLt;simp;omega);rw [hr]
    · intro x hx
      rw [Fin.prod_univ_castSucc (fun r : Fin (c+1) => _)];refine congrArg₂ (· * ·) ?_ ?_
      · refine prod_congr rfl fun i _ => ?_
        dsimp only;rw [dif_pos (by simp [i.isLt])];simp
      · dsimp only;rw [dif_neg (by simp)]
lemma ia (n:ℕ) : coeff n G1=((ab n).card : ℚ):=by
  by_cases hn:n=0
  · subst hn
    simp only [G1,c2,map_add,coeff_one,coeff_mk,↓reduceIte,add_zero]
    have h0:(ab 0).card=1:=by
      have : ab 0=univ:=by
        ext σ;simp only [ab,mf,mu,ta,iff_true];rintro ⟨p,_⟩;exact Fin.elim0 p
      rw [this];simp
    simp [h0]
  · simp [G1,c2,hn]
lemma en (n:ℕ) :
    coeff n (a8 G1)=((ab n).card : PQ):=by
  simp [a8,ia]
noncomputable def b7 {k:ℕ} (L:Pm (Fin k)) : Fin (ad L) → ℕ :=
  fun r=>(ap L).orderEmbOfFin rfl r
lemma b9 {k:ℕ} (L:Pm (Fin k)) : StrictMono (b7 L) :=
  ((ap L).orderEmbOfFin rfl).strictMono
lemma k8 {k:ℕ} (L:Pm (Fin k)) (r:Fin (ad L)) : b7 L r ∈ ap L :=
  orderEmbOfFin_mem (ap L) rfl r
lemma e0 {k:ℕ} (L:Pm (Fin k)) (r:Fin (ad L)) : b7 L r ≤ k:=by
  have:=k8 L r;simp only [ap,mf,mr] at this;omega
lemma gp {k:ℕ} (L:Pm (Fin k)) (r:Fin (ad L)) : ¬ an L (b7 L r):=by
  have:=k8 L r;simp only [ap,mf] at this;exact this.2
lemma d4 {k:ℕ} (L:Pm (Fin k)) (g:ℕ) :
    g ∈ ap L ↔ ∃ r : Fin (ad L),b7 L r=g:=by
  constructor
  · intro hg
    have h0:=range_orderEmbOfFin (ap L) rfl;have : g ∈ Set.range ((ap L).orderEmbOfFin rfl):=by rw [h0];exact hg
    rcases this with ⟨r,hr⟩;exact ⟨r,hr⟩
  · rintro ⟨r,rfl⟩;exact k8 L r
def a6 {a:ℕ} (k:ℕ) (m:Fin a → ℕ) (r:Fin a) : ℕ :=
  k+1 + ∑ s ∈ univ.filter (fun s : Fin a=>r < s),m s
lemma cy {a:ℕ} (k:ℕ) (m:Fin a → ℕ) (r:Fin a) :
    a6 k m r=k+1 + a0 (fun j=>m (Fin.rev j)) (Fin.rev r):=by
  unfold a6 a0
  congr 1;refine sum_bij (fun s _ => Fin.rev s) ?_ ?_ ?_ ?_
  · intro s hs;simp only [mf,mu,ta] at hs ⊢
    exact Fin.rev_lt_rev.mpr hs
  · intro _ _ _ _ h;exact Fin.rev_injective h
  · intro j hj;simp only [mf,mu,ta] at hj
    exact ⟨Fin.rev j,by simp only [mf,mu,ta];exact Fin.rev_lt_rev.mp (by simpa using hj),Fin.rev_rev j⟩
  · intro s _;simp
lemma h8 {a:ℕ} (m:Fin a → ℕ) :
    ∑ j : Fin a,m (Fin.rev j)=∑ r : Fin a,m r :=
  Equiv.sum_comp Fin.revPerm m
lemma c1 {a:ℕ} (k:ℕ) (m:Fin a → ℕ) (r:Fin a) :
    a6 k m r+m r ≤ k+1 + ∑ s : Fin a,m s:=by
  rw [cy,← h8 m];have h:=aa (fun j=>m (Fin.rev j)) (Fin.rev r);simp only [Fin.rev_rev] at h;omega
lemma il {a:ℕ} (k:ℕ) (m:Fin a → ℕ) {r₁ r₂ : Fin a} (h:r₁ < r₂) :
    a6 k m r₂+m r₂ ≤ a6 k m r₁:=by
  rw [cy,cy];have h0:Fin.rev r₂ < Fin.rev r₁:=Fin.rev_lt_rev.mpr h;have h1:=ao (fun j=>m (Fin.rev j)) h0;simp only [Fin.rev_rev] at h1;omega
noncomputable def dm {a k n : ℕ} (m:Fin a → ℕ) (h0:k+∑ r : Fin a,m r=n)
    (x:Fin (n+1)) (hx:k < x.val) : Fin a :=
  Fin.rev (aj (fun j=>m (Fin.rev j))
    (show ∑ j : Fin a,m (Fin.rev j)=n - k by rw [h8];omega)
    ⟨x.val - (k+1),by omega⟩)
lemma fo {a k n : ℕ} (m:Fin a → ℕ) (h0:k+∑ r : Fin a,m r=n)
    (x:Fin (n+1)) (hx:k < x.val) :
    a6 k m (dm m h0 x hx) ≤ x.val ∧
    x.val < a6 k m (dm m h0 x hx)+m (dm m h0 x hx):=by
  unfold dm
  rw [cy,Fin.rev_rev]
  have h:=a9 (fun j=>m (Fin.rev j))
    (show ∑ j : Fin a,m (Fin.rev j)=n - k by rw [h8];omega)
    ⟨x.val - (k+1),by omega⟩
  dsimp at h;omega
lemma ik {a k n : ℕ} (m:Fin a → ℕ) (h0:k+∑ r : Fin a,m r=n)
    (x:Fin (n+1)) (hx:k < x.val) {r:Fin a}
    (h1:a6 k m r ≤ x.val) (h2:x.val < a6 k m r+m r) :
    dm m h0 x hx=r:=by
  unfold dm
  rw [cy] at h1 h2
  have h3:=d7 (fun j=>m (Fin.rev j))
    (show ∑ j : Fin a,m (Fin.rev j)=n - k by rw [h8];omega)
    ⟨x.val - (k+1),by omega⟩ (r:=Fin.rev r) (by dsimp;omega) (by dsimp;simp only [Fin.rev_rev];omega)
  rw [h3,Fin.rev_rev]
noncomputable def em {k:ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ) (v:ℕ) : ℕ :=
  v+∑ s ∈ univ.filter (fun s : Fin (ad L)=>b7 L s ≤ v),m s
noncomputable def dq {k:ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (r:Fin (ad L)) (w:ℕ) : ℕ :=
  b7 L r+(∑ s ∈ univ.filter (fun s : Fin (ad L)=>s < r),m s)+w
lemma jw {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h0:k+∑ r,m r=n) {v:ℕ} (hv:v < k) : em L m v < n:=by
  unfold em
  have h1:∑ s ∈ univ.filter (fun s : Fin (ad L)=>b7 L s ≤ v),m s ≤ ∑ s,m s :=
    sum_le_sum_of_subset (filter_subset _ _)
  omega
lemma k6 {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h0:k+∑ r,m r=n) (r:Fin (ad L)) {w:ℕ} (hw:w < m r) : dq L m r w < n:=by
  unfold dq
  have h1:=e0 L r;have h2:=aa m r
  unfold a0 at h2
  omega
lemma ck {k:ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ) :
    StrictMono (em L m):=by
  intro v₁ v₂ hlt
  unfold em
  have h0:univ.filter (fun s : Fin (ad L)=>b7 L s ≤ v₁) ⊆
      univ.filter (fun s : Fin (ad L)=>b7 L s ≤ v₂):=by
    intro s hs;simp only [mf,mu,ta] at hs ⊢;omega
  have h1:=sum_le_sum_of_subset (f:=m) h0;omega
lemma eu {k:ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    {r₁ r₂ : Fin (ad L)} (hr:r₁ < r₂) {w₁ w₂ : ℕ} (hw₁:w₁ < m r₁) :
    dq L m r₁ w₁ < dq L m r₂ w₂:=by
  unfold dq
  have hg:b7 L r₁ < b7 L r₂:=b9 L hr;have h0:=ao m hr
  unfold a0 at h0
  omega
lemma dv {k:ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    {v:ℕ} {r:Fin (ad L)} (hv:v < b7 L r) (w:ℕ) :
    em L m v < dq L m r w:=by
  unfold em dq
  have h0:univ.filter (fun s : Fin (ad L)=>b7 L s ≤ v) ⊆
      univ.filter (fun s : Fin (ad L)=>s < r):=by
    intro s hs;simp only [mf,mu,ta] at hs ⊢;exact (b9 L).lt_iff_lt.mp (by omega)
  have h1:=sum_le_sum_of_subset (f:=m) h0;omega
lemma dw {k:ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    {v:ℕ} {r:Fin (ad L)} (hv:b7 L r ≤ v) {w:ℕ} (hw:w < m r) :
    dq L m r w < em L m v:=by
  unfold em dq
  have h0:insert r (univ.filter (fun s : Fin (ad L)=>s < r)) ⊆
      univ.filter (fun s : Fin (ad L)=>b7 L s ≤ v):=by
    intro s hs;simp only [mem_insert,mf,mu,ta] at hs ⊢;rcases hs with rfl | hlt
    · exact hv
    · exact le_trans (le_of_lt (b9 L hlt)) hv
  have h1:r ∉ univ.filter (fun s : Fin (ad L)=>s < r):=by simp
  have h2:=sum_le_sum_of_subset (f:=m) h0;rw [sum_insert h1] at h2;omega
noncomputable def e8 {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h0:k+∑ r,m r=n) (R:(r : Fin (ad L)) → Pm (Fin (m r)))
    (x:Fin (n+1)) : Fin (n+1) :=
  if h1 : x.val < k then
    ⟨em L m (L ⟨x.val,h1⟩).val,by have:=jw L m h0 (L ⟨x.val,h1⟩).isLt;omega⟩
  else if h2 : x.val=k then
    ⟨n,by omega⟩
  else
    let hx:k < x.val:=by omega
    let r:=dm m h0 x hx;have hr:a6 k m r ≤ x.val ∧ x.val < a6 k m r+m r:=fo m h0 x hx;let t:Fin (m r):=⟨x.val - a6 k m r,by omega⟩
    ⟨dq L m r (R r t).val,by have:=k6 L m h0 r (R r t).isLt;omega⟩
lemma dt {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h0:k+∑ r,m r=n) (R:(r : Fin (ad L)) → Pm (Fin (m r)))
    (x:Fin (n+1)) (hx:x.val < k) :
    (e8 L m h0 R x).val=em L m (L ⟨x.val,hx⟩).val:=by
  unfold e8;rw [dif_pos hx]
lemma du {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h0:k+∑ r,m r=n) (R:(r : Fin (ad L)) → Pm (Fin (m r)))
    (x:Fin (n+1)) (hx:x.val=k) :
    (e8 L m h0 R x).val=n:=by
  unfold e8;rw [dif_neg (by omega),dif_pos hx]
lemma gn {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h0:k+∑ r,m r=n) (R:(r : Fin (ad L)) → Pm (Fin (m r)))
    (r:Fin (ad L)) (t:Fin (m r)) (hx:a6 k m r+t.val < n+1) :
    (e8 L m h0 R ⟨a6 k m r+t.val,hx⟩).val=dq L m r (R r t).val:=by
  unfold e8
  have h1:k < (⟨a6 k m r+t.val,hx⟩ : Fin (n+1)).val:=by
    dsimp;unfold a6;omega
  rw [dif_neg (by omega),dif_neg (by omega)]
  have h2:dm m h0 ⟨a6 k m r+t.val,hx⟩ h1=r :=
    ik m h0 ⟨a6 k m r+t.val,hx⟩ h1 (by dsimp;omega) (by dsimp;have:=t.isLt;omega)
  have h3:∀ (r':Fin (ad L)) (h5:r'=r)
      (pf:a6 k m r+t.val - a6 k m r' < m r'),
      dq L m r' (R r' ⟨a6 k m r+t.val - a6 k m r',pf⟩).val =
        dq L m r (R r t).val:=by
    rintro r' rfl pf
    have h4:(⟨a6 k m r'+t.val - a6 k m r',pf⟩ : Fin (m r'))=t:=by
      ext;simp
    rw [h4]
  exact h3 _ h2 _
lemma j4 {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h0:k+∑ r,m r=n) (R:(r : Fin (ad L)) → Pm (Fin (m r))) :
    FI (e8 L m h0 R):=by
  intro x₁ x₂ heq;have hv:=congrArg Fin.val heq
  have h1:∀ x : Fin (n+1),k < x.val →
      ∃ (r:Fin (ad L)) (t:Fin (m r)),
        x.val=a6 k m r+t.val ∧ (e8 L m h0 R x).val=dq L m r (R r t).val:=by
    intro x hx;set r:=dm m h0 x hx;have hr:a6 k m r ≤ x.val ∧ x.val < a6 k m r+m r:=fo m h0 x hx;let t:Fin (m r):=⟨x.val - a6 k m r,by omega⟩
    have hc:x=⟨a6 k m r+t.val,by dsimp [t];omega⟩ :=
      fe (by show x.val=a6 k m r+t.val;dsimp [t];omega)
    refine ⟨r,t,by dsimp [t];omega,?_⟩
    conv_lhs=>rw [hc]
    exact gn L m h0 R r t (by dsimp [t];omega)
  by_cases h2:x₁.val < k <;> by_cases h3:x₂.val < k
  · rw [dt L m h0 R x₁ h2,dt L m h0 R x₂ h3] at hv
    have:=(ck L m).injective hv;exact fe (Fin.mk.inj (L.injective (fe this)))
  · rw [dt L m h0 R x₁ h2] at hv
    by_cases h5:x₂.val=k
    · rw [du L m h0 R x₂ h5] at hv
      have:=jw L m h0 (L ⟨x₁.val,h2⟩).isLt;omega
    · rcases h1 x₂ (by omega) with ⟨r₂,t₂,_,hv₂⟩
      rw [hv₂] at hv;by_cases h4:(L ⟨x₁.val,h2⟩).val < b7 L r₂
      · have:=dv L m h4 (R r₂ t₂).val;omega
      · have:=dw L m (by omega : b7 L r₂ ≤ (L ⟨x₁.val,h2⟩).val) (R r₂ t₂).isLt;omega
  · rw [dt L m h0 R x₂ h3] at hv
    by_cases h6:x₁.val=k
    · rw [du L m h0 R x₁ h6] at hv
      have:=jw L m h0 (L ⟨x₂.val,h3⟩).isLt;omega
    · rcases h1 x₁ (by omega) with ⟨r₁,t₁,_,hv₁⟩
      rw [hv₁] at hv;by_cases h4:(L ⟨x₂.val,h3⟩).val < b7 L r₁
      · have:=dv L m h4 (R r₁ t₁).val;omega
      · have:=dw L m (by omega : b7 L r₁ ≤ (L ⟨x₂.val,h3⟩).val) (R r₁ t₁).isLt;omega
  · by_cases h6:x₁.val=k <;> by_cases h5:x₂.val=k
    · exact fe (by omega)
    · rw [du L m h0 R x₁ h6] at hv
      rcases h1 x₂ (by omega) with ⟨r₂,t₂,_,hv₂⟩;rw [hv₂] at hv;have:=k6 L m h0 r₂ (R r₂ t₂).isLt;omega
    · rw [du L m h0 R x₂ h5] at hv
      rcases h1 x₁ (by omega) with ⟨r₁,t₁,_,hv₁⟩;rw [hv₁] at hv;have:=k6 L m h0 r₁ (R r₁ t₁).isLt;omega
    · rcases h1 x₁ (by omega) with ⟨r₁,t₁,hx₁,hv₁⟩
      rcases h1 x₂ (by omega) with ⟨r₂,t₂,hx₂,hv₂⟩;rw [hv₁,hv₂] at hv
      have ha:r₁=r₂:=by
        rcases lt_trichotomy r₁ r₂ with hlt | heq' | hgt
        · have:=eu L m hlt (R r₁ t₁).isLt (w₂:=(R r₂ t₂).val);omega
        · exact heq'
        · have:=eu L m hgt (R r₂ t₂).isLt (w₂:=(R r₁ t₁).val);omega
      subst ha
      unfold dq at hv
      have hb:t₁=t₂:=R r₁ |>.injective (fe (by omega));subst hb;exact fe (by omega)
noncomputable def ae {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h0:k+∑ r,m r=n) (R:(r : Fin (ad L)) → Pm (Fin (m r))) :
    Pm (Fin (n+1)) :=
  Equiv.ofBijective (e8 L m h0 R)
    (Finite.injective_iff_bijective.mp (j4 L m h0 R))
lemma ah {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h0:k+∑ r,m r=n) (R:(r : Fin (ad L)) → Pm (Fin (m r)))
    (x:Fin (n+1)) (hx:x.val < k) :
    (ae L m h0 R x).val=em L m (L ⟨x.val,hx⟩).val :=
  dt L m h0 R x hx
lemma cf {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h0:k+∑ r,m r=n) (R:(r : Fin (ad L)) → Pm (Fin (m r)))
    (x:Fin (n+1)) (hx:x.val=k) :
    (ae L m h0 R x).val=n :=
  du L m h0 R x hx
lemma cm {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h0:k+∑ r,m r=n) (R:(r : Fin (ad L)) → Pm (Fin (m r)))
    (r:Fin (ad L)) (t:Fin (m r)) (hx:a6 k m r+t.val < n+1) :
    (ae L m h0 R ⟨a6 k m r+t.val,hx⟩).val=dq L m r (R r t).val :=
  gn L m h0 R r t hx
lemma df {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h0:k+∑ r,m r=n) (R:(r : Fin (ad L)) → Pm (Fin (m r)))
    (x:Fin (n+1)) (hx:k < x.val) :
    ∃ (r:Fin (ad L)) (t:Fin (m r)),
      x.val=a6 k m r+t.val ∧ (ae L m h0 R x).val=dq L m r (R r t).val:=by
  set r:=dm m h0 x hx;have hr:a6 k m r ≤ x.val ∧ x.val < a6 k m r+m r:=fo m h0 x hx;let t:Fin (m r):=⟨x.val - a6 k m r,by omega⟩
  have h1:x=⟨a6 k m r+t.val,by dsimp [t];omega⟩ :=
    fe (by show x.val=a6 k m r+t.val;dsimp [t];omega)
  refine ⟨r,t,by dsimp [t];omega,?_⟩
  conv_lhs=>rw [h1]
  exact cm L m h0 R r t (by dsimp [t];omega)
lemma k5 {k n : ℕ} {L:Pm (Fin k)} (hL:Avoids2413 L)
    (m:Fin (ad L) → ℕ) (h0:k+∑ r,m r=n)
    {R:(r : Fin (ad L)) → Pm (Fin (m r))} (hR : ∀ r,Avoids2413 (R r)) :
    Avoids2413 (ae L m h0 R):=by
  rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩
  have hv:(ae L m h0 R p).val < n:=by
    have : (ae L m h0 R p).val < (ae L m h0 R s).val:=hps;have:=(ae L m h0 R s).isLt;omega
  have hw:(ae L m h0 R r).val < n:=by
    have : (ae L m h0 R r).val < (ae L m h0 R p).val:=hrp;omega
  have hx:(ae L m h0 R s).val < n:=by
    have : (ae L m h0 R s).val < (ae L m h0 R q).val:=hsq;have:=(ae L m h0 R q).isLt;omega
  have hB:p.val ≠ k:=fun h=>by rw [cf L m h0 R p h] at hv;omega
  have hC:r.val ≠ k:=fun h=>by rw [cf L m h0 R r h] at hw;omega
  have hD:s.val ≠ k:=fun h=>by rw [cf L m h0 R s h] at hx;omega
  have h5:∀ {x₁ x₂ : Fin (n+1)} {b₁ b₂ : Fin (ad L)} {t₁:Fin (m b₁)} {t₂:Fin (m b₂)},
      x₁.val=a6 k m b₁+t₁.val → x₂.val=a6 k m b₂+t₂.val →
      x₁ < x₂ → b₂ ≤ b₁:=by
    intro x₁ x₂ b₁ b₂ t₁ t₂ hx₁ hx₂ hlt;by_contra hgt;push Not at hgt;have:=il k m hgt;have : x₁.val < x₂.val:=hlt;have:=t₂.isLt;omega
  have hb:∀ {b₁ b₂ : Fin (ad L)} {t₁:Fin (m b₁)} {t₂:Fin (m b₂)},
      dq L m b₁ (R b₁ t₁).val < dq L m b₂ (R b₂ t₂).val → b₁ ≤ b₂:=by
    intro b₁ b₂ t₁ t₂ hlt;by_contra hgt;push Not at hgt;have:=eu L m hgt (R b₂ t₂).isLt (w₂:=(R b₁ t₁).val);omega
  by_cases hc:s.val < k
  ·
    have h4:p.val < k:=lt_trans (lt_trans hpq hqr) (lt_trans hrs hc);have h6:q.val < k:=lt_trans hqr (lt_trans hrs hc);have ha:r.val < k:=lt_trans hrs hc;have h1:(ae L m h0 R r).val < (ae L m h0 R p).val:=hrp;have h2:(ae L m h0 R p).val < (ae L m h0 R s).val:=hps;have h3:(ae L m h0 R s).val < (ae L m h0 R q).val:=hsq;rw [ah L m h0 R r ha,ah L m h0 R p h4] at h1;rw [ah L m h0 R p h4,ah L m h0 R s hc] at h2;rw [ah L m h0 R s hc,ah L m h0 R q h6] at h3
    exact hL ⟨⟨p.val,h4⟩,⟨q.val,h6⟩,⟨r.val,ha⟩,⟨s.val,hc⟩,hpq,hqr,hrs,
      (ck L m).lt_iff_lt.mp h1,
      (ck L m).lt_iff_lt.mp h2,
      (ck L m).lt_iff_lt.mp h3⟩
  · have hg:k < s.val:=by omega
    by_cases hh:k < p.val
    ·
      have hi:k < q.val:=lt_trans hh hpq;have hd:k < r.val:=lt_trans hi hqr;rcases df L m h0 R p hh with ⟨bp,tp,hpx,hpv⟩;rcases df L m h0 R q hi with ⟨bq,tq,hqx,hqv⟩;rcases df L m h0 R r hd with ⟨br,tr,hrx,hrv⟩;rcases df L m h0 R s hg with ⟨bs,ts,hsx,hsv⟩;have he:bq ≤ bp:=h5 hpx hqx hpq;have hq:br ≤ bq:=h5 hqx hrx hqr;have hf:bs ≤ br:=h5 hrx hsx hrs;have h1:(ae L m h0 R r).val < (ae L m h0 R p).val:=hrp;have h2:(ae L m h0 R p).val < (ae L m h0 R s).val:=hps;have h3:(ae L m h0 R s).val < (ae L m h0 R q).val:=hsq;rw [hrv,hpv] at h1;rw [hpv,hsv] at h2;rw [hsv,hqv] at h3;have hE:br ≤ bp:=hb h1;have hj:bp ≤ bs:=hb h2;have hk:bs ≤ bq:=hb h3;have hF:bq=bp:=le_antisymm he (le_trans hj hk);have hy:bs=bp:=le_antisymm (le_trans hk he) hj;have hG:br=bp:=le_antisymm (le_trans hq he) (hy ▸ hf);subst bq;subst br;subst bs
      unfold dq at h1 h2 h3
      have hr:tp < tq:=by show tp.val < tq.val;have : p.val < q.val:=hpq;omega
      have hs:tq < tr:=by show tq.val < tr.val;have : q.val < r.val:=hqr;omega
      have ht:tr < ts:=by show tr.val < ts.val;have : r.val < s.val:=hrs;omega
      exact hR bp ⟨tp,tq,tr,ts,hr,hs,ht,
        by show (R bp tr).val < (R bp tp).val;omega,
        by show (R bp tp).val < (R bp ts).val;omega,
        by show (R bp ts).val < (R bp tq).val;omega⟩
    ·
      have h4:p.val < k:=by omega
      rcases df L m h0 R s hg with ⟨bs,ts,hsx,hsv⟩;by_cases ha:r.val < k
      ·
        have h6:q.val < k:=lt_trans hqr ha;have h1:(ae L m h0 R r).val < (ae L m h0 R p).val:=hrp;have h2:(ae L m h0 R p).val < (ae L m h0 R s).val:=hps;have h3:(ae L m h0 R s).val < (ae L m h0 R q).val:=hsq;rw [ah L m h0 R r ha,ah L m h0 R p h4] at h1;rw [ah L m h0 R p h4,hsv] at h2;rw [hsv,ah L m h0 R q h6] at h3;have hu:L ⟨r.val,ha⟩ < L ⟨p.val,h4⟩:=(ck L m).lt_iff_lt.mp h1
        have hm:(L ⟨p.val,h4⟩).val < b7 L bs:=by
          by_contra hge;have:=dw L m (by omega : b7 L bs ≤ (L ⟨p.val,h4⟩).val) (R bs ts).isLt;omega
        have hn:b7 L bs ≤ (L ⟨q.val,h6⟩).val:=by
          by_contra hlt;have:=dv L m (by omega : (L ⟨q.val,h6⟩).val < b7 L bs) (R bs ts).val;omega
        exact gp L bs ⟨⟨p.val,h4⟩,⟨q.val,h6⟩,⟨r.val,ha⟩,hpq,hqr,hu,hm,hn⟩
      ·
        have hd:k < r.val:=by omega
        rcases df L m h0 R r hd with ⟨br,tr,hrx,hrv⟩;have hf:bs ≤ br:=h5 hrx hsx hrs;have h1:(ae L m h0 R r).val < (ae L m h0 R p).val:=hrp;have h2:(ae L m h0 R p).val < (ae L m h0 R s).val:=hps;rw [hrv,ah L m h0 R p h4] at h1;rw [ah L m h0 R p h4,hsv] at h2
        have hz:b7 L br ≤ (L ⟨p.val,h4⟩).val:=by
          by_contra hlt;have:=dv L m (by omega : (L ⟨p.val,h4⟩).val < b7 L br) (R br tr).val;omega
        have hA:(L ⟨p.val,h4⟩).val < b7 L bs:=by
          by_contra hge;have:=dw L m (by omega : b7 L bs ≤ (L ⟨p.val,h4⟩).val) (R bs ts).isLt;omega
        have hp:br < bs:=(b9 L).lt_iff_lt.mp (by omega);exact not_lt_of_ge hf hp
lemma j6 {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h2:k+∑ r,m r=n) (R:(r : Fin (ad L)) → Pm (Fin (m r)))
    (h0 : ∀ r,m r=0) :
    ad (ae L m h2 R)=ad L+1:=by
  have he:k=n:=by
    have : ∑ r : Fin (ad L),m r=0:=sz fun r _ => h0 r;omega
  subst he
  have h3:∀ v,em L m v=v:=fun v=>by
    unfold em;simp [h0]
  have ha:∀ g ≤ k,an (ae L m h2 R) g ↔ an L g:=by
    intro g hg;constructor
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      have h4:r.val < k:=by
        by_contra hge;have hf:r.val=k:=by have:=r.isLt;omega
        have h1:(ae L m h2 R r).val < (ae L m h2 R p).val:=hrp;rw [cf L m h2 R r hf] at h1;have:=(ae L m h2 R p).isLt;omega
      have h5:q.val < k:=lt_trans hqr h4;have h6:p.val < k:=lt_trans hpq h5;have h1:(ae L m h2 R r).val < (ae L m h2 R p).val:=hrp;rw [ah L m h2 R r h4,ah L m h2 R p h6,h3,h3] at h1;rw [ah L m h2 R p h6,h3] at hp;rw [ah L m h2 R q h5,h3] at hq;exact ⟨⟨p.val,h6⟩,⟨q.val,h5⟩,⟨r.val,h4⟩,hpq,hqr,h1,hp,hq⟩
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      refine ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,⟨r.val,by omega⟩,hpq,hqr,?_,?_,?_⟩
      · show (ae L m h2 R ⟨r.val,by omega⟩).val < (ae L m h2 R ⟨p.val,by omega⟩).val
        rw [ah L m h2 R _ r.isLt,ah L m h2 R _ p.isLt,h3,h3];exact hrp
      · rw [ah L m h2 R _ p.isLt,h3];exact hp
      · rw [ah L m h2 R _ q.isLt,h3];exact hq
  have hb:ap (ae L m h2 R)=insert (k+1) (ap L):=by
    ext g;simp only [ap,mem_insert,mf,mr];constructor
    · rintro ⟨hg,hnc⟩
      by_cases hd:g=k+1
      · exact Or.inl hd
      · exact Or.inr ⟨by omega,fun hc=>hnc ((ha g (by omega)).mpr hc)⟩
    · rintro (rfl | ⟨hg,hnc⟩)
      · exact ⟨by omega,dx _⟩
      · exact ⟨by omega,fun hc=>hnc ((ha g (by omega)).mp hc)⟩
  have hh:k+1 ∉ ap L:=by simp only [ap,mf,mr];omega
  unfold ad;rw [hb,card_insert_of_notMem hh]
lemma ja {k n : ℕ} (L:Pm (Fin k)) (m:Fin (ad L) → ℕ)
    (h3:k+∑ r,m r=n) (R:(r : Fin (ad L)) → Pm (Fin (m r)))
    (h0:Fin (ad L)) (hz:0 < m h0) (hm : ∀ s < h0,m s=0) :
    ad (ae L m h3 R)=(h0.val+1)+ad (R h0):=by
  let h4:=b7 L h0
  have hu:∑ s ∈ univ.filter (fun s : Fin (ad L)=>s < h0),m s=0 :=
    sz fun s hs=>hm s (mf.mp hs).2
  have hb:∀ v < h4,em L m v=v:=by
    intro v hv;unfold em
    have : ∑ s ∈ univ.filter (fun s : Fin (ad L)=>b7 L s ≤ v),m s=0:=by
      refine sz fun s hs=>hm s ?_
      exact (b9 L).lt_iff_lt.mp (by have:=(mf.mp hs).2;omega)
    omega
  have hf:∀ v,h4 ≤ v → h4+m h0 ≤ em L m v:=by
    intro v hv;unfold em
    have hL:h0 ∈ univ.filter (fun s : Fin (ad L)=>b7 L s ≤ v):=by
      simp [h4,hv]
    have:=single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) hL;omega
  have h5:∀ w,dq L m h0 w=h4+w:=by
    intro w;unfold dq;rw [hu];simp [h4]
  have hi:∀ {s:Fin (ad L)},h0 < s → ∀ w,h4+m h0 ≤ dq L m s w:=by
    intro s hs w;have:=eu L m hs (w₁:=m h0 - 1) (w₂:=w) (by omega);rw [h5] at this;omega
  have ha:∀ {x:Fin (n+1)} (hx:k < x.val),
      ∃ (r:Fin (ad L)) (t:Fin (m r)),h0 ≤ r ∧ x.val=a6 k m r+t.val ∧
        (ae L m h3 R x).val=dq L m r (R r t).val:=by
    intro x hx;rcases df L m h3 R x hx with ⟨r,t,hrx,hrv⟩
    have hA:h0 ≤ r:=by
      by_contra hlt;push Not at hlt;have:=hm r hlt;have:=t.isLt;omega
    exact ⟨r,t,hA,hrx,hrv⟩
  have hw:∀ g < h4,an (ae L m h3 R) g ↔ an L g:=by
    intro g hg;constructor
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      have hk:∀ x : Fin (n+1),(ae L m h3 R x).val < h4 → x.val < k:=by
        intro x hx;by_contra hA;by_cases hW:x.val=k
        · rw [cf L m h3 R x hW] at hx
          have:=e0 L h0;omega
        · rcases ha (by omega : k < x.val) with ⟨br,tr,hbr,_,hrv⟩
          rw [hrv] at hx;rcases eq_or_lt_of_le hbr with rfl | hgt
          · rw [h5] at hx;omega
          · have:=hi hgt (R br tr).val;omega
      have h6:p.val < k:=hk p (by omega);have he:r.val < k:=hk r (by have : (ae L m h3 R r).val < (ae L m h3 R p).val:=hrp;omega);have hd:q.val < k:=lt_trans hqr he;have h1:(ae L m h3 R r).val < (ae L m h3 R p).val:=hrp;rw [ah L m h3 R r he,ah L m h3 R p h6] at h1;rw [ah L m h3 R p h6] at hp;rw [ah L m h3 R q hd] at hq
      have hB:(L ⟨p.val,h6⟩).val < g:=by
        have hM:(L ⟨p.val,h6⟩).val < h4 ∨ h4 ≤ (L ⟨p.val,h6⟩).val:=lt_or_ge _ _;rcases hM with hlt | hge'
        · rw [hb _ hlt] at hp;omega
        · have:=hf _ hge';omega
      have hH:g ≤ (L ⟨q.val,hd⟩).val:=by
        by_contra hlt;rw [hb _ (by omega)] at hq;omega
      exact ⟨⟨p.val,h6⟩,⟨q.val,hd⟩,⟨r.val,he⟩,hpq,hqr,
        (ck L m).lt_iff_lt.mp h1,hB,hH⟩
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      refine ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,⟨r.val,by omega⟩,hpq,hqr,?_,?_,?_⟩
      · show (ae L m h3 R ⟨r.val,by omega⟩).val < (ae L m h3 R ⟨p.val,by omega⟩).val
        rw [ah L m h3 R _ r.isLt,ah L m h3 R _ p.isLt];simp only [Fin.eta];exact ck L m hrp
      · rw [ah L m h3 R _ p.isLt];simp only [Fin.eta];rw [hb _ (by omega)];exact hp
      · rw [ah L m h3 R _ q.isLt];simp only [Fin.eta]
        have : (L q).val ≤ em L m (L q).val:=by unfold em;omega
        omega
  have hn:∀ g,h4 ≤ g → g ≤ h4+m h0 →
      (an (ae L m h3 R) g ↔ an (R h0) (g - h4)):=by
    intro g hI hF;constructor
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      have hN:k < r.val:=by
        by_contra hle
        have v2:r.val ≠ k:=fun hrk=>by
          have h1:(ae L m h3 R r).val < (ae L m h3 R p).val:=hrp;rw [cf L m h3 R r hrk] at h1;have:=(ae L m h3 R p).isLt;omega
        have he:r.val < k:=by omega
        have hd:q.val < k:=lt_trans hqr he;have h6:p.val < k:=lt_trans hpq hd;have h1:(ae L m h3 R r).val < (ae L m h3 R p).val:=hrp;rw [ah L m h3 R r he,ah L m h3 R p h6] at h1;rw [ah L m h3 R p h6] at hp;rw [ah L m h3 R q hd] at hq
        have hB:(L ⟨p.val,h6⟩).val < h4:=by
          by_contra hA;have:=hf (L ⟨p.val,h6⟩).val (by omega);omega
        have hH:h4 ≤ (L ⟨q.val,hd⟩).val:=by
          by_contra hlt;rw [hb _ (by omega)] at hq;omega
        exact gp L h0 ⟨⟨p.val,h6⟩,⟨q.val,hd⟩,⟨r.val,he⟩,hpq,hqr,
          (ck L m).lt_iff_lt.mp h1,hB,hH⟩
      rcases ha hN with ⟨br,tr,hbr_ge,hrx,hrv⟩
      have hX:br=h0:=by
        rcases eq_or_lt_of_le hbr_ge with h | hgt
        · exact h.symm
        · have:=hi hgt (R br tr).val
          have : (ae L m h3 R r).val < (ae L m h3 R p).val:=hrp;omega
      subst br;rw [h5] at hrv
      have hE:k < p.val:=by
        by_contra hle;by_cases hY:p.val=k
        · rw [cf L m h3 R p hY] at hp
          have:=e0 L h0
          have hV:m h0 ≤ ∑ s : Fin (ad L),m s :=
            single_le_sum (fun _ _ => Nat.zero_le _) (mu h0)
          omega
        · rw [ah L m h3 R p (by omega)] at hp
          have hB:(L ⟨p.val,by omega⟩).val < h4:=by
            by_contra hA;have:=hf (L ⟨p.val,by omega⟩).val (by omega);omega
          have hσp:(ae L m h3 R p).val=(L ⟨p.val,by omega⟩).val:=by
            rw [ah L m h3 R p (by omega),hb _ hB]
          have : (ae L m h3 R r).val < (ae L m h3 R p).val:=hrp;omega
      rcases ha hE with ⟨bp,tp,hbp_ge,hpx,hpv⟩
      have hZ:bp=h0:=by
        rcases eq_or_lt_of_le hbp_ge with h | hgt
        · exact h.symm
        · have:=hi hgt (R bp tp).val;omega
      subst bp;rw [h5] at hpv;have hO:k < q.val:=lt_trans hE hpq;rcases ha hO with ⟨bq,tq,hbq_ge,hqx,hqv⟩
      have v0:bq=h0:=by
        rcases eq_or_lt_of_le hbq_ge with h | hgt
        · exact h.symm
        · have:=il k m hgt
          have : p.val < q.val:=hpq;have:=tq.isLt;omega
      subst bq;rw [h5] at hqv;have hC:tp < tq:=by show tp.val < tq.val;have : p.val < q.val:=hpq;omega
      have hD:tq < tr:=by show tq.val < tr.val;have : q.val < r.val:=hqr;omega
      have h1:(ae L m h3 R r).val < (ae L m h3 R p).val:=hrp
      exact ⟨tp,tq,tr,hC,hD,by show (R h0 tr).val < (R h0 tp).val;omega,
        by omega,by omega⟩
    · rintro ⟨tp,tq,tr,hC,hD,hrp,hp,hq⟩
      have hj:∀ t : Fin (m h0),a6 k m h0+t.val < n+1:=fun t=>by
        have:=c1 k m h0;have:=t.isLt;omega
      refine ⟨⟨a6 k m h0+tp.val,hj tp⟩,
        ⟨a6 k m h0+tq.val,hj tq⟩,
        ⟨a6 k m h0+tr.val,hj tr⟩,
        by show a6 k m h0+tp.val < a6 k m h0+tq.val;have : tp.val < tq.val:=hC;omega,
        by show a6 k m h0+tq.val < a6 k m h0+tr.val;have : tq.val < tr.val:=hD;omega,
        ?_,?_,?_⟩
      · show (ae L m h3 R ⟨a6 k m h0+tr.val,hj tr⟩).val <
            (ae L m h3 R ⟨a6 k m h0+tp.val,hj tp⟩).val
        rw [cm L m h3 R h0 tr,cm L m h3 R h0 tp,
          h5,h5]
        have : (R h0 tr).val < (R h0 tp).val:=hrp;omega
      · rw [cm L m h3 R h0 tp,h5];omega
      · rw [cm L m h3 R h0 tq,h5];omega
  have hG:∀ g,h4+m h0 < g → g ≤ n → an (ae L m h3 R) g:=by
    intro g hI hF
    have ht:h4 < k:=by
      by_contra hA;have v3:h4=k:=le_antisymm (e0 L h0) (by omega)
      have v6:∑ s : Fin (ad L),m s=m h0:=by
        rw [sum_eq_single h0]
        · intro s _ hsne
          rcases lt_or_gt_of_ne hsne with hlt | hgt
          · exact hm s hlt
          · have:=b9 L hgt;have:=e0 L s;omega
        · intro h;exact absurd (mu h0) h
      omega
    let x0:Fin k:=L.symm ⟨h4,ht⟩
    have hy:em L m h4=h4+m h0:=by
      unfold em
      have hS:univ.filter (fun s : Fin (ad L)=>b7 L s ≤ h4) =
          insert h0 (univ.filter (fun s : Fin (ad L)=>s < h0)):=by
        ext s;simp only [mf,mu,ta,mem_insert];constructor
        · intro hle
          rcases eq_or_lt_of_le ((b9 L).le_iff_le.mp hle) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr hlt
        · rintro (rfl | hlt)
          · exact le_refl _
          · exact le_of_lt (b9 L hlt)
      have v1:h0 ∉ univ.filter (fun s : Fin (ad L)=>s < h0):=by simp
      rw [hS,sum_insert v1,hu,add_zero]
    let p:Fin (n+1):=⟨x0.val,by have:=x0.isLt;omega⟩;let q:Fin (n+1):=⟨k,by omega⟩;let r:Fin (n+1):=⟨a6 k m h0+0,by have:=c1 k m h0;omega⟩
    refine ⟨p,q,r,by show x0.val < k;exact x0.isLt,by show k < a6 k m h0+0;unfold a6;omega,
      ?_,?_,?_⟩
    · show (ae L m h3 R r).val < (ae L m h3 R p).val
      have v4:(ae L m h3 R r).val=h4+(R h0 ⟨0,hz⟩).val:=by
        have:=cm L m h3 R h0 ⟨0,hz⟩ (by have:=c1 k m h0;omega);rw [h5] at this;exact this
      have v5:(ae L m h3 R p).val=h4+m h0:=by
        rw [ah L m h3 R p x0.isLt];have : (⟨p.val,x0.isLt⟩ : Fin k)=x0:=fe rfl;rw [this];simp [x0,hy]
      have:=(R h0 ⟨0,hz⟩).isLt;omega
    · rw [ah L m h3 R p x0.isLt]
      have : (⟨p.val,x0.isLt⟩ : Fin k)=x0:=fe rfl;rw [this];simp [x0,hy];omega
    · rw [cf L m h3 R q rfl];exact hF
  let S1:Finset ℕ:=(univ.filter (fun s : Fin (ad L)=>s < h0)).image (b7 L);let S2:Finset ℕ:=(ap (R h0)).image (fun h=>h4+h);let S3:Finset ℕ:={n+1}
  have hP:ap (ae L m h3 R)=S1 ∪ S2 ∪ S3:=by
    ext g
    simp only [ap,S1,S2,S3,mem_union,mf,mr,
      mem_image,mu,ta,mem_singleton]
    constructor
    · rintro ⟨hg,hnc⟩
      by_cases hT:g=n+1
      · exact Or.inr hT
      · by_cases h1:g < h4
        · refine Or.inl (Or.inl ?_)
          have hQ:g ∈ ap L:=by
            simp only [ap,mf,mr];have:=e0 L h0;exact ⟨by omega,fun hc=>hnc ((hw g h1).mpr hc)⟩
          rcases (d4 L g).mp hQ with ⟨s,rfl⟩;exact ⟨s,(b9 L).lt_iff_lt.mp h1,rfl⟩
        · by_cases h2:g ≤ h4+m h0
          · refine Or.inl (Or.inr ⟨g - h4,⟨by omega,fun hc=>hnc ((hn g (by omega) h2).mpr hc)⟩,by omega⟩)
          · exact absurd (hG g (by omega) (by omega)) hnc
    · rintro ((⟨s,hs,rfl⟩ | ⟨h,⟨hh,hnc⟩,rfl⟩) | rfl)
      · have hI:b7 L s < h4:=b9 L hs
        have hF:=e0 L s;exact ⟨by omega,fun hc=>gp L s ((hw _ hI).mp hc)⟩
      · have hF:h4+h ≤ n:=by
          have:=e0 L h0;have:=aa m h0;omega
        exact ⟨by omega,fun hc=>hnc (by simpa using (hn (h4+h) (by omega) (by omega)).mp hc)⟩
      · exact ⟨by omega,dx _⟩
  have hU:Disjoint S1 S2:=by
    rw [disjoint_left];intro g h1 h2;simp only [S1,S2,mem_image,mf,mu,ta] at h1 h2;rcases h1 with ⟨s,hs,rfl⟩;rcases h2 with ⟨h,_,heq⟩;have:=b9 L hs;omega
  have hR:Disjoint (S1 ∪ S2) S3:=by
    rw [disjoint_left];intro g h1 h2
    simp only [S1,S2,S3,mem_union,mem_image,mf,
      mu,ta,mem_singleton,ap,mr] at h1 h2
    subst h2;rcases h1 with ⟨s,_,heq⟩ | ⟨h,⟨hh,_⟩,heq⟩
    · have:=e0 L s;omega
    · have:=e0 L h0;have:=aa m h0;omega
  have hJ:S1.card=h0.val:=by
    rw [card_image_of_injective _ (b9 L).injective]
    have : (univ.filter (fun s : Fin (ad L)=>s < h0)).card=(range h0.val).card:=by
      refine card_bij (fun s _ => s.val) ?_ ?_ ?_
      · intro s hs;simp only [mf,mu,ta] at hs
        exact mr.mpr hs
      · intro _ _ _ _ h;exact fe h
      · intro r hr;rw [mr] at hr
        exact ⟨⟨r,lt_trans hr h0.isLt⟩,by simp only [mf,mu,ta];exact hr,rfl⟩
    rw [this,card_range]
  have hK:S2.card=ad (R h0):=by
    unfold S2 ad
    exact card_image_of_injective _ (fun _ _ h=>by omega)
  change (ap (ae L m h3 R)).card=(h0.val+1)+ad (R h0)
  rw [hP,card_union_of_disjoint hR,card_union_of_disjoint hU,
    hJ,hK,card_singleton]
  omega
lemma ke {n:ℕ}
    {k₁ k₂ : ℕ} {L₁:Pm (Fin k₁)} {L₂:Pm (Fin k₂)}
    {m₁:Fin (ad L₁) → ℕ} {m₂:Fin (ad L₂) → ℕ}
    (h0₁:k₁+∑ r,m₁ r=n) (h0₂:k₂+∑ r,m₂ r=n)
    {R₁:(r : Fin (ad L₁)) → Pm (Fin (m₁ r))}
    {R₂:(r : Fin (ad L₂)) → Pm (Fin (m₂ r))}
    (h6:ae L₁ m₁ h0₁ R₁=ae L₂ m₂ h0₂ R₂) :
    ∃ (hk:k₁=k₂),
      (∀ i : Fin k₁,(L₁ i).val=(L₂ ⟨i.val,hk ▸ i.isLt⟩).val) ∧
      (∀ (r:Fin (ad L₁)) (hr:r.val < ad L₂),m₁ r=m₂ ⟨r.val,hr⟩) ∧
      (∀ (r:Fin (ad L₁)) (hr:r.val < ad L₂) (t:ℕ) (ht₁:t < m₁ r) (ht₂:t < m₂ ⟨r.val,hr⟩),
        (R₁ r ⟨t,ht₁⟩).val=(R₂ ⟨r.val,hr⟩ ⟨t,ht₂⟩).val):=by
  have hk:k₁=k₂:=by
    have h1:=cf L₁ m₁ h0₁ R₁ ⟨k₁,by omega⟩ rfl;have h2:=cf L₂ m₂ h0₂ R₂ ⟨k₂,by omega⟩ rfl
    have he:(⟨k₁,by omega⟩ : Fin (n+1))=⟨k₂,by omega⟩:=by
      apply (ae L₁ m₁ h0₁ R₁).injective
      conv_rhs=>rw [h6]
      exact fe (by rw [h1,h2])
    exact Fin.mk.inj he
  subst hk
  have hL:L₁=L₂:=by
    let f:Fin k₁ → ℕ:=fun i=>(ae L₁ m₁ h0₁ R₁ ⟨i.val,by omega⟩).val
    have hf:FI f:=fun i₁ i₂ h =>
      fe (Fin.mk.inj ((ae L₁ m₁ h0₁ R₁).injective (fe h)))
    have hb:∀ i j : Fin k₁,L₁ i < L₁ j ↔ f i < f j:=fun i j=>by
      dsimp only [f]
      rw [ah L₁ m₁ h0₁ R₁ ⟨i.val,by omega⟩ i.isLt,
          ah L₁ m₁ h0₁ R₁ ⟨j.val,by omega⟩ j.isLt]
      simp only [Fin.eta];exact (ck L₁ m₁).lt_iff_lt.symm
    have hc:∀ i j : Fin k₁,L₂ i < L₂ j ↔ f i < f j:=fun i j=>by
      dsimp only [f]
      rw [h6,ah L₂ m₂ h0₂ R₂ ⟨i.val,by omega⟩ i.isLt,
          ah L₂ m₂ h0₂ R₂ ⟨j.val,by omega⟩ j.isLt]
      simp only [Fin.eta];exact (ck L₂ m₂).lt_iff_lt.symm
    exact (da L₁ hf hb).trans (da L₂ hf hc).symm
  subst hL
  have h3:∀ (m:Fin (ad L₁) → ℕ) (h0:k₁+∑ r,m r=n)
      (R:(r : Fin (ad L₁)) → Pm (Fin (m r)))
      (x:Fin (n+1)) (hx:k₁ < x.val),
      (univ.filter (fun i : Fin k₁ =>
        (ae L₁ m h0 R ⟨i.val,by omega⟩).val < (ae L₁ m h0 R x).val)).card =
        b7 L₁ (dm m h0 x hx):=by
    intro m h0 R x hx;set r:=dm m h0 x hx;have hr:a6 k₁ m r ≤ x.val ∧ x.val < a6 k₁ m r+m r:=fo m h0 x hx;let t:Fin (m r):=⟨x.val - a6 k₁ m r,by omega⟩
    have hg:x=⟨a6 k₁ m r+t.val,by dsimp [t];omega⟩ :=
      fe (by show x.val=a6 k₁ m r+t.val;dsimp [t];omega)
    have hσx:(ae L₁ m h0 R x).val=dq L₁ m r (R r t).val:=by
      conv_lhs=>rw [hg];exact cm L₁ m h0 R r t (by dsimp [t];omega)
    have h5:univ.filter (fun i : Fin k₁ =>
        (ae L₁ m h0 R ⟨i.val,by omega⟩).val < (ae L₁ m h0 R x).val) =
        univ.filter (fun i : Fin k₁=>(L₁ i).val < b7 L₁ r):=by
      ext i;simp only [mf,mu,ta];rw [ah L₁ m h0 R ⟨i.val,by omega⟩ i.isLt,hσx];simp only [Fin.eta];constructor
      · intro hlt;by_contra hge
        have:=dw L₁ m (by omega : b7 L₁ r ≤ (L₁ i).val) (R r t).isLt;omega
      · intro hlt;exact dv L₁ m hlt (R r t).val
    rw [h5]
    have hd:(univ.filter (fun i : Fin k₁=>(L₁ i).val < b7 L₁ r)).card =
        (range (b7 L₁ r)).card:=by
      refine card_bij (fun i _ => (L₁ i).val) ?_ ?_ ?_
      · intro i hi;simp only [mf,mu,ta] at hi
        exact mr.mpr hi
      · intro _ _ _ _ h;exact L₁.injective (fe h)
      · intro v hv;rw [mr] at hv
        have:=e0 L₁ r
        have hh:L₁.symm ⟨v,by omega⟩ ∈ univ.filter (fun i : Fin k₁=>(L₁ i).val < b7 L₁ r):=by
          simp only [mf,mu,ta,Equiv.apply_symm_apply];exact hv
        exact ⟨L₁.symm ⟨v,by omega⟩,hh,by simp⟩
    rw [hd,card_range]
  have hm:m₁=m₂:=by
    funext r
    have h4:∀ (m:Fin (ad L₁) → ℕ) (h0:k₁+∑ r,m r=n)
        (R:(r : Fin (ad L₁)) → Pm (Fin (m r))),
        m r=(univ.filter (fun x : Fin (n+1) =>
          k₁ < x.val ∧ (univ.filter (fun i : Fin k₁ =>
            (ae L₁ m h0 R ⟨i.val,by omega⟩).val < (ae L₁ m h0 R x).val)).card=b7 L₁ r)).card:=by
      intro m h0 R
      have h5:univ.filter (fun x : Fin (n+1) =>
          k₁ < x.val ∧ (univ.filter (fun i : Fin k₁ =>
            (ae L₁ m h0 R ⟨i.val,by omega⟩).val < (ae L₁ m h0 R x).val)).card=b7 L₁ r) =
          univ.filter (fun x : Fin (n+1)=>a6 k₁ m r ≤ x.val ∧ x.val < a6 k₁ m r+m r):=by
        ext x;simp only [mf,mu,ta];constructor
        · rintro ⟨hx,hcnt⟩
          rw [h3 m h0 R x hx] at hcnt;have hj:dm m h0 x hx=r:=(b9 L₁).injective hcnt;rw [← hj];exact fo m h0 x hx
        · rintro ⟨h1,h2⟩
          have hx:k₁ < x.val:=by unfold a6 at h1;omega
          refine ⟨hx,?_⟩
          rw [h3 m h0 R x hx,ik m h0 x hx h1 h2]
      rw [h5]
      have : (univ.filter (fun x : Fin (n+1) =>
          a6 k₁ m r ≤ x.val ∧ x.val < a6 k₁ m r+m r)).card =
          (Ico (a6 k₁ m r) (a6 k₁ m r+m r)).card:=by
        refine card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx;simp only [mf,mu,ta] at hx
          exact mem_Ico.mpr hx
        · intro _ _ _ _ h;exact fe h
        · intro v hv;rw [mem_Ico] at hv
          have:=c1 k₁ m r;exact ⟨⟨v,by omega⟩,by simp [hv.1,hv.2],rfl⟩
      rw [this,Nat.card_Ico];omega
    rw [h4 m₁ h0₁ R₁,h4 m₂ h0₂ R₂,h6]
  subst hm;refine ⟨rfl,fun _ => rfl,fun _ _ => rfl,?_⟩
  intro r hr t ht₁ ht₂;have hx:a6 k₁ m₁ r+t < n+1:=by have:=c1 k₁ m₁ r;omega
  have ha:=congrArg (fun π=>(π ⟨a6 k₁ m₁ r+t,hx⟩).val) h6;rw [cm L₁ m₁ h0₁ R₁ r ⟨t,ht₁⟩ hx,cm L₁ m₁ h0₂ R₂ r ⟨t,ht₂⟩ hx] at ha
  unfold dq at ha
  have hn:∀ (r':Fin (ad L₁)) (hp:r'=r) (pf:t < m₁ r'),
      (R₂ r' ⟨t,pf⟩).val=(R₂ r ⟨t,hp ▸ pf⟩).val:=by rintro _ rfl _;rfl
  rw [hn ⟨r.val,hr⟩ (fe rfl) ht₂];omega
lemma k1 {n:ℕ} {σ:Pm (Fin (n+1))} (hσ:Avoids2413 σ) :
    ∃ (k:ℕ) (L:Pm (Fin k)) (_hL:Avoids2413 L)
      (m:Fin (ad L) → ℕ) (hk:k+∑ r,m r=n)
      (R:(r : Fin (ad L)) → Pm (Fin (m r))) (_hR : ∀ r,Avoids2413 (R r)),
      ae L m hk R=σ:=by
  let hC:Fin (n+1):=σ.symm ⟨n,by omega⟩;let k:ℕ:=hC.val;have hY:k ≤ n:=by have:=hC.isLt;omega
  have hσk:(σ ⟨k,by omega⟩).val=n:=by
    have : (⟨k,by omega⟩ : Fin (n+1))=hC:=fe rfl;rw [this];simp [hC]
  let eL:Fin k → Fin (n+1):=fun i=>⟨i.val,by omega⟩;have hF:StrictMono eL:=fun _ _ h=>h
  have hO:FI (fun i : Fin k=>(σ (eL i)).val) :=
    fun _ _ h=>hF.injective (σ.injective (fe h))
  let L:Pm (Fin k):=dn (fun i=>(σ (eL i)).val) hO;have hP:Avoids2413 L:=d6 hσ hF
  let h0 (x:Fin (n+1)) : ℕ :=
    (univ.filter (fun i : Fin k=>(σ (eL i)).val < (σ x).val)).card
  have h4:∀ (x:Fin (n+1)) (i:Fin k),
      (σ (eL i)).val < (σ x).val ↔ (L i).val < h0 x:=by
    intro x i;constructor
    · intro h5
      show dg (fun j : Fin k=>(σ (eL j)).val) i < h0 x
      unfold dg h0
      refine card_lt_card ?_
      rw [ssubset_iff_subset_ne];refine ⟨fun j hj=>by simp only [mf,mu,ta] at hj ⊢;omega,?_⟩
      intro heq
      have hi:i ∈ univ.filter (fun j : Fin k=>(σ (eL j)).val < (σ x).val):=by
        simp only [mf,mu,ta];exact h5
      rw [← heq] at hi;simp at hi
    · intro h5
      by_contra he
      have hI:(σ x).val < (σ (eL i)).val:=by
        rcases lt_or_eq_of_le (Nat.le_of_not_lt he) with h | h
        · exact h
        ·
          exfalso
          have hf:univ.filter (fun j : Fin k=>(σ (eL j)).val < (σ x).val) =
              univ.filter (fun j : Fin k=>(σ (eL j)).val < (σ (eL i)).val):=by
            ext j;simp [h]
          have : h0 x=(L i).val:=by unfold h0;rw [hf];rfl
          omega
      have hf:univ.filter (fun j : Fin k=>(σ (eL j)).val < (σ x).val) ⊆
          univ.filter (fun j : Fin k=>(σ (eL j)).val < (σ (eL i)).val):=fun j hj=>by
        simp only [mf,mu,ta] at hj ⊢;omega
      have:=card_le_card hf;change h0 x ≤ (L i).val at this;omega
  have hb:∀ x : Fin (n+1),k < x.val → h0 x ∈ ap L:=by
    intro x hx;simp only [ap,mf,mr];refine ⟨?_,?_⟩
    · have : h0 x ≤ (univ:Finset (Fin k)).card:=card_le_card (filter_subset _ _)
      simp at this;omega
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      have h1:(σ (eL r)).val < (σ (eL p)).val:=(cj hO r p).mp hrp;have h2:(σ (eL p)).val < (σ x).val:=(h4 x p).mpr hp
      have h3:(σ x).val < (σ (eL q)).val:=by
        have he:¬ (σ (eL q)).val < (σ x).val:=fun h=>by have:=(h4 x q).mp h;omega
        have ha:(σ (eL q)).val ≠ (σ x).val:=fun h=>by
          have:=σ.injective (fe h);have:=congrArg Fin.val this;dsimp [eL] at this;have:=q.isLt;omega
        omega
      exact hσ ⟨eL p,eL q,eL r,x,hF hpq,hF hqr,by show r.val < x.val;have:=r.isLt;omega,
        h1,h2,h3⟩
  have ht:∀ x₁ x₂ : Fin (n+1),k < x₁.val → x₁ < x₂ → h0 x₂ ≤ h0 x₁:=by
    intro x₁ x₂ hx₁ h5;by_contra hI;push Not at hI
    let p:Fin k:=L.symm ⟨h0 x₁,by
      have : h0 x₂ ≤ k:=by have:=card_le_card (filter_subset (fun i : Fin k=>(σ (eL i)).val < (σ x₂).val) univ);simp at this;exact this
      omega⟩
    have v1:(L p).val=h0 x₁:=by simp [p]
    have h1:(σ x₁).val < (σ (eL p)).val:=by
      have he:¬ (σ (eL p)).val < (σ x₁).val:=fun h=>by have:=(h4 x₁ p).mp h;omega
      have ha:(σ (eL p)).val ≠ (σ x₁).val:=fun h=>by
        have:=σ.injective (fe h);have:=congrArg Fin.val this;dsimp [eL] at this;have:=p.isLt;omega
      omega
    have h2:(σ (eL p)).val < (σ x₂).val:=(h4 x₂ p).mpr (by omega)
    have h3:(σ x₂).val < (σ ⟨k,by omega⟩).val:=by
      rw [hσk]
      have ha:(σ x₂).val ≠ n:=fun h=>by
        have hQ:=σ.injective (fe (h.trans hσk.symm));have hv:=congrArg Fin.val hQ;dsimp at hv;have : x₁.val < x₂.val:=h5;omega
      have:=(σ x₂).isLt;omega
    exact hσ ⟨eL p,⟨k,by omega⟩,x₁,x₂,by show p.val < k;exact p.isLt,hx₁,h5,h1,h2,h3⟩
  let m:Fin (ad L) → ℕ:=fun r =>
    (univ.filter (fun x : Fin (n+1)=>k < x.val ∧ h0 x=b7 L r)).card
  have hk:k+∑ r : Fin (ad L),m r=n:=by
    have hZ:(univ.filter (fun x : Fin (n+1)=>k < x.val)).card=∑ r : Fin (ad L),m r:=by
      have hz:univ.filter (fun x : Fin (n+1)=>k < x.val) =
          univ.biUnion (fun r : Fin (ad L) =>
            univ.filter (fun x : Fin (n+1)=>k < x.val ∧ h0 x=b7 L r)):=by
        ext x;simp only [mf,mu,ta,mem_biUnion];constructor
        · intro hx
          rcases (d4 L (h0 x)).mp (hb x hx) with ⟨r,hr⟩;exact ⟨r,hx,hr.symm⟩
        · rintro ⟨_,hx,_⟩;exact hx
      rw [hz,card_biUnion];intro r₁ _ r₂ _ ha
      exact disjoint_left.mpr fun x h1 h2=>by
        simp only [mf,mu,ta] at h1 h2;exact ha ((b9 L).injective (h1.2.symm.trans h2.2))
    have v0:(univ.filter (fun x : Fin (n+1)=>k < x.val)).card=n - k:=by
      have : (univ.filter (fun x : Fin (n+1)=>k < x.val)).card=(Ico (k+1) (n+1)).card:=by
        refine card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx;simp only [mf,mu,ta] at hx
          exact mem_Ico.mpr ⟨by omega,x.isLt⟩
        · intro _ _ _ _ h;exact fe h
        · intro v hv;rw [mem_Ico] at hv
          exact ⟨⟨v,hv.2⟩,by simp only [mf,mu,ta];omega,rfl⟩
      rw [this,Nat.card_Ico];omega
    omega
  have h6:∀ (r:Fin (ad L)) (x:Fin (n+1)),
      (k < x.val ∧ h0 x=b7 L r) ↔
        (a6 k m r ≤ x.val ∧ x.val < a6 k m r+m r):=by
    intro r
    have hm:(univ.filter (fun x : Fin (n+1)=>k < x.val ∧ b7 L r < h0 x)).card =
        ∑ s ∈ univ.filter (fun s : Fin (ad L)=>r < s),m s:=by
      have hz:univ.filter (fun x : Fin (n+1)=>k < x.val ∧ b7 L r < h0 x) =
          (univ.filter (fun s : Fin (ad L)=>r < s)).biUnion (fun s =>
            univ.filter (fun x : Fin (n+1)=>k < x.val ∧ h0 x=b7 L s)):=by
        ext x;simp only [mf,mu,ta,mem_biUnion];constructor
        · rintro ⟨hx,h5⟩
          rcases (d4 L (h0 x)).mp (hb x hx) with ⟨s,hs⟩;exact ⟨s,(b9 L).lt_iff_lt.mp (by omega),hx,hs.symm⟩
        · rintro ⟨s,hs,hx,heq⟩
          exact ⟨hx,by rw [heq];exact b9 L hs⟩
      rw [hz,card_biUnion];intro s₁ _ s₂ _ ha
      exact disjoint_left.mpr fun x h1 h2=>by
        simp only [mf,mu,ta] at h1 h2;exact ha ((b9 L).injective (h1.2.symm.trans h2.2))
    have hG:∀ x : Fin (n+1),(k < x.val ∧ b7 L r < h0 x) ↔ (k < x.val ∧ x.val < a6 k m r):=by
      let A:=univ.filter (fun x : Fin (n+1)=>k < x.val ∧ b7 L r < h0 x);let B:=univ.filter (fun x : Fin (n+1)=>k < x.val ∧ x.val < a6 k m r)
      have hA:B.card=∑ s ∈ univ.filter (fun s : Fin (ad L)=>r < s),m s:=by
        have : B.card=(Ico (k+1) (a6 k m r)).card:=by
          refine card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx;simp only [B,mf,mu,ta] at hx
            exact mem_Ico.mpr ⟨by omega,hx.2⟩
          · intro _ _ _ _ h;exact fe h
          · intro v hv;rw [mem_Ico] at hv
            have:=c1 k m r;exact ⟨⟨v,by omega⟩,by simp only [B,mf,mu,ta];omega,rfl⟩
        rw [this,Nat.card_Ico];unfold a6;omega
      have hf:A ⊆ B:=by
        intro x hx;simp only [A,B,mf,mu,ta] at hx ⊢;refine ⟨hx.1,?_⟩
        by_contra he
        have hD:univ.filter (fun y : Fin (n+1)=>k < y.val ∧ y.val ≤ x.val) ⊆ A:=by
          intro y hy;simp only [A,mf,mu,ta] at hy ⊢;refine ⟨hy.1,?_⟩
          rcases eq_or_lt_of_le hy.2 with heq | h5
          · have : y=x:=fe heq;subst this;exact hx.2
          · have:=ht y x hy.1 h5;omega
        have hJ:(univ.filter (fun y : Fin (n+1)=>k < y.val ∧ y.val ≤ x.val)).card=x.val - k:=by
          have : (univ.filter (fun y : Fin (n+1)=>k < y.val ∧ y.val ≤ x.val)).card =
              (Icc (k+1) x.val).card:=by
            refine card_bij (fun y _ => y.val) ?_ ?_ ?_
            · intro y hy;simp only [mf,mu,ta] at hy
              exact mem_Icc.mpr ⟨by omega,hy.2⟩
            · intro _ _ _ _ h;exact fe h
            · intro v hv;rw [mem_Icc] at hv
              exact ⟨⟨v,by have:=x.isLt;omega⟩,by simp only [mf,mu,ta];omega,rfl⟩
          rw [this,Nat.card_Icc];omega
        have:=card_le_card hD;rw [hm] at this
        unfold a6 at he;omega
      have hK:A=B:=eq_of_subset_of_card_le hf (by rw [hA];exact le_of_eq hm.symm);intro x;have : x ∈ A ↔ x ∈ B:=by rw [hK]
      simpa [A,B] using this
    have hB:(univ.filter (fun x : Fin (n+1)=>k < x.val ∧ b7 L r ≤ h0 x)).card =
        (∑ s ∈ univ.filter (fun s : Fin (ad L)=>r < s),m s)+m r:=by
      have hh:Disjoint
          (univ.filter (fun x : Fin (n+1)=>k < x.val ∧ b7 L r < h0 x))
          (univ.filter (fun x : Fin (n+1)=>k < x.val ∧ h0 x=b7 L r)) :=
        disjoint_left.mpr fun x h1 h2=>by simp only [mf] at h1 h2;omega
      have hc :
          univ.filter (fun x : Fin (n+1)=>k < x.val ∧ b7 L r < h0 x) ∪
          univ.filter (fun x : Fin (n+1)=>k < x.val ∧ h0 x=b7 L r) =
          univ.filter (fun x : Fin (n+1)=>k < x.val ∧ b7 L r ≤ h0 x):=by
        ext x;simp only [mem_union,mf,mu,ta];omega
      rw [← hc,card_union_of_disjoint hh,hm]
    have hH:∀ x : Fin (n+1),
        (k < x.val ∧ b7 L r ≤ h0 x) ↔ (k < x.val ∧ x.val < a6 k m r+m r):=by
      let A:=univ.filter (fun x : Fin (n+1)=>k < x.val ∧ b7 L r ≤ h0 x);let B:=univ.filter (fun x : Fin (n+1)=>k < x.val ∧ x.val < a6 k m r+m r)
      have hA:B.card=(∑ s ∈ univ.filter (fun s : Fin (ad L)=>r < s),m s)+m r:=by
        have : B.card=(Ico (k+1) (a6 k m r+m r)).card:=by
          refine card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx;simp only [B,mf,mu,ta] at hx
            exact mem_Ico.mpr ⟨by omega,hx.2⟩
          · intro _ _ _ _ h;exact fe h
          · intro v hv;rw [mem_Ico] at hv
            have:=c1 k m r;exact ⟨⟨v,by omega⟩,by simp only [B,mf,mu,ta];omega,rfl⟩
        rw [this,Nat.card_Ico];unfold a6;omega
      have hf:A ⊆ B:=by
        intro x hx;simp only [A,B,mf,mu,ta] at hx ⊢;refine ⟨hx.1,?_⟩
        by_contra he
        have hD:univ.filter (fun y : Fin (n+1)=>k < y.val ∧ y.val ≤ x.val) ⊆ A:=by
          intro y hy;simp only [A,mf,mu,ta] at hy ⊢;refine ⟨hy.1,?_⟩
          rcases eq_or_lt_of_le hy.2 with heq | h5
          · have : y=x:=fe heq;subst this;exact hx.2
          · have:=ht y x hy.1 h5;omega
        have hJ:(univ.filter (fun y : Fin (n+1)=>k < y.val ∧ y.val ≤ x.val)).card=x.val - k:=by
          have : (univ.filter (fun y : Fin (n+1)=>k < y.val ∧ y.val ≤ x.val)).card =
              (Icc (k+1) x.val).card:=by
            refine card_bij (fun y _ => y.val) ?_ ?_ ?_
            · intro y hy;simp only [mf,mu,ta] at hy
              exact mem_Icc.mpr ⟨by omega,hy.2⟩
            · intro _ _ _ _ h;exact fe h
            · intro v hv;rw [mem_Icc] at hv
              exact ⟨⟨v,by have:=x.isLt;omega⟩,by simp only [mf,mu,ta];omega,rfl⟩
          rw [this,Nat.card_Icc];omega
        have:=card_le_card hD;rw [hB] at this
        unfold a6 at he;omega
      have hK:A=B:=eq_of_subset_of_card_le hf (by rw [hA];exact le_of_eq hB.symm);intro x;have : x ∈ A ↔ x ∈ B:=by rw [hK]
      simpa [A,B] using this
    intro x;have h1:=hG x;have h2:=hH x;have hU:k < a6 k m r:=by unfold a6;omega
    constructor
    · rintro ⟨hx,heq⟩
      have hE:=(h2.mp ⟨hx,le_of_eq heq.symm⟩).2
      have hL:a6 k m r ≤ x.val:=by
        by_contra h5;have:=(h1.mpr ⟨hx,by omega⟩).2;omega
      exact ⟨hL,hE⟩
    · rintro ⟨hL,hE⟩
      have hx:k < x.val:=by omega
      have v2:=(h2.mpr ⟨hx,hE⟩).2;have hV:¬ b7 L r < h0 x:=fun h=>by have:=(h1.mp ⟨hx,h⟩).2;omega
      exact ⟨hx,by omega⟩
  let R:(r:Fin (ad L)) → Pm (Fin (m r)):=fun r =>
    let eR:Fin (m r) → Fin (n+1):=fun t=>⟨a6 k m r+t.val,by
      have:=c1 k m r;have:=t.isLt;omega⟩
    have hW:StrictMono eR:=fun _ _ h=>Nat.add_lt_add_left h _
    dn (fun t=>(σ (eR t)).val) (fun _ _ h=>hW.injective (σ.injective (fe h)))
  have hR:∀ r : Fin (ad L),Avoids2413 (R r):=fun r =>
    d6 hσ (fun _ _ h=>Nat.add_lt_add_left h _)
  refine ⟨k,L,hP,m,hk,R,hR,?_⟩
  ext x
  have hw:∀ (x:Fin (n+1)),(σ x).val < n →
      (σ x).val =
        (univ.filter (fun i : Fin k=>(σ (eL i)).val < (σ x).val)).card +
        (univ.filter (fun y : Fin (n+1)=>k < y.val ∧ (σ y).val < (σ x).val)).card:=by
    intro x hx_lt
    conv_lhs=>rw [(fu σ x).symm];unfold dg
    have hh:Disjoint
        (univ.filter (fun y : Fin (n+1)=>y.val < k ∧ (σ y).val < (σ x).val))
        (univ.filter (fun y : Fin (n+1)=>k < y.val ∧ (σ y).val < (σ x).val)) :=
      disjoint_left.mpr fun y h1 h2=>by simp only [mf] at h1 h2;omega
    have hc :
        univ.filter (fun y : Fin (n+1)=>y.val < k ∧ (σ y).val < (σ x).val) ∪
        univ.filter (fun y : Fin (n+1)=>k < y.val ∧ (σ y).val < (σ x).val) =
        univ.filter (fun y : Fin (n+1)=>(σ y).val < (σ x).val):=by
      ext y;simp only [mem_union,mf,mu,ta];constructor
      · rintro (⟨_,h⟩ | ⟨_,h⟩) <;> exact h
      · intro h
        have ha:y.val ≠ k:=fun hyk=>by
          have hS:y=⟨k,by omega⟩:=fe hyk;rw [hS,hσk] at h;omega
        by_cases h5:y.val < k
        · exact Or.inl ⟨h5,h⟩
        · exact Or.inr ⟨by omega,h⟩
    rw [← hc,card_union_of_disjoint hh];congr 1;refine card_bij (fun y hy=>⟨y.val,(mf.mp hy).2.1⟩) ?_ ?_ ?_
    · intro y hy;simp only [mf,mu,ta] at hy ⊢;exact hy.2
    · intro _ _ _ _ h;exact fe (Fin.mk.inj h)
    · intro i hi;simp only [mf,mu,ta] at hi
      exact ⟨eL i,by simp only [mf,mu,ta,eL];exact ⟨i.isLt,hi⟩,rfl⟩
  have hd:∀ {s₁ s₂ : Fin (ad L)} {y₁ y₂ : Fin (n+1)},
      k < y₁.val → h0 y₁=b7 L s₁ →
      k < y₂.val → h0 y₂=b7 L s₂ →
      s₁ < s₂ → (σ y₁).val < (σ y₂).val:=by
    intro s₁ s₂ y₁ y₂ hy₁ hg₁ hy₂ hg₂ h5;have hg:b7 L s₁ < b7 L s₂:=b9 L h5;have hM:b7 L s₁ < k:=lt_of_lt_of_le hg (e0 L s₂);let i:Fin k:=L.symm ⟨b7 L s₁,hM⟩;have v3:(L i).val=b7 L s₁:=by simp [i]
    have h1:(σ y₁).val < (σ (eL i)).val:=by
      have he:¬ (σ (eL i)).val < (σ y₁).val:=fun h=>by have:=(h4 y₁ i).mp h;omega
      have ha:(σ (eL i)).val ≠ (σ y₁).val:=fun h=>by
        have:=congrArg Fin.val (σ.injective (fe h));dsimp [eL] at this;have:=i.isLt;omega
      omega
    have h2:(σ (eL i)).val < (σ y₂).val:=(h4 y₂ i).mpr (by omega);omega
  by_cases h1:x.val < k
  · rw [ah L m hk R x h1]
    let i0:Fin k:=⟨x.val,h1⟩;have hn:x=eL i0:=fe rfl
    have hσx_lt:(σ x).val < n:=by
      have ha:(σ x).val ≠ n:=fun h=>by
        have:=congrArg Fin.val (σ.injective (fe (h.trans hσk.symm)));dsimp at this;omega
      have:=(σ x).isLt;omega
    rw [hw x hσx_lt]
    unfold em
    have hN:(L ⟨x.val,h1⟩).val =
        (univ.filter (fun i : Fin k=>(σ (eL i)).val < (σ x).val)).card:=by
      change (univ.filter (fun j : Fin k=>(σ (eL j)).val < (σ (eL i0)).val)).card = _;rw [← hn]
    refine congrArg₂ (· + ·) hN ?_
    ·
      have hz:univ.filter (fun y : Fin (n+1)=>k < y.val ∧ (σ y).val < (σ x).val) =
          (univ.filter (fun s : Fin (ad L)=>b7 L s ≤ (L i0).val)).biUnion (fun s =>
            univ.filter (fun y : Fin (n+1)=>k < y.val ∧ h0 y=b7 L s)):=by
        ext y;simp only [mf,mu,ta,mem_biUnion];constructor
        · rintro ⟨hy,h5⟩
          rcases (d4 L (h0 y)).mp (hb y hy) with ⟨s,hs⟩;refine ⟨s,?_,hy,hs.symm⟩
          by_contra hI;have : (σ (eL i0)).val < (σ y).val:=(h4 y i0).mpr (by omega);rw [← hn] at this;omega
        · rintro ⟨s,hs,hy,heq⟩
          refine ⟨hy,?_⟩
          have he:¬ (σ (eL i0)).val < (σ y).val:=fun h=>by have:=(h4 y i0).mp h;omega
          have ha:(σ (eL i0)).val ≠ (σ y).val:=fun h=>by
            have:=congrArg Fin.val (σ.injective (fe h));dsimp [eL] at this;have:=i0.isLt;omega
          rw [← hn] at he ha;omega
      rw [hz,card_biUnion];intro s₁ _ s₂ _ ha
      exact disjoint_left.mpr fun y hy1 hy2=>by
        simp only [mf,mu,ta] at hy1 hy2;exact ha ((b9 L).injective (hy1.2.symm.trans hy2.2))
  · by_cases h2:x.val=k
    · rw [cf L m hk R x h2]
      have : x=⟨k,by omega⟩:=fe h2;rw [this,hσk]
    · have hx:k < x.val:=by omega
      rcases (d4 L (h0 x)).mp (hb x hx) with ⟨r,hr⟩;have hX:=(h6 r x).mp ⟨hx,hr.symm⟩;let t:Fin (m r):=⟨x.val - a6 k m r,by omega⟩
      have hn:x=⟨a6 k m r+t.val,by dsimp [t];omega⟩ :=
        fe (by show x.val=a6 k m r+t.val;dsimp [t];omega)
      conv_lhs=>rw [hn]
      rw [cm L m hk R r t (by dsimp [t];omega)]
      have hσx_lt:(σ x).val < n:=by
        have ha:(σ x).val ≠ n:=fun h=>by
          have:=congrArg Fin.val (σ.injective (fe (h.trans hσk.symm)));dsimp at this;omega
        have:=(σ x).isLt;omega
      rw [hw x hσx_lt]
      unfold dq
      rw [add_assoc];refine congrArg₂ (· + ·) hr ?_
      ·
        have hh:Disjoint
            ((univ.filter (fun s : Fin (ad L)=>s < r)).biUnion (fun s =>
              univ.filter (fun y : Fin (n+1)=>k < y.val ∧ h0 y=b7 L s)))
            (univ.filter (fun y : Fin (n+1)=>k < y.val ∧ h0 y=b7 L r ∧ (σ y).val < (σ x).val)) :=
          disjoint_left.mpr fun y h1 h2=>by
            simp only [mem_biUnion,mf,mu,ta] at h1 h2;rcases h1 with ⟨s,hs,_,heq⟩;have:=(b9 L).injective (heq.symm.trans h2.2.1);subst this;exact lt_irrefl _ hs
        have hc :
            (univ.filter (fun s : Fin (ad L)=>s < r)).biUnion (fun s =>
              univ.filter (fun y : Fin (n+1)=>k < y.val ∧ h0 y=b7 L s)) ∪
            univ.filter (fun y : Fin (n+1)=>k < y.val ∧ h0 y=b7 L r ∧ (σ y).val < (σ x).val) =
            univ.filter (fun y : Fin (n+1)=>k < y.val ∧ (σ y).val < (σ x).val):=by
          ext y;simp only [mem_union,mem_biUnion,mf,mu,ta];constructor
          · rintro (⟨s,hs,hy,heq⟩ | ⟨hy,_,h5⟩)
            · exact ⟨hy,hd hy heq hx hr.symm hs⟩
            · exact ⟨hy,h5⟩
          · rintro ⟨hy,h5⟩
            rcases (d4 L (h0 y)).mp (hb y hy) with ⟨s,hs⟩;rcases lt_trichotomy s r with hlt' | rfl | hgt'
            · exact Or.inl ⟨s,hlt',hy,hs.symm⟩
            · exact Or.inr ⟨hy,hs.symm,h5⟩
            · have:=hd hx hr.symm hy hs.symm hgt';omega
        rw [← hc,card_union_of_disjoint hh];congr 1
        · rw [card_biUnion]
          intro s₁ _ s₂ _ ha
          exact disjoint_left.mpr fun y h1 h2=>by
            simp only [mf,mu,ta] at h1 h2;exact ha ((b9 L).injective (h1.2.symm.trans h2.2))
        ·
          change (univ.filter (fun u : Fin (m r) =>
              (σ ⟨a6 k m r+u.val,by have:=c1 k m r;have:=u.isLt;omega⟩).val <
              (σ ⟨a6 k m r+t.val,by have:=c1 k m r;have:=t.isLt;omega⟩).val)).card = _
          rw [← hn]
          refine card_bij
            (fun u _ => ⟨a6 k m r+u.val,by have:=c1 k m r;have:=u.isLt;omega⟩)
            ?_ ?_ ?_
          · intro u hu;simp only [mf,mu,ta] at hu ⊢
            have hp:=(h6 r ⟨a6 k m r+u.val,by have:=c1 k m r;have:=u.isLt;omega⟩).mpr
              ⟨by dsimp;omega,by dsimp;exact Nat.add_lt_add_left u.isLt _⟩
            exact ⟨hp.1,hp.2,hu⟩
          · intro u₁ _ u₂ _ h
            have hv:=congrArg Fin.val h;dsimp at hv;exact fe (by omega)
          · intro y hy;simp only [mf,mu,ta] at hy
            have hp:=(h6 r y).mp ⟨hy.1,hy.2.1⟩;refine ⟨⟨y.val - a6 k m r,by omega⟩,?_,fe (by dsimp;omega)⟩
            simp only [mf,mu,ta]
            have hT:(⟨a6 k m r+(y.val - a6 k m r),by
                have:=c1 k m r;omega⟩ : Fin (n+1))=y :=
              fe (by show a6 k m r+(y.val - a6 k m r)=y.val;omega)
            rw [hT];exact hy.2.2
lemma fv {M:Type*} [AddCommMonoid M] (n:ℕ)
    (W:Pm (Fin (n+1)) → M) :
    ∑ σ ∈ ab (n+1),W σ =
      ∑ k : Fin (n+1),
        ∑ L : { L : Pm (Fin k.val) // L ∈ ab k.val },
          ∑ m : { m : Fin (ad L.val) → Fin (n - k.val+1) // ∑ r,(m r).val=n - k.val },
            ∑ R : ((r:Fin (ad L.val)) → { ρ : Pm (Fin (m.val r).val) // ρ ∈ ab (m.val r).val }),
              W (ae L.val (fun r=>(m.val r).val)
                (by rw [m.property];have:=k.isLt;omega)
                (fun r=>(R r).val)):=by
  let Dom := Σ (k:Fin (n+1)) (L:{ L : Pm (Fin k.val) // L ∈ ab k.val })
    (m:{ m : Fin (ad L.val) → Fin (n - k.val+1) // ∑ r,(m r).val=n - k.val }),
    ((r:Fin (ad L.val)) → { ρ : Pm (Fin (m.val r).val) // ρ ∈ ab (m.val r).val })
  let h0:Dom → { σ : Pm (Fin (n+1)) // σ ∈ ab (n+1) }:=fun d =>
    ⟨ae d.2.1.val (fun r=>(d.2.2.1.val r).val)
      (by rw [d.2.2.1.property];have:=d.1.isLt;omega)
      (fun r=>(d.2.2.2 r).val),
     by
       simp only [ab,mf,mu,ta];have hL:=(mf.mp d.2.1.property).2;have hR:∀ r,Avoids2413 (d.2.2.2 r).val:=fun r=>(mf.mp (d.2.2.2 r).property).2;exact k5 hL _ _ hR⟩
  have hb:Function.Bijective h0:=by
    constructor
    · intro d₁ d₂ heq
      have hc:(h0 d₁).val=(h0 d₂).val:=congrArg Subtype.val heq;rcases ke _ _ hc with ⟨hk,hLeq,hmeq,hReq⟩;rcases d₁ with ⟨⟨k₁,hk₁⟩,⟨L₁,hL₁⟩,⟨m₁,hm₁⟩,R₁⟩;rcases d₂ with ⟨⟨k₂,hk₂⟩,⟨L₂,hL₂⟩,⟨m₂,hm₂⟩,R₂⟩;dsimp only at hk hLeq hmeq hReq;subst hk;have h3:L₁=L₂:=by ext i;exact hLeq i
      subst h3;have h4:m₁=m₂:=funext fun r=>fe (hmeq r r.isLt);subst h4;have h5:R₁=R₂:=funext fun r=>Subtype.ext (by ext t;exact hReq r r.isLt t.val t.isLt t.isLt);subst h5;rfl
    · rintro ⟨σ,hσ⟩
      have hσAv:Avoids2413 σ:=(mf.mp hσ).2;rcases k1 hσAv with ⟨k,L,hLAv,m,hsum,R,hRAv,hglue⟩;have h6:k < n+1:=by omega
      let h2:Fin (ad L) → Fin (n - k+1):=fun r=>⟨m r,by
        have : m r ≤ ∑ s : Fin (ad L),m s :=
          single_le_sum (fun _ _ => Nat.zero_le _) (mu r)
        omega⟩
      have ha:∑ r,(h2 r).val=n - k:=by
        show ∑ r,m r=n - k;omega
      refine ⟨⟨⟨k,h6⟩,⟨L,by simp [ab,hLAv]⟩,⟨h2,ha⟩,
        fun r=>⟨R r,by simp [ab,hRAv r]⟩⟩,?_⟩
      exact Subtype.ext hglue
  have h1:∑ d : Dom,W (h0 d).val=∑ σ : { σ : Pm (Fin (n+1)) // σ ∈ ab (n+1) },W σ.val :=
    Fintype.sum_equiv (Equiv.ofBijective h0 hb) _ _ (fun _ => rfl)
  rw [← sum_coe_sort (ab (n+1)) W,← h1];simp only [Dom,Fintype.sum_sigma,h0]
lemma j8 : SX*bj G1 ai=G1 - 1:=by
  ext m;cases m with
  | zero =>
    simp only [coeff_zero_X_mul,map_sub,cz,
      map_one,G1,map_add,cd,add_zero,sub_self]
  | succ n =>
    rw [coeff_succ_X_mul]
    have hR:coeff (n+1) (G1 - 1)=((ab (n+1)).card : ℚ):=by
      simp [G1,c2]
    rw [hR]
    have hL:coeff n (bj G1 ai) =
        ∑ k ∈ range (n+1),∑ L ∈ ab k,coeff (n - k) (G1 ^ ad L):=by
      simp only [bj,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,coeff_mk,ai];refine cg rfl fun k _ => ?_
      rw [map_sum,map_sum];refine cg rfl fun L _ => ?_
      simp
    rw [hL];have h0:((ab (n+1)).card : ℚ)=∑ σ ∈ ab (n+1),(1:ℚ):=by simp
    rw [h0,fv n (fun _ => (1:ℚ))];rw [← Fin.sum_univ_eq_sum_range (fun k=>∑ L ∈ ab k,coeff (n - k) (G1 ^ ad L))];refine cg rfl fun k _ => ?_
    rw [← sum_coe_sort (ab k.val)];refine cg rfl fun L _ => ?_
    rw [dz G1 (ad L.val) (n - k.val)];refine sum_bij (fun m hm=>⟨m,(mf.mp hm).2⟩) ?_ ?_ ?_ ?_
    · intro _ _;exact mu _
    · intro _ _ _ _ h;exact congrArg Subtype.val h
    · intro m _;exact ⟨m.val,by simp only [mf,mu,ta];exact m.property,Subtype.ext rfl⟩
    · intro m _
      simp only [sum_const,card_univ,Fintype.card_pi,Fintype.card_coe,nsmul_eq_mul,
        mul_one,Nat.cast_prod,ia]
lemma dl {R:Type*} [Semiring R] (n:ℕ)
    (A:ℕ → R) (B:ℕ → ℕ → R) :
    ∑ p ∈ AD n,∑ k ∈ range (p.2+1),A p.1*B k (p.2 - k) =
    ∑ k ∈ range (n+1),∑ q ∈ AD (n - k),A q.1*B k q.2:=by
  rw [sum_sigma',sum_sigma'];refine sum_bij (fun (x:(p : ℕ × ℕ) × ℕ) _ => ⟨x.2,(x.1.1,x.1.2 - x.2)⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [ms,a5,mr] at hx ⊢;exact ⟨by omega,by omega⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [ms,a5,mr] at hx₁ hx₂;rcases x₁ with ⟨⟨a₁,b₁⟩,k₁⟩;rcases x₂ with ⟨⟨a₂,b₂⟩,k₂⟩;dsimp only at hx₁ hx₂;simp only [Sigma.mk.inj_iff,Prod.mk.injEq,heq_eq_eq] at heq;rcases heq with ⟨rfl,rfl,hsub⟩;have : b₁=b₂:=by omega
    subst this;rfl
  · intro y hy
    simp only [ms,a5,mr] at hy;rcases y with ⟨k,⟨a,r⟩⟩;dsimp only at hy;refine ⟨⟨(a,r+k),k⟩,?_,?_⟩
    · simp only [ms,a5,mr]
      exact ⟨by omega,by omega⟩
    · simp
  · intro _ _;rfl
noncomputable def ku : PS (PQ) :=
  PowerSeries.mk fun n =>
    ∑ k ∈ range (n+1),
      ∑ L ∈ ab k,
        coeff (n - k)
          (∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j))
lemma jn : (Cy - a8 G1)*ku=ai - a8 (bj G1 ai):=by
  refine PowerSeries.ext fun n => ?_
  rw [coeff_mul]
  have hL :
      ∑ p ∈ AD n,
        coeff p.1 (Cy - a8 G1)*coeff p.2 ku =
      ∑ p ∈ AD n,
        ∑ k ∈ range (p.2+1),
          coeff p.1 (Cy - a8 G1) *
            (∑ L ∈ ab k,coeff (p.2 - k)
              (∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j))):=by
    refine cg rfl fun p _ => by simp only [ku,coeff_mk,mul_sum]
  rw [hL,dl n (fun a=>coeff a (Cy - a8 G1))
    (fun k r=>∑ L ∈ ab k,coeff r (∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j)))]
  have h0 :
      ∑ k ∈ range (n+1),
        ∑ q ∈ AD (n - k),
          coeff q.1 (Cy - a8 G1) *
            (∑ L ∈ ab k,coeff q.2 (∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j))) =
      ∑ k ∈ range (n+1),
        ∑ L ∈ ab k,
          coeff (n - k)
            ((Cy - a8 G1)*∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j)):=by
    refine cg rfl fun k _ => ?_
    have h1:∀ q : ℕ × ℕ,
        coeff q.1 (Cy - a8 G1) *
          (∑ L ∈ ab k,coeff q.2 (∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j))) =
        ∑ L ∈ ab k,
          coeff q.1 (Cy - a8 G1) *
            coeff q.2 (∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j)) :=
      fun _ => mul_sum _ _ _
    simp_rw [h1];rw [sum_comm];refine cg rfl fun L _ => by rw [coeff_mul]
  rw [h0]
  have h2:∀ a : ℕ,
      (Cy - a8 G1)*∑ j ∈ range a,Cy ^ j*(a8 G1) ^ (a - 1 - j) =
        Cy ^ a - (a8 G1) ^ a:=fun a=>by
    have:=geom_sum₂_mul Cy (a8 G1) a;rw [mul_comm] at this;exact this
  have h4 :
      ∑ k ∈ range (n+1),
        ∑ L ∈ ab k,
          coeff (n - k)
            ((Cy - a8 G1)*∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j)) =
      (∑ k ∈ range (n+1),∑ L ∈ ab k,coeff (n - k) (Cy ^ ad L)) -
      (∑ k ∈ range (n+1),∑ L ∈ ab k,coeff (n - k) ((a8 G1) ^ ad L)):=by
    rw [← sum_sub_distrib];refine cg rfl fun k _ => ?_
    rw [← sum_sub_distrib];refine cg rfl fun L _ => ?_
    rw [h2 (ad L),map_sub]
  rw [h4,map_sub];refine congrArg₂ (· - ·) ?_ ?_
  ·
    rw [sum_eq_single n]
    · simp only [Nat.sub_self,ai,coeff_mk,Cy,← map_pow,coeff_C,↓reduceIte]
    · intro k hk hkn
      rw [mr] at hk;have h3:n - k ≠ 0:=by omega
      refine sz fun L _ => ?_
      simp only [Cy,← map_pow,coeff_C,if_neg h3]
    · intro h;simp at h
  ·
    simp only [a8,coeff_map,bj,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
      coeff_mk,ai,map_sum]
    refine cg rfl fun k _ => ?_
    refine cg rfl fun L _ => ?_
    rw [← coeff_map,← map_pow,map_pow (aeval G1),aeval_X]
lemma di {a d : ℕ} (h2:d ≠ 0)
    (m:{ m : Fin a → Fin (d+1) // ∑ r,(m r).val=d }) :
    (univ.filter (fun r : Fin a=>0 < (m.val r).val)).Nonempty:=by
  by_contra hemp;rw [not_nonempty_iff_eq_empty] at hemp
  have h0:∀ r : Fin a,(m.val r).val=0:=fun r=>by
    by_contra hne
    have : r ∈ univ.filter (fun r : Fin a=>0 < (m.val r).val):=by
      simp only [mf,mu,ta];omega
    rw [hemp] at this;exact notMem_empty r this
  have:=m.property;have h1:∑ r : Fin a,(m.val r).val=0:=sz fun r _ => h0 r;omega
def ec {a d : ℕ} (j:Fin a) (u v : ℕ) (h0:u+v=d)
    (m':Fin (a - 1 - j.val) → Fin (v+1)) (r:Fin a) : Fin (d+1) :=
  if h1 : r.val < j.val then ⟨0,by omega⟩
  else if h2 : r.val=j.val then ⟨u,by omega⟩
  else ⟨(m' ⟨r.val - (j.val+1),by have:=r.isLt;omega⟩).val,by
    have:=(m' ⟨r.val - (j.val+1),by have:=r.isLt;omega⟩).isLt;omega⟩
lemma i4 {a d : ℕ} (j:Fin a) (u v : ℕ) (h0:u+v=d)
    (m':Fin (a - 1 - j.val) → Fin (v+1)) {r:Fin a} (hr:r.val < j.val) :
    (ec j u v h0 m' r).val=0:=by
  unfold ec;rw [dif_pos hr]
lemma f1 {a d : ℕ} (j:Fin a) (u v : ℕ) (h0:u+v=d)
    (m':Fin (a - 1 - j.val) → Fin (v+1)) {r:Fin a} (hr:r.val=j.val) :
    (ec j u v h0 m' r).val=u:=by
  unfold ec;rw [dif_neg (by omega),dif_pos hr]
lemma fh {a d : ℕ} (j:Fin a) (u v : ℕ) (h0:u+v=d)
    (m':Fin (a - 1 - j.val) → Fin (v+1)) {r:Fin a} (hr:j.val < r.val) :
    (ec j u v h0 m' r).val=(m' ⟨r.val - (j.val+1),by have:=r.isLt;omega⟩).val:=by
  unfold ec;rw [dif_neg (by omega),dif_neg (by omega)]
lemma ll {a d : ℕ} (j:Fin a) (u v : ℕ) (h0:u+v=d)
    (m':Fin (a - 1 - j.val) → Fin (v+1)) (h4 : ∑ t,(m' t).val=v) :
    ∑ r : Fin a,(ec j u v h0 m' r).val=d:=by
  rw [← sum_filter_add_sum_filter_not univ (fun r : Fin a=>r=j)];have h1:univ.filter (fun r : Fin a=>r=j)={j}:=by ext r;simp
  rw [h1,sum_singleton,f1 j u v h0 m' rfl];rw [← sum_filter_add_sum_filter_not (univ.filter (fun r : Fin a=>r ≠ j)) (fun r : Fin a=>j < r)]
  have h2:∑ r ∈ (univ.filter (fun r : Fin a=>r ≠ j)).filter (fun r : Fin a=>¬ j < r),
      (ec j u v h0 m' r).val=0:=by
    refine sz fun r hr => ?_
    simp only [mf,mu,ta] at hr;exact i4 j u v h0 m' (lt_of_le_of_ne (not_lt.mp hr.2) (fun h=>hr.1 (fe h)))
  rw [h2,add_zero]
  have h3:∑ r ∈ (univ.filter (fun r : Fin a=>r ≠ j)).filter (fun r : Fin a=>j < r),
      (ec j u v h0 m' r).val=∑ t : Fin (a - 1 - j.val),(m' t).val:=by
    refine sum_bij (fun r hr=>⟨r.val - (j.val+1),by
        simp only [mf,mu,ta] at hr;have:=r.isLt;have : j.val < r.val:=hr.2;omega⟩) ?_ ?_ ?_ ?_
    · intro _ _;exact mu _
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [mf,mu,ta] at hr₁ hr₂;have hv:=Fin.mk.inj h;have : j.val < r₁.val:=hr₁.2;have : j.val < r₂.val:=hr₂.2;exact fe (by omega)
    · intro t _
      refine ⟨⟨j.val+1 + t.val,by have:=t.isLt;have:=j.isLt;omega⟩,?_,?_⟩
      · simp only [mf,mu,ta]
        exact ⟨fun h=>by have:=congrArg Fin.val h;dsimp at this;omega,
          by show j.val < j.val+1 + t.val;omega⟩
      · ext;simp
    · intro r hr
      simp only [mf,mu,ta] at hr;exact fh j u v h0 m' hr.2
  rw [h3,h4,h0]
lemma gv {a d : ℕ} (hf:d ≠ 0) (j:Fin a)
    (f:ℕ → PQ) (g:ℕ → PQ) :
    ∑ m ∈ univ.filter (fun m : { m : Fin a → Fin (d+1) // ∑ r,(m r).val=d } =>
        (univ.filter (fun r : Fin a=>0 < (m.val r).val)).min'
          (di hf m)=j),
      f (m.val j).val*∏ r ∈ univ.filter (fun r : Fin a=>j < r),g (m.val r).val =
    ∑ p ∈ (AD d).filter (fun p=>1 ≤ p.1),
      f p.1*∑ m' ∈ (univ:Finset (Fin (a - 1 - j.val) → Fin (p.2+1))).filter
          (fun m'=>∑ r,(m' r).val=p.2),
        ∏ r : Fin (a - 1 - j.val),g (m' r).val:=by
  have h5 :
      ∑ p ∈ (AD d).filter (fun p=>1 ≤ p.1),
        f p.1*∑ m' ∈ (univ:Finset (Fin (a - 1 - j.val) → Fin (p.2+1))).filter
            (fun m'=>∑ r,(m' r).val=p.2),
          ∏ r : Fin (a - 1 - j.val),g (m' r).val =
      ∑ x ∈ ((AD d).filter (fun p=>1 ≤ p.1)).sigma (fun p =>
          (univ:Finset (Fin (a - 1 - j.val) → Fin (p.2+1))).filter (fun m'=>∑ r,(m' r).val=p.2)),
        f x.1.1*∏ r : Fin (a - 1 - j.val),g (x.2 r).val:=by
    rw [sum_sigma];refine cg rfl fun p _ => by rw [mul_sum]
  rw [h5]
  symm
  refine sum_bij
    (fun (x:(p : ℕ × ℕ) × (Fin (a - 1 - j.val) → Fin (p.2+1))) hx =>
      let hp:=(mf (p:=fun p : ℕ × ℕ=>1 ≤ p.1)).mp (ms.mp hx).1;let h4:=a5.mp hp.1
      let hq:=((mf (p:=fun m' : Fin (a - 1 - j.val) → Fin (x.1.2+1)=>∑ r,(m' r).val=x.1.2)).mp
        (ms.mp hx).2).2
      ⟨ec j x.1.1 x.1.2 h4 x.2,ll j x.1.1 x.1.2 h4 x.2 hq⟩)
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mf,mu,ta];have hp:=(mf (p:=fun p : ℕ × ℕ=>1 ≤ p.1)).mp (ms.mp hx).1;apply le_antisymm
    · refine min'_le _ j ?_
      simp only [mf,mu,ta];rw [f1 j x.1.1 x.1.2 _ x.2 rfl];exact hp.2
    · refine le_min' _ _ _ fun r hr => ?_
      simp only [mf,mu,ta] at hr;by_contra hlt;push Not at hlt;rw [i4 j x.1.1 x.1.2 _ x.2 hlt] at hr;exact Nat.lt_irrefl 0 hr
  · intro x₁ hx₁ x₂ hx₂ heq
    have hv:=fun r : Fin a=>congrArg (fun m=>(m.val r).val) heq;have h0:=hv j;dsimp only at h0;rw [f1 j _ _ _ _ rfl,f1 j _ _ _ _ rfl] at h0;have h1:=a5.mp ((mf (p:=fun p : ℕ × ℕ=>1 ≤ p.1)).mp (ms.mp hx₁).1).1;have h2:=a5.mp ((mf (p:=fun p : ℕ × ℕ=>1 ≤ p.1)).mp (ms.mp hx₂).1).1;have hi:x₁.1.2=x₂.1.2:=by omega
    rcases x₁ with ⟨⟨u₁,v₁⟩,m₁'⟩;rcases x₂ with ⟨⟨u₂,v₂⟩,m₂'⟩;dsimp only at h0 hi;subst h0;subst hi;congr 1;funext t;have ht:=hv ⟨j.val+1 + t.val,by have:=t.isLt;have:=j.isLt;omega⟩;dsimp only at ht;rw [fh j _ _ _ _ (by dsimp;omega),fh j _ _ _ _ (by dsimp;omega)] at ht
    have hu:(⟨j.val+1 + t.val - (j.val+1),by have:=t.isLt;omega⟩ : Fin (a - 1 - j.val))=t:=by
      ext;simp
    rw [hu] at ht;exact fe ht
  · intro m hm
    have he:(univ.filter (fun r : Fin a=>0 < (m.val r).val)).min' (di hf m)=j :=
      (mf.mp hm).2
    have hg:0 < (m.val j).val:=by
      have:=(mf.mp (min'_mem _ (di hf m))).2;rw [he] at this;exact this
    have ha:∀ s : Fin a,s < j → (m.val s).val=0:=fun s hs=>by
      by_contra hj
      have hk:s ∈ univ.filter (fun r : Fin a=>0 < (m.val r).val):=by
        simp only [mf,mu,ta];omega
      have hb:=min'_le _ s hk;rw [he] at hb;exact not_lt_of_ge hb hs
    let u:=(m.val j).val;let v:=d - u;have hc:u+v=d:=by have:=(m.val j).isLt;omega
    let m':Fin (a - 1 - j.val) → Fin (v+1):=fun t =>
      ⟨(m.val ⟨j.val+1 + t.val,by have:=t.isLt;have:=j.isLt;omega⟩).val,by
        have hb:(m.val j).val+(m.val ⟨j.val+1 + t.val,by have:=t.isLt;have:=j.isLt;omega⟩).val ≤
            ∑ r : Fin a,(m.val r).val:=by
          have hj:j ≠ ⟨j.val+1 + t.val,by have:=t.isLt;have:=j.isLt;omega⟩:=by
            intro h;have:=congrArg Fin.val h;dsimp at this;omega
          have:=sum_le_sum_of_subset (f:=fun r : Fin a=>(m.val r).val)
            (subset_univ ({j,⟨j.val+1 + t.val,by have:=t.isLt;have:=j.isLt;omega⟩} : Finset (Fin a)))
          rw [sum_pair hj] at this;exact this
        rw [m.property] at hb;omega⟩
    have hd:∑ t : Fin (a - 1 - j.val),(m' t).val=v:=by
      have h3:=m.property;rw [← sum_filter_add_sum_filter_not univ (fun r : Fin a=>r=j)] at h3;have hh:univ.filter (fun r : Fin a=>r=j)={j}:=by ext r;simp
      rw [hh,sum_singleton] at h3;rw [← sum_filter_add_sum_filter_not (univ.filter (fun r : Fin a=>r ≠ j)) (fun r : Fin a=>j < r)] at h3
      have hw:∑ r ∈ (univ.filter (fun r : Fin a=>r ≠ j)).filter (fun r : Fin a=>¬ j < r),(m.val r).val=0:=by
        refine sz fun r hr => ?_
        simp only [mf,mu,ta] at hr;exact ha r (lt_of_le_of_ne (not_lt.mp hr.2) hr.1)
      rw [hw,add_zero] at h3
      have hn:∑ t : Fin (a - 1 - j.val),(m' t).val =
          ∑ r ∈ (univ.filter (fun r : Fin a=>r ≠ j)).filter (fun r : Fin a=>j < r),(m.val r).val:=by
        refine sum_bij (fun t _ => ⟨j.val+1 + t.val,by have:=t.isLt;have:=j.isLt;omega⟩) ?_ ?_ ?_ ?_
        · intro t _;simp only [mf,mu,ta]
          exact ⟨fun h=>by have:=congrArg Fin.val h;dsimp at this;omega,by show j.val < j.val+1 + t.val;omega⟩
        · intro _ _ _ _ h;exact fe (by have:=Fin.mk.inj h;omega)
        · intro r hr;simp only [mf,mu,ta] at hr
          have hy:j.val < r.val:=hr.2;exact ⟨⟨r.val - (j.val+1),by have:=r.isLt;omega⟩,mu _,fe (by dsimp;omega)⟩
        · intro _ _;rfl
      rw [hn];omega
    refine ⟨⟨(u,v),m'⟩,?_,?_⟩
    · simp only [ms,mf,a5,mu,ta]
      exact ⟨⟨hc,hg⟩,hd⟩
    · apply Subtype.ext;funext r;ext;dsimp only
      by_cases h1:r.val < j.val
      · rw [i4 j u v hc m' h1];exact (ha r h1).symm
      · by_cases h2:r.val=j.val
        · rw [f1 j u v hc m' h2];have h6:r=j:=fe h2;rw [h6]
        · rw [fh j u v hc m' (by omega)]
          show (m.val ⟨j.val+1 + (r.val - (j.val+1)),_⟩).val=(m.val r).val
          have h6:(⟨j.val+1 + (r.val - (j.val+1)),by have:=r.isLt;omega⟩ : Fin a)=r :=
            fe (by dsimp;omega)
          rw [h6]
  · intro x hx
    dsimp only;rw [f1 j x.1.1 x.1.2 _ x.2 rfl];congr 1
    refine prod_bij
      (fun t _ => ⟨j.val+1 + t.val,by have:=t.isLt;have:=j.isLt;omega⟩) ?_ ?_ ?_ ?_
    · intro t _;simp only [mf,mu,ta]
      show j.val < j.val+1 + t.val;omega
    · intro _ _ _ _ h;exact fe (by have:=Fin.mk.inj h;omega)
    · intro r hr;simp only [mf,mu,ta] at hr
      have hy:j.val < r.val:=hr;exact ⟨⟨r.val - (j.val+1),by have:=r.isLt;omega⟩,mu _,fe (by dsimp;omega)⟩
    · intro t _
      rw [fh j x.1.1 x.1.2 _ x.2 (by dsimp;omega)]
      have ht:(⟨j.val+1 + t.val - (j.val+1),by have:=t.isLt;omega⟩ : Fin (a - 1 - j.val))=t:=by
        ext;simp
      rw [ht]
lemma l0 :
    ai - Cy=SX*Cy*ai+SX*Cy*(ai - Cy)*ku:=by
  refine PowerSeries.ext fun m => ?_
  cases m with
  | zero =>
    have ha:coeff 0 (ai - Cy)=0:=by
      rw [map_sub,c9];simp [Cy]
    rw [ha,map_add,mul_assoc SX,mul_assoc SX,mul_assoc SX,
      coeff_zero_X_mul,coeff_zero_X_mul,add_zero]
  | succ n =>
    have hL:coeff (n+1) (ai - Cy) =
        ∑ σ ∈ ab (n+1),PX ^ (ad σ):=by
      simp [ai,Cy]
    rw [hL,fv n (fun σ=>PX ^ (ad σ))]
    have hy:coeff (n+1) (SX*Cy*ai) =
        ∑ L ∈ ab n,PX ^ (ad L+1):=by
      rw [mul_assoc,coeff_succ_X_mul];change coeff n (SC PX*ai) = _;rw [coeff_C_mul];simp only [ai,coeff_mk,mul_sum];refine cg rfl fun L _ => by ring
    have hA:coeff (n+1) (SX*Cy*(ai - Cy)*ku) =
        ∑ k ∈ range (n+1),∑ L ∈ ab k,
          coeff (n - k)
            (Cy*(ai - Cy)*∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j)):=by
      rw [mul_assoc SX,mul_assoc SX,coeff_succ_X_mul,coeff_mul]
      have h1 :
          ∑ p ∈ AD n,
            coeff p.1 (Cy*(ai - Cy))*coeff p.2 ku =
          ∑ p ∈ AD n,
            ∑ k ∈ range (p.2+1),
              coeff p.1 (Cy*(ai - Cy)) *
                (∑ L ∈ ab k,coeff (p.2 - k)
                  (∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j))):=by
        refine cg rfl fun p _ => by simp only [ku,coeff_mk,mul_sum]
      rw [h1,dl n (fun a=>coeff a (Cy*(ai - Cy)))
        (fun k r=>∑ L ∈ ab k,coeff r (∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j)))]
      refine cg rfl fun k _ => ?_
      have h2:∀ q : ℕ × ℕ,
          coeff q.1 (Cy*(ai - Cy)) *
            (∑ L ∈ ab k,coeff q.2 (∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j))) =
          ∑ L ∈ ab k,
            coeff q.1 (Cy*(ai - Cy)) *
              coeff q.2 (∑ j ∈ range (ad L),Cy ^ j*(a8 G1) ^ (ad L - 1 - j)) :=
        fun _ => mul_sum _ _ _
      simp_rw [h2];rw [sum_comm];refine cg rfl fun L _ => by rw [coeff_mul]
    rw [map_add,hy,hA]
    have hv:∑ L ∈ ab n,PX ^ (ad L+1) =
        ∑ k ∈ range (n+1),∑ L ∈ ab k,if k=n then PX ^ (ad L+1) else 0:=by
      rw [sum_eq_single n]
      · simp
      · intro k _ hb;simp [hb]
      · intro h;simp at h
    rw [hv,← sum_add_distrib,← Fin.sum_univ_eq_sum_range];refine cg rfl fun k _ => ?_
    rw [← sum_add_distrib,← sum_coe_sort (ab k.val)];refine cg rfl fun L _ => ?_
    set d:=n - k.val;set a:=ad L.val;by_cases h4:d=0
    · have hb:k.val=n:=by have:=k.isLt;omega
      rw [if_pos hb]
      have hg:coeff d
          (Cy*(ai - Cy)*∑ j ∈ range a,Cy ^ j*(a8 G1) ^ (a - 1 - j))=0:=by
        rw [h4,cz,map_mul,map_mul]
        have ha:constantCoeff (ai - Cy)=0:=by
          rw [← cz,map_sub,c9];simp [Cy]
        rw [ha,mul_zero,zero_mul]
      rw [hg,add_zero]
      have hf:∀ m : { m : Fin a → Fin (d+1) // ∑ r,(m r).val=d },
          m=⟨fun _ => ⟨0,by omega⟩,by simp [h4]⟩:=fun m=>by
        apply Subtype.ext;funext r;ext;dsimp
        have hE:(m.val r).val ≤ ∑ s,(m.val s).val :=
          single_le_sum (f:=fun s : Fin a=>(m.val s).val) (fun _ _ => Nat.zero_le _) (mu r)
        omega
      let m0:{ m : Fin a → Fin (d+1) // ∑ r,(m r).val=d }:=⟨fun _ => ⟨0,by omega⟩,by simp [h4]⟩;rw [sum_eq_single m0]
      · have hB:∀ R : ((r:Fin a) → { ρ : Pm (Fin (m0.val r).val) // ρ ∈ ab (m0.val r).val }),
            R=fun r=>⟨1,by simp only [m0,ab,mf,mu,ta];rintro ⟨p,_⟩;exact Fin.elim0 p⟩:=fun R=>by
          funext r;apply Subtype.ext;ext i;exact Fin.elim0 i
        let R0:(r:Fin a) → { ρ : Pm (Fin (m0.val r).val) // ρ ∈ ab (m0.val r).val } :=
          fun r=>⟨1,by simp only [m0,ab,mf,mu,ta];rintro ⟨p,_⟩;exact Fin.elim0 p⟩
        rw [sum_eq_single R0]
        · rw [j6 L.val (fun r=>(m0.val r).val) _ _ (fun _ => rfl)]
        · intro R _ hne;exact absurd (hB R) hne
        · intro h;exact absurd (mu R0) h
      · intro m _ hne;exact absurd (hf m) hne
      · intro h;exact absurd (mu m0) h
    ·
      have hb:k.val ≠ n:=by have:=k.isLt;omega
      rw [if_neg hb,zero_add]
      let h0 (m:{ m : Fin a → Fin (d+1) // ∑ r,(m r).val=d }) : Fin a :=
        (univ.filter (fun r : Fin a=>0 < (m.val r).val)).min' (di h4 m)
      have h5:∀ (m:{ m : Fin a → Fin (d+1) // ∑ r,(m r).val=d }),
          0 < (m.val (h0 m)).val:=fun m =>
        (mf.mp (min'_mem _ (di h4 m))).2
      have h3:∀ (m:{ m : Fin a → Fin (d+1) // ∑ r,(m r).val=d }) (s:Fin a),
          s < h0 m → (m.val s).val=0:=fun m s hs=>by
        by_contra hne
        have hw:s ∈ univ.filter (fun r : Fin a=>0 < (m.val r).val):=by
          simp only [mf,mu,ta];omega
        have:=min'_le _ s hw;exact not_lt_of_ge this hs
      have hd :
          ∑ m : { m : Fin a → Fin (d+1) // ∑ r,(m r).val=d },
            ∑ R : ((r:Fin a) → { ρ : Pm (Fin (m.val r).val) // ρ ∈ ab (m.val r).val }),
              PX ^ (ad (ae (n:=n) L.val (fun r=>(m.val r).val)
                (by rw [m.property];have:=k.isLt;omega) (fun r=>(R r).val))) =
          ∑ j : Fin a,
            ∑ m ∈ univ.filter (fun m : { m : Fin a → Fin (d+1) // ∑ r,(m r).val=d }=>h0 m=j),
              ∑ R : ((r:Fin a) → { ρ : Pm (Fin (m.val r).val) // ρ ∈ ab (m.val r).val }),
                PX ^ ((j.val+1)+ad (R j).val):=by
        rw [← sum_fiberwise_of_maps_to (g:=h0) (t:=univ) (fun _ _ => mu _)];refine cg rfl fun j _ => cg rfl fun m hm=>cg rfl fun R _ => ?_
        have h6:h0 m=j:=(mf.mp hm).2;have hq:0 < (m.val j).val:=h6 ▸ h5 m;have ht:∀ s : Fin a,s < j → (m.val s).val=0:=fun s hs=>h3 m s (h6.symm ▸ hs);rw [ja L.val (fun r=>(m.val r).val) _ _ j hq ht]
      refine Eq.trans hd ?_
      rw [mul_sum,map_sum,← Fin.sum_univ_eq_sum_range];refine cg rfl fun j _ => ?_
      have hh :
          coeff d (Cy*(ai - Cy)*(Cy ^ j.val*(a8 G1) ^ (a - 1 - j.val))) =
          ∑ p ∈ (AD d).filter (fun p=>1 ≤ p.1),
            PX ^ (j.val+1) *
              (∑ ρ ∈ ab p.1,PX ^ (ad ρ)) *
              (∑ m' ∈ (univ:Finset (Fin (a - 1 - j.val) → Fin (p.2+1))).filter (fun m'=>∑ r,(m' r).val=p.2),
                ∏ r : Fin (a - 1 - j.val),((ab (m' r).val).card : PQ)):=by
        have hi:Cy*(ai - Cy)*(Cy ^ j.val*(a8 G1) ^ (a - 1 - j.val)) =
            SC (PX ^ (j.val+1))*((ai - Cy)*(a8 G1) ^ (a - 1 - j.val)):=by
          have : SC (PX ^ (j.val+1))=Cy*Cy ^ j.val:=by
            simp [Cy,pow_succ,mul_comm]
          rw [this];ring
        rw [hi,coeff_C_mul,coeff_mul,mul_sum];rw [← sum_filter_add_sum_filter_not (AD d) (fun p=>1 ≤ p.1)]
        have hz:∑ p ∈ (AD d).filter (fun p=>¬ 1 ≤ p.1),
            PX ^ (j.val+1)*(coeff p.1 (ai - Cy)*coeff p.2 ((a8 G1) ^ (a - 1 - j.val)))=0:=by
          refine sz fun p hp => ?_
          have hj:p.1=0:=by have:=(mf.mp hp).2;omega
          have ha:coeff 0 (ai - Cy)=0:=by rw [map_sub,c9];simp [Cy]
          rw [hj,ha,zero_mul,mul_zero]
        rw [hz,add_zero];refine cg rfl fun p hp => ?_
        have hj:p.1 ≠ 0:=by have:=(mf.mp hp).2;omega
        rw [dz (a8 G1) (a - 1 - j.val) p.2]
        simp only [map_sub,ai,Cy,coeff_mk,coeff_C,if_neg hj,sub_zero,
          en,mul_assoc]
      rw [hh]
      have hk :
          ∑ m ∈ univ.filter (fun m : { m : Fin a → Fin (d+1) // ∑ r,(m r).val=d }=>h0 m=j),
            ∑ R : ((r:Fin a) → { ρ : Pm (Fin (m.val r).val) // ρ ∈ ab (m.val r).val }),
              PX ^ ((j.val+1)+ad (R j).val) =
          ∑ m ∈ univ.filter (fun m : { m : Fin a → Fin (d+1) // ∑ r,(m r).val=d }=>h0 m=j),
            PX ^ (j.val+1) *
              (∑ ρ ∈ ab (m.val j).val,PX ^ (ad ρ)) *
              (∏ r ∈ univ.filter (fun r : Fin a=>j < r),((ab (m.val r).val).card : PQ)):=by
        refine cg rfl fun m hm => ?_
        have h6:h0 m=j:=(mf.mp hm).2
        have hC:=Fintype.sum_equiv (Equiv.piSplitAt j (fun r : Fin a=>{ ρ : Pm (Fin (m.val r).val) // ρ ∈ ab (m.val r).val }))
          (fun R=>PX ^ ((j.val+1)+ad (R j).val))
          (fun p=>PX ^ ((j.val+1)+ad p.1.val))
          (fun _ => rfl)
        rw [hC,Fintype.sum_prod_type];simp only [sum_const,card_univ,Fintype.card_pi,Fintype.card_coe,nsmul_eq_mul]
        have he:(∏ r : { r : Fin a // r ≠ j },(ab (m.val r.val).val).card) =
            ∏ r ∈ univ.filter (fun r : Fin a=>j < r),(ab (m.val r).val).card:=by
          have hc:(∏ r : { r : Fin a // r ≠ j },(ab (m.val r.val).val).card) =
              ∏ r ∈ univ.filter (fun r : Fin a=>r ≠ j),(ab (m.val r).val).card:=by
            refine prod_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
            · intro r _;simp only [mf,mu,ta];exact r.property
            · intro _ _ _ _ h;exact Subtype.ext h
            · intro r hr;simp only [mf,mu,ta] at hr
              exact ⟨⟨r,hr⟩,mu _,rfl⟩
            · intro _ _;rfl
          rw [hc]
          rw [← prod_subset (s₁:=univ.filter (fun r : Fin a=>j < r))
              (s₂:=univ.filter (fun r : Fin a=>r ≠ j))]
          · intro r hr;simp only [mf,mu,ta] at hr ⊢;exact ne_of_gt hr
          · intro r hr1 hr2
            simp only [mf,mu,ta] at hr1 hr2;have hx:r < j:=lt_of_le_of_ne (not_lt.mp hr2) hr1;have hD:(m.val r).val=0:=h3 m r (by rw [h6];exact hx);rw [hD]
            have : ab 0=univ:=by
              ext σ;simp only [ab,mf,mu,ta,iff_true];rintro ⟨p,_⟩;exact Fin.elim0 p
            rw [this];simp
        rw [he,Nat.cast_prod,← mul_sum]
        have hn:(∑ i : { ρ : Pm (Fin (m.val j).val) // ρ ∈ ab (m.val j).val },
            PX ^ ((j.val+1)+ad i.val)) =
            ∑ ρ ∈ ab (m.val j).val,PX ^ ((j.val+1)+ad ρ) :=
          sum_coe_sort (ab (m.val j).val) (fun ρ=>PX ^ ((j.val+1)+ad ρ))
        rw [hn]
        have hu:∑ ρ ∈ ab (m.val j).val,PX ^ ((j.val+1)+ad ρ) =
            PX ^ (j.val+1)*∑ ρ ∈ ab (m.val j).val,PX ^ (ad ρ):=by
          rw [mul_sum];refine cg rfl fun ρ _ => pow_add _ _ _
        rw [hu,mul_comm (∏ r ∈ univ.filter (fun r : Fin a=>j < r),((ab (m.val r).val).card : PQ))]
      rw [hk]
      exact gv h4 j
        (fun u=>PX ^ (j.val+1)*∑ ρ ∈ ab u,PX ^ (ad ρ))
        (fun u=>((ab u).card : PQ))
lemma i2 :
    SX*Cy*ai ^ 2 +
      a8 G1*(1 - Cy - SX*Cy)*ai +
      Cy*a8 G1*(Cy - 1)=0:=by
  have h1:=congrArg (fun F=>(Cy - a8 G1)*F) l0;have h2:=jn
  have h3:SX*a8 (bj G1 ai)=a8 G1 - 1:=by
    rw [← mq,← mb,j8,mg,md]
  linear_combination -h1 - SX*Cy*(ai - Cy)*h2+Cy*(ai - Cy)*h3
lemma ju {Y₁ Y₂ : PS ℚ} (F:PS (PQ)) {n:ℕ}
    (h : ∀ j ≤ n,coeff j Y₁=coeff j Y₂) :
    coeff n (bj Y₁ F)=coeff n (bj Y₂ F):=by
  have h1:∀ (d m : ℕ),m ≤ n → coeff m (Y₁ ^ d)=coeff m (Y₂ ^ d):=by
    intro d;induction d with
    | zero=>intro m _;simp
    | succ d ih =>
      intro m hm;rw [pow_succ,pow_succ,coeff_mul,coeff_mul];refine cg rfl fun p hp => ?_
      rw [a5] at hp;rw [ih p.1 (by omega),h p.2 (by omega)]
  have h0:∀ (p:PQ) (m:ℕ),m ≤ n →
      coeff m (aeval Y₁ p)=coeff m (aeval Y₂ p):=by
    intro p;induction p using Polynomial.induction_on' with
    | add p q hp hq=>intro m hm;simp only [map_add,hp m hm,hq m hm]
    | monomial d c =>
      intro m hm
      simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
        map_smul,smul_eq_mul,h1 d m hm]
  simp only [bj,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,coeff_mk];refine cg rfl fun k hk => ?_
  rw [mr] at hk;exact h0 _ (n - k) (by omega)
noncomputable def ex : ℕ → ℚ
  | 0=>1
  | m+1 =>
    let Yprev:PS ℚ:=PowerSeries.mk fun j=>if _h : j ≤ m then ex j else 0
    coeff (m+1) G1
      - coeff m (G1*Yprev)
      + 2*coeff m (Yprev*bj Yprev ai)
      - ∑ k : Fin (m+1),coeff (k.val+1) G1*ex (m - k.val)
noncomputable def Y1 : PS ℚ:=PowerSeries.mk ex
lemma f9 : constantCoeff Y1=1:=by
  simp [Y1,ex]
lemma i1 :
    2*SX*Y1*bj Y1 ai+G1*(1 - Y1 - SX*Y1)=0:=by
  ext n;cases n with
  | zero =>
    simp only [map_add,map_sub,cz,map_mul,
      constantCoeff_X,mul_zero,zero_mul,zero_add,map_one,f9,
      sub_self,map_zero]
  | succ m =>
    simp only [map_add,map_zero];let Yprev:PS ℚ:=PowerSeries.mk fun j=>if h : j ≤ m then ex j else 0
    have h3:∀ j ≤ m,coeff j Yprev=coeff j Y1:=fun j hj=>by
      simp [Yprev,Y1,hj]
    have h4:∀ (A B₁ B₂ : PS ℚ),
        (∀ j ≤ m,coeff j B₁=coeff j B₂) →
        coeff m (A*B₁)=coeff m (A*B₂):=by
      intro A B₁ B₂ hB;rw [coeff_mul,coeff_mul];refine cg rfl fun p hp => ?_
      rw [a5] at hp;rw [hB p.2 (by omega)]
    have hb:coeff m (G1*Yprev)=coeff m (G1*Y1) :=
      h4 G1 Yprev Y1 h3
    have hg:coeff m (Yprev*bj Yprev ai) =
        coeff m (Y1*bj Y1 ai):=by
      rw [coeff_mul,coeff_mul];refine cg rfl fun p hp => ?_
      rw [a5] at hp;rw [h3 p.1 (by omega),ju ai (fun j hj=>h3 j (by omega))]
    have h5:coeff (m+1) (G1*Y1) =
        ex (m+1)+∑ k : Fin (m+1),coeff (k.val+1) G1*ex (m - k.val):=by
      rw [coeff_mul];have h0:(0,m+1) ∈ AD (m+1):=by rw [a5];omega
      rw [← add_sum_erase _ _ h0];have hc:coeff 0 G1=1:=by simp [G1,c2]
      rw [hc,one_mul];congr 1
      · simp [Y1]
      · refine sum_bij (fun p hp=>⟨p.1 - 1,by
            rw [mem_erase,a5] at hp;have : p.1 ≠ 0:=fun h0'=>hp.1 (Prod.ext h0' (by omega));omega⟩) ?_ ?_ ?_ ?_
        · intro _ _;exact mu _
        · intro p₁ hp₁ p₂ hp₂ h
          rw [mem_erase,a5] at hp₁ hp₂;have h1:p₁.1 ≠ 0:=fun h0'=>hp₁.1 (Prod.ext h0' (by omega));have h2:p₂.1 ≠ 0:=fun h0'=>hp₂.1 (Prod.ext h0' (by omega));have hv:=Fin.mk.inj h;exact Prod.ext (by omega) (by omega)
        · intro k _
          refine ⟨(k.val+1,m - k.val),?_,by ext;simp⟩
          rw [mem_erase,a5];exact ⟨fun h=>by have:=congrArg Prod.fst h;dsimp at this;omega,by have:=k.isLt;omega⟩
        · intro p hp
          rw [mem_erase,a5] at hp;have h1:p.1 ≠ 0:=fun h0'=>hp.1 (Prod.ext h0' (by omega));have hd:p.1 - 1+1=p.1:=by omega
          have he:m - (p.1 - 1)=p.2:=by omega
          simp [hd,he,Y1]
    have hf:ex (m+1) =
        coeff (m+1) G1
          - coeff m (G1*Y1)
          + 2*coeff m (Y1*bj Y1 ai)
          - ∑ k : Fin (m+1),coeff (k.val+1) G1*ex (m - k.val):=by
      rw [← hb,← hg];rw [ex]
    have h6:coeff (m+1) (2*SX*Y1*bj Y1 ai) =
        2*coeff m (Y1*bj Y1 ai):=by
      have : 2*SX*Y1*bj Y1 ai =
          SC (2:ℚ)*(SX*(Y1*bj Y1 ai)):=by
        rw [show SC (2:ℚ)=(2:PS ℚ) from map_ofNat _ 2];ring
      rw [this,coeff_C_mul,coeff_succ_X_mul]
    have ha:coeff (m+1) (G1*(1 - Y1 - SX*Y1)) =
        coeff (m+1) G1 - coeff (m+1) (G1*Y1) - coeff m (G1*Y1):=by
      have : G1*(1 - Y1 - SX*Y1)=G1 - G1*Y1 - SX*(G1*Y1):=by ring
      rw [this,map_sub,map_sub,coeff_succ_X_mul]
    rw [h6,ha,h5,hf];ring
lemma l5 : G1 ≠ 0:=by
  intro h0;have:=congrArg constantCoeff h0;simp [G1,cd] at this
lemma m8 : Y1 ≠ 0:=by
  intro h0;have:=congrArg constantCoeff h0;simp [f9] at this
lemma fp : bj Y1 ai=Y1 ^ 2:=by
  have h5:=congrArg (bj Y1) i2
  simp only [map_add,map_sub,map_mul,map_pow,map_zero,map_one,
    i7,f2,e5] at h5
  have hB:=i1;have h2:=congrArg ce i2;have h1:ce (0:PS (PQ))=0:=by ext n;simp [ce]
  rw [h1] at h2
  have h0 :
      ce (SX*Cy*ai ^ 2 +
        a8 G1*(1 - Cy - SX*Cy)*ai +
        Cy*a8 G1*(Cy - 1)) =
      (2*SX*Cy*ai+a8 G1*(1 - Cy - SX*Cy))*ce ai +
        (SX*ai ^ 2 - a8 G1*(1+SX)*ai+a8 G1*(2*Cy - 1)):=by
    have hb:ce (1:PS (PQ))=0:=by
      refine PowerSeries.ext fun n => ?_
      by_cases hn:n=0 <;> simp [ce,coeff_one,hn]
    have hc:ai ^ 2=ai*ai:=sq ai;rw [hc];simp only [m6,mc,m9,mn,mi,lk,hb];ring
  rw [h0] at h2;have h6:=congrArg (bj Y1) h2
  simp only [map_add,map_sub,map_mul,map_pow,map_zero,map_one,map_ofNat,
    i7,f2,e5] at h6
  have ha:SX*(bj Y1 ai) ^ 2 - G1*(1+SX)*bj Y1 ai +
      G1*(2*Y1 - 1)=0:=by
    linear_combination h6 - bj Y1 (ce ai)*hB
  have h3:G1*(Y1 ^ 2 - bj Y1 ai)=0:=by
    linear_combination Y1*ha - h5
  have h4:Y1 ^ 2 - bj Y1 ai=0:=(mul_eq_zero.mp h3).resolve_left l5;linear_combination -h4
lemma ma : (1+SX)*Y1 ^ 2 - 3*Y1+2=0:=by
  have h1:=congrArg (bj Y1) i2
  simp only [map_add,map_sub,map_mul,map_pow,map_zero,map_one,
    i7,f2,e5,fp] at h1
  have hB:=i1;rw [fp] at hB
  have h0:G1*Y1*((1+SX)*Y1 ^ 2 - 3*Y1+2)=0:=by
    linear_combination Y1 ^ 2*hB - 2*h1
  have h2:G1*Y1 ≠ 0:=mul_ne_zero l5 m8;exact (mul_eq_zero.mp h0).resolve_left h2
lemma li : IsUnit Y1 :=
  isUnit_iff_constantCoeff.mpr (by rw [f9];exact isUnit_one)
noncomputable def lr : PS ℚ:=(li.unit⁻¹ : (PS ℚ)ˣ)
lemma lj : Y1*lr=1:=li.unit.mul_inv
noncomputable def am : PS ℚ:=1 - lr
lemma db : Y1*(1 - am)=1:=by
  have : 1 - am=lr:=by unfold am;ring
  rw [this,lj]
lemma es : constantCoeff am=0:=by
  have h:=congrArg constantCoeff db;simp only [map_mul,map_sub,map_one,f9,one_mul] at h
  linarith
lemma m5 : am=SX+2*am ^ 2:=by
  have h1:=ma;have h2:=db
  have h3:SX - am+2*am ^ 2=0:=by
    linear_combination (1 - am) ^ 2*h1 -
      ((1+SX)*(Y1*(1 - am)+1) - 3*(1 - am))*h2
  linear_combination -h3
lemma fx : SX=am*(1 - 2*am):=by
  linear_combination -m5
lemma i5 : am ≠ 0:=by
  intro h0;have h:=m5;rw [h0] at h;have h1:=congrArg (coeff 1) h;simp at h1
theorem dj : G1*(1 - am) ^ 3=1 - 2*am:=by
  have hB:=i1;rw [fp] at hB;have h1:=db;have hX:=fx
  have h3:2*am*(G1*(1 - am) ^ 3 - (1 - 2*am))=0:=by
    linear_combination -(1 - am) ^ 3*hB
      + (2*SX*(Y1 ^ 2*(1 - am) ^ 2+Y1*(1 - am)+1) - G1*(1+SX)*(1 - am) ^ 2)*h1
      + (2 - G1*(1 - am) ^ 2)*hX
  have h5:(2:PS ℚ)*am ≠ 0:=by
    intro h0
    have h2:(2:PS ℚ) ≠ 0:=by
      intro h;have:=congrArg constantCoeff h;rw [map_ofNat,map_zero] at this;norm_num at this
    exact i5 ((mul_eq_zero.mp h0).resolve_left h2)
  have h4:G1*(1 - am) ^ 3 - (1 - 2*am)=0:=(mul_eq_zero.mp h3).resolve_left h5;linear_combination h4
def i6 {M N : ℕ} (h:M=N) (π:Pm (Fin M)) : Pm (Fin N) :=
  (Equiv.cast (congrArg Fin h)).symm.trans (π.trans (Equiv.cast (congrArg Fin h)))
lemma cs {M N : ℕ} (h:M=N) (π:Pm (Fin M)) (i:Fin N) :
    (i6 h π i).val=(π ⟨i.val,by omega⟩).val:=by
  subst h;rfl
lemma dd {N:ℕ} (π:Pm (Fin N)) : i6 rfl π=π:=by
  ext i;rfl
noncomputable def ba {n:ℕ} (σ:Pm (Fin (2*n))) : Finset ℕ :=
  (range (n+1)).filter (fun g=>¬ an σ g)
noncomputable def a3 {n:ℕ} (σ:Pm (Fin (2*n))) : ℕ :=
  (ba σ).card
lemma f5 {n:ℕ} (σ:Pm (Fin (2*n))) : 0 ∈ ba σ:=by
  simp [ba,dy]
lemma f0 (σ:Pm (Fin (2*0))) : a3 σ=1:=by
  unfold a3 ba
  have : (range 1).filter (fun g=>¬ an σ g)={0}:=by
    ext g;simp only [mf,mr,mem_singleton];constructor
    · intro h;omega
    · rintro rfl;exact ⟨by omega,dy σ⟩
  rw [this];simp
lemma ki {n:ℕ} (σ:Pm (Fin (2*n))) : 1 ≤ a3 σ :=
  card_pos.mpr ⟨0,f5 σ⟩
noncomputable def cb (n:ℕ) : Finset (Pm (Fin (2*n))) :=
  (cw n).filter cu
noncomputable def f6 (n:ℕ) : Finset (Pm (Fin (2*n))) :=
  (cw n).filter b3
noncomputable def ez : PS (PQ) :=
  PowerSeries.mk fun n=>∑ σ ∈ cw n,PX ^ (a3 σ)
noncomputable def ci : PS (PQ) :=
  PowerSeries.mk fun n=>if n=0 then 0 else ∑ σ ∈ cb n,PX ^ (a3 σ)
noncomputable def dc : PS (PQ) :=
  PowerSeries.mk fun n=>if n=0 then 0 else ∑ σ ∈ f6 n,PX ^ (a3 σ)
noncomputable def k9 : PS ℚ :=
  PowerSeries.mk fun n=>if n=0 then 0 else ((cb n).card : ℚ)
noncomputable def fl : PS ℚ :=
  PowerSeries.mk fun n=>if n=0 then 0 else ((f6 n).card : ℚ)
noncomputable def c3 : PS ℚ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ range (n+1),if k=0 then 0 else
      ∑ C ∈ cb k,coeff (n - k) (G1 ^ (a3 C - 1))
lemma io : coeff 0 ez=PX:=by
  simp only [ez,coeff_mk]
  have h0:cw 0={1}:=by
    ext σ;simp only [cw,mf,mu,ta,mem_singleton];constructor
    · intro _;ext i;exact Fin.elim0 i
    · rintro rfl;exact ⟨fun i=>Fin.elim0 i,fun ⟨p,_⟩=>Fin.elim0 p⟩
  rw [h0,sum_singleton,f0,pow_one]
lemma im : bj 1 ez=fa:=by
  ext n;rw [eg]
  simp only [ez,fa,coeff_mk,eval_finsetSum,eval_pow,
    eval_X,one_pow,sum_const,nsmul_eq_mul,mul_one]
lemma gw : bj 1 ci=k9:=by
  ext n;rw [eg];by_cases hn:n=0
  · subst hn;simp [ci,k9]
  · simp [ci,k9,hn,eval_finsetSum]
lemma gz : bj 1 dc=fl:=by
  ext n;rw [eg];by_cases hn:n=0
  · subst hn;simp [dc,fl]
  · simp [dc,fl,hn,eval_finsetSum]
lemma e9 {n k : ℕ} {σ:Pm (Fin (2*n))}
    (h3:RCInvariant σ) (hk:g3 σ k) : g3 σ (2*n - k):=by
  rcases hk with ⟨hk1,hk2,hcut⟩;have h2:=dr σ (by omega) hcut;refine ⟨by omega,by omega,fun i hi => ?_⟩
  have h0:¬ (Fin.rev i).val < k:=by simp only [Fin.val_rev];omega
  have hσrev_ge:¬ (σ (Fin.rev i)).val < k:=fun h=>h0 ((h2 (Fin.rev i)).mpr h);have h1:=congrArg Fin.val (h3 i);simp only [Fin.val_rev] at h1;have h5:=(σ (Fin.rev i)).isLt;have h4:=(σ i).isLt;omega
lemma ea {n k : ℕ} {σ:Pm (Fin (2*n))}
    (h3:RCInvariant σ) (hk:cv σ k) : cv σ (2*n - k):=by
  rcases hk with ⟨hk1,hk2,hcut⟩;have h2:=de σ (by omega) hcut;refine ⟨by omega,by omega,fun i hi => ?_⟩
  have h0:¬ (Fin.rev i).val < k:=by simp only [Fin.val_rev];omega
  have hσrev_lt:(σ (Fin.rev i)).val < 2*n - k:=by
    by_contra hge;exact h0 ((h2 (Fin.rev i)).mpr (by omega))
  have h1:=congrArg Fin.val (h3 i);simp only [Fin.val_rev] at h1;have h5:=(σ (Fin.rev i)).isLt;have h4:=(σ i).isLt;omega
lemma gk {a:ℕ} {α:Pm (Fin a)} (h:b3 α) :
    b3 (be α):=by
  intro k ⟨hk1,hk2,hcut⟩;have h1:=de (be α) (by omega) hcut;refine h (a - k) ⟨by omega,by omega,fun i hi => ?_⟩
  have h0:¬ (Fin.rev i).val < k:=by simp only [Fin.val_rev];omega
  have h2:(be α (Fin.rev i)).val < a - k:=by
    by_contra hge;exact h0 ((h1 (Fin.rev i)).mpr (by omega))
  simp only [ch,Fin.rev_rev,Fin.val_rev] at h2;have:=(α i).isLt;omega
def ct {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b)))
    (i:Fin (2*(a+b))) : Fin (2*(a+b)) :=
  if h1 : i.val < a then
    ⟨(α ⟨i.val,h1⟩).val,by have:=(α ⟨i.val,h1⟩).isLt;omega⟩
  else if h2 : i.val < a+2*b then
    ⟨a+(C ⟨i.val - a,by omega⟩).val,by have:=(C ⟨i.val - a,by omega⟩).isLt;omega⟩
  else
    ⟨a+2*b+(be α ⟨i.val - (a+2*b),by omega⟩).val,
      by have:=(be α ⟨i.val - (a+2*b),by omega⟩).isLt;omega⟩
lemma ed {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b)))
    (i:Fin (2*(a+b))) :
    (ct α C i).val =
      (al α (al C (be α)) ⟨i.val,by omega⟩).val:=by
  unfold ct
  by_cases h1:i.val < a
  · rw [dif_pos h1,ag α _ ⟨i.val,by omega⟩ h1]
  · rw [dif_neg h1,aq α _ ⟨i.val,by omega⟩ (by dsimp;omega)]
    by_cases h2:i.val < a+2*b
    · rw [dif_pos h2,ag C (be α) _ (by dsimp;omega)]
    · rw [dif_neg h2,aq C (be α) _ (by dsimp;omega)]
      dsimp only
      have h0:(⟨i.val - a - 2*b,by omega⟩ : Fin a)=⟨i.val - (a+2*b),by omega⟩ :=
        fe (by dsimp;omega)
      rw [h0];omega
lemma i3 {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b))) :
    FI (ct α C):=fun i₁ i₂ h=>by
  have hv:=congrArg Fin.val h;rw [ed,ed] at hv;have h0:=(al α (al C (be α))).injective (fe hv);exact fe (Fin.mk.inj h0)
noncomputable def b4 {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b))) :
    Pm (Fin (2*(a+b))) :=
  Equiv.ofBijective (ct α C) (Finite.injective_iff_bijective.mp (i3 α C))
lemma aw {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b)))
    (i:Fin (2*(a+b))) (hi:i.val < a) :
    (b4 α C i).val=(α ⟨i.val,hi⟩).val:=by
  change (ct α C i).val = _;unfold ct;rw [dif_pos hi]
lemma b8 {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b)))
    (i:Fin (2*(a+b))) (h1:a ≤ i.val) (h2:i.val < a+2*b) :
    (b4 α C i).val=a+(C ⟨i.val - a,by omega⟩).val:=by
  change (ct α C i).val = _;unfold ct;rw [dif_neg (by omega),dif_pos h2]
lemma cp {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b)))
    (i:Fin (2*(a+b))) (hi:a+2*b ≤ i.val) :
    (b4 α C i).val=a+2*b+(be α ⟨i.val - (a+2*b),by omega⟩).val:=by
  change (ct α C i).val = _;unfold ct;rw [dif_neg (by omega),dif_neg (by omega)]
lemma it {a b : ℕ} {α:Pm (Fin a)} {C:Pm (Fin (2*b))}
    (hα:Avoids2413 α) (hC:Avoids2413 C) : Avoids2413 (b4 α C):=by
  have h4:Avoids2413 (al α (al C (be α))) :=
    ei hα (ei hC (e6 hα))
  rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩
  have h0:∀ x : Fin (2*(a+b)),(b4 α C x).val =
      (al α (al C (be α)) ⟨x.val,by omega⟩).val:=ed α C
  have h1:(b4 α C r).val < (b4 α C p).val:=hrp;have h2:(b4 α C p).val < (b4 α C s).val:=hps;have h3:(b4 α C s).val < (b4 α C q).val:=hsq;rw [h0 r,h0 p] at h1;rw [h0 p,h0 s] at h2;rw [h0 s,h0 q] at h3
  exact h4 ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,⟨r.val,by omega⟩,⟨s.val,by omega⟩,
    hpq,hqr,hrs,h1,h2,h3⟩
lemma ic {a b : ℕ} (α:Pm (Fin a)) {C:Pm (Fin (2*b))}
    (hC:RCInvariant C) : RCInvariant (b4 α C):=by
  intro i;apply fe;rw [Fin.val_rev];by_cases h1:i.val < a
  · have h4:a+2*b ≤ (Fin.rev i).val:=by simp only [Fin.val_rev];omega
    rw [aw α C i h1,cp α C (Fin.rev i) h4];simp only [ch,Fin.val_rev]
    have h3:(⟨2*(a+b) - (i.val+1) - (a+2*b),by omega⟩ : Fin a).rev=⟨i.val,h1⟩:=by
      apply fe;simp only [Fin.val_rev];omega
    rw [h3];have:=(α ⟨i.val,h1⟩).isLt;omega
  · by_cases h2:i.val < a+2*b
    · have h5:a ≤ (Fin.rev i).val:=by simp only [Fin.val_rev];omega
      have h6:(Fin.rev i).val < a+2*b:=by simp only [Fin.val_rev];omega
      rw [b8 α C i (by omega) h2,b8 α C (Fin.rev i) h5 h6]
      have h3:(⟨(Fin.rev i).val - a,by omega⟩ : Fin (2*b))=Fin.rev ⟨i.val - a,by omega⟩:=by
        apply fe;simp only [Fin.val_rev];omega
      rw [h3,hC,Fin.val_rev];have:=(C ⟨i.val - a,by omega⟩).isLt;omega
    · have h0:(Fin.rev i).val < a:=by simp only [Fin.val_rev];omega
      rw [cp α C i (by omega),aw α C (Fin.rev i) h0];simp only [ch,Fin.val_rev]
      have h3:(⟨i.val - (a+2*b),by omega⟩ : Fin a).rev =
          ⟨2*(a+b) - (i.val+1),by simp only [Fin.val_rev] at h0;omega⟩:=by
        apply fe;simp only [Fin.val_rev];omega
      rw [h3];have:=(α ⟨2*(a+b) - (i.val+1),by simp only [Fin.val_rev] at h0;omega⟩).isLt;omega
lemma jc {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b))) :
    a3 (b4 α C)+1=ad α+a3 C:=by
  have hk:∀ g ≤ a,an (b4 α C) g ↔ an α g:=by
    intro g hg;constructor
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      have h0:p.val < a:=by
        by_contra ha;by_cases h2:p.val < a+2*b
        · rw [b8 α C p (by omega) h2] at hp;omega
        · rw [cp α C p (by omega)] at hp;omega
      have h3:r.val < a:=by
        by_contra ha;have h1:(b4 α C r).val < (b4 α C p).val:=hrp;by_cases h2:r.val < a+2*b
        · rw [b8 α C r (by omega) h2] at h1;omega
        · rw [cp α C r (by omega)] at h1;omega
      have h4:q.val < a:=by have : q.val < r.val:=hqr;omega
      have h1:(b4 α C r).val < (b4 α C p).val:=hrp;rw [aw α C r h3,aw α C p h0] at h1;rw [aw α C p h0] at hp;rw [aw α C q h4] at hq;exact ⟨⟨p.val,h0⟩,⟨q.val,h4⟩,⟨r.val,h3⟩,hpq,hqr,h1,hp,hq⟩
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      refine ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,⟨r.val,by omega⟩,hpq,hqr,?_,?_,?_⟩
      · show (b4 α C ⟨r.val,by omega⟩).val < (b4 α C ⟨p.val,by omega⟩).val
        rw [aw α C _ r.isLt,aw α C _ p.isLt];exact hrp
      · rw [aw α C _ p.isLt];exact hp
      · rw [aw α C _ q.isLt];exact hq
  have hm:∀ h ≤ b,an (b4 α C) (a+h) ↔ an C h:=by
    intro h hh;constructor
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      have h4:q.val < a+2*b:=by
        by_contra ha;have h5:a+2*b ≤ r.val:=by have : q.val < r.val:=hqr;omega
        have h1:(b4 α C r).val < (b4 α C p).val:=hrp;rw [cp α C r h5] at h1;omega
      have h5:a ≤ r.val:=by
        by_contra hlt;have h6:q.val < a:=by have : q.val < r.val:=hqr;omega
        rw [aw α C q h6] at hq;have:=(α ⟨q.val,h6⟩).isLt;omega
      have h3:r.val < a+2*b:=by
        by_contra ha;have h1:(b4 α C r).val < (b4 α C p).val:=hrp;rw [cp α C r (by omega)] at h1;omega
      have hb:a ≤ p.val:=by
        by_contra hlt;rw [aw α C p (by omega)] at hp;have h1:(b4 α C r).val < (b4 α C p).val:=hrp;rw [b8 α C r h5 h3,aw α C p (by omega)] at h1;have:=(α ⟨p.val,by omega⟩).isLt;omega
      have h0:p.val < a+2*b:=by have : p.val < q.val:=hpq;omega
      have hj:a ≤ q.val:=by have : p.val < q.val:=hpq;omega
      have h1:(b4 α C r).val < (b4 α C p).val:=hrp;rw [b8 α C r h5 h3,b8 α C p hb h0] at h1;rw [b8 α C p hb h0] at hp;rw [b8 α C q hj h4] at hq
      refine ⟨⟨p.val - a,by omega⟩,⟨q.val - a,by omega⟩,⟨r.val - a,by omega⟩,
        by show p.val - a < q.val - a;have : p.val < q.val:=hpq;omega,
        by show q.val - a < r.val - a;have : q.val < r.val:=hqr;omega,
        by show (C _).val < (C _).val;omega,by omega,by omega⟩
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      refine ⟨⟨a+p.val,by omega⟩,⟨a+q.val,by omega⟩,⟨a+r.val,by omega⟩,
        by show a+p.val < a+q.val;have : p.val < q.val:=hpq;omega,
        by show a+q.val < a+r.val;have : q.val < r.val:=hqr;omega,?_,?_,?_⟩
      · show (b4 α C ⟨a+r.val,by omega⟩).val < (b4 α C ⟨a+p.val,by omega⟩).val
        rw [b8 α C _ (by dsimp;omega) (by dsimp;omega),
            b8 α C _ (by dsimp;omega) (by dsimp;omega)]
        have hn:(⟨a+r.val - a,by omega⟩ : Fin (2*b))=r:=fe (by dsimp;omega);have he:(⟨a+p.val - a,by omega⟩ : Fin (2*b))=p:=fe (by dsimp;omega);rw [hn,he];have : (C r).val < (C p).val:=hrp;omega
      · rw [b8 α C _ (by dsimp;omega) (by dsimp;omega)]
        have he:(⟨a+p.val - a,by omega⟩ : Fin (2*b))=p:=fe (by dsimp;omega);rw [he];omega
      · rw [b8 α C _ (by dsimp;omega) (by dsimp;omega)]
        have hs:(⟨a+q.val - a,by omega⟩ : Fin (2*b))=q:=fe (by dsimp;omega);rw [hs];omega
  have hf:ba (b4 α C)=ap α ∪ (ba C).image (fun h=>a+h):=by
    ext g;simp only [ba,ap,mem_union,mf,mr,mem_image];constructor
    · rintro ⟨hg,hnc⟩
      by_cases ht:g ≤ a
      · exact Or.inl ⟨by omega,fun hc=>hnc ((hk g ht).mpr hc)⟩
      · refine Or.inr ⟨g - a,⟨by omega,fun hc=>hnc ?_⟩,by omega⟩
        have ha:a+(g - a)=g:=by omega
        rw [← ha];exact (hm (g - a) (by omega)).mpr hc
    · rintro (⟨hg,hnc⟩ | ⟨h,⟨hh,hnc⟩,rfl⟩)
      · exact ⟨by omega,fun hc=>hnc ((hk g (by omega)).mp hc)⟩
      · exact ⟨by omega,fun hc=>hnc ((hm h (by omega)).mp hc)⟩
  have hi:ap α ∩ (ba C).image (fun h=>a+h)={a}:=by
    ext g;simp only [mem_inter,mem_image,mem_singleton];constructor
    · rintro ⟨hg1,h,_,rfl⟩
      simp only [ap,mf,mr] at hg1;omega
    · rintro rfl
      exact ⟨g0 α,0,f5 C,by omega⟩
  have hd:=card_union_add_card_inter (ap α) ((ba C).image (fun h=>a+h));rw [← hf,hi,card_singleton,card_image_of_injective _ (fun _ _ h=>by omega)] at hd;exact hd
lemma ly : Cy*ez=Cy ^ 2+dk*ez+Cy*ci:=by
  refine PowerSeries.ext fun n => ?_
  by_cases hn:n=0
  · subst hn
    simp only [Cy,dk,ci,map_add,cz,map_mul,
      map_pow,constantCoeff_C,constantCoeff_mk,↓reduceIte,zero_mul,
      mul_zero,add_zero]
    rw [← cz,io];ring
  · have hL:coeff n (Cy*ez) =
        ∑ σ ∈ cw n,PX ^ (a3 σ+1):=by
      simp only [Cy,coeff_C_mul,ez,coeff_mk,mul_sum];refine cg rfl fun σ _ => by ring
    have hA:coeff n (Cy ^ 2)=0:=by
      rw [sq];simp only [Cy,coeff_C_mul,coeff_C,if_neg hn,mul_zero]
    have hC:coeff n (Cy*ci) =
        ∑ σ ∈ cb n,PX ^ (a3 σ+1):=by
      simp only [Cy,coeff_C_mul,ci,coeff_mk,if_neg hn,mul_sum];refine cg rfl fun σ _ => by ring
    rw [map_add,map_add,hA,zero_add,hL,hC];rw [← sum_filter_add_sum_filter_not (cw n) cu,add_comm]
    change _ + ∑ σ ∈ cb n,PX ^ (a3 σ+1) =
        _ + ∑ σ ∈ cb n,PX ^ (a3 σ+1)
    congr 1;rw [coeff_mul]
    have hR :
        ∑ p ∈ AD n,
          coeff p.1 dk*coeff p.2 ez =
        ∑ p ∈ (AD n).filter (fun p=>1 ≤ p.1),
          ∑ x ∈ (f3 p.1) ×ˢ (cw p.2),
            PX ^ (ad x.1+a3 x.2):=by
      rw [← sum_filter_add_sum_filter_not (AD n) (fun p=>1 ≤ p.1)]
      have hr:∑ p ∈ (AD n).filter (fun p=>¬ 1 ≤ p.1),
          coeff p.1 dk*coeff p.2 ez=0:=by
        refine sz fun p hp => ?_
        simp only [mf] at hp;have hq:p.1=0:=by omega
        simp [hq,dk]
      rw [hr,add_zero];refine cg rfl fun p hp => ?_
      simp only [mf] at hp;have hq:p.1 ≠ 0:=by omega
      simp only [dk,ez,coeff_mk,if_neg hq];rw [sum_product,sum_mul];refine cg rfl fun α _ => ?_
      rw [mul_sum];exact cg rfl fun C _ => (pow_add _ _ _).symm
    rw [hR,sum_sigma']
    symm
    refine sum_bij
      (fun (x:(p : ℕ × ℕ) × (Pm (Fin p.1) × Pm (Fin (2*p.2)))) hx =>
        let hH:x.1.1+x.1.2=n :=
          a5.mp ((mf (p:=fun p : ℕ × ℕ=>1 ≤ p.1)).mp (ms.mp hx).1).1
        i6 (by omega : 2*(x.1.1+x.1.2)=2*n) (b4 x.2.1 x.2.2))
      ?_ ?_ ?_ ?_
    · intro x hx
      simp only [ms,mf,a5,mem_product,
        f3,ab,cw,mu,ta] at hx ⊢
      rcases x with ⟨⟨a,b⟩,⟨α,C⟩⟩;dsimp only at hx ⊢;rcases hx with ⟨⟨ha,ha1⟩,⟨⟨hαAv,_⟩,⟨hd,hc⟩⟩⟩;subst ha;rw [dd];refine ⟨⟨ic α hd,it hαAv hc⟩,?_⟩
      intro hInd;refine hInd a ⟨ha1,by omega,fun i hi => ?_⟩
      rw [aw α C i hi];exact (α ⟨i.val,hi⟩).isLt
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [ms,mf,a5,mem_product,
        f3,ab,cw,mu,ta] at hx₁ hx₂
      rcases x₁ with ⟨⟨a₁,b₁⟩,⟨α₁,C₁⟩⟩;rcases x₂ with ⟨⟨a₂,b₂⟩,⟨α₂,C₂⟩⟩;dsimp only at hx₁ hx₂ heq;rcases hx₁ with ⟨⟨h1,ha1⟩,⟨⟨_,hInd1⟩,_⟩⟩;rcases hx₂ with ⟨⟨h2,ha2⟩,⟨⟨_,hInd2⟩,_⟩⟩
      have hs:a₁=a₂:=by
        by_contra hg;rcases lt_or_gt_of_ne hg with hb | hgt
        · refine hInd2 a₁ ⟨ha1,hb,fun i hi => ?_⟩
          have h5:=congrArg (fun π=>(π ⟨i.val,by omega⟩).val) heq
          rw [cs,cs,aw α₁ C₁ _ (by dsimp;omega),
              aw α₂ C₂ _ (by dsimp;omega)] at h5
          have:=(α₁ ⟨i.val,hi⟩).isLt;have hD:(⟨i.val,by omega⟩ : Fin a₂)=i:=fe rfl;rw [hD] at h5;omega
        · refine hInd1 a₂ ⟨ha2,hgt,fun i hi => ?_⟩
          have h5:=congrArg (fun π=>(π ⟨i.val,by omega⟩).val) heq
          rw [cs,cs,aw α₁ C₁ _ (by dsimp;omega),
              aw α₂ C₂ _ (by dsimp;omega)] at h5
          have:=(α₂ ⟨i.val,hi⟩).isLt;have hE:(⟨i.val,by omega⟩ : Fin a₁)=i:=fe rfl;rw [hE] at h5;omega
      have ht:b₁=b₂:=by omega
      subst hs;subst ht;subst h1;rw [dd,dd] at heq
      have hα_eq : α₁=α₂:=by
        ext i;have h:=congrArg (fun π=>(π ⟨i.val,by omega⟩).val) heq;rw [aw α₁ C₁ _ i.isLt,aw α₂ C₂ _ i.isLt] at h;exact h
      have hu:C₁=C₂:=by
        ext j;have h:=congrArg (fun π=>(π ⟨a₁+j.val,by omega⟩).val) heq
        rw [b8 α₁ C₁ _ (by dsimp;omega) (by dsimp;omega),
            b8 α₂ C₂ _ (by dsimp;omega) (by dsimp;omega)] at h
        have hF:(⟨a₁+j.val - a₁,by omega⟩ : Fin (2*b₁))=j:=fe (by dsimp;omega);rw [hF] at h;omega
      subst hα_eq;subst hu;rfl
    · intro σ hσ
      simp only [cw,mf,mu,ta] at hσ;rcases hσ with ⟨⟨hRC,hAv⟩,hNotInd⟩
      unfold cu at hNotInd;push Not at hNotInd
      let Cuts:=(Icc 1 (2*n - 1)).filter (fun k=>g3 σ k)
      have hg:Cuts.Nonempty:=by
        rcases hNotInd with ⟨k,hk⟩;exact ⟨k,by simp only [Cuts,mf,mem_Icc];exact ⟨⟨hk.1,by have:=hk.2.1;omega⟩,hk⟩⟩
      set a:=Cuts.min' hg;have h6:a ∈ Cuts:=min'_mem Cuts hg;simp only [Cuts,mf,mem_Icc] at h6;rcases h6 with ⟨⟨ha1,ha_lt⟩,⟨_,_,ha_cut⟩⟩;have h4:g3 σ (2*n - a):=e9 hRC ⟨ha1,by omega,ha_cut⟩
      have hz:a ≤ 2*n - a:=by
        refine min'_le Cuts (2*n - a) ?_
        simp only [Cuts,mf,mem_Icc];exact ⟨⟨by omega,by omega⟩,h4⟩
      have hI:a ≤ n:=by omega
      have hh:=dr σ (by omega) ha_cut;have hj:=dr σ (by omega) h4.2.2;set b:=n - a;have ha:a+b=n:=by omega
      let αFwd:Fin a → Fin a:=fun i=>⟨(σ ⟨i.val,by omega⟩).val,ha_cut ⟨i.val,by omega⟩ i.isLt⟩
      have hαInj:FI αFwd:=fun i₁ i₂ h=>by
        have hv:(αFwd i₁).val=(αFwd i₂).val:=congrArg Fin.val h;change (σ ⟨i₁.val,by omega⟩).val=(σ ⟨i₂.val,by omega⟩).val at hv;exact fe (Fin.mk.inj (σ.injective (fe hv)))
      let α:Pm (Fin a):=Equiv.ofBijective αFwd (Finite.injective_iff_bijective.mp hαInj)
      let CFwd:Fin (2*b) → Fin (2*b):=fun j =>
        ⟨(σ ⟨a+j.val,by omega⟩).val - a,by
          have hb:=h4.2.2 ⟨a+j.val,by omega⟩ (by dsimp;omega);have:=j.isLt;omega⟩
      have h0:∀ j : Fin (2*b),a ≤ (σ ⟨a+j.val,by omega⟩).val:=fun j=>by
        by_contra hb;have:=(hh ⟨a+j.val,by omega⟩).mpr (by omega);dsimp at this;omega
      have hw:FI CFwd:=fun j₁ j₂ h=>by
        have hv:(CFwd j₁).val=(CFwd j₂).val:=congrArg Fin.val h;change (σ ⟨a+j₁.val,by omega⟩).val - a=(σ ⟨a+j₂.val,by omega⟩).val - a at hv;have:=h0 j₁;have:=h0 j₂
        have hB:(⟨a+j₁.val,by omega⟩ : Fin (2*n))=⟨a+j₂.val,by omega⟩ :=
          σ.injective (fe (by omega))
        have hJ:=Fin.mk.inj hB;exact fe (by omega)
      let C:Pm (Fin (2*b)):=Equiv.ofBijective CFwd (Finite.injective_iff_bijective.mp hw)
      have hαAv:Avoids2413 α:=by
        rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩
        exact hAv ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,⟨r.val,by omega⟩,⟨s.val,by omega⟩,
          hpq,hqr,hrs,hrp,hps,hsq⟩
      have hαInd:cu α:=by
        intro c ⟨hc1,hc2,hcut⟩
        have hy:c ∈ Cuts:=by
          simp only [Cuts,mf,mem_Icc];exact ⟨⟨hc1,by omega⟩,⟨hc1,by omega,fun i hi=>hcut ⟨i.val,by omega⟩ hi⟩⟩
        have:=min'_le Cuts c hy;omega
      have hc:Avoids2413 C:=by
        rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩;have:=h0 p;have:=h0 q;have:=h0 r;have:=h0 s;have h1:(σ ⟨a+r.val,by omega⟩).val - a < (σ ⟨a+p.val,by omega⟩).val - a:=hrp;have h2:(σ ⟨a+p.val,by omega⟩).val - a < (σ ⟨a+s.val,by omega⟩).val - a:=hps;have h3:(σ ⟨a+s.val,by omega⟩).val - a < (σ ⟨a+q.val,by omega⟩).val - a:=hsq
        exact hAv ⟨⟨a+p.val,by omega⟩,⟨a+q.val,by omega⟩,⟨a+r.val,by omega⟩,⟨a+s.val,by omega⟩,
          by show a+p.val < a+q.val;have : p.val < q.val:=hpq;omega,
          by show a+q.val < a+r.val;have : q.val < r.val:=hqr;omega,
          by show a+r.val < a+s.val;have : r.val < s.val:=hrs;omega,
          by show (σ _).val < (σ _).val;omega,by show (σ _).val < (σ _).val;omega,
          by show (σ _).val < (σ _).val;omega⟩
      have hd:RCInvariant C:=by
        intro j;apply fe;change (σ ⟨a+(Fin.rev j).val,by omega⟩).val - a=(Fin.rev (C j)).val;rw [Fin.val_rev (C j)];change (σ ⟨a+(Fin.rev j).val,by omega⟩).val - a=2*b - (((σ ⟨a+j.val,by omega⟩).val - a)+1)
        have he:(⟨a+(Fin.rev j).val,by omega⟩ : Fin (2*n))=Fin.rev ⟨a+j.val,by omega⟩:=by
          apply fe;simp only [Fin.val_rev];omega
        rw [he,hRC,Fin.val_rev];have:=h0 j;have:=h4.2.2 ⟨a+j.val,by omega⟩ (by dsimp;omega);omega
      refine ⟨⟨(a,b),(α,C)⟩,?_,?_⟩
      · simp only [ms,mf,a5,mem_product,
          f3,ab,cw,mu,ta]
        exact ⟨⟨ha,ha1⟩,⟨⟨hαAv,hαInd⟩,⟨hd,hc⟩⟩⟩
      · ext i
        rw [cs];by_cases h1:i.val < a
        · rw [aw α C ⟨i.val,by omega⟩ h1];rfl
        · by_cases h2:i.val < a+2*b
          · rw [b8 α C ⟨i.val,by omega⟩ (by dsimp;omega) (by dsimp;omega)]
            change a+((σ ⟨a+(i.val - a),by omega⟩).val - a)=(σ i).val;have hf:(⟨a+(i.val - a),by omega⟩ : Fin (2*n))=i:=fe (by dsimp;omega);rw [hf]
            have hG:a ≤ (σ i).val:=by
              by_contra hb;have:=(hh i).mpr (by omega);omega
            omega
          · rw [cp α C ⟨i.val,by omega⟩ (by dsimp;omega)]
            simp only [ch,Fin.val_rev];have hm:(Fin.rev i).val < a:=by simp only [Fin.val_rev];omega
            have he:(⟨i.val - (a+2*b),by omega⟩ : Fin a).rev=⟨(Fin.rev i).val,hm⟩:=by
              apply fe;simp only [Fin.val_rev];omega
            rw [he];change a+2*b+(a - ((σ ⟨(Fin.rev i).val,by omega⟩).val+1))=(σ i).val;have hf:(⟨(Fin.rev i).val,by omega⟩ : Fin (2*n))=Fin.rev i:=fe rfl;rw [hf,hRC,Fin.val_rev]
            have hG:2*n - a ≤ (σ i).val:=by
              by_contra hb;have:=(hj i).mpr (by omega);omega
            have:=(σ i).isLt;omega
    · intro x hx
      simp only [ms,mf,a5] at hx;rcases x with ⟨⟨a,b⟩,⟨α,C⟩⟩;dsimp only at hx ⊢;rcases hx with ⟨⟨ha,_⟩,_⟩;subst ha;rw [dd,jc α C]
lemma iy : Cy*ez=ai*(Cy+ci):=by
  have h1:=m3;have h2:=ly
  have h4:Cy*(Cy*ez - ai*(Cy+ci))=0:=by
    linear_combination -ez*h1+ai*h2
  have h3:Cy ≠ 0:=by
    intro h0;have:=congrArg (coeff 0) h0;simp [Cy] at this
  have h5:Cy*ez - ai*(Cy+ci)=0:=(mul_eq_zero.mp h4).resolve_left h3;linear_combination h5
lemma gu : fa=G1*(1+k9):=by
  have h:=congrArg (bj 1) iy;simp only [map_mul,map_add,f2,im,fd,gw,one_mul] at h;exact h
lemma fc {N:ℕ} (σ:Pm (Fin N)) {h:ℕ} (ha:0 < h) (hb:h < N) :
    cv σ (N - h) ↔ ¬ ∃ p q : Fin N,p < q ∧ (σ p).val < h ∧ h ≤ (σ q).val:=by
  constructor
  · rintro ⟨_,_,hcut⟩ ⟨p,q,hpq,hp,hq⟩
    have h2:=de σ (by omega) hcut;have h5:q.val < N - h:=(h2 q).mpr (by omega);have h6:¬ p.val < N - h:=fun h'=>by have:=hcut p h';omega
    have : p.val < q.val:=hpq;omega
  · intro hno
    push Not at hno
    let k:=N - h;refine ⟨by omega,by omega,fun i hi => ?_⟩
    by_contra hlt;have hσi:(σ i).val < h:=by omega
    have h0:∀ j : Fin N,i.val ≤ j.val → (σ j).val < h:=fun j hj=>by
      rcases eq_or_lt_of_le hj with heq | hlt'
      · have : j=i:=fe heq.symm;subst this;exact hσi
      · exact hno i j hlt' hσi
    have h3:(univ.filter (fun j : Fin N=>h ≤ (σ j).val)).card=k:=by
      have : (univ.filter (fun j : Fin N=>h ≤ (σ j).val)).card=(Ico h N).card:=by
        refine card_bij (fun j _ => (σ j).val) ?_ ?_ ?_
        · intro j hj;simp only [mf,mu,ta] at hj
          exact mem_Ico.mpr ⟨hj,(σ j).isLt⟩
        · intro _ _ _ _ heq;exact σ.injective (fe heq)
        · intro m hm;rw [mem_Ico] at hm
          exact ⟨σ.symm ⟨m,hm.2⟩,
            (by simp only [mf,mu,ta,Equiv.apply_symm_apply];exact hm.1),
            by simp⟩
      rw [this,Nat.card_Ico]
    have h1:univ.filter (fun j : Fin N=>h ≤ (σ j).val) ⊆
        univ.filter (fun j : Fin N=>j.val < i.val):=by
      intro j hj;simp only [mf,mu,ta] at hj ⊢;by_contra hge;have:=h0 j (by omega);omega
    have h4:(univ.filter (fun j : Fin N=>j.val < i.val)).card=i.val:=by
      have : (univ.filter (fun j : Fin N=>j.val < i.val)).card=(range i.val).card:=by
        refine card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj;simp only [mf,mu,ta] at hj
          exact mr.mpr hj
        · intro _ _ _ _ heq;exact fe heq
        · intro m hm;rw [mr] at hm
          exact ⟨⟨m,by omega⟩,by simp only [mf,mu,ta];exact hm,rfl⟩
      rw [this,card_range]
    have:=card_le_card h1;omega
noncomputable def ej {b:ℕ} (C:Pm (Fin (2*b))) : ℕ :=
  ((Icc 1 b).filter (fun h=>cv C h)).card
lemma m7 (C:Pm (Fin (2*0))) : ej C=0:=by
  simp [ej]
lemma jl {b:ℕ} {C:Pm (Fin (2*b))} (h0:b3 C) :
    ej C=0:=by
  unfold ej
  have : (Icc 1 b).filter (fun h=>cv C h)=∅:=by
    ext h;simp only [mf,notMem_empty,iff_false,not_and];intro _;exact h0 h
  rw [this];simp
def cr {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b)))
    (i:Fin (2*(a+b))) : Fin (2*(a+b)) :=
  if h1 : i.val < a then
    ⟨a+2*b+(α ⟨i.val,h1⟩).val,by have:=(α ⟨i.val,h1⟩).isLt;omega⟩
  else if h2 : i.val < a+2*b then
    ⟨a+(C ⟨i.val - a,by omega⟩).val,by have:=(C ⟨i.val - a,by omega⟩).isLt;omega⟩
  else
    ⟨(be α ⟨i.val - (a+2*b),by omega⟩).val,
      by have:=(be α ⟨i.val - (a+2*b),by omega⟩).isLt;omega⟩
lemma eh {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b)))
    (i:Fin (2*(a+b))) :
    (cr α C i).val =
      (az α (az C (be α)) ⟨i.val,by omega⟩).val:=by
  unfold cr
  by_cases h1:i.val < a
  · rw [dif_pos h1,b5 α _ ⟨i.val,by omega⟩ h1];dsimp;omega
  · rw [dif_neg h1,b0 α _ ⟨i.val,by omega⟩ (by dsimp;omega)]
    by_cases h2:i.val < a+2*b
    · rw [dif_pos h2,b5 C (be α) _ (by dsimp;omega)]
    · rw [dif_neg h2,b0 C (be α) _ (by dsimp;omega)]
      dsimp only
      have h0:(⟨i.val - a - 2*b,by omega⟩ : Fin a)=⟨i.val - (a+2*b),by omega⟩ :=
        fe (by dsimp;omega)
      rw [h0]
lemma i9 {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b))) :
    FI (cr α C):=fun i₁ i₂ h=>by
  have hv:=congrArg Fin.val h;rw [eh,eh] at hv;exact fe (Fin.mk.inj ((az α (az C (be α))).injective (fe hv)))
noncomputable def bm {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b))) :
    Pm (Fin (2*(a+b))) :=
  Equiv.ofBijective (cr α C) (Finite.injective_iff_bijective.mp (i9 α C))
lemma bh {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b)))
    (i:Fin (2*(a+b))) (hi:i.val < a) :
    (bm α C i).val=a+2*b+(α ⟨i.val,hi⟩).val:=by
  change (cr α C i).val = _;unfold cr;rw [dif_pos hi]
lemma bn {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b)))
    (i:Fin (2*(a+b))) (h1:a ≤ i.val) (h2:i.val < a+2*b) :
    (bm α C i).val=a+(C ⟨i.val - a,by omega⟩).val:=by
  change (cr α C i).val = _;unfold cr;rw [dif_neg (by omega),dif_pos h2]
lemma bu {a b : ℕ} (α:Pm (Fin a)) (C:Pm (Fin (2*b)))
    (i:Fin (2*(a+b))) (hi:a+2*b ≤ i.val) :
    (bm α C i).val=(be α ⟨i.val - (a+2*b),by omega⟩).val:=by
  change (cr α C i).val = _;unfold cr;rw [dif_neg (by omega),dif_neg (by omega)]
lemma iq {a b : ℕ} {α:Pm (Fin a)} {C:Pm (Fin (2*b))}
    (hα:Avoids2413 α) (hC:Avoids2413 C) : Avoids2413 (bm α C):=by
  have h4:Avoids2413 (az α (az C (be α))) :=
    fb hα (fb hC (e6 hα))
  rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩
  have h0:∀ x : Fin (2*(a+b)),(bm α C x).val =
      (az α (az C (be α)) ⟨x.val,by omega⟩).val:=eh α C
  have h1:(bm α C r).val < (bm α C p).val:=hrp;have h2:(bm α C p).val < (bm α C s).val:=hps;have h3:(bm α C s).val < (bm α C q).val:=hsq;rw [h0 r,h0 p] at h1;rw [h0 p,h0 s] at h2;rw [h0 s,h0 q] at h3
  exact h4 ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,⟨r.val,by omega⟩,⟨s.val,by omega⟩,
    hpq,hqr,hrs,h1,h2,h3⟩
lemma ie {a b : ℕ} (α:Pm (Fin a)) {C:Pm (Fin (2*b))}
    (hC:RCInvariant C) : RCInvariant (bm α C):=by
  intro i;apply fe;rw [Fin.val_rev];by_cases h1:i.val < a
  · have h4:a+2*b ≤ (Fin.rev i).val:=by simp only [Fin.val_rev];omega
    rw [bh α C i h1,bu α C (Fin.rev i) h4];simp only [ch,Fin.val_rev]
    have h3:(⟨2*(a+b) - (i.val+1) - (a+2*b),by omega⟩ : Fin a).rev=⟨i.val,h1⟩:=by
      apply fe;simp only [Fin.val_rev];omega
    rw [h3];have:=(α ⟨i.val,h1⟩).isLt;omega
  · by_cases h2:i.val < a+2*b
    · have h5:a ≤ (Fin.rev i).val:=by simp only [Fin.val_rev];omega
      have h6:(Fin.rev i).val < a+2*b:=by simp only [Fin.val_rev];omega
      rw [bn α C i (by omega) h2,bn α C (Fin.rev i) h5 h6]
      have h3:(⟨(Fin.rev i).val - a,by omega⟩ : Fin (2*b))=Fin.rev ⟨i.val - a,by omega⟩:=by
        apply fe;simp only [Fin.val_rev];omega
      rw [h3,hC,Fin.val_rev];have:=(C ⟨i.val - a,by omega⟩).isLt;omega
    · have h0:(Fin.rev i).val < a:=by simp only [Fin.val_rev];omega
      rw [bu α C i (by omega),bh α C (Fin.rev i) h0];simp only [ch,Fin.val_rev]
      have h3:(⟨i.val - (a+2*b),by omega⟩ : Fin a).rev =
          ⟨2*(a+b) - (i.val+1),by simp only [Fin.val_rev] at h0;omega⟩:=by
        apply fe;simp only [Fin.val_rev];omega
      rw [h3];have:=(α ⟨2*(a+b) - (i.val+1),by simp only [Fin.val_rev] at h0;omega⟩).isLt;omega
lemma jf {a b : ℕ} (ha:1 ≤ a) (α:Pm (Fin a))
    {C:Pm (Fin (2*b))} (h6:RCInvariant C) :
    a3 (bm α C)=ad (be α)+ej C:=by
  have hh:∀ g ≤ a,an (bm α C) g ↔ an (be α) g:=by
    intro g hg;constructor
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      have h0:a+2*b ≤ p.val:=by
        by_contra hlt;by_cases h1:p.val < a
        · rw [bh α C p h1] at hp;omega
        · rw [bn α C p (by omega) (by omega)] at hp;omega
      have h2:a+2*b ≤ q.val:=by have : p.val < q.val:=hpq;omega
      have hb:a+2*b ≤ r.val:=by have : q.val < r.val:=hqr;omega
      have h1:(bm α C r).val < (bm α C p).val:=hrp;rw [bu α C r hb,bu α C p h0] at h1;rw [bu α C p h0] at hp;rw [bu α C q h2] at hq
      exact ⟨⟨p.val - (a+2*b),by omega⟩,⟨q.val - (a+2*b),by omega⟩,⟨r.val - (a+2*b),by omega⟩,
        by show p.val - (a+2*b) < q.val - (a+2*b);have : p.val < q.val:=hpq;omega,
        by show q.val - (a+2*b) < r.val - (a+2*b);have : q.val < r.val:=hqr;omega,
        h1,hp,hq⟩
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      refine ⟨⟨a+2*b+p.val,by omega⟩,⟨a+2*b+q.val,by omega⟩,⟨a+2*b+r.val,by omega⟩,
        by show a+2*b+p.val < a+2*b+q.val;have : p.val < q.val:=hpq;omega,
        by show a+2*b+q.val < a+2*b+r.val;have : q.val < r.val:=hqr;omega,?_,?_,?_⟩
      · show (bm α C ⟨a+2*b+r.val,by omega⟩).val < (bm α C ⟨a+2*b+p.val,by omega⟩).val
        rw [bu α C _ (by dsimp;omega),bu α C _ (by dsimp;omega)];have hm:(⟨a+2*b+r.val - (a+2*b),by omega⟩ : Fin a)=r:=fe (by dsimp;omega);have h3:(⟨a+2*b+p.val - (a+2*b),by omega⟩ : Fin a)=p:=fe (by dsimp;omega);rw [hm,h3];exact hrp
      · rw [bu α C _ (by dsimp;omega)]
        have h3:(⟨a+2*b+p.val - (a+2*b),by omega⟩ : Fin a)=p:=fe (by dsimp;omega);rw [h3];exact hp
      · rw [bu α C _ (by dsimp;omega)]
        have h4:(⟨a+2*b+q.val - (a+2*b),by omega⟩ : Fin a)=q:=fe (by dsimp;omega);rw [h4];exact hq
  have hi:∀ h,1 ≤ h → h ≤ b → (¬ an (bm α C) (a+h) ↔ cv C h):=by
    intro h hh1 hh2
    have hk:cv C h ↔ cv C (2*b - h) :=
      ⟨ea h6,fun h'=>by
        have:=ea h6 h';have hn:2*b - (2*b - h)=h:=by omega
        rwa [hn] at this⟩
    rw [hk,fc C (by omega) (by omega)];refine not_congr ⟨?_,?_⟩
    · rintro ⟨p,q,r,hpq,hqr,_,hp,hq⟩
      have h0:a ≤ p.val:=by
        by_contra hlt;rw [bh α C p (by omega)] at hp;omega
      have hd:q.val < a+2*b:=by
        by_contra hj;rw [bu α C q (by omega)] at hq;have:=(be α ⟨q.val - (a+2*b),by omega⟩).isLt;omega
      have he:p.val < a+2*b:=by have : p.val < q.val:=hpq;omega
      have h2:a ≤ q.val:=by have : p.val < q.val:=hpq;omega
      rw [bn α C p h0 he] at hp;rw [bn α C q h2 hd] at hq
      exact ⟨⟨p.val - a,by omega⟩,⟨q.val - a,by omega⟩,
        by show p.val - a < q.val - a;have : p.val < q.val:=hpq;omega,by omega,by omega⟩
    · rintro ⟨p,q,hpq,hp,hq⟩
      refine ⟨⟨a+p.val,by omega⟩,⟨a+q.val,by omega⟩,⟨a+2*b,by omega⟩,
        by show a+p.val < a+q.val;have : p.val < q.val:=hpq;omega,
        by show a+q.val < a+2*b;have:=q.isLt;omega,?_,?_,?_⟩
      · show (bm α C ⟨a+2*b,by omega⟩).val < (bm α C ⟨a+p.val,by omega⟩).val
        rw [bu α C _ (by dsimp;omega),
            bn α C _ (by dsimp;omega) (by dsimp;omega)]
        have:=(be α ⟨a+2*b - (a+2*b),by omega⟩).isLt;omega
      · rw [bn α C _ (by dsimp;omega) (by dsimp;omega)]
        have h3:(⟨a+p.val - a,by omega⟩ : Fin (2*b))=p:=fe (by dsimp;omega);rw [h3];omega
      · rw [bn α C _ (by dsimp;omega) (by dsimp;omega)]
        have h4:(⟨a+q.val - a,by omega⟩ : Fin (2*b))=q:=fe (by dsimp;omega);rw [h4];omega
  have h5:ba (bm α C) =
      ap (be α) ∪ ((Icc 1 b).filter (fun h=>cv C h)).image (fun h=>a+h):=by
    ext g
    simp only [ba,ap,mem_union,mf,mr,
      mem_image,mem_Icc]
    constructor
    · rintro ⟨hg,hnc⟩
      by_cases hs:g ≤ a
      · exact Or.inl ⟨by omega,fun hc=>hnc ((hh g hs).mpr hc)⟩
      · refine Or.inr ⟨g - a,⟨⟨by omega,by omega⟩,?_⟩,by omega⟩
        rw [← hi (g - a) (by omega) (by omega)];have hj:a+(g - a)=g:=by omega
        rwa [hj]
    · rintro (⟨hg,hnc⟩ | ⟨h,⟨⟨hh1,hh2⟩,hcut⟩,rfl⟩)
      · exact ⟨by omega,fun hc=>hnc ((hh g (by omega)).mp hc)⟩
      · exact ⟨by omega,(hi h hh1 hh2).mpr hcut⟩
  have hf:Disjoint (ap (be α))
      (((Icc 1 b).filter (fun h=>cv C h)).image (fun h=>a+h)):=by
    refine disjoint_left.mpr fun g hg1 hg2 => ?_
    simp only [ap,mf,mr] at hg1;simp only [mem_image,mf,mem_Icc] at hg2;rcases hg2 with ⟨h,⟨⟨hh1,_⟩,_⟩,rfl⟩;omega
  unfold a3 ad ej
  rw [h5,card_union_of_disjoint hf,
      card_image_of_injective _ (fun _ _ h=>by omega)]
lemma kb {a b : ℕ} (ha:1 ≤ a) {α:Pm (Fin a)} (h5:b3 α)
    (C:Pm (Fin (2*b))) :
    ej (bm α C)=1+ej C:=by
  have h4:(Icc 1 (a+b)).filter (fun h=>cv (bm α C) h) =
      insert a (((Icc 1 b).filter (fun h=>cv C h)).image (fun h=>a+h)):=by
    ext h;simp only [mf,mem_Icc,mem_insert,mem_image];constructor
    · rintro ⟨⟨hh1,hh2⟩,⟨_,_,hcut⟩⟩
      by_cases h6:h < a
      · exfalso
        refine h5 h ⟨hh1,h6,fun i hi => ?_⟩
        have h1:=hcut ⟨i.val,by omega⟩ hi;rw [bh α C ⟨i.val,by omega⟩ i.isLt] at h1;have h2:(⟨i.val,i.isLt⟩ : Fin a)=i:=fe rfl;rw [h2] at h1;omega
      · by_cases h3:h=a
        · exact Or.inl h3
        · refine Or.inr ⟨h - a,⟨⟨by omega,by omega⟩,⟨by omega,by omega,fun i hi => ?_⟩⟩,by omega⟩
          have h1:=hcut ⟨a+i.val,by omega⟩ (by dsimp;omega);rw [bn α C ⟨a+i.val,by omega⟩ (by dsimp;omega) (by dsimp;omega)] at h1;have h2:(⟨a+i.val - a,by omega⟩ : Fin (2*b))=i:=fe (by dsimp;omega);rw [h2] at h1;omega
    · rintro (rfl | ⟨h',⟨⟨hh1,hh2⟩,⟨_,_,hcut⟩⟩,rfl⟩)
      · refine ⟨⟨ha,by omega⟩,⟨ha,by omega,fun i hi => ?_⟩⟩
        rw [bh α C i hi];omega
      · refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega,fun i hi => ?_⟩⟩
        by_cases hb:i.val < a
        · rw [bh α C i hb];omega
        · rw [bn α C i (by omega) (by omega)]
          have h1:=hcut ⟨i.val - a,by omega⟩ (by dsimp;omega);omega
  have h0:a ∉ ((Icc 1 b).filter (fun h=>cv C h)).image (fun h=>a+h):=by
    simp only [mem_image,mf,mem_Icc,not_exists,not_and];intro h' hh' h3;omega
  unfold ej
  rw [h4,card_insert_of_notMem h0,
      card_image_of_injective _ (fun _ _ h=>by omega),add_comm]
lemma gc {R:Type*} [AddCommMonoid R] (n:ℕ) (hn:1 ≤ n)
    (w:Pm (Fin (2*n)) → R)
    (f:(p : ℕ × ℕ) × (Pm (Fin p.1) × Pm (Fin (2*p.2))) → R)
    (hf : ∀ x (hx:x ∈ ((AD n).filter (fun p=>1 ≤ p.1)).sigma
        (fun p=>(ax p.1) ×ˢ (cw p.2))),
      f x=w (i6 (by
        have hA:=a5.mp ((mf (p:=fun p : ℕ × ℕ=>1 ≤ p.1)).mp
          (ms.mp hx).1).1
        omega : 2*(x.1.1+x.1.2)=2*n) (bm x.2.1 x.2.2))) :
    ∑ σ ∈ cw n,w σ =
      (∑ σ ∈ f6 n,w σ) +
      ∑ x ∈ ((AD n).filter (fun p=>1 ≤ p.1)).sigma
          (fun p=>(ax p.1) ×ˢ (cw p.2)),f x:=by
  rw [← sum_filter_add_sum_filter_not (cw n) b3];change (∑ σ ∈ f6 n,w σ) + _ = (∑ σ ∈ f6 n,w σ) + _;congr 1
  symm
  refine sum_bij
    (fun (x:(p : ℕ × ℕ) × (Pm (Fin p.1) × Pm (Fin (2*p.2)))) hx =>
      let hA:x.1.1+x.1.2=n :=
        a5.mp ((mf (p:=fun p : ℕ × ℕ=>1 ≤ p.1)).mp (ms.mp hx).1).1
      i6 (by omega : 2*(x.1.1+x.1.2)=2*n) (bm x.2.1 x.2.2))
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [ms,mf,a5,mem_product,
      ax,ab,cw,mu,ta] at hx ⊢
    rcases x with ⟨⟨a,b⟩,⟨α,C⟩⟩;dsimp only at hx ⊢;rcases hx with ⟨⟨hp,ha1⟩,⟨⟨hαAv,_⟩,⟨hd,hc⟩⟩⟩;subst hp;rw [dd];refine ⟨⟨ie α hd,iq hαAv hc⟩,?_⟩
    intro hInd;refine hInd a ⟨ha1,by omega,fun i hi => ?_⟩
    rw [bh α C i hi];omega
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [ms,mf,a5,mem_product,
      ax,ab,cw,mu,ta] at hx₁ hx₂
    rcases x₁ with ⟨⟨a₁,b₁⟩,⟨α₁,C₁⟩⟩;rcases x₂ with ⟨⟨a₂,b₂⟩,⟨α₂,C₂⟩⟩;dsimp only at hx₁ hx₂ heq;rcases hx₁ with ⟨⟨h1,ha1⟩,⟨⟨_,hInd1⟩,_⟩⟩;rcases hx₂ with ⟨⟨h2,ha2⟩,⟨⟨_,hInd2⟩,_⟩⟩
    have hq:a₁=a₂:=by
      by_contra hg;rcases lt_or_gt_of_ne hg with hz | hgt
      · refine hInd2 a₁ ⟨ha1,hz,fun i hi => ?_⟩
        have h6:=congrArg (fun π=>(π ⟨i.val,by omega⟩).val) heq
        rw [cs,cs,bh α₁ C₁ _ (by dsimp;omega),
            bh α₂ C₂ _ (by dsimp;omega)] at h6
        have hB:(⟨i.val,by omega⟩ : Fin a₂)=i:=fe rfl;rw [hB] at h6;omega
      · refine hInd1 a₂ ⟨ha2,hgt,fun i hi => ?_⟩
        have h6:=congrArg (fun π=>(π ⟨i.val,by omega⟩).val) heq
        rw [cs,cs,bh α₁ C₁ _ (by dsimp;omega),
            bh α₂ C₂ _ (by dsimp;omega)] at h6
        have hC:(⟨i.val,by omega⟩ : Fin a₁)=i:=fe rfl;rw [hC] at h6;omega
    have hr:b₁=b₂:=by omega
    subst hq;subst hr;subst h1;rw [dd,dd] at heq
    have hα_eq : α₁=α₂:=by
      ext i;have h:=congrArg (fun π=>(π ⟨i.val,by omega⟩).val) heq;rw [bh α₁ C₁ _ i.isLt,bh α₂ C₂ _ i.isLt] at h;simp only [Fin.eta] at h;omega
    have hs:C₁=C₂:=by
      ext j;have h:=congrArg (fun π=>(π ⟨a₁+j.val,by omega⟩).val) heq
      rw [bn α₁ C₁ _ (by dsimp;omega) (by dsimp;omega),
          bn α₂ C₂ _ (by dsimp;omega) (by dsimp;omega)] at h
      have hD:(⟨a₁+j.val - a₁,by omega⟩ : Fin (2*b₁))=j:=fe (by dsimp;omega);rw [hD] at h;omega
    subst hα_eq;subst hs;rfl
  · intro σ hσ
    simp only [cw,mf,mu,ta] at hσ;rcases hσ with ⟨⟨hRC,hAv⟩,hNotInd⟩
    unfold b3 at hNotInd;push Not at hNotInd
    let SCuts:=(Icc 1 (2*n - 1)).filter (fun k=>cv σ k)
    have hg:SCuts.Nonempty:=by
      rcases hNotInd with ⟨k,hk⟩;exact ⟨k,by simp only [SCuts,mf,mem_Icc];exact ⟨⟨hk.1,by have:=hk.2.1;omega⟩,hk⟩⟩
    set a:=SCuts.min' hg;have ha:a ∈ SCuts:=min'_mem SCuts hg;simp only [SCuts,mf,mem_Icc] at ha;rcases ha with ⟨⟨ha1,ha_lt⟩,⟨_,_,ha_cut⟩⟩;have h5:cv σ (2*n - a):=ea hRC ⟨ha1,by omega,ha_cut⟩
    have hy:a ≤ 2*n - a:=by
      refine min'_le SCuts (2*n - a) ?_
      simp only [SCuts,mf,mem_Icc];exact ⟨⟨by omega,by omega⟩,h5⟩
    have hE:a ≤ n:=by omega
    have ht:=de σ (by omega) ha_cut;have hj:=de σ (by omega) h5.2.2;set b:=n - a;have hp:a+b=n:=by omega
    let αFwd:Fin a → Fin a:=fun i =>
      ⟨(σ ⟨i.val,by omega⟩).val - (a+2*b),by have:=(σ ⟨i.val,by omega⟩).isLt;omega⟩
    have hαInj:FI αFwd:=fun i₁ i₂ h=>by
      have hv:(αFwd i₁).val=(αFwd i₂).val:=congrArg Fin.val h;change (σ ⟨i₁.val,by omega⟩).val - (a+2*b)=(σ ⟨i₂.val,by omega⟩).val - (a+2*b) at hv;have h1:=ha_cut ⟨i₁.val,by omega⟩ i₁.isLt;have h2:=ha_cut ⟨i₂.val,by omega⟩ i₂.isLt;have hb:(⟨i₁.val,by omega⟩ : Fin (2*n))=⟨i₂.val,by omega⟩:=σ.injective (fe (by omega));exact fe (Fin.mk.inj hb)
    let α:Pm (Fin a):=Equiv.ofBijective αFwd (Finite.injective_iff_bijective.mp hαInj)
    have h0:∀ j : Fin (2*b),a ≤ (σ ⟨a+j.val,by omega⟩).val:=fun j=>by
      have:=h5.2.2 ⟨a+j.val,by omega⟩ (by dsimp;omega);omega
    have hh:∀ j : Fin (2*b),(σ ⟨a+j.val,by omega⟩).val < a+2*b:=fun j=>by
      by_contra hge;have:=(ht ⟨a+j.val,by omega⟩).mpr (by omega);dsimp at this;omega
    let CFwd:Fin (2*b) → Fin (2*b):=fun j =>
      ⟨(σ ⟨a+j.val,by omega⟩).val - a,by have:=hh j;have:=j.isLt;omega⟩
    have hu:FI CFwd:=fun j₁ j₂ h=>by
      have hv:(CFwd j₁).val=(CFwd j₂).val:=congrArg Fin.val h;change (σ ⟨a+j₁.val,by omega⟩).val - a=(σ ⟨a+j₂.val,by omega⟩).val - a at hv;have:=h0 j₁;have:=h0 j₂
      have hb:(⟨a+j₁.val,by omega⟩ : Fin (2*n))=⟨a+j₂.val,by omega⟩ :=
        σ.injective (fe (by omega))
      exact fe (by have:=Fin.mk.inj hb;omega)
    let C:Pm (Fin (2*b)):=Equiv.ofBijective CFwd (Finite.injective_iff_bijective.mp hu)
    have hαAv:Avoids2413 α:=by
      rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩;have:=ha_cut ⟨p.val,by omega⟩ p.isLt;have:=ha_cut ⟨q.val,by omega⟩ q.isLt;have:=ha_cut ⟨r.val,by omega⟩ r.isLt;have:=ha_cut ⟨s.val,by omega⟩ s.isLt;have h1:(σ ⟨r.val,by omega⟩).val - (a+2*b) < (σ ⟨p.val,by omega⟩).val - (a+2*b):=hrp;have h2:(σ ⟨p.val,by omega⟩).val - (a+2*b) < (σ ⟨s.val,by omega⟩).val - (a+2*b):=hps;have h3:(σ ⟨s.val,by omega⟩).val - (a+2*b) < (σ ⟨q.val,by omega⟩).val - (a+2*b):=hsq
      exact hAv ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,⟨r.val,by omega⟩,⟨s.val,by omega⟩,
        hpq,hqr,hrs,by show (σ _).val < (σ _).val;omega,
        by show (σ _).val < (σ _).val;omega,by show (σ _).val < (σ _).val;omega⟩
    have hαInd:b3 α:=by
      intro c ⟨hc1,hc2,hcut⟩
      have hw:c ∈ SCuts:=by
        simp only [SCuts,mf,mem_Icc];refine ⟨⟨hc1,by omega⟩,⟨hc1,by omega,fun i hi => ?_⟩⟩
        have h1:=hcut ⟨i.val,by omega⟩ hi;have h2:=ha_cut i (by omega);change a - c ≤ (σ ⟨i.val,by omega⟩).val - (a+2*b) at h1;have h4:(⟨i.val,by omega⟩ : Fin (2*n))=i:=fe rfl;rw [h4] at h1;omega
      have:=min'_le SCuts c hw;omega
    have hc:Avoids2413 C:=by
      rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩;have:=h0 p;have:=h0 q;have:=h0 r;have:=h0 s;have h1:(σ ⟨a+r.val,by omega⟩).val - a < (σ ⟨a+p.val,by omega⟩).val - a:=hrp;have h2:(σ ⟨a+p.val,by omega⟩).val - a < (σ ⟨a+s.val,by omega⟩).val - a:=hps;have h3:(σ ⟨a+s.val,by omega⟩).val - a < (σ ⟨a+q.val,by omega⟩).val - a:=hsq
      exact hAv ⟨⟨a+p.val,by omega⟩,⟨a+q.val,by omega⟩,⟨a+r.val,by omega⟩,⟨a+s.val,by omega⟩,
        by show a+p.val < a+q.val;have : p.val < q.val:=hpq;omega,
        by show a+q.val < a+r.val;have : q.val < r.val:=hqr;omega,
        by show a+r.val < a+s.val;have : r.val < s.val:=hrs;omega,
        by show (σ _).val < (σ _).val;omega,by show (σ _).val < (σ _).val;omega,
        by show (σ _).val < (σ _).val;omega⟩
    have hd:RCInvariant C:=by
      intro j;apply fe;change (σ ⟨a+(Fin.rev j).val,by omega⟩).val - a=(Fin.rev (C j)).val;rw [Fin.val_rev (C j)];change (σ ⟨a+(Fin.rev j).val,by omega⟩).val - a=2*b - (((σ ⟨a+j.val,by omega⟩).val - a)+1)
      have he:(⟨a+(Fin.rev j).val,by omega⟩ : Fin (2*n))=Fin.rev ⟨a+j.val,by omega⟩:=by
        apply fe;simp only [Fin.val_rev];omega
      rw [he,hRC,Fin.val_rev];have:=h0 j;have:=hh j;omega
    refine ⟨⟨(a,b),(α,C)⟩,?_,?_⟩
    · simp only [ms,mf,a5,mem_product,
        ax,ab,cw,mu,ta]
      exact ⟨⟨hp,ha1⟩,⟨⟨hαAv,hαInd⟩,⟨hd,hc⟩⟩⟩
    · ext i
      rw [cs];by_cases h1:i.val < a
      · rw [bh α C ⟨i.val,by omega⟩ h1]
        change a+2*b+((σ ⟨i.val,by omega⟩).val - (a+2*b))=(σ i).val;have h4:(⟨i.val,by omega⟩ : Fin (2*n))=i:=fe rfl;rw [h4];have:=ha_cut i h1;omega
      · by_cases h2:i.val < a+2*b
        · rw [bn α C ⟨i.val,by omega⟩ (by dsimp;omega) (by dsimp;omega)]
          change a+((σ ⟨a+(i.val - a),by omega⟩).val - a)=(σ i).val;have h4:(⟨a+(i.val - a),by omega⟩ : Fin (2*n))=i:=fe (by dsimp;omega);rw [h4];have:=h5.2.2 i (by omega);omega
        · rw [bu α C ⟨i.val,by omega⟩ (by dsimp;omega)]
          simp only [ch,Fin.val_rev];have hm:(Fin.rev i).val < a:=by simp only [Fin.val_rev];omega
          have he:(⟨i.val - (a+2*b),by omega⟩ : Fin a).rev=⟨(Fin.rev i).val,hm⟩:=by
            apply fe;simp only [Fin.val_rev];omega
          rw [he];change a - (((σ ⟨(Fin.rev i).val,by omega⟩).val - (a+2*b))+1)=(σ i).val;have h4:(⟨(Fin.rev i).val,by omega⟩ : Fin (2*n))=Fin.rev i:=fe rfl;rw [h4,hRC,Fin.val_rev]
          have hz:(σ i).val < a:=by
            by_contra hge;have:=(hj i).mpr (by omega);omega
          have:=(σ i).isLt;omega
  · exact hf
noncomputable def d9 : PS (PQ) :=
  PowerSeries.mk fun m=>∑ C ∈ cw m,PX ^ (ej C)
lemma lq : d9=1+a8 fl+Cy*a8 cl*d9:=by
  refine PowerSeries.ext fun n => ?_
  by_cases hn:n=0
  · subst hn
    have h4:cw 0={1}:=by
      ext σ;simp only [cw,mf,mu,ta,mem_singleton];constructor
      · intro _;ext i;exact Fin.elim0 i
      · rintro rfl;exact ⟨fun i=>Fin.elim0 i,fun ⟨p,_⟩=>Fin.elim0 p⟩
    have hL:coeff 0 d9=1:=by
      simp [d9,h4,m7]
    have h3:coeff 0 (a8 fl)=0:=by simp [a8,fl]
    have h5:coeff 0 (a8 cl)=0:=by simp [a8,cl]
    rw [hL,map_add,map_add,cz,map_one,
      ← cz,h3,add_zero,
      cz,map_mul,map_mul,
      ← cz,h5,mul_zero,zero_mul,add_zero]
  · have hL:coeff n d9 =
        ∑ σ ∈ cw n,PX ^ (ej σ):=by simp [d9]
    have h1:coeff n (1:PS (PQ))=0:=by
      rw [coeff_one,if_neg hn]
    have h6:coeff n (a8 fl) =
        ∑ σ ∈ f6 n,PX ^ (ej σ):=by
      simp only [a8,coeff_map,fl,coeff_mk,if_neg hn,map_natCast]
      have : ∀ σ ∈ f6 n,PX ^ (ej σ)=1:=fun σ hσ=>by
        rw [jl (mf.mp hσ).2,pow_zero]
      rw [cg rfl this,sum_const,nsmul_eq_mul,mul_one]
    have hR:coeff n (Cy*a8 cl*d9) =
        ∑ x ∈ ((AD n).filter (fun p=>1 ≤ p.1)).sigma
            (fun p=>(ax p.1) ×ˢ (cw p.2)),
          PX ^ (1+ej x.2.2):=by
      rw [mul_assoc];change coeff n (SC PX*(a8 cl*d9)) = _;rw [coeff_C_mul,coeff_mul,mul_sum];rw [← sum_filter_add_sum_filter_not (AD n) (fun p=>1 ≤ p.1)]
      have h2:∑ p ∈ (AD n).filter (fun p=>¬ 1 ≤ p.1),
          PX*(coeff p.1 (a8 cl)*coeff p.2 d9)=0:=by
        refine sz fun p hp => ?_
        simp only [mf] at hp;have h0:p.1=0:=by omega
        simp [h0,a8,cl]
      rw [h2,add_zero,sum_sigma];refine cg rfl fun p hp => ?_
      simp only [mf] at hp;have h0:p.1 ≠ 0:=by omega
      simp only [a8,cl,d9,coeff_map,coeff_mk,if_neg h0,
        map_natCast]
      rw [sum_product];simp only [sum_const,nsmul_eq_mul,mul_sum];rw [← mul_sum,mul_sum];refine cg rfl fun C _ => by ring
    rw [hL,map_add,map_add,h1,zero_add,h6,hR]
    refine gc n (by omega) (fun σ=>PX ^ (ej σ))
      (fun x=>PX ^ (1+ej x.2.2)) fun x hx => ?_
    simp only [ms,mf,a5,mem_product,ax] at hx;rcases x with ⟨⟨a,b⟩,⟨α,C⟩⟩;dsimp only at hx ⊢;rcases hx with ⟨⟨hab,ha1⟩,⟨⟨_,hInd⟩,_⟩⟩;subst hab;rw [dd,kb ha1 hInd C]
lemma lv : ez=Cy+dc+bb*d9:=by
  refine PowerSeries.ext fun n => ?_
  by_cases hn:n=0
  · subst hn
    have h4:coeff 0 dc=0:=by simp [dc]
    have h5:coeff 0 bb=0:=by simp [bb]
    rw [io,map_add,map_add,h4,add_zero,
      cz,map_mul,← cz,
      h5,zero_mul,add_zero]
    simp [Cy]
  · have hL:coeff n ez=∑ σ ∈ cw n,PX ^ (a3 σ):=by
      simp [ez]
    have h6:coeff n Cy=0:=by simp [Cy,coeff_C,hn]
    have hM:coeff n dc=∑ σ ∈ f6 n,PX ^ (a3 σ):=by
      simp [dc,hn]
    have h0:∀ a : ℕ,∑ α ∈ ax a,PX ^ (ad (be α)) =
        ∑ α ∈ ax a,PX ^ (ad α):=fun a=>by
      refine sum_bij (fun α _ => be α) ?_ ?_ ?_ ?_
      · intro α hα;simp only [ax,ab,mf,mu,ta] at hα ⊢
        exact ⟨e6 hα.1,gk hα.2⟩
      · intro α₁ _ α₂ _ h
        have:=congrArg be h;rwa [fr,fr] at this
      · intro β hβ;simp only [ax,ab,mf,mu,ta] at hβ
        have h3:be β ∈ ax a:=by
          simp only [ax,ab,mf,mu,ta];exact ⟨e6 hβ.1,gk hβ.2⟩
        exact ⟨be β,h3,fr β⟩
      · intro _ _;rfl
    have hR:coeff n (bb*d9) =
        ∑ x ∈ ((AD n).filter (fun p=>1 ≤ p.1)).sigma
            (fun p=>(ax p.1) ×ˢ (cw p.2)),
          PX ^ (ad (be x.2.1)+ej x.2.2):=by
      rw [coeff_mul];rw [← sum_filter_add_sum_filter_not (AD n) (fun p=>1 ≤ p.1)]
      have h2:∑ p ∈ (AD n).filter (fun p=>¬ 1 ≤ p.1),
          coeff p.1 bb*coeff p.2 d9=0:=by
        refine sz fun p hp => ?_
        simp only [mf] at hp;have h1:p.1=0:=by omega
        simp [h1,bb]
      rw [h2,add_zero,sum_sigma];refine cg rfl fun p hp => ?_
      simp only [mf] at hp;have h1:p.1 ≠ 0:=by omega
      simp only [bb,d9,coeff_mk,if_neg h1];rw [← h0 p.1,sum_product,sum_mul];refine cg rfl fun α _ => ?_
      rw [mul_sum];exact cg rfl fun C _ => (pow_add _ _ _).symm
    rw [hL,map_add,map_add,h6,zero_add,hM,hR]
    refine gc n (by omega) (fun σ=>PX ^ (a3 σ))
      (fun x=>PX ^ (ad (be x.2.1)+ej x.2.2)) fun x hx => ?_
    simp only [ms,mf,a5,mem_product,cw,
      mu,ta] at hx
    rcases x with ⟨⟨a,b⟩,⟨α,C⟩⟩;dsimp only at hx ⊢;rcases hx with ⟨⟨hab,ha1⟩,⟨_,⟨hCRC,_⟩⟩⟩;subst hab;rw [dd,jf ha1 α hCRC]
lemma ga : ez=Cy+(ai - Cy)*(1+a8 fl)+dc:=by
  have hS:=lq;have hF:=lv;have hI:=jo
  have h1:(1 - Cy*a8 cl)*(ez - (Cy+(ai - Cy)*(1+a8 fl)+dc))=0:=by
    linear_combination (1 - Cy*a8 cl)*hF+bb*hS+(1+a8 fl)*hI
  have h3:(1 - Cy*a8 cl : PS (PQ)) ≠ 0:=by
    intro h0;have h:=congrArg (coeff 0) h0
    rw [map_sub,map_zero,coeff_one,if_pos rfl,
      cz,map_mul,
      ← cz,a8,coeff_map] at h
    have h4:coeff 0 cl=0:=by simp [cl]
    rw [h4,map_zero,mul_zero,sub_zero] at h;exact one_ne_zero h
  have h2:=(mul_eq_zero.mp h1).resolve_left h3;linear_combination h2
lemma jv : k9=fl:=by
  have h1:=gu;have h2:=congrArg (bj 1) ga
  simp only [map_add,map_sub,map_mul,map_one,f2,e5,
    im,fd,gz] at h2
  have h4:G1*(k9 - fl)=0:=by linear_combination -h1+h2
  have h3:G1 ≠ 0:=by
    intro h0;have:=congrArg (coeff 0) h0;simp [G1,c2] at this
  have h5:=(mul_eq_zero.mp h4).resolve_left h3;linear_combination h5
lemma ko : Cy*dc=ai*ci - Cy*(ai - Cy)*a8 fl:=by
  have h0:=iy;have h1:=ga;linear_combination h0 - Cy*h1
lemma l6 : cb 0={1}:=by
  ext σ;simp only [cb,cw,mf,mu,ta,mem_singleton];constructor
  · intro _;ext i;exact Fin.elim0 i
  · rintro rfl
    refine ⟨⟨fun i=>Fin.elim0 i,fun ⟨p,_⟩=>Fin.elim0 p⟩,fun k hk=>by have:=hk.1;have:=hk.2.1;omega⟩
lemma c6 {N:ℕ} (hN:2 ≤ N)
    {σ:Pm (Fin N)} (hm:Avoids2413 σ) :
    b3 σ ↔ (σ.symm ⟨0,by omega⟩).val < (σ.symm ⟨N - 1,by omega⟩).val:=by
  set p0:=σ.symm ⟨0,by omega⟩;set pM:=σ.symm ⟨N - 1,by omega⟩;have hσ0:(σ p0).val=0:=by simp [p0]
  have hσM:(σ pM).val=N - 1:=by simp [pM]
  constructor
  · intro hInd
    by_contra hge
    have hg:pM.val < p0.val:=by
      have hh:pM ≠ p0:=fun h=>by
        have:=congrArg (fun x=>(σ x).val) h;rw [hσM,hσ0] at this;omega
      have : pM.val ≠ p0.val:=fun h=>hh (fe h);omega
    let S:=(univ.filter (fun i : Fin N=>i.val ≤ pM.val)).image (fun i=>(σ i).val);have ha:S.Nonempty:=⟨(σ pM).val,mem_image.mpr ⟨pM,by simp,rfl⟩⟩;set h1:=S.min' ha;have h2:h1 ∈ S:=min'_mem S ha;rcases mem_image.mp h2 with ⟨pm,hpm_le,hσpm⟩;simp only [mf,mu,ta] at hpm_le
    have h3:0 < h1:=by
      by_contra h0;have he:pm=p0:=σ.injective (fe (by rw [hσpm,hσ0];omega));rw [he] at hpm_le;omega
    have h4:∀ i : Fin N,i.val ≤ pM.val → h1 ≤ (σ i).val:=fun i hi =>
      min'_le S (σ i).val (mem_image.mpr ⟨i,by simp only [mf,mu,ta];exact hi,rfl⟩)
    have h6:¬ ∃ r s : Fin N,r < s ∧ (σ r).val < h1 ∧ h1 ≤ (σ s).val:=by
      rintro ⟨r,s,hrs,hr,hs⟩;have hc:pM.val < r.val:=by by_contra hle;have:=h4 r (by omega);omega
      have hn:(σ s).val ≠ h1:=fun h=>by
        have h5:s=pm:=σ.injective (fe (by rw [h,hσpm]));have : r.val < s.val:=hrs;rw [h5] at this;omega
      have hb:pm.val < pM.val:=by
        by_contra hge';have hd:pm=pM:=fe (by omega);rw [hd,hσM] at hσpm;have:=(σ s).isLt;omega
      have hp:(σ s).val < N - 1:=by
        by_contra hge';have h5:s=pM:=σ.injective (fe (by have:=(σ s).isLt;rw [hσM];omega));have : r.val < s.val:=hrs;rw [h5] at this;omega
      exact hm ⟨pm,pM,r,s,hb,hc,hrs,
        by show (σ r).val < (σ pm).val;omega,
        by show (σ pm).val < (σ s).val;omega,
        by show (σ s).val < (σ pM).val;omega⟩
    exact hInd (N - h1) ((fc σ h3 (by have:=(σ pm).isLt;omega)).mpr h6)
  · intro hg k ⟨hk1,hk2,hcut⟩
    have hj:=de σ (by omega) hcut;by_cases hk:p0.val < k
    · have:=hcut p0 hk;omega
    · have hf:¬ pM.val < k:=by omega
      have:=mt (hj pM).mpr hf;omega
lemma gm {n:ℕ} (hn:1 ≤ n) {σ:Pm (Fin (2*n))}
    (h0:RCInvariant σ) (h1:Avoids2413 σ) :
    b3 σ ↔ (σ.symm ⟨0,by omega⟩).val < n:=by
  rw [c6 (by omega) h1]
  have hM:σ.symm ⟨2*n - 1,by omega⟩=Fin.rev (σ.symm ⟨0,by omega⟩):=by
    apply σ.injective;rw [Equiv.apply_symm_apply,h0,Equiv.apply_symm_apply];apply fe;simp [Fin.val_rev]
  rw [hM,Fin.val_rev];omega
lemma bt {a:ℕ} (ha:1 ≤ a) {π:Pm (Fin (a+1))}
    (h1:Avoids2413 π) (h0:b3 π) :
    (π.symm ⟨0,by omega⟩).val < (π.symm ⟨a,by omega⟩).val :=
  (c6 (by omega) h1).mp h0
noncomputable def cx {m:ℕ} (C:Pm (Fin (2*m))) : Finset ℕ :=
  (ba C).erase 0
lemma et {m:ℕ} (C:Pm (Fin (2*m))) :
    (cx C).card=a3 C - 1 :=
  card_erase_of_mem (f5 C)
noncomputable def af {m:ℕ} (C:Pm (Fin (2*m))) : Fin (a3 C - 1) → ℕ :=
  fun r=>(cx C).orderEmbOfFin (et C) r
lemma bl {m:ℕ} (C:Pm (Fin (2*m))) : StrictMono (af C) :=
  ((cx C).orderEmbOfFin (et C)).strictMono
lemma ml {m:ℕ} (C:Pm (Fin (2*m))) (r:Fin (a3 C - 1)) :
    af C r ∈ cx C :=
  orderEmbOfFin_mem (cx C) (et C) r
lemma ar {m:ℕ} (C:Pm (Fin (2*m))) (r:Fin (a3 C - 1)) :
    1 ≤ af C r ∧ af C r ≤ m ∧ ¬ an C (af C r):=by
  have hm:=ml C r;simp only [cx,ba,mem_erase,mf,mr] at hm;exact ⟨by omega,by omega,hm.2.2⟩
lemma g9 {m:ℕ} (C:Pm (Fin (2*m))) {g:ℕ}
    (hg:g ∈ cx C) : ∃ r : Fin (a3 C - 1),af C r=g:=by
  have h0:g ∈ Set.range ((cx C).orderEmbOfFin (et C)):=by
    rw [range_orderEmbOfFin];exact hg
  exact h0
noncomputable def c7 {m:ℕ} (C:Pm (Fin (2*m)))
    (k:Fin (a3 C - 1) → ℕ) (v:ℕ) : ℕ :=
  (∑ r : Fin (a3 C - 1),if af C r ≤ v then k r else 0) +
  (∑ r : Fin (a3 C - 1),if 2*m - af C r ≤ v then k r else 0)
lemma d8 {m:ℕ} (C:Pm (Fin (2*m))) (k:Fin (a3 C - 1) → ℕ)
    {u v : ℕ} (h0:u ≤ v) : c7 C k u ≤ c7 C k v:=by
  unfold c7
  refine Nat.add_le_add ?_ ?_ <;>
    exact sum_le_sum fun r _ => by split_ifs <;> omega
lemma kj {m:ℕ} (C:Pm (Fin (2*m))) (k:Fin (a3 C - 1) → ℕ) :
    c7 C k 0=0:=by
  unfold c7
  have h1:∀ r : Fin (a3 C - 1),¬ af C r ≤ 0:=fun r=>by have:=(ar C r).1;omega
  have h2:∀ r : Fin (a3 C - 1),¬ 2*m - af C r ≤ 0:=fun r=>by
    have:=(ar C r).1;have:=(ar C r).2.1;omega
  simp [h1,h2]
lemma lf {m:ℕ} (C:Pm (Fin (2*m))) (k:Fin (a3 C - 1) → ℕ) (v:ℕ) :
    c7 C k v ≤ 2*∑ r : Fin (a3 C - 1),k r:=by
  unfold c7
  have h1:(∑ r : Fin (a3 C - 1),if af C r ≤ v then k r else 0) ≤ ∑ r,k r :=
    sum_le_sum fun r _ => by split_ifs <;> omega
  have h2:(∑ r : Fin (a3 C - 1),if 2*m - af C r ≤ v then k r else 0) ≤ ∑ r,k r :=
    sum_le_sum fun r _ => by split_ifs <;> omega
  omega
lemma kv {m:ℕ} (C:Pm (Fin (2*m))) (k:Fin (a3 C - 1) → ℕ)
    {v:ℕ} (hv:v < 2*m) :
    c7 C k v+c7 C k (2*m - 1 - v)=2*∑ r : Fin (a3 C - 1),k r:=by
  unfold c7
  have hA:(∑ r : Fin (a3 C - 1),if af C r ≤ v then k r else 0) +
      (∑ r : Fin (a3 C - 1),if 2*m - af C r ≤ 2*m - 1 - v then k r else 0) =
      ∑ r : Fin (a3 C - 1),k r:=by
    rw [← sum_add_distrib];refine cg rfl fun r _ => ?_
    have:=(ar C r).1;have:=(ar C r).2.1;split_ifs <;> omega
  have hB:(∑ r : Fin (a3 C - 1),if 2*m - af C r ≤ v then k r else 0) +
      (∑ r : Fin (a3 C - 1),if af C r ≤ 2*m - 1 - v then k r else 0) =
      ∑ r : Fin (a3 C - 1),k r:=by
    rw [← sum_add_distrib];refine cg rfl fun r _ => ?_
    have:=(ar C r).1;have:=(ar C r).2.1;split_ifs <;> omega
  omega
lemma fw {m:ℕ} (C:Pm (Fin (2*m))) (k:Fin (a3 C - 1) → ℕ)
    (r:Fin (a3 C - 1)) {v:ℕ} (hv:v < af C r) :
    c7 C k v ≤ a0 k r:=by
  unfold c7 a0
  have h2:∑ s : Fin (a3 C - 1),(if 2*m - af C s ≤ v then k s else 0)=0:=by
    refine sz fun s _ => ?_
    have:=(ar C s).2.1;have:=(ar C r).2.1;rw [if_neg (by omega)]
  rw [h2,add_zero,← sum_filter];refine sum_le_sum_of_subset fun s hs => ?_
  simp only [mf,mu,ta] at hs ⊢;by_contra hge;push Not at hge;have : af C r ≤ af C s:=(bl C).monotone hge;omega
lemma eo {m:ℕ} (C:Pm (Fin (2*m))) (k:Fin (a3 C - 1) → ℕ)
    (r:Fin (a3 C - 1)) {v:ℕ} (hv:af C r ≤ v) :
    a0 k r+k r ≤ c7 C k v:=by
  unfold c7 a0
  have h1:insert r (univ.filter (fun s : Fin (a3 C - 1)=>s < r)) ⊆
      univ.filter (fun s : Fin (a3 C - 1)=>af C s ≤ v):=by
    intro s hs;simp only [mem_insert,mf,mu,ta] at hs ⊢;rcases hs with rfl | hlt
    · exact hv
    · exact le_trans (le_of_lt (bl C hlt)) hv
  have h0:r ∉ univ.filter (fun s : Fin (a3 C - 1)=>s < r):=by simp
  have h2:=sum_le_sum_of_subset (f:=k) h1;rw [sum_insert h0,add_comm] at h2;rw [← sum_filter];omega
noncomputable def c0 {n a m : ℕ} (π:Pm (Fin (a+1)))
    (C:Pm (Fin (2*m))) (k:Fin (a3 C - 1) → ℕ)
    (h0:a+m + ∑ r,k r=n)
    (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    (i:ℕ) (hi:i < n - m) : Fin (2*n) :=
  let pa:=(π.symm ⟨a,by omega⟩).val;let r0:=a - pa;let d:=∑ r,k r
  if h1 : i < r0 then
    ⟨2*n - 1 - (π ⟨a - i,by omega⟩).val,by omega⟩
  else if h2 : i < r0+d then
    let j:Fin d:=⟨i - r0,by omega⟩;let r:=aj k rfl j
    let t:Fin (k r):=Fin.rev ⟨j.val - a0 k r,by
      have h3:a0 k r ≤ j.val:=(a9 k rfl j).1;have h4:j.val < a0 k r+k r:=(a9 k rfl j).2;omega⟩
    ⟨2*n - 1 - (a+af C r+a0 k r+(ρ r t).val),by omega⟩
  else
    ⟨(π ⟨i - (r0+d),by have:=(π.symm ⟨a,by omega⟩).isLt;omega⟩).val,
      by have:=(π ⟨i - (r0+d),by have:=(π.symm ⟨a,by omega⟩).isLt;omega⟩).isLt;omega⟩
noncomputable def ay {n a m : ℕ} (π:Pm (Fin (a+1)))
    (C:Pm (Fin (2*m))) (k:Fin (a3 C - 1) → ℕ)
    (h0:a+m + ∑ r,k r=n)
    (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    (i:Fin (2*n)) : Fin (2*n) :=
  if h1 : i.val < n - m then
    c0 π C k h0 ρ i.val h1
  else if h2 : i.val < n+m then
    let v:=(C ⟨i.val - (n - m),by omega⟩).val
    ⟨a+v + c7 C k v,by have:=(C ⟨i.val - (n - m),by omega⟩).isLt;have:=lf C k v;omega⟩
  else
    Fin.rev (c0 π C k h0 ρ (Fin.rev i).val (by simp only [Fin.val_rev];omega))
lemma cc {n a m : ℕ} (π:Pm (Fin (a+1)))
    (C:Pm (Fin (2*m))) (k:Fin (a3 C - 1) → ℕ)
    (h0:a+m + ∑ r,k r=n)
    (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    {i:ℕ} (hi:i < n - m) (h1:i < a - (π.symm ⟨a,by omega⟩).val) :
    2*n - a ≤ (c0 π C k h0 ρ i hi).val:=by
  unfold c0;rw [dif_pos h1];dsimp only
  have h2:(⟨a - i,by omega⟩ : Fin (a+1)) ≠ π.symm ⟨a,by omega⟩:=fun h=>by
    have:=congrArg Fin.val h;dsimp at this;omega
  have h5:(π ⟨a - i,by omega⟩).val < a:=by
    have h3:=(π ⟨a - i,by omega⟩).isLt;have h4:(π ⟨a - i,by omega⟩).val ≠ a:=fun h=>h2 (π.injective (fe (by simp [h])));omega
  omega
lemma bi {n a m : ℕ} (π:Pm (Fin (a+1)))
    (C:Pm (Fin (2*m))) (k:Fin (a3 C - 1) → ℕ)
    (h0:a+m + ∑ r,k r=n)
    (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    {i:ℕ} (hi:i < n - m) (h1 : ¬ i < a - (π.symm ⟨a,by omega⟩).val)
    (h2:i < (a - (π.symm ⟨a,by omega⟩).val)+∑ r,k r) :
    n ≤ (c0 π C k h0 ρ i hi).val ∧ (c0 π C k h0 ρ i hi).val < 2*n - a:=by
  unfold c0;rw [dif_neg h1,dif_pos h2];dsimp only
  set j:Fin (∑ r,k r):=⟨i - (a - (π.symm ⟨a,by omega⟩).val),by omega⟩;set r:=aj k rfl j;have h3:=ar C r;have hp:=aa k r;have h4:a0 k r ≤ j.val:=(a9 k rfl j).1;have h5:j.val < a0 k r+k r:=(a9 k rfl j).2;have hρ:=(ρ r (Fin.rev ⟨j.val - a0 k r,by omega⟩)).isLt
  change n ≤ 2*n - 1 - (a+af C r+a0 k r+(ρ r (Fin.rev ⟨j.val - a0 k r,by omega⟩)).val) ∧
    2*n - 1 - (a+af C r+a0 k r+(ρ r (Fin.rev ⟨j.val - a0 k r,by omega⟩)).val) < 2*n - a
  omega
lemma c4 {n a m : ℕ} (π:Pm (Fin (a+1)))
    (C:Pm (Fin (2*m))) (k:Fin (a3 C - 1) → ℕ)
    (h0:a+m + ∑ r,k r=n)
    (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    {i:ℕ} (hi:i < n - m) (h1 : ¬ i < a - (π.symm ⟨a,by omega⟩).val)
    (h2 : ¬ i < (a - (π.symm ⟨a,by omega⟩).val)+∑ r,k r) :
    (c0 π C k h0 ρ i hi).val < a:=by
  unfold c0;rw [dif_neg h1,dif_neg h2];dsimp only
  set idx:Fin (a+1):=⟨i - ((a - (π.symm ⟨a,by omega⟩).val)+∑ r,k r),
    by have:=(π.symm ⟨a,by omega⟩).isLt;omega⟩
  have h3:idx ≠ π.symm ⟨a,by omega⟩:=fun h=>by
    have:=congrArg Fin.val h;dsimp [idx] at this;omega
  have h4:=(π idx).isLt;have h5:(π idx).val ≠ a:=fun h=>h3 (π.injective (fe (by simp [h])));omega
lemma fj {n a m : ℕ} (π:Pm (Fin (a+1)))
    {C:Pm (Fin (2*m))} (hb:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h4:a+m + ∑ r,k r=n)
    (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    (i:Fin (2*n)) :
    ay π C k h4 ρ (Fin.rev i)=Fin.rev (ay π C k h4 ρ i):=by
  have h5:∀ {x y : ℕ} (hx:x < n - m) (hy:y < n - m),x=y →
      c0 π C k h4 ρ x hx=c0 π C k h4 ρ y hy:=by rintro _ _ _ _ rfl;rfl
  unfold ay
  by_cases h1:i.val < n - m
  · have h0:¬ (Fin.rev i).val < n - m:=by simp only [Fin.val_rev];omega
    have h3:¬ (Fin.rev i).val < n+m:=by simp only [Fin.val_rev];omega
    rw [dif_pos h1,dif_neg h0,dif_neg h3];exact congrArg Fin.rev (h5 _ _ (by rw [Fin.rev_rev]))
  · by_cases h2:i.val < n+m
    · have h0:¬ (Fin.rev i).val < n - m:=by simp only [Fin.val_rev];omega
      have h3:(Fin.rev i).val < n+m:=by simp only [Fin.val_rev];omega
      rw [dif_neg h1,dif_pos h2,dif_neg h0,dif_pos h3];apply fe;simp only [Fin.val_rev]
      have h6:(⟨2*n - (i.val+1) - (n - m),by omega⟩ : Fin (2*m)) =
          Fin.rev ⟨i.val - (n - m),by omega⟩:=by
        apply fe;simp only [Fin.val_rev];omega
      rw [h6,hb,Fin.val_rev];set v:=(C ⟨i.val - (n - m),by omega⟩).val;have hv:v < 2*m:=(C _).isLt;have hc:=kv C k hv;have ha:2*m - (v+1)=2*m - 1 - v:=by omega
      rw [ha];omega
    · have h0:(Fin.rev i).val < n - m:=by simp only [Fin.val_rev];omega
      rw [dif_neg h1,dif_neg h2,dif_pos h0,Fin.rev_rev]
lemma je {n a m : ℕ} (π:Pm (Fin (a+1)))
    {C:Pm (Fin (2*m))} (hd:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h0:a+m + ∑ r,k r=n)
    (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r))) :
    FI (ay π C k h0 ρ):=by
  let pa:=(π.symm ⟨a,by omega⟩).val;have hu:pa ≤ a:=by have:=(π.symm ⟨a,by omega⟩).isLt;omega
  let r0:=a - pa;let d:=∑ r,k r
  have he:∀ (v:Fin (2*m)) (r:Fin (a3 C - 1)) (t:Fin (k r)),
      a+v.val+c7 C k v.val ≠ a+af C r+a0 k r+(ρ r t).val:=fun v r t=>by
    by_cases hv:v.val < af C r
    · have:=fw C k r hv;omega
    · have:=eo C k r (v:=v.val) (by omega);have:=(ρ r t).isLt;omega
  have hg:∀ (j₁ j₂ : Fin d),
      let r₁:=aj k rfl j₁;let r₂:=aj k rfl j₂;let t₁:Fin (k r₁):=Fin.rev ⟨j₁.val - a0 k r₁,by have hw:a0 k r₁ ≤ j₁.val:=(a9 k rfl j₁).1;have hx:j₁.val < a0 k r₁+k r₁:=(a9 k rfl j₁).2;omega⟩;let t₂:Fin (k r₂):=Fin.rev ⟨j₂.val - a0 k r₂,by have hw:a0 k r₂ ≤ j₂.val:=(a9 k rfl j₂).1;have hx:j₂.val < a0 k r₂+k r₂:=(a9 k rfl j₂).2;omega⟩
      a+af C r₁+a0 k r₁+(ρ r₁ t₁).val=a+af C r₂+a0 k r₂+(ρ r₂ t₂).val →
      j₁=j₂:=fun j₁ j₂ heq=>by
    set r₁:=aj k rfl j₁;set r₂:=aj k rfl j₂;have hk:a0 k r₁ ≤ j₁.val ∧ j₁.val < a0 k r₁+k r₁:=a9 k rfl j₁;have hm:a0 k r₂ ≤ j₂.val ∧ j₂.val < a0 k r₂+k r₂:=a9 k rfl j₂
    change a+af C r₁+a0 k r₁+(ρ r₁ (Fin.rev ⟨j₁.val - a0 k r₁,by omega⟩)).val =
      a+af C r₂+a0 k r₂+(ρ r₂ (Fin.rev ⟨j₂.val - a0 k r₂,by omega⟩)).val at heq
    have ha:r₁=r₂:=by
      rcases lt_trichotomy r₁ r₂ with hlt | h | hgt
      · have:=bl C hlt;have:=ao k hlt
        have:=(ρ r₁ (Fin.rev ⟨j₁.val - a0 k r₁,by omega⟩)).isLt;omega
      · exact h
      · have:=bl C hgt;have:=ao k hgt
        have:=(ρ r₂ (Fin.rev ⟨j₂.val - a0 k r₂,by omega⟩)).isLt;omega
    have hρ2:∀ (r':Fin (a3 C - 1)) (hz:r'=r₁) (pf:j₂.val - a0 k r' < k r'),
        (ρ r' (Fin.rev ⟨j₂.val - a0 k r',pf⟩)).val =
        (ρ r₁ (Fin.rev ⟨j₂.val - a0 k r₁,hz ▸ pf⟩)).val:=by rintro _ rfl _;rfl
    have hρeq:(ρ r₁ (Fin.rev ⟨j₁.val - a0 k r₁,by omega⟩)).val =
        (ρ r₁ (Fin.rev ⟨j₂.val - a0 k r₁,by rw [ha];omega⟩)).val:=by
      have hy:=hρ2 r₂ ha.symm (by omega);rw [← hy];have hC:af C r₁=af C r₂:=congrArg (af C) ha;have hD:a0 k r₁=a0 k r₂:=congrArg (a0 k) ha;omega
    have hn:=Fin.rev_injective ((ρ r₁).injective (fe hρeq));have hf:=Fin.mk.inj hn;rw [← ha] at hm;exact fe (by omega)
  have hb:∀ {i₁ i₂ : ℕ} (h1:i₁ < n - m) (h2:i₂ < n - m),
      c0 π C k h0 ρ i₁ h1=c0 π C k h0 ρ i₂ h2 → i₁=i₂:=by
    intro i₁ i₂ h1 h2 heq;have hv:=congrArg Fin.val heq;by_cases a1:i₁ < r0 <;> by_cases a2:i₂ < r0
    · unfold c0 at hv;rw [dif_pos a1,dif_pos a2] at hv;dsimp at hv
      have hπeq:(π ⟨a - i₁,by omega⟩).val=(π ⟨a - i₂,by omega⟩).val:=by
        have:=(π ⟨a - i₁,by omega⟩).isLt;have:=(π ⟨a - i₂,by omega⟩).isLt;omega
      have hf:=Fin.mk.inj (π.injective (fe hπeq));omega
    · have hc:=cc π C k h0 ρ h1 a1
      by_cases b2:i₂ < r0+d
      · have h6:=bi π C k h0 ρ h2 a2 b2;omega
      · have h6:=c4 π C k h0 ρ h2 a2 b2;omega
    · have h6:=cc π C k h0 ρ h2 a2
      by_cases b1:i₁ < r0+d
      · have hc:=bi π C k h0 ρ h1 a1 b1;omega
      · have hc:=c4 π C k h0 ρ h1 a1 b1;omega
    · by_cases b1:i₁ < r0+d <;> by_cases b2:i₂ < r0+d
      · unfold c0 at hv;rw [dif_neg a1,dif_pos b1,dif_neg a2,dif_pos b2] at hv;dsimp at hv
        have hj:=hg ⟨i₁ - r0,by omega⟩ ⟨i₂ - r0,by omega⟩ (by
          set j1:Fin d:=⟨i₁ - r0,by omega⟩;set j2:Fin d:=⟨i₂ - r0,by omega⟩;set r1:=aj k rfl j1;set r2:=aj k rfl j2;have hk:a0 k r1 ≤ j1.val ∧ j1.val < a0 k r1+k r1:=a9 k rfl j1;have hm:a0 k r2 ≤ j2.val ∧ j2.val < a0 k r2+k r2:=a9 k rfl j2
          change 2*n - 1 - (a+af C r1+a0 k r1+(ρ r1 (Fin.rev ⟨j1.val - a0 k r1,by omega⟩)).val) =
            2*n - 1 - (a+af C r2+a0 k r2+(ρ r2 (Fin.rev ⟨j2.val - a0 k r2,by omega⟩)).val) at hv
          change a+af C r1+a0 k r1+(ρ r1 (Fin.rev ⟨j1.val - a0 k r1,by omega⟩)).val =
            a+af C r2+a0 k r2+(ρ r2 (Fin.rev ⟨j2.val - a0 k r2,by omega⟩)).val
          have hp:a+af C r1+a0 k r1+(ρ r1 (Fin.rev ⟨j1.val - a0 k r1,by omega⟩)).val < n:=by
            have:=(ar C r1).2.1;have:=aa k r1;have:=(ρ r1 (Fin.rev ⟨j1.val - a0 k r1,by omega⟩)).isLt;omega
          have hE:a+af C r2+a0 k r2+(ρ r2 (Fin.rev ⟨j2.val - a0 k r2,by omega⟩)).val < n:=by
            have:=(ar C r2).2.1;have:=aa k r2;have:=(ρ r2 (Fin.rev ⟨j2.val - a0 k r2,by omega⟩)).isLt;omega
          omega)
        have:=Fin.mk.inj hj;omega
      · have hc:=bi π C k h0 ρ h1 a1 b1
        have h6:=c4 π C k h0 ρ h2 a2 b2;omega
      · have hc:=c4 π C k h0 ρ h1 a1 b1
        have h6:=bi π C k h0 ρ h2 a2 b2;omega
      · unfold c0 at hv;rw [dif_neg a1,dif_neg b1,dif_neg a2,dif_neg b2] at hv;dsimp at hv
        have hf:=Fin.mk.inj (π.injective (fe hv));omega
  have h5:∀ {i₁ i₂ : ℕ} (h1:i₁ < n - m) (h2:i₂ < n - m),
      c0 π C k h0 ρ i₁ h1 ≠ Fin.rev (c0 π C k h0 ρ i₂ h2):=by
    intro i₁ i₂ h1 h2 heq;have hv:=congrArg Fin.val heq;rw [Fin.val_rev] at hv;by_cases a1:i₁ < r0
    · have hc:=cc π C k h0 ρ h1 a1
      by_cases a2:i₂ < r0
      · have h6:=cc π C k h0 ρ h2 a2;omega
      · by_cases b2:i₂ < r0+d
        · have h6:=bi π C k h0 ρ h2 a2 b2;omega
        · unfold c0 at hv;rw [dif_pos a1,dif_neg a2,dif_neg b2] at hv;dsimp at hv
          change 2*n - 1 - (π ⟨a - i₁,by omega⟩).val=2*n - ((π ⟨i₂ - (r0+d),by omega⟩).val+1) at hv
          have hπeq:(π ⟨a - i₁,by omega⟩).val=(π ⟨i₂ - (r0+d),by omega⟩).val:=by
            have:=(π ⟨a - i₁,by omega⟩).isLt;have:=(π ⟨i₂ - (r0+d),by omega⟩).isLt;omega
          have hf:=Fin.mk.inj (π.injective (fe hπeq));omega
    · by_cases b1:i₁ < r0+d
      · have hc:=bi π C k h0 ρ h1 a1 b1
        by_cases a2:i₂ < r0
        · have h6:=cc π C k h0 ρ h2 a2;omega
        · by_cases b2:i₂ < r0+d
          · have h6:=bi π C k h0 ρ h2 a2 b2;omega
          · have h6:=c4 π C k h0 ρ h2 a2 b2;omega
      · have hc:=c4 π C k h0 ρ h1 a1 b1
        by_cases a2:i₂ < r0
        · unfold c0 at hv;rw [dif_neg a1,dif_neg b1,dif_pos a2] at hv;dsimp at hv
          have hh:i₁ - (r0+d) < a+1:=by omega
          have hi:a - i₂ < a+1:=by omega
          have hG:(π ⟨i₁ - (r0+d),hh⟩).val=2*n - ((2*n - 1 - (π ⟨a - i₂,hi⟩).val)+1):=hv
          have hπeq:(π ⟨i₁ - (r0+d),hh⟩).val=(π ⟨a - i₂,hi⟩).val:=by
            have:=(π ⟨a - i₂,hi⟩).isLt;have:=(π ⟨i₁ - (r0+d),hh⟩).isLt;omega
          have hf:=Fin.mk.inj (π.injective (fe hπeq));omega
        · by_cases b2:i₂ < r0+d
          · have h6:=bi π C k h0 ρ h2 a2 b2;omega
          · have h6:=c4 π C k h0 ρ h2 a2 b2;omega
  have h3:∀ {i₁:ℕ} (h1:i₁ < n - m) (v:Fin (2*m)),
      (c0 π C k h0 ρ i₁ h1).val ≠ a+v.val+c7 C k v.val:=by
    intro i₁ h1 v hv;have hA:a ≤ a+v.val+c7 C k v.val:=by omega
    have hB:a+v.val+c7 C k v.val < 2*n - a:=by have:=lf C k v.val;have:=v.isLt;omega
    by_cases a1:i₁ < r0
    · have:=cc π C k h0 ρ h1 a1;omega
    · by_cases b1:i₁ < r0+d
      · unfold c0 at hv;rw [dif_neg a1,dif_pos b1] at hv;dsimp at hv
        have hF:=kv C k v.isLt;set j1:Fin d:=⟨i₁ - r0,by omega⟩;set r1:=aj k rfl j1;have hk:a0 k r1 ≤ j1.val ∧ j1.val < a0 k r1+k r1:=a9 k rfl j1;set t1:Fin (k r1):=Fin.rev ⟨j1.val - a0 k r1,by omega⟩;change 2*n - 1 - (a+af C r1+a0 k r1+(ρ r1 t1).val)=a+v.val+c7 C k v.val at hv
        have hp:a+af C r1+a0 k r1+(ρ r1 t1).val < n:=by
          have:=(ar C r1).2.1;have:=aa k r1;have:=(ρ r1 t1).isLt;omega
        exact he (Fin.rev v) r1 t1 (by
          simp only [Fin.val_rev];have hq:2*m - (v.val+1)=2*m - 1 - v.val:=by omega
          rw [hq];omega)
      · have:=c4 π C k h0 ρ h1 a1 b1;omega
  intro i₁ i₂ heq;by_cases l1:i₁.val < n - m
  · by_cases l2:i₂.val < n - m
    · unfold ay at heq;rw [dif_pos l1,dif_pos l2] at heq
      exact fe (hb l1 l2 heq)
    · by_cases m2:i₂.val < n+m
      · unfold ay at heq;rw [dif_pos l1,dif_neg l2,dif_pos m2] at heq
        exact absurd (congrArg Fin.val heq) (h3 l1 (C ⟨i₂.val - (n - m),by omega⟩))
      · unfold ay at heq;rw [dif_pos l1,dif_neg l2,dif_neg m2] at heq
        exact absurd heq (h5 l1 _)
  · by_cases m1:i₁.val < n+m
    · by_cases l2:i₂.val < n - m
      · unfold ay at heq;rw [dif_neg l1,dif_pos m1,dif_pos l2] at heq
        exact absurd (congrArg Fin.val heq.symm) (h3 l2 (C ⟨i₁.val - (n - m),by omega⟩))
      · by_cases m2:i₂.val < n+m
        · unfold ay at heq;rw [dif_neg l1,dif_pos m1,dif_neg l2,dif_pos m2] at heq
          have hv:=congrArg Fin.val heq;dsimp at hv
          have hs:(C ⟨i₁.val - (n - m),by omega⟩).val=(C ⟨i₂.val - (n - m),by omega⟩).val:=by
            rcases lt_trichotomy (C ⟨i₁.val - (n - m),by omega⟩).val (C ⟨i₂.val - (n - m),by omega⟩).val with h | h | h
            · have:=d8 C k (le_of_lt h);omega
            · exact h
            · have:=d8 C k (le_of_lt h);omega
          have hf:=Fin.mk.inj (C.injective (fe hs));exact fe (by omega)
        ·
          have h4:=congrArg Fin.rev heq;rw [← fj π hd k h0 ρ i₁,← fj π hd k h0 ρ i₂] at h4;have l2':(Fin.rev i₂).val < n - m:=by simp only [Fin.val_rev];omega
          have l1':¬ (Fin.rev i₁).val < n - m:=by simp only [Fin.val_rev];omega
          have m1':(Fin.rev i₁).val < n+m:=by simp only [Fin.val_rev];omega
          unfold ay at h4;rw [dif_neg l1',dif_pos m1',dif_pos l2'] at h4
          exact absurd (congrArg Fin.val h4.symm) (h3 l2' (C ⟨(Fin.rev i₁).val - (n - m),by omega⟩))
    · by_cases l2:i₂.val < n - m
      · unfold ay at heq;rw [dif_neg l1,dif_neg m1,dif_pos l2] at heq
        exact absurd heq.symm (h5 l2 _)
      · by_cases m2:i₂.val < n+m
        · have h4:=congrArg Fin.rev heq
          rw [← fj π hd k h0 ρ i₁,← fj π hd k h0 ρ i₂] at h4;have l1':(Fin.rev i₁).val < n - m:=by simp only [Fin.val_rev];omega
          have l2':¬ (Fin.rev i₂).val < n - m:=by simp only [Fin.val_rev];omega
          have m2':(Fin.rev i₂).val < n+m:=by simp only [Fin.val_rev];omega
          unfold ay at h4;rw [dif_pos l1',dif_neg l2',dif_pos m2'] at h4
          exact absurd (congrArg Fin.val h4) (h3 l1' (C ⟨(Fin.rev i₂).val - (n - m),by omega⟩))
        · unfold ay at heq;rw [dif_neg l1,dif_neg m1,dif_neg l2,dif_neg m2] at heq
          have h4:=Fin.rev_injective heq;have ht:=hb (by simp only [Fin.val_rev];omega) (by simp only [Fin.val_rev];omega) h4;exact Fin.rev_injective (fe ht)
noncomputable def au {n a m : ℕ} (π:Pm (Fin (a+1)))
    {C:Pm (Fin (2*m))} (h1:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h0:a+m + ∑ r,k r=n)
    (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r))) : Pm (Fin (2*n)) :=
  Equiv.ofBijective (ay π C k h0 ρ)
    (Finite.injective_iff_bijective.mp (je π h1 k h0 ρ))
lemma bk {n a m : ℕ} (π:Pm (Fin (a+1)))
    {C:Pm (Fin (2*m))} (h0:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h1:a+m + ∑ r,k r=n)
    (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r))) :
    RCInvariant (au π h0 k h1 ρ) :=
  fj π h0 k h1 ρ
lemma fs {n a m : ℕ} (π:Pm (Fin (a+1)))
    {C:Pm (Fin (2*m))} (h1:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h0:a+m + ∑ r,k r=n) (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    (i:Fin (2*n)) (hi:i.val < a - (π.symm ⟨a,by omega⟩).val) :
    (au π h1 k h0 ρ i).val=2*n - 1 - (π ⟨a - i.val,by omega⟩).val:=by
  change (ay π C k h0 ρ i).val = _
  unfold ay c0;rw [dif_pos (by omega),dif_pos hi]
lemma k2 {n a m : ℕ} (π:Pm (Fin (a+1)))
    {C:Pm (Fin (2*m))} (h3:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h0:a+m + ∑ r,k r=n) (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    (i:Fin (2*n)) (h1:a - (π.symm ⟨a,by omega⟩).val ≤ i.val)
    (h2:i.val < (a - (π.symm ⟨a,by omega⟩).val)+∑ r,k r) :
    let j:Fin (∑ r,k r):=⟨i.val - (a - (π.symm ⟨a,by omega⟩).val),by omega⟩;let r:=aj k rfl j;let t:Fin (k r):=Fin.rev ⟨j.val - a0 k r,by have h4:a0 k r ≤ j.val:=(a9 k rfl j).1;have h5:j.val < a0 k r+k r:=(a9 k rfl j).2;omega⟩
    (au π h3 k h0 ρ i).val=2*n - 1 - (a+af C r+a0 k r+(ρ r t).val):=by
  change (ay π C k h0 ρ i).val = _
  unfold ay c0;rw [dif_pos (by omega),dif_neg (by omega),dif_pos h2]
lemma bx {n a m : ℕ} (π:Pm (Fin (a+1)))
    {C:Pm (Fin (2*m))} (h3:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h0:a+m + ∑ r,k r=n) (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    (i:Fin (2*n)) (h1:(a - (π.symm ⟨a,by omega⟩).val)+∑ r,k r ≤ i.val) (h2:i.val < n - m) :
    (au π h3 k h0 ρ i).val =
      (π ⟨i.val - ((a - (π.symm ⟨a,by omega⟩).val)+∑ r,k r),
        by have:=(π.symm ⟨a,by omega⟩).isLt;omega⟩).val:=by
  change (ay π C k h0 ρ i).val = _
  unfold ay c0;rw [dif_pos h2,dif_neg (by omega),dif_neg (by omega)]
lemma ac {n a m : ℕ} (π:Pm (Fin (a+1)))
    {C:Pm (Fin (2*m))} (h3:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h0:a+m + ∑ r,k r=n) (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    (i:Fin (2*n)) (h1:n - m ≤ i.val) (h2:i.val < n+m) :
    let v:=(C ⟨i.val - (n - m),by omega⟩).val
    (au π h3 k h0 ρ i).val=a+v + c7 C k v:=by
  change (ay π C k h0 ρ i).val = _
  unfold ay;rw [dif_neg (by omega),dif_pos h2]
lemma bg {n a m : ℕ} (π:Pm (Fin (a+1)))
    {C:Pm (Fin (2*m))} (h0:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h3:a+m + ∑ r,k r=n) (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    (i:Fin (2*n)) (h1:2*n - ((a - (π.symm ⟨a,by omega⟩).val)+∑ r,k r) ≤ i.val)
    (h2:i.val < 2*n - (a - (π.symm ⟨a,by omega⟩).val)) :
    let j:Fin (∑ r,k r):=⟨(Fin.rev i).val - (a - (π.symm ⟨a,by omega⟩).val),by simp only [Fin.val_rev];omega⟩;let r:=aj k rfl j;let t:Fin (k r):=Fin.rev ⟨j.val - a0 k r,by have h5:a0 k r ≤ j.val:=(a9 k rfl j).1;have h6:j.val < a0 k r+k r:=(a9 k rfl j).2;omega⟩
    (au π h0 k h3 ρ i).val=a+af C r+a0 k r+(ρ r t).val:=by
  have h4:=congrArg Fin.val (bk π h0 k h3 ρ (Fin.rev i));rw [Fin.rev_rev,Fin.val_rev] at h4
  rw [h4,k2 π h0 k h3 ρ (Fin.rev i) (by simp only [Fin.val_rev];omega)
    (by simp only [Fin.val_rev];omega)]
  set j:Fin (∑ r,k r):=⟨(Fin.rev i).val - (a - (π.symm ⟨a,by omega⟩).val),by simp only [Fin.val_rev];omega⟩;set r:=aj k rfl j;have h5:a0 k r ≤ j.val:=(a9 k rfl j).1;have h6:j.val < a0 k r+k r:=(a9 k rfl j).2;have:=(ar C r).2.1;have:=aa k r;have:=(ρ r (Fin.rev ⟨j.val - a0 k r,by omega⟩)).isLt
  change 2*n - (2*n - 1 - (a+af C r+a0 k r+(ρ r (Fin.rev ⟨j.val - a0 k r,by omega⟩)).val)+1) =
    a+af C r+a0 k r+(ρ r (Fin.rev ⟨j.val - a0 k r,by omega⟩)).val
  omega
lemma d3 {n a m : ℕ} (π:Pm (Fin (a+1)))
    {C:Pm (Fin (2*m))} (h0:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h1:a+m + ∑ r,k r=n) (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    (i:Fin (2*n)) (hi:2*n - (a - (π.symm ⟨a,by omega⟩).val) ≤ i.val) :
    (au π h0 k h1 ρ i).val=(π ⟨a - (Fin.rev i).val,by simp only [Fin.val_rev];omega⟩).val:=by
  have h2:=congrArg Fin.val (bk π h0 k h1 ρ (Fin.rev i));rw [Fin.rev_rev,Fin.val_rev] at h2;rw [h2,fs π h0 k h1 ρ (Fin.rev i) (by simp only [Fin.val_rev];omega)];have:=(π ⟨a - (Fin.rev i).val,by simp only [Fin.val_rev];omega⟩).isLt;omega
lemma a7 {n a m : ℕ} (π:Pm (Fin (a+1)))
    {C:Pm (Fin (2*m))} (h5:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h0:a+m + ∑ r,k r=n) (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    (i:Fin (2*n)) :
    (au π h5 k h0 ρ i).val < a ↔
      (((a - (π.symm ⟨a,by omega⟩).val)+∑ r,k r ≤ i.val ∧ i.val < n - m) ∨
        2*n - (a - (π.symm ⟨a,by omega⟩).val) ≤ i.val):=by
  let r0:=a - (π.symm ⟨a,by omega⟩).val;let d:=∑ r,k r;constructor
  · intro hlt
    by_cases h1:i.val < n - m
    · have h6:(au π h5 k h0 ρ i).val=(c0 π C k h0 ρ i.val h1).val:=by
        change (ay π C k h0 ρ i).val = _;unfold ay;rw [dif_pos h1]
      rw [h6] at hlt;by_cases hb:i.val < r0
      · have:=cc π C k h0 ρ h1 hb;omega
      · by_cases he:i.val < r0+d
        · have:=bi π C k h0 ρ h1 hb he;omega
        · exact Or.inl ⟨by omega,h1⟩
    · by_cases h2:i.val < n+m
      · rw [ac π h5 k h0 ρ i (by omega) h2] at hlt;omega
      · have h4:(Fin.rev i).val < n - m:=by simp only [Fin.val_rev];omega
        have hc:=congrArg Fin.val (bk π h5 k h0 ρ (Fin.rev i));rw [Fin.rev_rev,Fin.val_rev] at hc;rw [hc] at hlt
        have h6:(au π h5 k h0 ρ (Fin.rev i)).val=(c0 π C k h0 ρ (Fin.rev i).val h4).val:=by
          change (ay π C k h0 ρ (Fin.rev i)).val = _;unfold ay;rw [dif_pos h4]
        rw [h6] at hlt;by_cases ha:(Fin.rev i).val < r0
        · exact Or.inr (by simp only [Fin.val_rev] at ha;omega)
        · by_cases hd:(Fin.rev i).val < r0+d
          · have:=bi π C k h0 ρ h4 ha hd;omega
          · have:=c4 π C k h0 ρ h4 ha hd;omega
  · rintro (⟨h1,h2⟩ | h3)
    · have:=c4 π C k h0 ρ h2 (by omega) (by omega)
      change (ay π C k h0 ρ i).val < a;unfold ay;rw [dif_pos h2];exact this
    · rw [d3 π h5 k h0 ρ i h3]
      set idx:Fin (a+1):=⟨a - (Fin.rev i).val,by simp only [Fin.val_rev];omega⟩
      have hf:idx ≠ π.symm ⟨a,by omega⟩:=fun h=>by
        have:=congrArg Fin.val h;simp only [idx,Fin.val_rev] at this;omega
      have hg:=(π idx).isLt;have hh:(π idx).val ≠ a:=fun h=>hf (π.injective (fe (by simp [h])));omega
lemma gy {n a m : ℕ} (ha:1 ≤ a) {π:Pm (Fin (a+1))} (hπAv:Avoids2413 π)
    {C:Pm (Fin (2*m))} (h5:RCInvariant C) (vl:Avoids2413 C)
    (k:Fin (a3 C - 1) → ℕ) (h0:a+m + ∑ r,k r=n)
    {ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r))} (hρAv : ∀ r,Avoids2413 (ρ r)) :
    Avoids2413 (au π h5 k h0 ρ):=by
  let σ:=au π h5 k h0 ρ
  have h6:∀ x : Fin (2*n),(σ (Fin.rev x)).val=2*n - 1 - (σ x).val:=fun x=>by
    have h:=congrArg Fin.val (bk π h5 k h0 ρ x);rw [Fin.val_rev] at h;change (σ (Fin.rev x)).val=2*n - ((σ x).val+1) at h;have:=(σ x).isLt;omega
  let pa:=(π.symm ⟨a,by omega⟩).val;have vn:pa ≤ a:=by have:=(π.symm ⟨a,by omega⟩).isLt;omega
  let r0:=a - pa;let d:=∑ r,k r
  have hLo_to_π:∀ x : Fin (2*n),(σ x).val < a →
      ∃ j : Fin (a+1),j.val ≠ pa ∧ (π j).val=(σ x).val ∧
        (x.val < n - m → j.val=x.val - (r0+d)) ∧
        (2*n - r0 ≤ x.val → j.val=a - (Fin.rev x).val):=fun x hx=>by
    rcases (a7 π h5 k h0 ρ x).mp hx with ⟨h1,h2⟩ | h3
    · refine ⟨⟨x.val - (r0+d),by omega⟩,
        by dsimp;omega,(bx π h5 k h0 ρ x h1 h2).symm,fun _ => rfl,fun h=>by omega⟩
    · refine ⟨⟨a - (Fin.rev x).val,by simp only [Fin.val_rev];omega⟩,
        by simp only [Fin.val_rev];omega,(d3 π h5 k h0 ρ x h3).symm,
        fun h=>by omega,fun _ => rfl⟩
  have hj:∀ {x y : Fin (2*n)} (hx:(σ x).val < a) (hy:(σ y).val < a)
      {jx jy : Fin (a+1)} (h1:x.val < n - m → jx.val=x.val - (r0+d))
      (h2:2*n - r0 ≤ x.val → jx.val=a - (Fin.rev x).val)
      (h3:y.val < n - m → jy.val=y.val - (r0+d))
      (h4:2*n - r0 ≤ y.val → jy.val=a - (Fin.rev y).val),
      x < y → jx < jy:=fun {x y} hx hy {jx jy} h1 h2 h3 h4 hxy=>by
    have : x.val < y.val:=hxy;rcases (a7 π h5 k h0 ρ x).mp hx with ⟨hx1,hx2⟩ | hx3 <;>
    rcases (a7 π h5 k h0 ρ y).mp hy with ⟨hy1,hy2⟩ | hy3
    · have:=h1 hx2;have:=h3 hy2;show jx.val < jy.val;omega
    · have:=h1 hx2;have:=h4 hy3;simp only [Fin.val_rev] at this;show jx.val < jy.val;omega
    · omega
    · have:=h2 hx3;have:=h4 hy3;simp only [Fin.val_rev] at *;show jx.val < jy.val;omega
  have hb:∀ x : Fin (2*n),a ≤ (σ x).val → (σ x).val < 2*n - a →
      (r0 ≤ x.val ∧ x.val < r0+d) ∨ (n - m ≤ x.val ∧ x.val < n+m) ∨
      (2*n - (r0+d) ≤ x.val ∧ x.val < 2*n - r0):=fun x h1 h2=>by
    by_cases hz:x.val < n - m
    · by_cases vc:x.val < r0
      · have:=cc π C k h0 ρ hz vc
        have v3:(σ x).val=(c0 π C k h0 ρ x.val hz).val:=by
          change (ay π C k h0 ρ x).val = _;unfold ay;rw [dif_pos hz]
        omega
      · by_cases vd:x.val < r0+d
        · exact Or.inl ⟨by omega,vd⟩
        · have:=c4 π C k h0 ρ hz vc vd
          have v3:(σ x).val=(c0 π C k h0 ρ x.val hz).val:=by
            change (ay π C k h0 ρ x).val = _;unfold ay;rw [dif_pos hz]
          omega
    · by_cases hm:x.val < n+m
      · exact Or.inr (Or.inl ⟨by omega,hm⟩)
      · have hi:(Fin.rev x).val < n - m:=by simp only [Fin.val_rev];omega
        have vo:=h6 (Fin.rev x);rw [Fin.rev_rev] at vo;by_cases v4:(Fin.rev x).val < r0
        · have:=cc π C k h0 ρ hi v4
          have v3:(σ (Fin.rev x)).val=(c0 π C k h0 ρ (Fin.rev x).val hi).val:=by
            change (ay π C k h0 ρ (Fin.rev x)).val = _;unfold ay;rw [dif_pos hi]
          omega
        · by_cases ve:(Fin.rev x).val < r0+d
          · exact Or.inr (Or.inr ⟨by simp only [Fin.val_rev] at ve;omega,by simp only [Fin.val_rev] at v4;omega⟩)
          · have:=c4 π C k h0 ρ hi v4 ve
            have v3:(σ (Fin.rev x)).val=(c0 π C k h0 ρ (Fin.rev x).val hi).val:=by
              change (ay π C k h0 ρ (Fin.rev x)).val = _;unfold ay;rw [dif_pos hi]
            omega
  have hg:∀ {x y z : Fin (2*n)},
      (2*n - (r0+d) ≤ y.val ∧ y.val < 2*n - r0) →
      (2*n - (r0+d) ≤ z.val ∧ z.val < 2*n - r0) →
      y < z → (σ y).val < (σ x).val → (σ x).val < (σ z).val →
      ¬ (n - m ≤ x.val ∧ x.val < n+m):=by
    rintro x y z ⟨hy1,hy2⟩ ⟨hz1,hz2⟩ hyz hxy hxz ⟨hx1,hx2⟩;rw [bg π h5 k h0 ρ y hy1 hy2] at hxy;rw [bg π h5 k h0 ρ z hz1 hz2] at hxz;rw [ac π h5 k h0 ρ x hx1 hx2] at hxy hxz;set jy:Fin d:=⟨(Fin.rev y).val - r0,by simp only [Fin.val_rev];omega⟩;set jz:Fin d:=⟨(Fin.rev z).val - r0,by simp only [Fin.val_rev];omega⟩;set ry:=aj k rfl jy;set rz:=aj k rfl jz;have vF:a0 k ry ≤ jy.val ∧ jy.val < a0 k ry+k ry:=a9 k rfl jy;have vG:a0 k rz ≤ jz.val ∧ jz.val < a0 k rz+k rz:=a9 k rfl jz;set v:=(C ⟨x.val - (n - m),by omega⟩).val;change a+af C ry+a0 k ry+(ρ ry (Fin.rev ⟨jy.val - a0 k ry,by omega⟩)).val < a+v + c7 C k v at hxy;change a+v + c7 C k v < a+af C rz+a0 k rz+(ρ rz (Fin.rev ⟨jz.val - a0 k rz,by omega⟩)).val at hxz;have vH:jz.val < jy.val:=by simp only [jy,jz,Fin.val_rev];have : y.val < z.val:=hyz;omega
    have v9:rz ≤ ry:=by
      by_contra hgt;push Not at hgt;have:=ao k hgt;omega
    have hX:rz=ry:=by
      rcases eq_or_lt_of_le v9 with h | hz
      · exact h
      · have:=bl C hz;have:=ao k hz
        have:=(ρ rz (Fin.rev ⟨jz.val - a0 k rz,by omega⟩)).isLt;omega
    have vx:af C ry=af C rz:=congrArg (af C) hX.symm;have vy:a0 k ry=a0 k rz:=congrArg (a0 k) hX.symm;by_cases hv:v < af C rz
    · have:=fw C k rz hv;omega
    · have:=eo C k rz (v:=v) (by omega)
      have:=(ρ rz (Fin.rev ⟨jz.val - a0 k rz,by omega⟩)).isLt;omega
  have hk:∀ {p q r s : Fin (2*n)},p < q → q < r → r < s →
      σ r < σ p → σ p < σ s → σ s < σ q →
      (n - m ≤ p.val ∧ p.val < n+m ∨ 2*n - (r0+d) ≤ p.val ∧ p.val < 2*n - r0) →
      (n - m ≤ q.val ∧ q.val < n+m ∨ 2*n - (r0+d) ≤ q.val ∧ q.val < 2*n - r0) →
      (n - m ≤ r.val ∧ r.val < n+m ∨ 2*n - (r0+d) ≤ r.val ∧ r.val < 2*n - r0) →
      (n - m ≤ s.val ∧ s.val < n+m ∨ 2*n - (r0+d) ≤ s.val ∧ s.val < 2*n - r0) → False:=by
    intro p q r s hpq hqr hrs hrp hps hsq hp hq hr hs;rcases hs with hsC | hh
    ·
      have hD:n - m ≤ p.val ∧ p.val < n+m:=hp.resolve_right (fun h=>by have : p.val < s.val:=lt_trans (lt_trans hpq hqr) hrs;omega);have hY:n - m ≤ q.val ∧ q.val < n+m:=hq.resolve_right (fun h=>by have : q.val < s.val:=lt_trans hqr hrs;omega);have hZ:n - m ≤ r.val ∧ r.val < n+m:=hr.resolve_right (fun h=>by have : r.val < s.val:=hrs;omega)
      have hS:∀ {x y : Fin (2*n)} (hx:n - m ≤ x.val ∧ x.val < n+m)
          (hy:n - m ≤ y.val ∧ y.val < n+m),σ x < σ y →
          C ⟨x.val - (n - m),by omega⟩ < C ⟨y.val - (n - m),by omega⟩:=fun {x y} hx hy hxy=>by
        have hv:(σ x).val < (σ y).val:=hxy;rw [ac π h5 k h0 ρ x hx.1 hx.2,ac π h5 k h0 ρ y hy.1 hy.2] at hv;by_contra hge;push Not at hge;have:=d8 C k hge;omega
      exact vl ⟨⟨p.val - (n - m),by omega⟩,⟨q.val - (n - m),by omega⟩,
        ⟨r.val - (n - m),by omega⟩,⟨s.val - (n - m),by omega⟩,
        by show p.val - (n - m) < q.val - (n - m);have : p.val < q.val:=hpq;omega,
        by show q.val - (n - m) < r.val - (n - m);have : q.val < r.val:=hqr;omega,
        by show r.val - (n - m) < s.val - (n - m);have : r.val < s.val:=hrs;omega,
        hS hZ hD hrp,hS hD hsC hps,hS hsC hY hsq⟩
    ·
      rcases hr with hZ | hE
      ·
        have hD:n - m ≤ p.val ∧ p.val < n+m:=hp.resolve_right (fun h=>by have : p.val < r.val:=lt_trans hpq hqr;omega);have hY:n - m ≤ q.val ∧ q.val < n+m:=hq.resolve_right (fun h=>by have : q.val < r.val:=hqr;omega);set js:Fin d:=⟨(Fin.rev s).val - r0,by simp only [Fin.val_rev];omega⟩;set rs:=aj k rfl js;have h1:(σ r).val < (σ p).val:=hrp;have h2:(σ p).val < (σ s).val:=hps;have h3:(σ s).val < (σ q).val:=hsq;rw [ac π h5 k h0 ρ r hZ.1 hZ.2,ac π h5 k h0 ρ p hD.1 hD.2] at h1;rw [ac π h5 k h0 ρ p hD.1 hD.2,bg π h5 k h0 ρ s hh.1 hh.2] at h2;rw [bg π h5 k h0 ρ s hh.1 hh.2,ac π h5 k h0 ρ q hY.1 hY.2] at h3
        have vj:C ⟨r.val - (n - m),by omega⟩ < C ⟨p.val - (n - m),by omega⟩:=by
          by_contra hge;push Not at hge;have:=d8 C k hge;omega
        have v5:(C ⟨p.val - (n - m),by omega⟩).val < af C rs:=by
          by_contra hge;have:=eo C k rs (v:=(C ⟨p.val - (n - m),by omega⟩).val) (by omega);have ht:a0 k rs ≤ js.val:=(a9 k rfl js).1;have hu:js.val < a0 k rs+k rs:=(a9 k rfl js).2;have:=(ρ rs (Fin.rev ⟨js.val - a0 k rs,by omega⟩)).isLt
          change a+(C ⟨p.val - (n - m),by omega⟩).val+c7 C k (C ⟨p.val - (n - m),by omega⟩).val <
            a+af C rs+a0 k rs+(ρ rs (Fin.rev ⟨js.val - a0 k rs,by omega⟩)).val at h2
          omega
        have v6:af C rs ≤ (C ⟨q.val - (n - m),by omega⟩).val:=by
          by_contra hz;have:=fw C k rs (v:=(C ⟨q.val - (n - m),by omega⟩).val) (by omega);have ht:a0 k rs ≤ js.val:=(a9 k rfl js).1;have hu:js.val < a0 k rs+k rs:=(a9 k rfl js).2
          change a+af C rs+a0 k rs+(ρ rs (Fin.rev ⟨js.val - a0 k rs,by omega⟩)).val <
            a+(C ⟨q.val - (n - m),by omega⟩).val+c7 C k (C ⟨q.val - (n - m),by omega⟩).val at h3
          omega
        exact (ar C rs).2.2 ⟨⟨p.val - (n - m),by omega⟩,⟨q.val - (n - m),by omega⟩,
          ⟨r.val - (n - m),by omega⟩,
          by show p.val - (n - m) < q.val - (n - m);have : p.val < q.val:=hpq;omega,
          by show q.val - (n - m) < r.val - (n - m);have : q.val < r.val:=hqr;omega,
          vj,v5,v6⟩
      ·
        rcases hp with hD | hpR
        · exact hg hE hh hrs hrp hps hD
        ·
          have hQ:2*n - (r0+d) ≤ q.val ∧ q.val < 2*n - r0 :=
            hq.resolve_left (fun h=>by have : p.val < q.val:=hpq;omega)
          let mkJ:=fun (x:Fin (2*n)) (hx:2*n - (r0+d) ≤ x.val ∧ x.val < 2*n - r0) =>
            (⟨(Fin.rev x).val - r0,by simp only [Fin.val_rev];omega⟩ : Fin d)
          set jp:=mkJ p hpR;set jq:=mkJ q hQ;set jr:=mkJ r hE;set js:=mkJ s hh;set rp:=aj k rfl jp;set rq:=aj k rfl jq;set rr:=aj k rfl jr;set rs:=aj k rfl js;have vI:a0 k rp ≤ jp.val ∧ jp.val < a0 k rp+k rp:=a9 k rfl jp;have vf:a0 k rq ≤ jq.val ∧ jq.val < a0 k rq+k rq:=a9 k rfl jq;have vg:a0 k rr ≤ jr.val ∧ jr.val < a0 k rr+k rr:=a9 k rfl jr;have v7:a0 k rs ≤ js.val ∧ js.val < a0 k rs+k rs:=a9 k rfl js;have vz:jq.val < jp.val:=by simp only [jp,jq,mkJ,Fin.val_rev];have : p.val < q.val:=hpq;omega
          have vA:jr.val < jq.val:=by simp only [jq,jr,mkJ,Fin.val_rev];have : q.val < r.val:=hqr;omega
          have vB:js.val < jr.val:=by simp only [jr,js,mkJ,Fin.val_rev];have : r.val < s.val:=hrs;omega
          have hT:rq ≤ rp:=by by_contra h;push Not at h;have:=ao k h;omega
          have hU:rr ≤ rq:=by by_contra h;push Not at h;have:=ao k h;omega
          have hV:rs ≤ rr:=by by_contra h;push Not at h;have:=ao k h;omega
          have hN:(σ p).val < (σ s).val:=hps;rw [bg π h5 k h0 ρ p hpR.1 hpR.2,bg π h5 k h0 ρ s hh.1 hh.2] at hN
          have hc:rs=rp:=by
            rcases eq_or_lt_of_le (le_trans (le_trans hV hU) hT) with h | hz
            · exact h
            · change a+af C rp+a0 k rp+(ρ rp (Fin.rev ⟨jp.val - a0 k rp,by omega⟩)).val <
                a+af C rs+a0 k rs+(ρ rs (Fin.rev ⟨js.val - a0 k rs,by omega⟩)).val at hN
              have:=bl C hz;have:=ao k hz;have:=(ρ rs (Fin.rev ⟨js.val - a0 k rs,by omega⟩)).isLt;omega
          have hd:rq=rp:=le_antisymm hT (hc ▸ le_trans hV hU);have hf:rr=rp:=le_antisymm (le_trans hU hT) (hc ▸ hV);have h1:(σ r).val < (σ p).val:=hrp;have h3:(σ s).val < (σ q).val:=hsq;rw [bg π h5 k h0 ρ r hE.1 hE.2,bg π h5 k h0 ρ p hpR.1 hpR.2] at h1;rw [bg π h5 k h0 ρ s hh.1 hh.2,bg π h5 k h0 ρ q hQ.1 hQ.2] at h3
          let mkT:=fun (j:Fin d) (he:aj k rfl j=rp) =>
            (Fin.rev ⟨j.val - a0 k rp,by have ht:=(a9 k rfl j).1;have hu:=(a9 k rfl j).2;rw [he] at ht hu;omega⟩ : Fin (k rp))
          have hA:∀ (j:Fin d) (he:aj k rfl j=rp),
              (ρ (aj k rfl j)
                (Fin.rev ⟨j.val - a0 k (aj k rfl j),
                  by have ht:=(a9 k rfl j).1;have hu:=(a9 k rfl j).2;omega⟩)).val =
              (ρ rp (mkT j he)).val:=fun j he=>by
            have vp:∀ (r':Fin (a3 C - 1)) (vs:r'=rp) (pf:j.val - a0 k r' < k r'),
                (ρ r' (Fin.rev ⟨j.val - a0 k r',pf⟩)).val =
                (ρ rp (Fin.rev ⟨j.val - a0 k rp,vs ▸ pf⟩)).val:=by rintro _ rfl _;rfl
            exact vp (aj k rfl j) he _
          have ht:(ρ rp (mkT jr hf)).val < (ρ rp (mkT jp rfl)).val:=by
            change a+af C rr+a0 k rr+(ρ (aj k rfl jr) (Fin.rev ⟨jr.val - a0 k (aj k rfl jr),by have ht:=(a9 k rfl jr).1;have hu:=(a9 k rfl jr).2;omega⟩)).val <
              a+af C rp+a0 k rp+(ρ (aj k rfl jp) (Fin.rev ⟨jp.val - a0 k (aj k rfl jp),by have ht:=(a9 k rfl jp).1;have hu:=(a9 k rfl jp).2;omega⟩)).val at h1
            have vh:af C rr=af C rp:=congrArg (af C) hf;have vi:a0 k rr=a0 k rp:=congrArg (a0 k) hf;rw [hA jr hf,hA jp rfl] at h1;omega
          have hu:(ρ rp (mkT jp rfl)).val < (ρ rp (mkT js hc)).val:=by
            change a+af C rp+a0 k rp+(ρ (aj k rfl jp) (Fin.rev ⟨jp.val - a0 k (aj k rfl jp),by have ht:=(a9 k rfl jp).1;have hu:=(a9 k rfl jp).2;omega⟩)).val <
              a+af C rs+a0 k rs+(ρ (aj k rfl js) (Fin.rev ⟨js.val - a0 k (aj k rfl js),by have ht:=(a9 k rfl js).1;have hu:=(a9 k rfl js).2;omega⟩)).val at hN
            have vh:af C rs=af C rp:=congrArg (af C) hc;have vi:a0 k rs=a0 k rp:=congrArg (a0 k) hc;rw [hA jp rfl,hA js hc] at hN;omega
          have vq:(ρ rp (mkT js hc)).val < (ρ rp (mkT jq hd)).val:=by
            change a+af C rs+a0 k rs+(ρ (aj k rfl js) (Fin.rev ⟨js.val - a0 k (aj k rfl js),by have ht:=(a9 k rfl js).1;have hu:=(a9 k rfl js).2;omega⟩)).val <
              a+af C rq+a0 k rq+(ρ (aj k rfl jq) (Fin.rev ⟨jq.val - a0 k (aj k rfl jq),by have ht:=(a9 k rfl jq).1;have hu:=(a9 k rfl jq).2;omega⟩)).val at h3
            have vh:af C rs=af C rp:=congrArg (af C) hc;have vi:a0 k rs=a0 k rp:=congrArg (a0 k) hc;have vJ:af C rq=af C rp:=congrArg (af C) hd;have vK:a0 k rq=a0 k rp:=congrArg (a0 k) hd;rw [hA js hc,hA jq hd] at h3;omega
          exact hρAv rp ⟨mkT jp rfl,mkT jq hd,mkT jr hf,mkT js hc,
            by show (mkT jp rfl).val < (mkT jq hd).val;simp only [mkT,Fin.val_rev];rw [hd] at vf;omega,
            by show (mkT jq hd).val < (mkT jr hf).val;simp only [mkT,Fin.val_rev];rw [hd] at vf;rw [hf] at vg;omega,
            by show (mkT jr hf).val < (mkT js hc).val;simp only [mkT,Fin.val_rev];rw [hf] at vg;rw [hc] at v7;omega,
            ht,hu,vq⟩
  have hO:∀ {p q r s : Fin (2*n)},p < q → q < r → r < s →
      σ r < σ p → σ p < σ s → σ s < σ q →
      (σ r).val < a ∨ (a ≤ (σ r).val ∧ (σ q).val < 2*n - a) → False:=by
    intro p q r s hpq hqr hrs hrp hps hsq hbase;have vL:(σ r).val < (σ p).val:=hrp;have v0:(σ p).val < (σ s).val:=hps;have vM:(σ s).val < (σ q).val:=hsq;rcases hbase with hrLo | ⟨hrMid,hqMid⟩
    ·
      by_cases hJ:(σ p).val < a
      · by_cases hP:(σ s).val < a
        ·
          rcases hLo_to_π p hJ with ⟨jp,hjp_ne,hπp,hp1,hp2⟩;rcases hLo_to_π r hrLo with ⟨jr,hjr_ne,hπr,hr1,hr2⟩;rcases hLo_to_π s hP with ⟨js,hjs_ne,hπs,hs1,hs2⟩;by_cases hG:(σ q).val < a
          · rcases hLo_to_π q hG with ⟨jq,_,hπq,hq1,hq2⟩
            exact hπAv ⟨jp,jq,jr,js,hj hJ hG hp1 hp2 hq1 hq2 hpq,
              hj hG hrLo hq1 hq2 hr1 hr2 hqr,hj hrLo hP hr1 hr2 hs1 hs2 hrs,
              by show (π jr).val < (π jp).val;omega,by show (π jp).val < (π js).val;omega,
              by show (π js).val < (π jq).val;omega⟩
          ·
            have hM:p.val < n - m:=by
              rcases (a7 π h5 k h0 ρ p).mp hJ with ⟨_,h⟩ | h
              · exact h
              · exfalso
                have hQ:2*n - r0 ≤ q.val:=by have : p.val < q.val:=hpq;omega
                exact hG ((a7 π h5 k h0 ρ q).mpr (Or.inr hQ))
            have hE:2*n - r0 ≤ r.val:=by
              rcases (a7 π h5 k h0 ρ r).mp hrLo with ⟨h1,h2⟩ | h
              · exfalso
                have vr:r0+d ≤ q.val ∧ q.val < n - m:=by
                  have : p.val < q.val:=hpq;have : q.val < r.val:=hqr;rcases (a7 π h5 k h0 ρ p).mp hJ with ⟨hp',_⟩ | hp'
                  · exact ⟨by omega,by omega⟩
                  · omega
                exact hG ((a7 π h5 k h0 ρ q).mpr (Or.inl vr))
              · exact h
            have hh:2*n - r0 ≤ s.val:=by have : r.val < s.val:=hrs;omega
            have hK:jp.val < pa:=by have:=hp1 hM;omega
            have hL:pa < jr.val:=by have:=hr2 hE;simp only [Fin.val_rev] at this;omega
            have hπpa:(π (π.symm ⟨a,by omega⟩)).val=a:=by simp
            exact hπAv ⟨jp,π.symm ⟨a,by omega⟩,jr,js,hK,hL,
              hj hrLo hP hr1 hr2 hs1 hs2 hrs,
              by show (π jr).val < (π jp).val;omega,by show (π jp).val < (π js).val;omega,
              by show (π js).val < (π (π.symm ⟨a,by omega⟩)).val;rw [hπpa];omega⟩
        ·
          rcases (a7 π h5 k h0 ρ r).mp hrLo with ⟨hr1,hr2⟩ | hr3
          · rcases (a7 π h5 k h0 ρ p).mp hJ with ⟨hp1,_⟩ | hp3
            · have : p.val < q.val:=hpq;have : q.val < r.val:=hqr
              have hG:(σ q).val < a:=(a7 π h5 k h0 ρ q).mpr (Or.inl ⟨by omega,by omega⟩);omega
            · have : p.val < r.val:=lt_trans hpq hqr;omega
          · have : r.val < s.val:=hrs
            exact hP ((a7 π h5 k h0 ρ s).mpr (Or.inr (by omega)))
      ·
        by_cases vC:2*n - a ≤ (σ q).val
        ·
          by_cases vD:2*n - a ≤ (σ s).val
          ·
            have v1:(σ (Fin.rev q)).val < a:=by have:=h6 q;omega
            have v2:(σ (Fin.rev s)).val < a:=by have:=h6 s;omega
            by_cases vE:2*n - a ≤ (σ p).val
            ·
              have hw:(σ (Fin.rev q)).val < a:=v1;have hB:(σ (Fin.rev s)).val < a:=v2;have hH:(σ (Fin.rev p)).val < a:=by have:=h6 p;omega
              have hF:¬ (σ (Fin.rev r)).val < a:=by have:=h6 r;omega
              rcases hLo_to_π (Fin.rev s) hB with ⟨jp,_,hπp,hp1,hp2⟩;rcases hLo_to_π (Fin.rev q) hw with ⟨jr,_,hπr,hr1,hr2⟩;rcases hLo_to_π (Fin.rev p) hH with ⟨js,_,hπs,hs1,hs2⟩
              have hM:(Fin.rev s).val < n - m:=by
                rcases (a7 π h5 k h0 ρ (Fin.rev s)).mp hB with ⟨_,h⟩ | h
                · exact h
                · exfalso
                  have : (Fin.rev s).val < (Fin.rev r).val:=Fin.rev_lt_rev.mpr hrs;exact hF ((a7 π h5 k h0 ρ (Fin.rev r)).mpr (Or.inr (by omega)))
              have hE:2*n - r0 ≤ (Fin.rev q).val:=by
                rcases (a7 π h5 k h0 ρ (Fin.rev q)).mp hw with ⟨h1,h2⟩ | h
                · exfalso
                  have ht:(Fin.rev s).val < (Fin.rev r).val:=Fin.rev_lt_rev.mpr hrs;have hu:(Fin.rev r).val < (Fin.rev q).val:=Fin.rev_lt_rev.mpr hqr;rcases (a7 π h5 k h0 ρ (Fin.rev s)).mp hB with ⟨hp',_⟩ | hp'
                  · exact hF ((a7 π h5 k h0 ρ (Fin.rev r)).mpr (Or.inl ⟨by omega,by omega⟩))
                  · omega
                · exact h
              have hh:2*n - r0 ≤ (Fin.rev p).val:=by have : (Fin.rev q).val < (Fin.rev p).val:=Fin.rev_lt_rev.mpr hpq;omega
              have hK:jp.val < pa:=by have:=hp1 hM;omega
              have hL:pa < jr.val:=by
                have:=hr2 hE;rw [Fin.rev_rev] at this;simp only [Fin.val_rev] at hE;omega
              have hπpa:(π (π.symm ⟨a,by omega⟩)).val=a:=by simp
              have:=h6 p;have:=h6 q;have:=h6 s
              exact hπAv ⟨jp,π.symm ⟨a,by omega⟩,jr,js,hK,hL,
                hj hw hH hr1 hr2 hs1 hs2 (Fin.rev_lt_rev.mpr hpq),
                by show (π jr).val < (π jp).val;omega,by show (π jp).val < (π js).val;omega,
                by show (π js).val < (π (π.symm ⟨a,by omega⟩)).val;rw [hπpa];omega⟩
            ·
              have va:¬ (σ (Fin.rev p)).val < a:=by have:=h6 p;omega
              rcases (a7 π h5 k h0 ρ (Fin.rev q)).mp v1 with ⟨hr1,hr2⟩ | hr3
              · rcases (a7 π h5 k h0 ρ (Fin.rev s)).mp v2 with ⟨hp1,_⟩ | hp3
                · have ht:(Fin.rev s).val < (Fin.rev r).val:=Fin.rev_lt_rev.mpr hrs
                  have hu:(Fin.rev r).val < (Fin.rev q).val:=Fin.rev_lt_rev.mpr hqr
                  have hw:(σ (Fin.rev r)).val < a :=
                    (a7 π h5 k h0 ρ (Fin.rev r)).mpr (Or.inl ⟨by omega,by omega⟩)
                  have:=h6 r;omega
                · have : (Fin.rev s).val < (Fin.rev q).val:=Fin.rev_lt_rev.mpr (lt_trans hqr hrs);omega
              · have : (Fin.rev q).val < (Fin.rev p).val:=Fin.rev_lt_rev.mpr hpq
                exact va ((a7 π h5 k h0 ρ (Fin.rev p)).mpr (Or.inr (by omega)))
          ·
            have vb:(σ (Fin.rev q)).val < a:=by have:=h6 q;omega
            have vt:n+m ≤ q.val:=by
              rcases (a7 π h5 k h0 ρ (Fin.rev q)).mp vb with ⟨h1,h2⟩ | h3
              · simp only [Fin.val_rev] at h1 h2;omega
              ·
                simp only [Fin.val_rev] at h3
                rcases hb p (by omega) (by omega) with ⟨hp1,_⟩ | ⟨hp1,_⟩ | ⟨hp1,_⟩ <;>
                  (have:p.val < q.val:=hpq;omega)
            have vu:2*n - r0 ≤ r.val:=by
              rcases (a7 π h5 k h0 ρ r).mp hrLo with ⟨_,hr2⟩ | hr3
              · have : q.val < r.val:=hqr;omega
              · exact hr3
            rcases hb s (by omega) (by omega) with ⟨_,hs2⟩ | ⟨_,hs2⟩ | ⟨_,hs2⟩ <;>
              (have:r.val < s.val:=hrs;omega)
        ·
          have vN:r0+d ≤ r.val ∧ r.val < n - m:=by
            rcases (a7 π h5 k h0 ρ r).mp hrLo with h | hr3
            · exact h
            · rcases hb s (by omega) (by omega) with ⟨_,hs2⟩ | ⟨_,hs2⟩ | ⟨_,hs2⟩ <;>
                (have:r.val < s.val:=hrs;omega)
          have hW:r0 ≤ p.val ∧ p.val < r0+d:=by
            rcases hb p (by omega) (by omega) with h | ⟨h,_⟩ | ⟨h,_⟩
            · exact h
            · have : p.val < r.val:=lt_trans hpq hqr;omega
            · have : p.val < r.val:=lt_trans hpq hqr;omega
          have vk:r0 ≤ q.val ∧ q.val < r0+d:=by
            rcases hb q (by omega) (by omega) with h | ⟨h,_⟩ | ⟨h,_⟩
            · exact h
            · have : q.val < r.val:=hqr;omega
            · have : q.val < r.val:=hqr;omega
          have vm:n ≤ (σ p).val:=by
            have:=bi π C k h0 ρ (by omega) (by omega) hW.2;change (ay π C k h0 ρ p).val ≥ n;unfold ay;rw [dif_pos (by omega)];exact this.1
          rcases hb s (by omega) (by omega) with ⟨_,hs2⟩ | hsC | hh
          · have : r.val < s.val:=hrs;omega
          ·
            have:=h6 p;have:=h6 q;have:=h6 s
            exact hg (x:=Fin.rev s) (y:=Fin.rev q) (z:=Fin.rev p)
              ⟨by simp only [Fin.val_rev];omega,by simp only [Fin.val_rev];omega⟩
              ⟨by simp only [Fin.val_rev];omega,by simp only [Fin.val_rev];omega⟩
              (Fin.rev_lt_rev.mpr hpq) (by omega) (by omega)
              ⟨by simp only [Fin.val_rev];omega,by simp only [Fin.val_rev];omega⟩
          ·
            rw [bg π h5 k h0 ρ s hh.1 hh.2] at v0;set js:Fin d:=⟨(Fin.rev s).val - r0,by simp only [Fin.val_rev];omega⟩;set rs:=aj k rfl js;have v7:a0 k rs ≤ js.val ∧ js.val < a0 k rs+k rs:=a9 k rfl js;change (σ p).val < a+af C rs+a0 k rs+(ρ rs (Fin.rev ⟨js.val - a0 k rs,by omega⟩)).val at v0;have:=(ar C rs).2.1;have:=aa k rs;have:=(ρ rs (Fin.rev ⟨js.val - a0 k rs,by omega⟩)).isLt;omega
    ·
      have v8:¬ (r0 ≤ p.val ∧ p.val < r0+d ∧ 2*n - (r0+d) ≤ s.val ∧ s.val < 2*n - r0):=by
        rintro ⟨hp1,hp2,hs1,hs2⟩;have vv:=(bi π C k h0 ρ (by omega) (by omega) hp2).1
        have vw:(σ p).val=(c0 π C k h0 ρ p.val (by omega)).val:=by
          change (ay π C k h0 ρ p).val = _;unfold ay;rw [dif_pos (by omega)]
        rw [bg π h5 k h0 ρ s hs1 hs2] at v0;set js:Fin d:=⟨(Fin.rev s).val - r0,by simp only [Fin.val_rev];omega⟩;set rs:=aj k rfl js;have v7:a0 k rs ≤ js.val ∧ js.val < a0 k rs+k rs:=a9 k rfl js;change (σ p).val < a+af C rs+a0 k rs+(ρ rs (Fin.rev ⟨js.val - a0 k rs,by omega⟩)).val at v0;have:=(ar C rs).2.1;have:=aa k rs;have:=(ρ rs (Fin.rev ⟨js.val - a0 k rs,by omega⟩)).isLt;omega
      rcases hb p (by omega) (by omega) with hM | hpM | hpR
      ·
        have hI:∀ x : Fin (2*n),x.val ≤ s.val → a ≤ (σ x).val → (σ x).val < 2*n - a →
            (n - m ≤ (Fin.rev x).val ∧ (Fin.rev x).val < n+m) ∨
            (2*n - (r0+d) ≤ (Fin.rev x).val ∧ (Fin.rev x).val < 2*n - r0):=fun x hxs hx1 hx2=>by
          rcases hb x hx1 hx2 with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
          · exact Or.inr ⟨by simp only [Fin.val_rev];omega,by simp only [Fin.val_rev];omega⟩
          · exact Or.inl ⟨by simp only [Fin.val_rev];omega,by simp only [Fin.val_rev];omega⟩
          · exfalso
            rcases hb s (by omega) (by omega) with ⟨_,hs2⟩ | ⟨_,hs2⟩ | hh
            · omega
            · omega
            · exact v8 ⟨hM.1,hM.2,hh.1,hh.2⟩
        have hn:∀ {x y : Fin (2*n)},σ x < σ y → σ (Fin.rev y) < σ (Fin.rev x):=fun {x y} h=>by
          rw [bk π h5 k h0 ρ x,bk π h5 k h0 ρ y];exact Fin.rev_lt_rev.mpr h
        exact hk (Fin.rev_lt_rev.mpr hrs) (Fin.rev_lt_rev.mpr hqr) (Fin.rev_lt_rev.mpr hpq)
          (hn hsq) (hn hps) (hn hrp)
          (hI s (le_refl _) (by omega) (by omega))
          (hI r (le_of_lt hrs) (by omega) (by omega))
          (hI q (le_of_lt (lt_trans hqr hrs)) (by omega) (by omega))
          (hI p (le_of_lt (lt_trans (lt_trans hpq hqr) hrs)) (by omega) (by omega))
      · have hC:∀ x : Fin (2*n),p.val ≤ x.val → a ≤ (σ x).val → (σ x).val < 2*n - a →
            (n - m ≤ x.val ∧ x.val < n+m) ∨ (2*n - (r0+d) ≤ x.val ∧ x.val < 2*n - r0):=fun x hpx hx1 hx2 =>
          (hb x hx1 hx2).resolve_left (fun h=>by omega)
        exact hk hpq hqr hrs hrp hps hsq (Or.inl hpM)
          (hC q (le_of_lt hpq) (by omega) (by omega))
          (hC r (le_of_lt (lt_trans hpq hqr)) (by omega) (by omega))
          (hC s (le_of_lt (lt_trans (lt_trans hpq hqr) hrs)) (by omega) (by omega))
      · have hC:∀ x : Fin (2*n),p.val ≤ x.val → a ≤ (σ x).val → (σ x).val < 2*n - a →
            (n - m ≤ x.val ∧ x.val < n+m) ∨ (2*n - (r0+d) ≤ x.val ∧ x.val < 2*n - r0):=fun x hpx hx1 hx2 =>
          (hb x hx1 hx2).resolve_left (fun h=>by omega)
        exact hk hpq hqr hrs hrp hps hsq (Or.inr hpR)
          (hC q (le_of_lt hpq) (by omega) (by omega))
          (hC r (le_of_lt (lt_trans hpq hqr)) (by omega) (by omega))
          (hC s (le_of_lt (lt_trans (lt_trans hpq hqr) hrs)) (by omega) (by omega))
  rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩;by_cases h1:(σ r).val < a
  · exact hO hpq hqr hrs hrp hps hsq (Or.inl h1)
  · by_cases h2:(σ q).val < 2*n - a
    · exact hO hpq hqr hrs hrp hps hsq (Or.inr ⟨by omega,h2⟩)
    ·
      have hn:∀ {x y : Fin (2*n)},σ x < σ y → σ (Fin.rev y) < σ (Fin.rev x):=fun {x y} h=>by
        rw [bk π h5 k h0 ρ x,bk π h5 k h0 ρ y];exact Fin.rev_lt_rev.mpr h
      have hR:(σ (Fin.rev q)).val < a:=by have:=h6 q;omega
      exact hO (Fin.rev_lt_rev.mpr hrs) (Fin.rev_lt_rev.mpr hqr) (Fin.rev_lt_rev.mpr hpq)
        (hn hsq) (hn hps) (hn hrp) (Or.inl hR)
lemma kr {n a m : ℕ} (ha:1 ≤ a) {π:Pm (Fin (a+1))}
    (hπAv:Avoids2413 π) (hπInd:b3 π)
    {C:Pm (Fin (2*m))} (h0:RCInvariant C) (h5:Avoids2413 C)
    (k:Fin (a3 C - 1) → ℕ) (h1:a+m + ∑ r,k r=n)
    {ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r))} (hρAv : ∀ r,Avoids2413 (ρ r)) :
    b3 (au π h0 k h1 ρ):=by
  rw [gm (by omega) (bk π h0 k h1 ρ)
      (gy ha hπAv h0 h5 k h1 hρAv)]
  have hb:=bt ha hπAv hπInd;set p0:=(π.symm ⟨0,by omega⟩).val;set pa:=(π.symm ⟨a,by omega⟩).val;have h6:pa ≤ a:=by have:=(π.symm ⟨a,by omega⟩).isLt;omega
  set r0:=a - pa;set d:=∑ r,k r;let i0:Fin (2*n):=⟨r0+d + p0,by omega⟩
  have h2:au π h0 k h1 ρ i0=⟨0,by omega⟩:=by
    apply fe;rw [bx π h0 k h1 ρ i0 (by dsimp [i0];omega) (by dsimp [i0];omega)]
    have h3:(⟨i0.val - (r0+d),by dsimp [i0];omega⟩ : Fin (a+1)) =
        π.symm ⟨0,by omega⟩:=fe (by dsimp [i0,p0];omega)
    rw [h3];simp
  have h4:(au π h0 k h1 ρ).symm ⟨0,by omega⟩=i0:=by
    rw [← h2,Equiv.symm_apply_apply]
  rw [h4];dsimp [i0];omega
lemma kl {n a₁ a₂ m₁ m₂ : ℕ} (ha₁:1 ≤ a₁) (ha₂:1 ≤ a₂)
    {π₁:Pm (Fin (a₁+1))} (hπ₁Av:Avoids2413 π₁) (hπ₁Ind:b3 π₁)
    {π₂:Pm (Fin (a₂+1))} (hπ₂Av:Avoids2413 π₂) (hπ₂Ind:b3 π₂)
    {C₁:Pm (Fin (2*m₁))} (hC₁RC:RCInvariant C₁) (hC₁Ind:cu C₁)
    {C₂:Pm (Fin (2*m₂))} (hC₂RC:RCInvariant C₂) (hC₂Ind:cu C₂)
    {k₁:Fin (a3 C₁ - 1) → ℕ} (hs₁:a₁+m₁+∑ r,k₁ r=n)
    {k₂:Fin (a3 C₂ - 1) → ℕ} (hs₂:a₂+m₂+∑ r,k₂ r=n)
    {ρ₁:(r : Fin (a3 C₁ - 1)) → Pm (Fin (k₁ r))}
    {ρ₂:(r : Fin (a3 C₂ - 1)) → Pm (Fin (k₂ r))}
    (h5:au π₁ hC₁RC k₁ hs₁ ρ₁=au π₂ hC₂RC k₂ hs₂ ρ₂) :
    ∃ (hm:m₁=m₂) (_hC : ∀ i : Fin (2*m₁),(C₁ i).val=(C₂ ⟨i.val,by omega⟩).val)
      (ha:a₁=a₂) (_hπ : ∀ i : Fin (a₁+1),(π₁ i).val=(π₂ ⟨i.val,by omega⟩).val),
      (∀ r : Fin (a3 C₁ - 1),∃ hr : r.val < a3 C₂ - 1,k₁ r=k₂ ⟨r.val,hr⟩) ∧
      (∀ (r:Fin (a3 C₁ - 1)) (hr:r.val < a3 C₂ - 1) (t:ℕ) (ht₁:t < k₁ r)
        (ht₂:t < k₂ ⟨r.val,hr⟩),(ρ₁ r ⟨t,ht₁⟩).val=(ρ₂ ⟨r.val,hr⟩ ⟨t,ht₂⟩).val):=by
  have h0a₁:=bt ha₁ hπ₁Av hπ₁Ind;have h0a₂:=bt ha₂ hπ₂Av hπ₂Ind
  have hD:m₁=m₂:=by
    by_contra hne
    suffices h6 : ∀ {a₁' a₂' m₁' m₂' : ℕ} (ha₁':1 ≤ a₁') (ha₂':1 ≤ a₂')
        {π₁':Pm (Fin (a₁'+1))} (hπ₁Av':Avoids2413 π₁') (hπ₁Ind':b3 π₁')
        {π₂':Pm (Fin (a₂'+1))} (hπ₂Av':Avoids2413 π₂') (hπ₂Ind':b3 π₂')
        {C₁':Pm (Fin (2*m₁'))} (hC₁RC':RCInvariant C₁')
        {C₂':Pm (Fin (2*m₂'))} (hC₂RC':RCInvariant C₂') (hC₂Ind':cu C₂')
        {k₁':Fin (a3 C₁' - 1) → ℕ} (hs₁':a₁'+m₁'+∑ r,k₁' r=n)
        {k₂':Fin (a3 C₂' - 1) → ℕ} (hs₂':a₂'+m₂'+∑ r,k₂' r=n)
        {ρ₁':(r : Fin (a3 C₁' - 1)) → Pm (Fin (k₁' r))}
        {ρ₂':(r : Fin (a3 C₂' - 1)) → Pm (Fin (k₂' r))},
        au π₁' hC₁RC' k₁' hs₁' ρ₁'=au π₂' hC₂RC' k₂' hs₂' ρ₂' → m₁' < m₂' → False by
      rcases lt_or_gt_of_ne hne with h | h
      · exact h6 ha₁ ha₂ hπ₁Av hπ₁Ind hπ₂Av hπ₂Ind hC₁RC hC₂RC hC₂Ind hs₁ hs₂ h5 h
      · exact h6 ha₂ ha₁ hπ₂Av hπ₂Ind hπ₁Av hπ₁Ind hC₂RC hC₁RC hC₁Ind hs₂ hs₁ h5.symm h
    intro a₁' a₂' m₁' m₂' ha₁' ha₂' π₁' hπ₁Av' hπ₁Ind' π₂' hπ₂Av' hπ₂Ind' C₁' hC₁RC' C₂' hC₂RC' hC₂Ind'
      k₁' hs₁' k₂' hs₂' ρ₁' ρ₂' heq' hmlt
    have v4:=bt ha₁' hπ₁Av' hπ₁Ind';have v5:=bt ha₂' hπ₂Av' hπ₂Ind';let p01:=(π₁'.symm ⟨0,by omega⟩).val;let pa1:=(π₁'.symm ⟨a₁',by omega⟩).val;let p02:=(π₂'.symm ⟨0,by omega⟩).val;let pa2:=(π₂'.symm ⟨a₂',by omega⟩).val;have hX:pa1 ≤ a₁':=by have:=(π₁'.symm ⟨a₁',by omega⟩).isLt;omega
    have hY:pa2 ≤ a₂':=by have:=(π₂'.symm ⟨a₂',by omega⟩).isLt;omega
    let r01:=a₁' - pa1;let d1:=∑ r,k₁' r;let r02:=a₂' - pa2;let d2:=∑ r,k₂' r
    have hS:r01+d1+p01=r02+d2+p02:=by
      have h1:(au π₁' hC₁RC' k₁' hs₁' ρ₁' ⟨r01+d1+p01,by omega⟩).val=0:=by
        rw [bx π₁' hC₁RC' k₁' hs₁' ρ₁' _ (by dsimp;omega) (by dsimp;omega)]
        have : (⟨r01+d1+p01 - (r01+d1),by have:=(π₁'.symm ⟨a₁',by omega⟩).isLt;omega⟩ : Fin (a₁'+1)) =
            π₁'.symm ⟨0,by omega⟩:=fe (by dsimp [p01];omega)
        rw [this];simp
      have h2:(au π₂' hC₂RC' k₂' hs₂' ρ₂' ⟨r02+d2+p02,by omega⟩).val=0:=by
        rw [bx π₂' hC₂RC' k₂' hs₂' ρ₂' _ (by dsimp;omega) (by dsimp;omega)]
        have : (⟨r02+d2+p02 - (r02+d2),by have:=(π₂'.symm ⟨a₂',by omega⟩).isLt;omega⟩ : Fin (a₂'+1)) =
            π₂'.symm ⟨0,by omega⟩:=fe (by dsimp [p02];omega)
        rw [this];simp
      rw [heq'] at h1;have:=(au π₂' hC₂RC' k₂' hs₂' ρ₂').injective (fe (h1.trans h2.symm));exact Fin.mk.inj this
    have he:∀ i j : Fin (2*m₂'),i.val < m₂' - m₁' → m₂' - m₁' ≤ j.val →
        (C₂' i).val < (C₂' j).val:=fun i j hi hj=>by
      let xi:Fin (2*n):=⟨n - m₂'+i.val,by omega⟩;let xj:Fin (2*n):=⟨n - m₂'+j.val,by omega⟩
      have hσi_lt:(au π₁' hC₁RC' k₁' hs₁' ρ₁' xi).val < a₁' :=
        (a7 π₁' hC₁RC' k₁' hs₁' ρ₁' xi).mpr (Or.inl ⟨by dsimp [xi];omega,by dsimp [xi];omega⟩)
      have hσj_ge:a₁' ≤ (au π₁' hC₁RC' k₁' hs₁' ρ₁' xj).val:=by
        by_contra h6;push Not at h6;rcases (a7 π₁' hC₁RC' k₁' hs₁' ρ₁' xj).mp h6 with ⟨_,h2⟩ | h3
        · dsimp [xj] at h2;omega
        · dsimp [xj] at h3;omega
      have hb:(au π₂' hC₂RC' k₂' hs₂' ρ₂' xi).val < (au π₂' hC₂RC' k₂' hs₂' ρ₂' xj).val:=by
        rw [← heq'];omega
      rw [ac π₂' hC₂RC' k₂' hs₂' ρ₂' xi (by dsimp [xi];omega) (by dsimp [xi];omega),
          ac π₂' hC₂RC' k₂' hs₂' ρ₂' xj (by dsimp [xj];omega) (by dsimp [xj];omega)] at hb
      have hg:(⟨xi.val - (n - m₂'),by dsimp [xi];omega⟩ : Fin (2*m₂'))=i:=fe (by dsimp [xi];omega);have hh:(⟨xj.val - (n - m₂'),by dsimp [xj];omega⟩ : Fin (2*m₂'))=j:=fe (by dsimp [xj];omega);rw [hg,hh] at hb;by_contra hge;push Not at hge;have:=d8 C₂' k₂' hge;omega
    refine hC₂Ind' (m₂' - m₁') ⟨by omega,by omega,fun i hi => ?_⟩
    by_contra hge;push Not at hge
    have hT:univ.filter (fun j : Fin (2*m₂')=>(C₂' j).val < m₂' - m₁') ⊆
        (univ.filter (fun j : Fin (2*m₂')=>j.val < m₂' - m₁')).erase i:=by
      intro j hj;simp only [mf,mu,ta,mem_erase] at hj ⊢;refine ⟨fun h=>by subst h;omega,?_⟩
      by_contra hge';have:=he i j hi (by omega);omega
    have hk:(univ.filter (fun j : Fin (2*m₂')=>(C₂' j).val < m₂' - m₁')).card=m₂' - m₁':=by
      have : (univ.filter (fun j : Fin (2*m₂')=>(C₂' j).val < m₂' - m₁')).card=(range (m₂' - m₁')).card:=by
        refine card_bij (fun j _ => (C₂' j).val) ?_ ?_ ?_
        · intro j hj;simp only [mf,mu,ta] at hj;exact mr.mpr hj
        · intro _ _ _ _ h;exact C₂'.injective (fe h)
        · intro v hv;rw [mr] at hv
          exact ⟨C₂'.symm ⟨v,by omega⟩,by simp [hv],by simp⟩
      rw [this,card_range]
    have hn:(univ.filter (fun j : Fin (2*m₂')=>j.val < m₂' - m₁')).card=m₂' - m₁':=by
      have : (univ.filter (fun j : Fin (2*m₂')=>j.val < m₂' - m₁')).card=(range (m₂' - m₁')).card:=by
        refine card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj;simp only [mf,mu,ta] at hj;exact mr.mpr hj
        · intro _ _ _ _ h;exact fe h
        · intro v hv;rw [mr] at hv
          exact ⟨⟨v,by omega⟩,by simp [hv],rfl⟩
      rw [this,card_range]
    have hp:i ∈ univ.filter (fun j : Fin (2*m₂')=>j.val < m₂' - m₁'):=by simp [hi]
    have hZ:=card_le_card hT;rw [hk,card_erase_of_mem hp,hn] at hZ;omega
  subst hD
  have hE:C₁=C₂:=by
    have hF:C₁=dn (fun i=>(C₂ i).val) (fun _ _ h=>C₂.injective (fe h)):=by
      refine da C₁ (fun _ _ h=>C₂.injective (fe h)) fun i j => ?_
      have hU:∀ x y : Fin (2*m₁),C₁ x < C₁ y ↔
          au π₁ hC₁RC k₁ hs₁ ρ₁ ⟨n - m₁+x.val,by omega⟩ <
          au π₁ hC₁RC k₁ hs₁ ρ₁ ⟨n - m₁+y.val,by omega⟩:=fun x y=>by
        change (C₁ x).val < (C₁ y).val ↔ (au π₁ hC₁RC k₁ hs₁ ρ₁ _).val < (au π₁ hC₁RC k₁ hs₁ ρ₁ _).val
        rw [ac π₁ hC₁RC k₁ hs₁ ρ₁ _ (by dsimp;omega) (by dsimp;omega),
            ac π₁ hC₁RC k₁ hs₁ ρ₁ _ (by dsimp;omega) (by dsimp;omega)]
        have hx:(⟨n - m₁+x.val - (n - m₁),by omega⟩ : Fin (2*m₁))=x:=fe (by dsimp;omega);have hy:(⟨n - m₁+y.val - (n - m₁),by omega⟩ : Fin (2*m₁))=y:=fe (by dsimp;omega);rw [hx,hy]
        exact ⟨fun h=>by have:=d8 C₁ k₁ (le_of_lt h);omega,
          fun h=>by by_contra hge;have:=d8 C₁ k₁ (by omega : (C₁ y).val ≤ (C₁ x).val);omega⟩
      have hG:∀ x y : Fin (2*m₁),C₂ x < C₂ y ↔
          au π₂ hC₂RC k₂ hs₂ ρ₂ ⟨n - m₁+x.val,by omega⟩ <
          au π₂ hC₂RC k₂ hs₂ ρ₂ ⟨n - m₁+y.val,by omega⟩:=fun x y=>by
        change (C₂ x).val < (C₂ y).val ↔ (au π₂ hC₂RC k₂ hs₂ ρ₂ _).val < (au π₂ hC₂RC k₂ hs₂ ρ₂ _).val
        rw [ac π₂ hC₂RC k₂ hs₂ ρ₂ _ (by dsimp;omega) (by dsimp;omega),
            ac π₂ hC₂RC k₂ hs₂ ρ₂ _ (by dsimp;omega) (by dsimp;omega)]
        have hx:(⟨n - m₁+x.val - (n - m₁),by omega⟩ : Fin (2*m₁))=x:=fe (by dsimp;omega);have hy:(⟨n - m₁+y.val - (n - m₁),by omega⟩ : Fin (2*m₁))=y:=fe (by dsimp;omega);rw [hx,hy]
        exact ⟨fun h=>by have:=d8 C₂ k₂ (le_of_lt h);omega,
          fun h=>by by_contra hge;have:=d8 C₂ k₂ (by omega : (C₂ y).val ≤ (C₂ x).val);omega⟩
      rw [hU i j,h5,← hG i j];rfl
    exact hF.trans (da C₂ (fun _ _ h=>C₂.injective (fe h)) (fun _ _ => Iff.rfl)).symm
  subst hE
  have hH:a₁=a₂:=by
    by_cases v0:m₁=0
    · subst v0
      have v6:a3 C₁ - 1=0:=by
        have v1:C₁=1:=by ext i;exact Fin.elim0 i
        rw [v1,f0]
      have v7:∑ r : Fin (a3 C₁ - 1),k₁ r=0 :=
        sz fun r _ => by have:=r.isLt;omega
      have v8:∑ r : Fin (a3 C₁ - 1),k₂ r=0 :=
        sz fun r _ => by have:=r.isLt;omega
      omega
    · let x0:Fin (2*n):=⟨n - m₁+(C₁.symm ⟨0,by omega⟩).val,by have:=(C₁.symm ⟨0,by omega⟩).isLt;omega⟩
      have hq:=congrArg (fun τ=>(τ x0).val) h5
      rw [ac π₁ hC₁RC k₁ hs₁ ρ₁ x0 (by dsimp [x0];omega) (by dsimp [x0];have:=(C₁.symm ⟨0,by omega⟩).isLt;omega),
          ac π₂ hC₂RC k₂ hs₂ ρ₂ x0 (by dsimp [x0];omega) (by dsimp [x0];have:=(C₁.symm ⟨0,by omega⟩).isLt;omega)] at hq
      have hc:(⟨x0.val - (n - m₁),by dsimp [x0];have:=(C₁.symm ⟨0,by omega⟩).isLt;omega⟩ : Fin (2*m₁)) =
          C₁.symm ⟨0,by omega⟩:=fe (by dsimp [x0];omega)
      rw [hc] at hq;simp only [Equiv.apply_symm_apply,kj] at hq;omega
  subst hH
  have hI:k₁=k₂:=by
    have ht:∀ r : Fin (a3 C₁ - 1),af C₁ r < m₁ →
        ∑ s ∈ univ.filter (fun s : Fin (a3 C₁ - 1)=>s ≤ r),k₁ s =
        ∑ s ∈ univ.filter (fun s : Fin (a3 C₁ - 1)=>s ≤ r),k₂ s:=by
      intro r hrlt;let v:Fin (2*m₁):=⟨af C₁ r,by omega⟩;let xv:Fin (2*n):=⟨n - m₁+(C₁.symm v).val,by have:=(C₁.symm v).isLt;omega⟩;have h0:=congrArg (fun τ=>(τ xv).val) h5
      rw [ac π₁ hC₁RC k₁ hs₁ ρ₁ xv (by dsimp [xv];omega) (by dsimp [xv];have:=(C₁.symm v).isLt;omega),
          ac π₂ hC₂RC k₂ hs₂ ρ₂ xv (by dsimp [xv];omega) (by dsimp [xv];have:=(C₁.symm v).isLt;omega)] at h0
      have hc:(⟨xv.val - (n - m₁),by dsimp [xv];have:=(C₁.symm v).isLt;omega⟩ : Fin (2*m₁))=C₁.symm v :=
        fe (by dsimp [xv];omega)
      rw [hc,Equiv.apply_symm_apply] at h0
      have hM:∀ k : Fin (a3 C₁ - 1) → ℕ,
          c7 C₁ k v.val=∑ s ∈ univ.filter (fun s : Fin (a3 C₁ - 1)=>s ≤ r),k s:=fun k=>by
        unfold c7
        have h2:∑ s : Fin (a3 C₁ - 1),(if 2*m₁ - af C₁ s ≤ v.val then k s else 0)=0 :=
          sz fun s _ => by have:=(ar C₁ s).2.1;rw [if_neg (by dsimp [v];omega)]
        rw [h2,add_zero,← sum_filter];congr 1;ext s;simp only [mf,mu,ta,v];exact (bl C₁).le_iff_le
      rw [hM k₁,hM k₂] at h0;omega
    have hu:∀ (i:ℕ) (hi:i < a3 C₁ - 1),k₁ ⟨i,hi⟩=k₂ ⟨i,hi⟩:=by
      intro i;induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi;by_cases h6:af C₁ ⟨i,hi⟩ < m₁
        · have hV:=ht ⟨i,hi⟩ h6
          have h4:∀ k : Fin (a3 C₁ - 1) → ℕ,
              ∑ s ∈ univ.filter (fun s : Fin (a3 C₁ - 1)=>s ≤ ⟨i,hi⟩),k s =
              k ⟨i,hi⟩+∑ s ∈ univ.filter (fun s : Fin (a3 C₁ - 1)=>s < ⟨i,hi⟩),k s:=fun k=>by
            have hd:univ.filter (fun s : Fin (a3 C₁ - 1)=>s ≤ ⟨i,hi⟩) =
                insert ⟨i,hi⟩ (univ.filter (fun s : Fin (a3 C₁ - 1)=>s < ⟨i,hi⟩)):=by
              ext s;simp only [mf,mu,ta,mem_insert];exact le_iff_eq_or_lt
            rw [hd,sum_insert (by simp)]
          rw [h4 k₁,h4 k₂] at hV
          have hJ:∑ s ∈ univ.filter (fun s : Fin (a3 C₁ - 1)=>s < ⟨i,hi⟩),k₁ s =
              ∑ s ∈ univ.filter (fun s : Fin (a3 C₁ - 1)=>s < ⟨i,hi⟩),k₂ s :=
            cg rfl fun s hs=>by
              simp only [mf,mu,ta] at hs;exact ih s.val hs s.isLt
          omega
        ·
          have hK:∀ s : Fin (a3 C₁ - 1),s ≠ ⟨i,hi⟩ → s.val < i:=fun s hs=>by
            by_contra hge;have hN:(⟨i,hi⟩ : Fin (a3 C₁ - 1)) < s:=lt_of_le_of_ne (by show i ≤ s.val;omega) hs.symm;have:=bl C₁ hN;have:=(ar C₁ s).2.1;omega
          have h4:∀ k : Fin (a3 C₁ - 1) → ℕ,
              ∑ s : Fin (a3 C₁ - 1),k s =
              k ⟨i,hi⟩+∑ s ∈ univ.erase ⟨i,hi⟩,k s:=fun k=>by
            rw [add_sum_erase _ _ (mu _)]
          have hf:∑ s,k₁ s=∑ s,k₂ s:=by omega
          rw [h4 k₁,h4 k₂] at hf
          have hJ:∑ s ∈ univ.erase ⟨i,hi⟩,k₁ s=∑ s ∈ univ.erase ⟨i,hi⟩,k₂ s :=
            cg rfl fun s hs=>ih s.val (hK s (mem_erase.mp hs).1) s.isLt
          omega
    funext r;exact hu r.val r.isLt
  subst hI;set pa₁:=(π₁.symm ⟨a₁,by omega⟩).val;set pa₂:=(π₂.symm ⟨a₁,by omega⟩).val
  have hw:pa₁=pa₂:=by
    have hz:∀ (π:Pm (Fin (a₁+1))) (hs:a₁+m₁+∑ r,k₁ r=n)
        (ρ:(r : Fin (a3 C₁ - 1)) → Pm (Fin (k₁ r))),
        (univ.filter (fun x : Fin (2*n)=>x.val < n - m₁ ∧ (au π hC₁RC k₁ hs ρ x).val < a₁)).card =
        (π.symm ⟨a₁,by omega⟩).val:=fun π hs ρ=>by
      have hd:univ.filter (fun x : Fin (2*n)=>x.val < n - m₁ ∧ (au π hC₁RC k₁ hs ρ x).val < a₁) =
          univ.filter (fun x : Fin (2*n)=>(a₁ - (π.symm ⟨a₁,by omega⟩).val)+∑ r,k₁ r ≤ x.val ∧ x.val < n - m₁):=by
        ext x;simp only [mf,mu,ta,a7];constructor
        · rintro ⟨h1,⟨h2,_⟩ | h3⟩
          · exact ⟨h2,h1⟩
          · omega
        · rintro ⟨h1,h2⟩;exact ⟨h2,Or.inl ⟨h1,h2⟩⟩
      rw [hd]
      have hW:(univ.filter (fun x : Fin (2*n) =>
            (a₁ - (π.symm ⟨a₁,by omega⟩).val)+∑ r,k₁ r ≤ x.val ∧ x.val < n - m₁)).card =
          (Ico ((a₁ - (π.symm ⟨a₁,by omega⟩).val)+∑ r,k₁ r) (n - m₁)).card:=by
        refine card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx;simp only [mf,mu,ta] at hx;exact mem_Ico.mpr hx
        · intro _ _ _ _ h;exact fe h
        · intro v hv;rw [mem_Ico] at hv;exact ⟨⟨v,by omega⟩,by simp [hv.1,hv.2],rfl⟩
      rw [hW,Nat.card_Ico];have:=(π.symm ⟨a₁,by omega⟩).isLt;omega
    change (π₁.symm ⟨a₁,by omega⟩).val=(π₂.symm ⟨a₁,by omega⟩).val;rw [← hz π₁ hs₁ ρ₁,← hz π₂ hs₂ ρ₂,h5]
  have hpa₁_le:pa₁ ≤ a₁:=by have:=(π₁.symm ⟨a₁,by omega⟩).isLt;omega
  have hπ_eq:∀ i : Fin (a₁+1),(π₁ i).val=(π₂ i).val:=fun i=>by
    rcases lt_trichotomy i.val pa₁ with h6 | heq_i | hN
    · let x:Fin (2*n):=⟨(a₁ - pa₁)+(∑ r,k₁ r)+i.val,by omega⟩
      have h0:=congrArg (fun τ=>(τ x).val) h5
      rw [bx π₁ hC₁RC k₁ hs₁ ρ₁ x (by dsimp [x];omega) (by dsimp [x];omega),
          bx π₂ hC₂RC k₁ hs₂ ρ₂ x (by dsimp [x];omega) (by dsimp [x];omega)] at h0
      have hA:(⟨x.val - ((a₁ - pa₁)+∑ r,k₁ r),by dsimp [x];omega⟩ : Fin (a₁+1))=i :=
        fe (by dsimp [x];omega)
      have hB:(⟨x.val - ((a₁ - pa₂)+∑ r,k₁ r),by dsimp [x];omega⟩ : Fin (a₁+1))=i :=
        fe (by dsimp [x];omega)
      rw [hA,hB] at h0;exact h0
    · have hA:i=π₁.symm ⟨a₁,by omega⟩:=fe heq_i
      have hB:i=π₂.symm ⟨a₁,by omega⟩:=fe (heq_i.trans hw)
      conv_lhs=>rw [hA];rw [Equiv.apply_symm_apply]
      conv_rhs=>rw [hB];rw [Equiv.apply_symm_apply]
    · let x:Fin (2*n):=⟨a₁ - i.val,by omega⟩
      have h0:=congrArg (fun τ=>(τ x).val) h5
      rw [fs π₁ hC₁RC k₁ hs₁ ρ₁ x (by dsimp [x];omega),
          fs π₂ hC₂RC k₁ hs₂ ρ₂ x (by dsimp [x];omega)] at h0
      have v2:(⟨a₁ - x.val,by omega⟩ : Fin (a₁+1))=i:=fe (by dsimp [x];omega);rw [v2] at h0;have:=(π₁ i).isLt;have:=(π₂ i).isLt;omega
  refine ⟨rfl,fun _ => rfl,rfl,hπ_eq,fun r=>⟨r.isLt,rfl⟩,fun r _ t ht₁ ht₂ => ?_⟩
  have v3:=aa k₁ r;let j:Fin (∑ r,k₁ r):=⟨a0 k₁ r+(k₁ r - 1 - t),by omega⟩;let x:Fin (2*n):=⟨2*n - 1 - ((a₁ - pa₁)+j.val),by omega⟩;have h0:=congrArg (fun τ=>(τ x).val) h5
  rw [bg π₁ hC₁RC k₁ hs₁ ρ₁ x (by dsimp [x,j];omega) (by dsimp [x,j];omega),
      bg π₂ hC₂RC k₁ hs₂ ρ₂ x (by dsimp [x,j];omega) (by dsimp [x,j];omega)] at h0
  have hO:(⟨(Fin.rev x).val - (a₁ - pa₁),by simp only [Fin.val_rev];dsimp [x];omega⟩ : Fin (∑ r,k₁ r))=j :=
    fe (by simp only [Fin.val_rev];dsimp [x,j];omega)
  have hP:(⟨(Fin.rev x).val - (a₁ - pa₂),by simp only [Fin.val_rev];dsimp [x];omega⟩ : Fin (∑ r,k₁ r))=j :=
    fe (by simp only [Fin.val_rev];dsimp [x,j];omega)
  have hQ:aj k₁ rfl j=r:=d7 k₁ rfl j (by dsimp [j];omega) (by dsimp [j];omega)
  have hρ_ev:∀ (ρ:(r' : Fin (a3 C₁ - 1)) → Pm (Fin (k₁ r'))) (j':Fin (∑ r,k₁ r)),
      j'=j → (ρ (aj k₁ rfl j') (Fin.rev ⟨j'.val - a0 k₁ (aj k₁ rfl j'),
        by have v9:=(a9 k₁ rfl j').1;have va:=(a9 k₁ rfl j').2;omega⟩)).val=(ρ r ⟨t,ht₁⟩).val:=by
    rintro ρ _ rfl
    have hL:∀ (r':Fin (a3 C₁ - 1)) (hR:r'=r) (pf:j.val - a0 k₁ r' < k₁ r'),
        (ρ r' (Fin.rev ⟨j.val - a0 k₁ r',pf⟩)).val=(ρ r ⟨t,ht₁⟩).val:=by
      rintro _ rfl pf;congr 2;apply fe;simp only [Fin.val_rev,j];omega
    exact hL (aj k₁ rfl j) hQ _
  rw [hρ_ev ρ₁ _ hO,hρ_ev ρ₂ _ hP] at h0;rw [hO,hP,hQ] at h0;have hC:(⟨r.val,r.isLt⟩ : Fin (a3 C₁ - 1))=r:=fe rfl
  have hρ2_eq:∀ (r':Fin (a3 C₁ - 1)) (hR:r'=r) (pf:t < k₁ r'),
      (ρ₂ r' ⟨t,pf⟩).val=(ρ₂ r ⟨t,hR ▸ pf⟩).val:=by rintro _ rfl _;rfl
  rw [hρ2_eq ⟨r.val,_⟩ hC ht₂];omega
lemma c8 {N k : ℕ} (hk:k ≤ N) :
    (univ.filter (fun i : Fin N=>i.val < k)).card=k:=by
  have h:(univ.filter (fun i : Fin N=>i.val < k)).card=(range k).card:=by
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi;simp only [mf,mu,ta] at hi;exact mr.mpr hi
    · intro _ _ _ _ h;exact fe h
    · intro v hv;rw [mr] at hv
      exact ⟨⟨v,by omega⟩,by simp only [mf,mu,ta];exact hv,rfl⟩
  rw [h,card_range]
lemma er {N:ℕ} (i:Fin N) :
    (univ.filter (fun j : Fin N=>j.val ≤ i.val)).card=i.val+1:=by
  have h:univ.filter (fun j : Fin N=>j.val ≤ i.val) =
      univ.filter (fun j : Fin N=>j.val < i.val+1):=by
    ext j;simp only [mf,mu,ta];omega
  rw [h,c8 i.isLt]
lemma co {N k : ℕ} (σ:Pm (Fin N)) (hk:k ≤ N) :
    (univ.filter (fun i : Fin N=>(σ i).val < k)).card=k:=by
  have h:(univ.filter (fun i : Fin N=>(σ i).val < k)).card=(range k).card:=by
    refine card_bij (fun i _ => (σ i).val) ?_ ?_ ?_
    · intro i hi;simp only [mf,mu,ta] at hi;exact mr.mpr hi
    · intro _ _ _ _ h;exact σ.injective (fe h)
    · intro v hv;rw [mr] at hv
      exact ⟨σ.symm ⟨v,by omega⟩,by simp only [mf,mu,ta,Equiv.apply_symm_apply];exact hv,by simp⟩
  rw [h,card_range]
lemma ii {N:ℕ} (σ:Pm (Fin N)) (j:Fin N) :
    (univ.filter (fun i : Fin N=>(σ i).val ≤ (σ j).val)).card=(σ j).val+1:=by
  have h:univ.filter (fun i : Fin N=>(σ i).val ≤ (σ j).val) =
      univ.filter (fun i : Fin N=>(σ i).val < (σ j).val+1):=by
    ext i;simp only [mf,mu,ta];omega
  rw [h,co σ (σ j).isLt]
lemma gb {N a b : ℕ} (hb:b ≤ N) :
    (univ.filter (fun i : Fin N=>a ≤ i.val ∧ i.val < b)).card=b - a:=by
  have h:(univ.filter (fun i : Fin N=>a ≤ i.val ∧ i.val < b)).card=(Ico a b).card:=by
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi;simp only [mf,mu,ta] at hi;exact mem_Ico.mpr hi
    · intro _ _ _ _ h;exact fe h
    · intro v hv;rw [mem_Ico] at hv
      exact ⟨⟨v,by omega⟩,by simp only [mf,mu,ta];exact hv,rfl⟩
  rw [h,Nat.card_Ico]
lemma gl {N a : ℕ} (_ha:a ≤ N) :
    (univ.filter (fun i : Fin N=>a ≤ i.val)).card=N - a:=by
  have h:univ.filter (fun i : Fin N=>a ≤ i.val) =
      univ.filter (fun i : Fin N=>a ≤ i.val ∧ i.val < N):=by
    ext i;simp only [mf,mu,ta];exact ⟨fun h=>⟨h,i.isLt⟩,fun h=>h.1⟩
  rw [h,gb (le_refl N)]
lemma kg {n p0 a m r0 d : ℕ} {σ:Pm (Fin (2*n))}
    (vn:Avoids2413 σ)
    (hw : ∀ x : Fin (2*n),(σ (Fin.rev x)).val=2*n - 1 - (σ x).val)
    (vX:1 ≤ a) (vY:p0 < n) (vJ:r0 ≤ a) (vx:r0+d ≤ p0)
    (vg:a+m + d=n) (vy:p0 < n - m)
    (vu:m=0 → a=n)
    (hσpM:(σ ⟨2*n - 1 - p0,by omega⟩).val=2*n - 1)
    {C:Pm (Fin (2*m))} (hn:RCInvariant C)
    (v0 : ∀ j : Fin (2*m),(C j).val =
      (univ.filter (fun u : Fin (2*m)=>(σ ⟨n - m+u.val,by omega⟩).val < (σ ⟨n - m+j.val,by omega⟩).val)).card)
    (hF : ∀ u v : Fin (2*m),C u < C v ↔ (σ ⟨n - m+u.val,by omega⟩).val < (σ ⟨n - m+v.val,by omega⟩).val)
    (hD : ∀ i : Fin (2*m),a ≤ (σ ⟨n - m+i.val,by omega⟩).val ∧ (σ ⟨n - m+i.val,by omega⟩).val < 2*n - a)
    (vo : ∀ hm : m ≠ 0,(σ ⟨n - m+(C.symm ⟨0,by omega⟩).val,by have:=(C.symm ⟨0,by omega⟩).isLt;omega⟩).val=a)
    (hG : ∀ i : Fin (2*n),(σ i).val < a ↔ ((r0+d ≤ i.val ∧ i.val < n - m) ∨ 2*n - r0 ≤ i.val))
    (v7 : ∀ y : Fin (2*n),y.val < r0+d → n ≤ (σ y).val)
    (hz : ∀ x : Fin (2*n),2*n - (r0+d) ≤ x.val → x.val < 2*n - r0 → a < (σ x).val ∧ (σ x).val < n)
    {π:Pm (Fin (a+1))}
    (hπ_symm_a:(π.symm ⟨a,by omega⟩).val=a - r0)
    (hπ_L0A : ∀ (y:Fin (2*n)) (_hy1:r0+d ≤ y.val) (_hy2:y.val < n - m),
      (π ⟨y.val - (r0+d),by omega⟩).val=(σ y).val)
    (hπ_R0 : ∀ (y:Fin (2*n)) (_hy1:2*n - r0 ≤ y.val),
      (π ⟨a - (Fin.rev y).val,by simp only [Fin.val_rev];omega⟩).val=(σ y).val) :
    ∃ (k:Fin (a3 C - 1) → ℕ) (hh:a+m + ∑ r,k r=n)
      (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r))) (_hρAv : ∀ r,Avoids2413 (ρ r)),
      au π hn k hh ρ=σ:=by
  let eC:Fin (2*m) → Fin (2*n):=fun i=>⟨n - m+i.val,by omega⟩;have vh:StrictMono eC:=fun i j h=>by change n - m+i.val < n - m+j.val;exact Nat.add_lt_add_left h _
  have hT:∀ i : Fin (2*m),eC (Fin.rev i)=Fin.rev (eC i):=fun i=>by
    apply fe;simp only [eC,Fin.val_rev];omega
  let hH:Fin (2*n):=⟨2*n - 1 - p0,by omega⟩
  let hf:Fin (2*n) → ℕ:=fun x =>
    (univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < (σ x).val)).card
  have hU:∀ x : Fin (2*n),2*n - (r0+d) ≤ x.val → x.val < 2*n - r0 →
      hf x ∈ cx C:=fun x h1 h2=>by
    have u1:=hz x h1 h2;have hm:m ≠ 0:=fun hm0=>by have:=vu hm0;omega
    have u0:0 < hf x:=card_pos.mpr ⟨C.symm ⟨0,by omega⟩,by
      simp only [mf,mu,ta];have vz:=vo hm;change (σ (eC (C.symm ⟨0,by omega⟩))).val=a at vz;omega⟩
    have vZ:hf x ≤ m:=by
      have hA:univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < (σ x).val) ⊆
          univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < n):=fun i hi=>by
        simp only [mf,mu,ta] at hi ⊢;omega
      have vp:(univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < n)).card=m:=by
        have vL:(univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < n)).card =
            (univ.filter (fun i : Fin (2*m)=>¬ (σ (eC i)).val < n)).card:=by
          refine card_bij (fun i _ => Fin.rev i) ?_ ?_ ?_
          · intro i hi;simp only [mf,mu,ta] at hi ⊢
            rw [hT,hw];omega
          · intro _ _ _ _ h;exact Fin.rev_injective h
          · intro j hj;simp only [mf,mu,ta] at hj
            refine ⟨Fin.rev j,?_,Fin.rev_rev j⟩
            simp only [mf,mu,ta];rw [hT,hw];omega
        have vA:=card_filter_add_card_filter_not (s:=(univ:Finset (Fin (2*m))))
          (p:=fun i=>(σ (eC i)).val < n)
        rw [card_univ,Fintype.card_fin] at vA;omega
      have:=card_le_card hA;dsimp [hf];omega
    have hV:∀ i : Fin (2*m),(σ (eC i)).val < (σ x).val ↔ (C i).val < hf x:=fun i=>by
      have vb:univ.filter (fun j : Fin (2*m)=>(σ (eC j)).val < (σ x).val) =
          univ.filter (fun j : Fin (2*m)=>(C j).val < hf x):=by
        have vq:∀ u v : Fin (2*m),(σ (eC u)).val < (σ x).val → C v < C u → (σ (eC v)).val < (σ x).val:=fun u v hu hvu =>
          lt_trans ((hF v u).mp hvu) hu
        have hA:univ.filter (fun j : Fin (2*m)=>(σ (eC j)).val < (σ x).val) ⊆
            univ.filter (fun j : Fin (2*m)=>(C j).val < hf x):=fun j hj=>by
          simp only [mf,mu,ta] at hj ⊢
          have hL:univ.filter (fun v : Fin (2*m)=>(C v).val ≤ (C j).val) ⊆
              univ.filter (fun v : Fin (2*m)=>(σ (eC v)).val < (σ x).val):=fun v hv=>by
            simp only [mf,mu,ta] at hv ⊢;rcases eq_or_lt_of_le hv with h | h
            · have : v=j:=C.injective (fe h);subst this;exact hj
            · exact vq j v hj h
          have hc:=ii C j;have:=card_le_card hL;dsimp [hf];omega
        have hE:=co C (k:=hf x) (by omega);exact eq_of_subset_of_card_le hA (by rw [hE])
      have : i ∈ univ.filter (fun j : Fin (2*m)=>(σ (eC j)).val < (σ x).val) ↔
          i ∈ univ.filter (fun j : Fin (2*m)=>(C j).val < hf x):=by rw [vb]
      simpa using this
    simp only [cx,ba,mem_erase,mf,mr];refine ⟨by omega,by omega,?_⟩
    rintro ⟨p',q',r',hpq',hqr',hrp',hp',hq'⟩;have vi:=(hF r' p').mp hrp';have vj:=(hV p').mpr hp'
    have vM:(σ x).val < (σ (eC q')).val:=by
      have v1:¬ (σ (eC q')).val < (σ x).val:=fun h=>by have:=(hV q').mp h;omega
      have vv:(σ (eC q')).val ≠ (σ x).val:=fun h=>by
        have:=congrArg Fin.val (σ.injective (fe h));dsimp [eC] at this;have:=q'.isLt;omega
      omega
    exact vn ⟨eC p',eC q',eC r',x,vh hpq',vh hqr',
      by show (eC r').val < x.val;dsimp [eC];have:=r'.isLt;omega,vi,vj,vM⟩
  have v5:∀ {x y : Fin (2*n)},2*n - (r0+d) ≤ x.val → x.val < 2*n - r0 →
      2*n - (r0+d) ≤ y.val → y.val < 2*n - r0 → x < y → hf y ≤ hf x:=by
    intro x y hx1 hx2 hC hJ hxy;by_contra hlt;push Not at hlt
    have hW:¬ (univ.filter (fun j : Fin (2*m)=>(σ (eC j)).val < (σ y).val) ⊆
        univ.filter (fun j : Fin (2*m)=>(σ (eC j)).val < (σ x).val)):=fun h =>
      not_lt_of_ge (card_le_card h) hlt
    rw [not_subset] at hW;rcases hW with ⟨j,hjy,hjx⟩;simp only [mf,mu,ta] at hjy hjx
    have vv:(σ (eC j)).val ≠ (σ x).val:=fun h=>by
      have:=congrArg Fin.val (σ.injective (fe h));dsimp [eC] at this;have:=j.isLt;omega
    exact vn ⟨eC j,hH,x,y,by show (eC j).val < hH.val;dsimp [eC,hH];have:=j.isLt;omega,
      by show hH.val < x.val;dsimp [hH];omega,hxy,by show (σ x).val < (σ (eC j)).val;omega,
      hjy,by show (σ y).val < (σ hH).val;rw [hσpM];have:=(hz y hC hJ).2;omega⟩
  let hb:Fin d → Fin (2*n):=fun j=>⟨2*n - 1 - (r0+j.val),by omega⟩
  have hd:∀ j : Fin d,2*n - (r0+d) ≤ (hb j).val ∧ (hb j).val < 2*n - r0:=fun j=>by
    dsimp [hb];have:=j.isLt;omega
  let h0:Fin d → Fin (a3 C - 1):=fun j =>
    (g9 C (hU (hb j) (hd j).1 (hd j).2)).choose
  have hs:∀ j : Fin d,af C (h0 j)=hf (hb j):=fun j =>
    (g9 C (hU (hb j) (hd j).1 (hd j).2)).choose_spec
  have hM:Monotone h0:=fun j₁ j₂ hle=>by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · have vN:hb j₂ < hb j₁:=by show (hb j₂).val < (hb j₁).val;dsimp [hb];have : j₁.val < j₂.val:=hlt;omega
      have vw:=v5 (hd j₂).1 (hd j₂).2 (hd j₁).1 (hd j₁).2 vN;rw [← hs j₁,← hs j₂] at vw;exact (bl C).le_iff_le.mp vw
  let k:Fin (a3 C - 1) → ℕ:=fun r=>(univ.filter (fun j : Fin d=>h0 j=r)).card
  have hx:∑ r : Fin (a3 C - 1),k r=d:=by
    have:=card_eq_sum_card_fiberwise (f:=h0) (s:=(univ:Finset (Fin d)))
      (t:=univ) (fun _ _ => mu _)
    rw [card_univ,Fintype.card_fin] at this;exact this.symm
  have hh:a+m + ∑ r,k r=n:=by rw [hx];exact vg
  have ha:∀ j : Fin d,a0 k (h0 j) ≤ j.val ∧ j.val < a0 k (h0 j)+k (h0 j):=fun j=>by
    have v6:univ.filter (fun u : Fin d=>h0 u < h0 j) =
        univ.filter (fun u : Fin d=>u.val < a0 k (h0 j)):=by
      have hX:(univ.filter (fun u : Fin d=>h0 u < h0 j)).card=a0 k (h0 j):=by
        have:=card_eq_sum_card_fiberwise (f:=h0)
          (s:=univ.filter (fun u : Fin d=>h0 u < h0 j))
          (t:=univ.filter (fun r : Fin (a3 C - 1)=>r < h0 j))
          (fun u hu=>by simpa using hu)
        rw [this];unfold a0;refine cg rfl fun r hr => ?_
        congr 1;ext u;simp only [mf,mu,ta] at hr ⊢;exact ⟨fun h=>h.2,fun h=>⟨h ▸ hr,h⟩⟩
      have hA:univ.filter (fun u : Fin d=>h0 u < h0 j) ⊆
          univ.filter (fun u : Fin d=>u.val < a0 k (h0 j)):=fun u hu=>by
        simp only [mf,mu,ta] at hu ⊢
        have hL:univ.filter (fun v : Fin d=>v.val ≤ u.val) ⊆
            univ.filter (fun v : Fin d=>h0 v < h0 j):=fun v hv=>by
          simp only [mf,mu,ta] at hv ⊢;exact lt_of_le_of_lt (hM hv) hu
        have hc:=er u;have:=card_le_card hL;omega
      have hY:a0 k (h0 j) ≤ d:=by rw [← hx];have:=aa k (h0 j);omega
      have hE:=c8 (N:=d) (k:=a0 k (h0 j)) hY;exact eq_of_subset_of_card_le hA (by rw [hX,hE])
    have vk:univ.filter (fun u : Fin d=>h0 u ≤ h0 j) =
        univ.filter (fun u : Fin d=>u.val < a0 k (h0 j)+k (h0 j)):=by
      have hX:(univ.filter (fun u : Fin d=>h0 u ≤ h0 j)).card=a0 k (h0 j)+k (h0 j):=by
        have vr:Disjoint (univ.filter (fun u : Fin d=>h0 u < h0 j))
            (univ.filter (fun u : Fin d=>h0 u=h0 j)) :=
          disjoint_left.mpr fun u h1 h2=>by simp only [mf,mu,ta] at h1 h2;exact ne_of_lt h1 h2
        have vO:univ.filter (fun u : Fin d=>h0 u ≤ h0 j) =
            univ.filter (fun u : Fin d=>h0 u < h0 j) ∪
            univ.filter (fun u : Fin d=>h0 u=h0 j):=by
          ext u;simp only [mf,mu,ta,mem_union];exact le_iff_lt_or_eq
        rw [vO,card_union_of_disjoint vr,v6];have hY:a0 k (h0 j) ≤ d:=by rw [← hx];have:=aa k (h0 j);omega
        rw [c8 (N:=d) (k:=a0 k (h0 j)) hY]
      have hA:univ.filter (fun u : Fin d=>h0 u ≤ h0 j) ⊆
          univ.filter (fun u : Fin d=>u.val < a0 k (h0 j)+k (h0 j)):=fun u hu=>by
        simp only [mf,mu,ta] at hu ⊢
        have hL:univ.filter (fun v : Fin d=>v.val ≤ u.val) ⊆
            univ.filter (fun v : Fin d=>h0 v ≤ h0 j):=fun v hv=>by
          simp only [mf,mu,ta] at hv ⊢;exact le_trans (hM hv) hu
        have hc:=er u;have:=card_le_card hL;omega
      have hY:a0 k (h0 j)+k (h0 j) ≤ d:=by rw [← hx];exact aa k (h0 j)
      have hE:=c8 (N:=d) (k:=a0 k (h0 j)+k (h0 j)) hY;exact eq_of_subset_of_card_le hA (by rw [hX,hE])
    have vK:¬ j.val < a0 k (h0 j):=fun h=>by
      have : j ∈ univ.filter (fun u : Fin d=>h0 u < h0 j):=by
        rw [v6];simp [h]
      simp only [mf,mu,ta] at this;exact lt_irrefl _ this
    have vl:j.val < a0 k (h0 j)+k (h0 j):=by
      have : j ∈ univ.filter (fun u : Fin d=>u.val < a0 k (h0 j)+k (h0 j)):=by
        rw [← vk];simp
      simpa using this
    exact ⟨by omega,vl⟩
  let eρ:(r:Fin (a3 C - 1)) → Fin (k r) → Fin (2*n):=fun r t =>
    hb ⟨a0 k r+(Fin.rev t).val,by have:=aa k r;have:=(Fin.rev t).isLt;omega⟩
  have heρ:∀ r,StrictMono (eρ r):=fun r t₁ t₂ h=>by
    show (eρ r t₁).val < (eρ r t₂).val;simp only [eρ,hb,Fin.val_rev];have : t₁.val < t₂.val:=h;have:=t₂.isLt;have:=aa k r;omega
  have hfρ:∀ r,FI (fun t=>(σ (eρ r t)).val):=fun r _ _ h=>(heρ r).injective (σ.injective (fe h));let ρ:(r:Fin (a3 C - 1)) → Pm (Fin (k r)):=fun r=>dn (fun t=>(σ (eρ r t)).val) (hfρ r);have hρAv:∀ r,Avoids2413 (ρ r):=fun r=>d6 vn (heρ r)
  have hk:∀ {j₁ j₂ : Fin d},h0 j₁ < h0 j₂ → (σ (hb j₁)).val < (σ (hb j₂)).val:=fun {j₁ j₂} hlt=>by
    have hg:hf (hb j₁) < hf (hb j₂):=by rw [← hs j₁,← hs j₂];exact bl C hlt
    by_contra v1;push Not at v1
    have hA:univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < (σ (hb j₂)).val) ⊆
        univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < (σ (hb j₁)).val):=fun i hi=>by
      simp only [mf,mu,ta] at hi ⊢;omega
    exact not_lt_of_ge (card_le_card hA) hg
  have hQ:∀ x : Fin (2*n),a ≤ (σ x).val → (σ x).val < n →
      (σ x).val=a +
        (univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < (σ x).val)).card +
        (univ.filter (fun j : Fin d=>(σ (hb j)).val < (σ x).val)).card:=by
    intro x hx1 hx2
    conv_lhs=>rw [(fu σ x).symm];unfold dg
    have hS:univ.filter (fun y : Fin (2*n)=>(σ y).val < (σ x).val) =
        univ.filter (fun y : Fin (2*n)=>(σ y).val < a) ∪
        ((univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < (σ x).val)).image eC ∪
         (univ.filter (fun j : Fin d=>(σ (hb j)).val < (σ x).val)).image hb):=by
      ext y;simp only [mf,mu,ta,mem_union,mem_image];constructor
      · intro hy
        by_cases v9:(σ y).val < a
        · exact Or.inl v9
        · by_cases hC:y.val < n - m
          · exfalso
            have vm:y.val < r0+d:=by
              by_contra v1;exact v9 ((hG y).mpr (Or.inl ⟨by omega,hC⟩))
            have:=v7 y vm;omega
          · by_cases hJ:y.val < n+m
            · exact Or.inr (Or.inl ⟨⟨y.val - (n - m),by omega⟩,by
                have vP:eC ⟨y.val - (n - m),by omega⟩=y:=fe (by dsimp [eC];omega);rw [vP];exact hy,fe (by dsimp [eC];omega)⟩)
            · by_cases u2:y.val < 2*n - (r0+d)
              · exfalso
                have vQ:(σ (Fin.rev y)).val < a:=(hG (Fin.rev y)).mpr (Or.inl ⟨by simp only [Fin.val_rev];omega,by simp only [Fin.val_rev];omega⟩);have u3:=hw y;omega
              · by_cases u4:y.val < 2*n - r0
                · exact Or.inr (Or.inr ⟨⟨2*n - 1 - y.val - r0,by omega⟩,by
                    have vR:hb ⟨2*n - 1 - y.val - r0,by omega⟩=y:=fe (by dsimp [hb];omega);rw [vR];exact hy,fe (by dsimp [hb];omega)⟩)
                · exfalso;exact v9 ((hG y).mpr (Or.inr (by omega)))
      · rintro (v9 | ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩)
        · omega
        · exact hi
        · exact hj
    have vS:Disjoint (univ.filter (fun y : Fin (2*n)=>(σ y).val < a))
        ((univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < (σ x).val)).image eC ∪
         (univ.filter (fun j : Fin d=>(σ (hb j)).val < (σ x).val)).image hb) :=
      disjoint_left.mpr fun y h1 h2=>by
        simp only [mf,mu,ta,mem_union,mem_image] at h1 h2;rcases h2 with ⟨i,_,rfl⟩ | ⟨j,_,rfl⟩
        · have:=(hD i).1;change a ≤ (σ (eC i)).val at this;omega
        · have:=(hz (hb j) (hd j).1 (hd j).2).1;omega
    have vT:Disjoint ((univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < (σ x).val)).image eC)
        ((univ.filter (fun j : Fin d=>(σ (hb j)).val < (σ x).val)).image hb) :=
      disjoint_left.mpr fun y h1 h2=>by
        rcases mem_image.mp h1 with ⟨i,_,rfl⟩;rcases mem_image.mp h2 with ⟨j,_,he⟩;have:=congrArg Fin.val he;dsimp [eC,hb] at this;have:=i.isLt;have:=j.isLt;omega
    have vc:=co σ (k:=a) (by omega)
    rw [hS,card_union_of_disjoint vS,card_union_of_disjoint vT,vc,
      card_image_of_injective _ vh.injective,
      card_image_of_injective _ (fun j₁ j₂ h=>fe (by have:=congrArg Fin.val h;dsimp [hb] at this;omega))]
    omega
  refine ⟨k,hh,ρ,hρAv,?_⟩
  ext x
  have hI:∀ y : Fin (2*n),(au π hn k hh ρ (Fin.rev y)).val =
      2*n - 1 - (au π hn k hh ρ y).val:=fun y=>by
    have h:=congrArg Fin.val (bk π hn k hh ρ y);rw [Fin.val_rev] at h;have:=(au π hn k hh ρ y).isLt;omega
  have hN:∀ y : Fin (2*n),2*n - (r0+d) ≤ y.val → y.val < 2*n - r0 →
      (au π hn k hh ρ y).val=(σ y).val:=fun y hC hJ=>by
    rw [bg π hn k hh ρ y (by rw [hπ_symm_a,hx];omega) (by rw [hπ_symm_a];omega)];let j:Fin d:=⟨(Fin.rev y).val - r0,by simp only [Fin.val_rev];omega⟩;have hB:hb j=y:=fe (by simp only [hb,j,Fin.val_rev];omega);let j':Fin (∑ r,k r):=⟨(Fin.rev y).val - (a - (π.symm ⟨a,by omega⟩).val),by simp only [Fin.val_rev];rw [hπ_symm_a,hx];omega⟩;have hP:j'.val=j.val:=by dsimp [j',j];rw [hπ_symm_a];omega
    have vU:aj k rfl j'=h0 j :=
      d7 k rfl j' (by rw [hP];exact (ha j).1) (by rw [hP];exact (ha j).2)
    have vV:=hQ y (le_of_lt (hz y hC hJ).1) (hz y hC hJ).2;rw [vV]
    have v3:(univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < (σ y).val)).card=af C (h0 j):=by
      rw [hs j,hB]
    have v4:(univ.filter (fun u : Fin d=>(σ (hb u)).val < (σ y).val)).card =
        a0 k (h0 j)+(ρ (h0 j) (Fin.rev ⟨j.val - a0 k (h0 j),by have:=(ha j).1;have:=(ha j).2;omega⟩)).val:=by
      rw [← card_filter_add_card_filter_not (s:=univ.filter (fun u : Fin d=>(σ (hb u)).val < (σ y).val))
          (p:=fun u=>h0 u < h0 j)]
      congr 1
      · have v8:(univ.filter (fun u : Fin d=>(σ (hb u)).val < (σ y).val)).filter (fun u=>h0 u < h0 j) =
            univ.filter (fun u : Fin d=>h0 u < h0 j):=by
          ext u;simp only [mf,mu,ta];exact ⟨fun h=>h.2,fun h=>⟨by rw [← hB];exact hk h,h⟩⟩
        rw [v8]
        have:=card_eq_sum_card_fiberwise (f:=h0)
          (s:=univ.filter (fun u : Fin d=>h0 u < h0 j))
          (t:=univ.filter (fun r : Fin (a3 C - 1)=>r < h0 j))
          (fun u hu=>by simpa using hu)
        rw [this];unfold a0;refine cg rfl fun r hr => ?_
        congr 1;ext u;simp only [mf,mu,ta] at hr ⊢;exact ⟨fun h=>h.2,fun h=>⟨h ▸ hr,h⟩⟩
      · change _ = (univ.filter (fun t : Fin (k (h0 j)) =>
            (σ (eρ (h0 j) t)).val < (σ (eρ (h0 j) (Fin.rev ⟨j.val - a0 k (h0 j),by have:=(ha j).1;have:=(ha j).2;omega⟩))).val)).card
        have heρ_j:eρ (h0 j) (Fin.rev ⟨j.val - a0 k (h0 j),by have:=(ha j).1;have:=(ha j).2;omega⟩)=y:=by
          trans hb j
          · dsimp [eρ];congr 1;apply fe;dsimp;have:=(ha j).1;have:=(ha j).2;omega
          · exact hB
        rw [heρ_j]
        refine card_bij (fun u hu=>Fin.rev ⟨u.val - a0 k (h0 j),by
            simp only [mf,mu,ta] at hu
            have v2:h0 u=h0 j:=by
              rcases lt_trichotomy (h0 u) (h0 j) with h | h | h
              · exact absurd h hu.2
              · exact h
              · exfalso;have:=hk h;rw [hB] at this;omega
            have h1:=(ha u).1;have h2:=(ha u).2;rw [v2] at h1 h2;omega⟩) ?_ ?_ ?_
        · intro u hu;simp only [mf,mu,ta] at hu ⊢
          have v2:h0 u=h0 j:=by
            rcases lt_trichotomy (h0 u) (h0 j) with h | h | h
            · exact absurd h hu.2
            · exact h
            · exfalso;have:=hk h;rw [hB] at this;omega
          have vs:eρ (h0 j) (Fin.rev ⟨u.val - a0 k (h0 j),by have h1:=(ha u).1;have h2:=(ha u).2;rw [v2] at h1 h2;omega⟩)=hb u:=by
            dsimp [eρ];congr 1;apply fe;dsimp;have h1:=(ha u).1;have h2:=(ha u).2;rw [v2] at h1 h2;omega
          rw [vs];exact hu.1
        · intro u₁ hu₁ u₂ hu₂ h
          have vB:h0 u₁=h0 j:=by
            simp only [mf,mu,ta] at hu₁;rcases lt_trichotomy (h0 u₁) (h0 j) with h' | h' | h'
            · exact absurd h' hu₁.2
            · exact h'
            · exfalso;have:=hk h';rw [hB] at this;omega
          have vC:h0 u₂=h0 j:=by
            simp only [mf,mu,ta] at hu₂;rcases lt_trichotomy (h0 u₂) (h0 j) with h' | h' | h'
            · exact absurd h' hu₂.2
            · exact h'
            · exfalso;have:=hk h';rw [hB] at this;omega
          have:=Fin.mk.inj (Fin.rev_injective h);have vi:=(ha u₁).1;have vj:=(ha u₂).1;rw [vB] at vi;rw [vC] at vj;exact fe (by omega)
        · intro t ht;simp only [mf,mu,ta] at ht
          let u:Fin d:=⟨a0 k (h0 j)+(Fin.rev t).val,by have:=aa k (h0 j);have:=(Fin.rev t).isLt;omega⟩
          have v2:h0 u=h0 j:=by
            have vD:=d7 k hx u (ha u).1 (ha u).2;have vE:=d7 k hx u (r:=h0 j) (by dsimp [u];omega) (by dsimp [u];have:=(Fin.rev t).isLt;omega);exact vD.symm.trans vE
          refine ⟨u,?_,?_⟩
          · simp only [mf,mu,ta]
            exact ⟨ht,by rw [v2];exact lt_irrefl _⟩
          · apply Fin.rev_injective;rw [Fin.rev_rev];apply fe;dsimp [u];omega
    have vW:∀ (r':Fin (a3 C - 1)) (u5:r'=h0 j) (pf:j'.val - a0 k r' < k r'),
        a+af C r'+a0 k r'+(ρ r' (Fin.rev ⟨j'.val - a0 k r',pf⟩)).val =
        a+af C (h0 j)+a0 k (h0 j) +
          (ρ (h0 j) (Fin.rev ⟨j.val - a0 k (h0 j),by have:=(ha j).1;have:=(ha j).2;omega⟩)).val:=by
      rintro _ rfl pf;congr 3;apply fe;simp only [Fin.val_rev,hP]
    rw [v3,v4,← add_assoc];exact vW (aj k rfl j') vU _
  have hZ:∀ y : Fin (2*n),n - m ≤ y.val → y.val < n+m → (σ y).val < n →
      (au π hn k hh ρ y).val=(σ y).val:=fun y hC hJ hy_lt=>by
    rw [ac π hn k hh ρ y hC hJ];let i:Fin (2*m):=⟨y.val - (n - m),by omega⟩;have va:eC i=y:=fe (by dsimp [eC,i];omega);rw [hQ y (by rw [← va];exact (hD i).1) hy_lt]
    have v3:(univ.filter (fun u : Fin (2*m)=>(σ (eC u)).val < (σ y).val)).card=(C i).val:=by
      rw [← va];exact (v0 i).symm
    have vF:(C i).val < m:=by
      by_contra v1;have vd:(C (Fin.rev i)).val < (C i).val:=by rw [hn,Fin.val_rev];omega
      have vG:(σ (eC (Fin.rev i))).val < (σ (eC i)).val:=(hF (Fin.rev i) i).mp vd;rw [hT,va,hw] at vG;omega
    have v4:(univ.filter (fun j : Fin d=>(σ (hb j)).val < (σ y).val)).card=c7 C k (C i).val:=by
      have v8:univ.filter (fun j : Fin d=>(σ (hb j)).val < (σ y).val) =
          univ.filter (fun j : Fin d=>af C (h0 j) ≤ (C i).val):=by
        ext j;simp only [mf,mu,ta,hs j]
        have ve:(σ (hb j)).val < (σ (eC i)).val ↔ hf (hb j) ≤ (C i).val:=by
          constructor
          · intro hlt
            have hA:univ.filter (fun u : Fin (2*m)=>(σ (eC u)).val < (σ (hb j)).val) ⊆
                univ.filter (fun u : Fin (2*m)=>(σ (eC u)).val < (σ (eC i)).val):=fun u hu=>by
              simp only [mf,mu,ta] at hu ⊢;omega
            rw [v0 i];exact card_le_card hA
          · intro hle
            by_contra v1;push Not at v1
            have vv:(σ (eC i)).val ≠ (σ (hb j)).val:=fun h=>by
              have:=congrArg Fin.val (σ.injective (fe h));dsimp [eC,hb] at this;have:=i.isLt;have:=j.isLt;omega
            have hA:insert i (univ.filter (fun u : Fin (2*m)=>(σ (eC u)).val < (σ (eC i)).val)) ⊆
                univ.filter (fun u : Fin (2*m)=>(σ (eC u)).val < (σ (hb j)).val):=fun u hu=>by
              simp only [mem_insert,mf,mu,ta] at hu ⊢;rcases hu with rfl | hu <;> omega
            have vf:i ∉ univ.filter (fun u : Fin (2*m)=>(σ (eC u)).val < (σ (eC i)).val):=by simp
            have hc:=card_le_card hA;rw [card_insert_of_notMem vf,← v0 i] at hc;dsimp [hf] at hle;omega
        rw [← va];exact ve
      rw [v8]
      have vH:=card_eq_sum_card_fiberwise (f:=h0)
        (s:=univ.filter (fun j : Fin d=>af C (h0 j) ≤ (C i).val))
        (t:=univ.filter (fun r : Fin (a3 C - 1)=>af C r ≤ (C i).val))
        (fun j hj=>by simpa using hj)
      rw [vH];unfold c7
      have h2:∑ r : Fin (a3 C - 1),(if 2*m - af C r ≤ (C i).val then k r else 0)=0 :=
        sz fun r _ => by have:=(ar C r).2.1;rw [if_neg (by omega)]
      rw [h2,add_zero,← sum_filter];refine cg rfl fun r hr => ?_
      congr 1;ext j;simp only [mf,mu,ta] at hr ⊢;exact ⟨fun h=>h.2,fun h=>⟨h ▸ hr,h⟩⟩
    rw [v3,v4]
  have hO:∀ y : Fin (2*n),r0+d ≤ y.val → y.val < n - m →
      (au π hn k hh ρ y).val=(σ y).val:=fun y hC hJ=>by
    rw [bx π hn k hh ρ y (by rw [hπ_symm_a,hx];omega) hJ]
    have vI:(⟨y.val - ((a - (π.symm ⟨a,by omega⟩).val)+∑ r,k r),by have:=(π.symm ⟨a,by omega⟩).isLt;omega⟩ : Fin (a+1)) =
        ⟨y.val - (r0+d),by omega⟩:=fe (by dsimp;rw [hπ_symm_a,hx];omega)
    rw [vI,hπ_L0A y hC hJ]
  have hR:∀ y : Fin (2*n),2*n - r0 ≤ y.val →
      (au π hn k hh ρ y).val=(σ y).val:=fun y hC=>by
    rw [d3 π hn k hh ρ y (by rw [hπ_symm_a];omega)];exact hπ_R0 y hC
  by_cases h1:x.val < r0
  · have hK:=hR (Fin.rev x) (by simp only [Fin.val_rev];omega)
    rw [hI x,hw x] at hK;have:=(au π hn k hh ρ x).isLt;have:=(σ x).isLt;omega
  · by_cases h2:x.val < r0+d
    · have hK:=hN (Fin.rev x) (by simp only [Fin.val_rev];omega) (by simp only [Fin.val_rev];omega)
      rw [hI x,hw x] at hK;have:=(au π hn k hh ρ x).isLt;have:=(σ x).isLt;omega
    · by_cases h3:x.val < n - m
      · exact hO x (by omega) h3
      · by_cases h4:x.val < n+m
        · by_cases vt:(σ x).val < n
          · exact hZ x (by omega) h4 vt
          · have hK:=hZ (Fin.rev x) (by simp only [Fin.val_rev];omega) (by simp only [Fin.val_rev];omega)
              (by rw [hw x];omega)
            rw [hI x,hw x] at hK;have:=(au π hn k hh ρ x).isLt;have:=(σ x).isLt;omega
        · by_cases h5:x.val < 2*n - (r0+d)
          · have hK:=hO (Fin.rev x) (by simp only [Fin.val_rev];omega) (by simp only [Fin.val_rev];omega)
            rw [hI x,hw x] at hK;have:=(au π hn k hh ρ x).isLt;have:=(σ x).isLt;omega
          · by_cases h6:x.val < 2*n - r0
            · exact hN x (by omega) h6
            · exact hR x (by omega)
lemma kc {n p0 a m : ℕ} {σ:Pm (Fin (2*n))}
    (hB:Avoids2413 σ)
    (h6 : ∀ x : Fin (2*n),(σ (Fin.rev x)).val=2*n - 1 - (σ x).val)
    (vs:p0 < n) (hZ:p0 < n - m)
    (hσp0:(σ ⟨p0,by omega⟩).val=0)
    (vt:1 ≤ a) (vC:a+m ≤ n) (hs:m=0 → a=n)
    {C:Pm (Fin (2*m))} (vu:RCInvariant C) (vw:cu C)
    (vv : ∀ j : Fin (2*m),(C j).val =
      (univ.filter (fun u : Fin (2*m)=>(σ ⟨n - m+u.val,by omega⟩).val < (σ ⟨n - m+j.val,by omega⟩).val)).card)
    (hC : ∀ u v : Fin (2*m),C u < C v ↔ (σ ⟨n - m+u.val,by omega⟩).val < (σ ⟨n - m+v.val,by omega⟩).val)
    (hd : ∀ i : Fin (2*m),a ≤ (σ ⟨n - m+i.val,by omega⟩).val ∧ (σ ⟨n - m+i.val,by omega⟩).val < 2*n - a)
    (hf : ∀ hm : m ≠ 0,(σ ⟨n - m+(C.symm ⟨0,by omega⟩).val,by have:=(C.symm ⟨0,by omega⟩).isLt;omega⟩).val=a)
    (hP : ∀ i : Fin (2*n),p0 < i.val → i.val < n - m → (σ i).val < a) :
    ∃ (π:Pm (Fin (a+1))) (_hπAv:Avoids2413 π) (_hπInd:b3 π)
      (k:Fin (a3 C - 1) → ℕ) (v4:a+m + ∑ r,k r=n)
      (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r))) (_hρAv : ∀ r,Avoids2413 (ρ r)),
      au π vu k v4 ρ=σ:=by
  let h4:Fin (2*n):=⟨p0,by omega⟩;let hn:Fin (2*n):=Fin.rev h4;have hσpM:(σ hn).val=2*n - 1:=by rw [h6 h4,hσp0];omega
  let eC:Fin (2*m) → Fin (2*n):=fun i=>⟨n - m+i.val,by omega⟩;have vf:StrictMono eC:=fun i j h=>by change n - m+i.val < n - m+j.val;exact Nat.add_lt_add_left h _
  have vg:∀ i : Fin (2*m),eC (Fin.rev i)=Fin.rev (eC i):=fun i=>by
    apply fe;simp only [eC,Fin.val_rev];omega
  have hg:∀ {q p : Fin (2*n)},q < p → p.val < p0 → (σ q).val < a → 2*n - a ≤ (σ p).val → False:=by
    intro q p hqp hp hq hpv
    have v5:(σ q).val+(σ p).val ≠ 2*n - 1:=fun h=>by
      have : σ p=σ (Fin.rev q):=fe (by rw [h6];have:=(σ q).isLt;omega);have vx:=congrArg Fin.val (σ.injective this);rw [Fin.val_rev] at vx;omega
    by_cases hA:(σ q).val+(σ p).val < 2*n - 1
    · have h1:(σ q).val < (σ (Fin.rev p)).val:=by rw [h6];omega
      have h2:(σ (Fin.rev p)).val < (σ p).val:=by rw [h6];omega
      exact hB ⟨q,p,h4,Fin.rev p,hqp,hp,by show p0 < (Fin.rev p).val;simp only [Fin.val_rev];omega,
        by show (σ h4).val < (σ q).val;rw [hσp0];by_contra h0;have : q=h4:=σ.injective (fe (by rw [hσp0];omega));have:=congrArg Fin.val this;dsimp [h4] at this;have : q.val < p.val:=hqp;omega,
        h1,h2⟩
    · have h1:(σ q).val < (σ (Fin.rev q)).val:=by rw [h6];omega
      have h2:(σ (Fin.rev q)).val < (σ p).val:=by rw [h6];omega
      exact hB ⟨q,p,h4,Fin.rev q,hqp,hp,by show p0 < (Fin.rev q).val;simp only [Fin.val_rev];have : q.val < p.val:=hqp;omega,
        by show (σ h4).val < (σ q).val;rw [hσp0];by_contra h0;have : q=h4:=σ.injective (fe (by rw [hσp0];omega));have:=congrArg Fin.val this;dsimp [h4] at this;have : q.val < p.val:=hqp;omega,
        h1,h2⟩
  have hD:∀ {q p : Fin (2*n)},q < p → p.val < p0 → (σ q).val < a → a ≤ (σ p).val → (σ p).val < 2*n - a → False:=by
    intro q p hqp hp hq hp1 hp2;have hm:m ≠ 0:=fun h=>by have:=hs h;omega
    let s:=eC (C.symm ⟨0,by omega⟩);have hσs:(σ s).val=a:=hf hm
    have v5:(σ p).val ≠ a:=fun h=>by
      have:=congrArg Fin.val (σ.injective (fe (h.trans hσs.symm)));dsimp [s,eC] at this;omega
    exact hB ⟨q,p,h4,s,hqp,hp,by show p0 < s.val;dsimp [s,eC];omega,
      by show (σ h4).val < (σ q).val;rw [hσp0];by_contra h0;have : q=h4:=σ.injective (fe (by rw [hσp0];omega));have:=congrArg Fin.val this;dsimp [h4] at this;have : q.val < p.val:=hqp;omega,
      by show (σ q).val < (σ s).val;omega,by show (σ s).val < (σ p).val;omega⟩
  have hE:∀ {q p : Fin (2*n)},q < p → p.val < p0 → a ≤ (σ q).val → (σ q).val < 2*n - a → 2*n - a ≤ (σ p).val → False:=by
    intro q p hqp hp hq1 hq2 hpv;have hm:m ≠ 0:=fun h=>by have:=hs h;omega
    let s:=Fin.rev (eC (C.symm ⟨0,by omega⟩));have hσs:(σ s).val=2*n - 1 - a:=by rw [h6];have:=hf hm;change (σ (eC (C.symm ⟨0,by omega⟩))).val=a at this;omega
    have v5:(σ q).val ≠ 2*n - 1 - a:=fun h=>by
      have:=congrArg Fin.val (σ.injective (fe (h.trans hσs.symm)));simp only [s,eC,Fin.val_rev] at this;have:=(C.symm ⟨0,by omega⟩).isLt;omega
    exact hB ⟨q,p,h4,s,hqp,hp,by show p0 < s.val;simp only [s,eC,Fin.val_rev];have:=(C.symm ⟨0,by omega⟩).isLt;omega,
      by show (σ h4).val < (σ q).val;rw [hσp0];omega,
      by show (σ q).val < (σ s).val;omega,by show (σ s).val < (σ p).val;omega⟩
  have hh:∀ p : Fin (2*n),p.val < p0 → a ≤ (σ p).val → (σ p).val < 2*n - a → n ≤ (σ p).val:=by
    intro p hp hp1 hp2;by_contra hA;push Not at hA;have hm:m ≠ 0:=fun h=>by have:=hs h;omega
    let s:=Fin.rev p;have hσs:(σ s).val=2*n - 1 - (σ p).val:=h6 p;have v6:(σ (eC (C.symm ⟨0,by omega⟩))).val=a:=hf hm
    have vO:(σ (eC (Fin.rev (C.symm ⟨0,by omega⟩)))).val=2*n - 1 - a:=by
      rw [vg,h6,v6]
    have vP:(σ p).val ≠ a:=fun h=>by
      have:=congrArg Fin.val (σ.injective (fe (h.trans v6.symm)));dsimp [eC] at this;omega
    let Dset:=univ.filter (fun i : Fin (2*m)=>(σ (eC i)).val < (σ p).val);have vh:Dset.Nonempty:=⟨C.symm ⟨0,by omega⟩,by simp only [Dset,mf,mu,ta];omega⟩;set h5:=Dset.max' vh;have hF:(σ (eC h5)).val < (σ p).val:=(mf.mp (max'_mem Dset vh)).2
    have hS:∀ i : Fin (2*m),h5 < i → (σ p).val < (σ (eC i)).val:=fun i hi=>by
      have hT:¬ (σ (eC i)).val < (σ p).val:=fun h=>by
        have vi:=le_max' Dset i (by simp only [Dset,mf,mu,ta];exact h);exact not_lt_of_ge vi hi
      have v5:(σ (eC i)).val ≠ (σ p).val:=fun h=>by
        have:=congrArg Fin.val (σ.injective (fe h));dsimp [eC] at this;omega
      omega
    let Qvals:=(univ.filter (fun i : Fin (2*m)=>i ≤ h5)).image (fun i=>(σ (eC i)).val);have vj:Qvals.Nonempty:=⟨(σ (eC h5)).val,mem_image.mpr ⟨h5,by simp,rfl⟩⟩;set hG:=Qvals.max' vj;rcases mem_image.mp (max'_mem Qvals vj) with ⟨q1,hq1_le,hσq1⟩;simp only [mf,mu,ta] at hq1_le
    have hL:∀ i : Fin (2*m),i ≤ h5 → (σ (eC i)).val ≤ hG:=fun i hi =>
      le_max' Qvals (σ (eC i)).val (mem_image.mpr ⟨i,by simp [hi],rfl⟩)
    by_cases vS:(σ s).val < hG
    · have hH:q1 < h5:=lt_of_le_of_ne hq1_le (fun h=>by subst h;omega)
      exact hB ⟨p,eC q1,eC h5,s,by show p.val < (eC q1).val;dsimp [eC];omega,
        vf hH,by show (eC h5).val < s.val;simp only [eC,s,Fin.val_rev];have:=h5.isLt;omega,
        hF,by show (σ p).val < (σ s).val;omega,by show (σ s).val < (σ (eC q1)).val;omega⟩
    ·
      have vQ:hG ≠ (σ s).val:=fun h=>by
        have:=congrArg Fin.val (σ.injective (fe (hσq1.trans h)));simp only [eC,s,Fin.val_rev] at this;have:=q1.isLt;omega
      have hI:h5.val+1 < 2*m:=by
        by_contra hT
        have vb:Fin.rev (C.symm ⟨0,by omega⟩) ≤ h5:=by
          have:=(Fin.rev (C.symm ⟨0,by omega⟩)).isLt;show (Fin.rev _).val ≤ h5.val;omega
        have:=hL _ vb;omega
      have hk:¬ (∀ j : Fin (2*m),h5 < j → hG < (σ (eC j)).val):=by
        intro hall;refine vw (h5.val+1) ⟨by omega,hI,fun i hi => ?_⟩
        by_contra hT;push Not at hT
        have hJ:univ.filter (fun j : Fin (2*m)=>(C j).val < h5.val+1) ⊆
            (univ.filter (fun j : Fin (2*m)=>j.val < h5.val+1)).erase i:=by
          intro j hj;simp only [mf,mu,ta,mem_erase] at hj ⊢;refine ⟨fun h=>by subst h;omega,?_⟩
          by_contra hge'
          have vy:(σ (eC i)).val < (σ (eC j)).val:=lt_of_le_of_lt (hL i (by show i.val ≤ h5.val;omega))
            (hall j (by show h5.val < j.val;omega))
          have vz:=(hC i j).mpr vy;have : (C i).val < (C j).val:=vz;omega
        have vk:=co C (k:=h5.val+1) (by omega);have vl:=c8 (N:=2*m) (k:=h5.val+1) (by omega)
        have vm:i ∈ univ.filter (fun j : Fin (2*m)=>j.val < h5.val+1):=by
          simp only [mf,mu,ta];exact hi
        have vi:=card_le_card hJ;rw [vk,card_erase_of_mem vm,vl] at vi;omega
      push Not at hk
      rcases hk with ⟨r2,hr2_gt,hr2_le⟩;have v0:(σ p).val < (σ (eC r2)).val:=hS r2 hr2_gt
      have vD:(σ (eC r2)).val ≠ hG:=fun h=>by
        have:=congrArg Fin.val (σ.injective (fe (h.trans hσq1.symm)));dsimp [eC] at this;have : q1.val ≤ h5.val:=hq1_le;have : h5.val < r2.val:=hr2_gt;omega
      have hH:q1 < h5:=lt_of_le_of_ne hq1_le (fun h=>by subst h;omega)
      exact hB ⟨p,eC q1,eC h5,eC r2,by show p.val < (eC q1).val;dsimp [eC];omega,
        vf hH,vf hr2_gt,hF,v0,by show (σ (eC r2)).val < (σ (eC q1)).val;omega⟩
  set Lhi:=univ.filter (fun i : Fin (2*n)=>i.val < p0 ∧ 2*n - a ≤ (σ i).val);set Lmid:=univ.filter (fun i : Fin (2*n)=>i.val < p0 ∧ a ≤ (σ i).val ∧ (σ i).val < 2*n - a);set Llo:=univ.filter (fun i : Fin (2*n)=>i.val < p0 ∧ (σ i).val < a);set r0:=Lhi.card;set d:=Lmid.card
  have hM:Lhi=univ.filter (fun i : Fin (2*n)=>i.val < r0):=by
    have hQ:∀ i j : Fin (2*n),i ∈ Lhi → j < i → j ∈ Lhi:=by
      intro i j hi hji;simp only [Lhi,mf,mu,ta] at hi ⊢;refine ⟨by have : j.val < i.val:=hji;omega,?_⟩
      by_contra hA;push Not at hA;by_cases v7:(σ j).val < a
      · exact hg hji hi.1 v7 hi.2
      · exact hE hji hi.1 (by omega) hA hi.2
    have hJ:Lhi ⊆ univ.filter (fun i : Fin (2*n)=>i.val < r0):=by
      intro i hi;simp only [mf,mu,ta]
      have ht:univ.filter (fun j : Fin (2*n)=>j.val ≤ i.val) ⊆ Lhi:=fun j hj=>by
        simp only [mf,mu,ta] at hj;rcases eq_or_lt_of_le hj with h | h
        · have : j=i:=fe h;subst this;exact hi
        · exact hQ i j hi h
      have v1:=er i;have:=card_le_card ht;omega
    have vE:r0 ≤ p0:=by
      have : Lhi ⊆ univ.filter (fun i : Fin (2*n)=>i.val < p0):=fun i hi=>by
        simp only [Lhi,mf,mu,ta] at hi ⊢;exact hi.1
      have hc:=c8 (N:=2*n) (k:=p0) (by omega);have:=card_le_card this;omega
    have hU:=c8 (N:=2*n) (k:=r0) (by omega);exact eq_of_subset_of_card_le hJ (by omega)
  have hw:Lhi ∪ Lmid=univ.filter (fun i : Fin (2*n)=>i.val < r0+d):=by
    have hr:Disjoint Lhi Lmid:=disjoint_left.mpr fun i h1 h2=>by
      simp only [Lhi,Lmid,mf,mu,ta] at h1 h2;omega
    have hQ:∀ i j : Fin (2*n),i ∈ Lhi ∪ Lmid → j < i → j ∈ Lhi ∪ Lmid:=by
      intro i j hi hji;simp only [mem_union,Lhi,Lmid,mf,mu,ta] at hi ⊢;have vn:j.val < p0:=by rcases hi with h | h <;> (have:j.val < i.val:=hji;omega)
      by_cases v7:(σ j).val < a
      · exfalso;rcases hi with h | h
        · exact hg hji h.1 v7 h.2
        · exact hD hji h.1 v7 h.2.1 h.2.2
      · by_cases vF:2*n - a ≤ (σ j).val
        · exact Or.inl ⟨vn,vF⟩
        · exact Or.inr ⟨vn,by omega,by omega⟩
    have hJ:Lhi ∪ Lmid ⊆ univ.filter (fun i : Fin (2*n)=>i.val < r0+d):=by
      intro i hi;simp only [mf,mu,ta]
      have ht:univ.filter (fun j : Fin (2*n)=>j.val ≤ i.val) ⊆ Lhi ∪ Lmid:=fun j hj=>by
        simp only [mf,mu,ta] at hj;rcases eq_or_lt_of_le hj with h | h
        · have : j=i:=fe h;subst this;exact hi
        · exact hQ i j hi h
      have v1:=er i;have:=card_le_card ht;rw [card_union_of_disjoint hr] at this;omega
    have vo:r0+d ≤ p0:=by
      have : Lhi ∪ Lmid ⊆ univ.filter (fun i : Fin (2*n)=>i.val < p0):=fun i hi=>by
        simp only [mem_union,Lhi,Lmid,mf,mu,ta] at hi ⊢;rcases hi with h | h <;> exact h.1
      have hc:=c8 (N:=2*n) (k:=p0) (by omega);have:=card_le_card this;rw [card_union_of_disjoint hr] at this;omega
    have hU:=c8 (N:=2*n) (k:=r0+d) (by omega);exact eq_of_subset_of_card_le hJ (by rw [card_union_of_disjoint hr,hU])
  have hV:∀ x : Fin (2*n),x.val < r0 ↔ x.val < p0 ∧ 2*n - a ≤ (σ x).val:=fun x=>by
    have : x ∈ Lhi ↔ x ∈ univ.filter (fun y : Fin (2*n)=>y.val < r0):=by rw [hM]
    simpa [Lhi] using this.symm
  have hK:∀ x : Fin (2*n),x.val < r0+d ↔ x.val < p0 ∧ a ≤ (σ x).val:=fun x=>by
    have : x ∈ Lhi ∪ Lmid ↔ x ∈ univ.filter (fun y : Fin (2*n)=>y.val < r0+d):=by rw [hw]
    simp only [mem_union,Lhi,Lmid,mf,mu,ta] at this;constructor
    · intro h;rcases this.mpr h with ⟨h1,h2⟩ | ⟨h1,h2,_⟩ <;> exact ⟨h1,by omega⟩
    · rintro ⟨h1,h2⟩;apply this.mp
      by_cases h3:2*n - a ≤ (σ x).val
      · exact Or.inl ⟨h1,h3⟩
      · exact Or.inr ⟨h1,h2,by omega⟩
  have hW:r0+d ≤ p0:=by
    by_contra hgt;have:=(hK h4).mp (by dsimp [h4];omega);dsimp [h4] at this;omega
  have ha:∀ i : Fin (2*n),(σ i).val < a ↔ ((r0+d ≤ i.val ∧ i.val < n - m) ∨ 2*n - r0 ≤ i.val):=by
    intro i;constructor
    · intro hA
      by_cases h1:i.val < n - m
      · by_cases h2:i.val < r0+d
        · have:=(hK i).mp h2;omega
        · exact Or.inl ⟨by omega,h1⟩
      · by_cases h2:i.val < n+m
        · have:=hd ⟨i.val - (n - m),by omega⟩
          have vG:(⟨n - m+(i.val - (n - m)),by omega⟩ : Fin (2*n))=i:=fe (by dsimp;omega);rw [vG] at this;omega
        · have vc:(Fin.rev i).val < n - m:=by simp only [Fin.val_rev];omega
          have hσrev:2*n - a ≤ (σ (Fin.rev i)).val:=by rw [h6];omega
          have vd:(Fin.rev i).val < p0:=by
            by_contra hT;by_cases v2:(Fin.rev i).val=p0
            · have : Fin.rev i=h4:=fe v2;rw [this,hσp0] at hσrev;omega
            · have:=hP (Fin.rev i) (by omega) vc;omega
          have hz:=(hV (Fin.rev i)).mpr ⟨vd,hσrev⟩;simp only [Fin.val_rev] at hz;exact Or.inr (by omega)
    · rintro (⟨h1,h2⟩ | h3)
      · by_cases hp:i.val < p0
        · by_contra hT;exact h1.not_gt ((hK i).mpr ⟨hp,by omega⟩)
        · by_cases v2:i.val=p0
          · have : i=h4:=fe v2;rw [this,hσp0];omega
          · exact hP i (by omega) h2
      · have hz:(Fin.rev i).val < r0:=by simp only [Fin.val_rev];omega
        have:=((hV (Fin.rev i)).mp hz).2;have vH:=h6 i;omega
  have ve:a+m + d=n:=by
    have vo:r0+d ≤ n - m:=by omega
    have hN:=co σ (k:=a) (by omega)
    have vp:univ.filter (fun i : Fin (2*n)=>(σ i).val < a) =
        univ.filter (fun i : Fin (2*n)=>r0+d ≤ i.val ∧ i.val < n - m) ∪
        univ.filter (fun i : Fin (2*n)=>2*n - r0 ≤ i.val):=by
      ext i;simp only [mf,mu,ta,mem_union];exact ha i
    have hr:Disjoint (univ.filter (fun i : Fin (2*n)=>r0+d ≤ i.val ∧ i.val < n - m))
        (univ.filter (fun i : Fin (2*n)=>2*n - r0 ≤ i.val)) :=
      disjoint_left.mpr fun i h1 h2=>by simp only [mf,mu,ta] at h1 h2;omega
    have vI:=gb (N:=2*n) (a:=r0+d) (b:=n - m) (by omega);have vJ:=gl (N:=2*n) (a:=2*n - r0) (by omega);rw [vp,card_union_of_disjoint hr,vI,vJ] at hN;omega
  set pa:=a - r0
  have v3:r0 ≤ a:=by
    have hN:(univ.filter (fun i : Fin (2*n)=>2*n - r0 ≤ i.val)).card ≤
        (univ.filter (fun i : Fin (2*n)=>(σ i).val < a)).card :=
      card_le_card fun i hi=>by
        simp only [mf,mu,ta] at hi ⊢;exact (ha i).mpr (Or.inr hi)
    have h1:=gl (N:=2*n) (a:=2*n - r0) (by omega);have h2:=co σ (k:=a) (by omega);omega
  let eπ:Fin (a+1) → Fin (2*n):=fun j =>
    if h1 : j.val < pa then ⟨r0+d + j.val,by omega⟩
    else if h2 : j.val=pa then hn
    else ⟨2*n - 1 - (a - j.val),by omega⟩
  have heπ:StrictMono eπ:=fun j₁ j₂ hA=>by
    have : j₁.val < j₂.val:=hA;show (eπ j₁).val < (eπ j₂).val;unfold eπ;split_ifs <;> simp only [hn,h4,Fin.val_rev] <;> omega
  have hfπ:FI (fun j=>(σ (eπ j)).val):=fun _ _ h=>heπ.injective (σ.injective (fe h));let π:=dn (fun j=>(σ (eπ j)).val) hfπ;have hπAv:Avoids2413 π:=d6 hB heπ
  have hπ_val:∀ j : Fin (a+1),(π j).val=if j.val=pa then a else (σ (eπ j)).val:=fun j=>by
    have v8:∀ u : Fin (a+1),u.val ≠ pa → (σ (eπ u)).val < a:=fun u hu=>by
      apply (ha (eπ u)).mpr;unfold eπ;by_cases h1:u.val < pa
      · rw [dif_pos h1];exact Or.inl ⟨by dsimp;omega,by dsimp;omega⟩
      · rw [dif_neg h1,dif_neg hu];exact Or.inr (by dsimp;omega)
    have hO:(σ (eπ ⟨pa,by omega⟩)).val=2*n - 1:=by
      unfold eπ;rw [dif_neg (by dsimp;omega),dif_pos rfl];exact hσpM
    by_cases v9:j.val=pa
    · rw [if_pos v9]
      have vA:j=⟨pa,by omega⟩:=fe v9;rw [vA];change (univ.filter (fun u : Fin (a+1)=>(σ (eπ u)).val < (σ (eπ ⟨pa,by omega⟩)).val)).card=a
      have vB:univ.filter (fun u : Fin (a+1)=>(σ (eπ u)).val < (σ (eπ ⟨pa,by omega⟩)).val) =
          univ.erase ⟨pa,by omega⟩:=by
        ext u;simp only [mf,mu,ta,mem_erase,and_true,hO];constructor
        · intro h he;subst he;rw [hO] at h;omega
        · intro h;have : u.val ≠ pa:=fun hv=>h (fe hv);have:=v8 u this;omega
      rw [vB,card_erase_of_mem (mu _),card_univ,Fintype.card_fin];omega
    · rw [if_neg v9]
      change (univ.filter (fun u : Fin (a+1)=>(σ (eπ u)).val < (σ (eπ j)).val)).card=(σ (eπ j)).val
      have hX:(univ.filter (fun x : Fin (2*n)=>(σ x).val < (σ (eπ j)).val)).card=(σ (eπ j)).val :=
        fu σ (eπ j)
      conv_rhs=>rw [← hX]
      refine card_bij (fun u _ => eπ u) ?_ ?_ ?_
      · intro u hu;simp only [mf,mu,ta] at hu ⊢;exact hu
      · intro _ _ _ _ h;exact heπ.injective h
      · intro x hx;simp only [mf,mu,ta] at hx
        have vK:(σ x).val < a:=lt_trans hx (v8 j v9);rcases (ha x).mp vK with ⟨h1,h2⟩ | h3
        · refine ⟨⟨x.val - (r0+d),by omega⟩,?_,?_⟩
          · simp only [mf,mu,ta]
            have : eπ ⟨x.val - (r0+d),by omega⟩=x:=by unfold eπ;rw [dif_pos (by dsimp;omega)];exact fe (by dsimp;omega)
            rw [this];exact hx
          · unfold eπ;rw [dif_pos (by dsimp;omega)];exact fe (by dsimp;omega)
        · refine ⟨⟨a - (2*n - 1 - x.val),by omega⟩,?_,?_⟩
          · simp only [mf,mu,ta]
            have : eπ ⟨a - (2*n - 1 - x.val),by omega⟩=x:=by
              unfold eπ;rw [dif_neg (by dsimp;omega),dif_neg (by dsimp;omega)];exact fe (by dsimp;have:=x.isLt;omega)
            rw [this];exact hx
          · unfold eπ;rw [dif_neg (by dsimp;omega),dif_neg (by dsimp;omega)];exact fe (by dsimp;have:=x.isLt;omega)
  have hπ_symm_a:(π.symm ⟨a,by omega⟩).val=pa:=by
    have : π ⟨pa,by omega⟩=⟨a,by omega⟩:=fe (by rw [hπ_val];simp);have vq:=congrArg π.symm this;rw [Equiv.symm_apply_apply] at vq;exact (congrArg Fin.val vq).symm
  have hπInd:b3 π:=by
    rw [c6 (by omega) hπAv]
    have h0:π ⟨p0 - (r0+d),by omega⟩=⟨0,by omega⟩:=by
      apply fe;rw [hπ_val,if_neg (by dsimp;omega)]
      have vL:eπ ⟨p0 - (r0+d),by omega⟩=h4:=by
        unfold eπ;rw [dif_pos (by dsimp;omega)];exact fe (by dsimp [h4];omega)
      rw [vL,hσp0]
    have va:=congrArg π.symm h0;rw [Equiv.symm_apply_apply] at va;have vT:(π.symm ⟨0,by omega⟩).val=p0 - (r0+d):=(congrArg Fin.val va).symm;have vU:(π.symm ⟨a+1 - 1,by omega⟩).val=pa:=hπ_symm_a;omega
  have hR:∀ x : Fin (2*n),2*n - (r0+d) ≤ x.val → x.val < 2*n - r0 →
      a < (σ x).val ∧ (σ x).val < n:=fun x h1 h2=>by
    have hb:Fin.rev x ∈ Lmid:=by
      have vM:Fin.rev x ∈ Lhi ∪ Lmid:=by rw [hw];simp only [mf,mu,ta,Fin.val_rev];omega
      have vN:Fin.rev x ∉ Lhi:=by rw [hM];simp only [mf,mu,ta,Fin.val_rev];omega
      exact (mem_union.mp vM).resolve_left vN
    simp only [Lmid,mf,mu,ta] at hb;have vR:=hh (Fin.rev x) hb.1 hb.2.1 hb.2.2;have vH:=h6 x
    have v5:(σ x).val ≠ a:=fun h=>by
      have hm:m ≠ 0:=fun hm0=>by have:=hs hm0;omega
      have v6:(σ (eC (C.symm ⟨0,by omega⟩))).val=a:=hf hm;have:=congrArg Fin.val (σ.injective (fe (h.trans v6.symm)));dsimp [eC] at this;have:=(C.symm ⟨0,by omega⟩).isLt;omega
    omega
  have hY:∀ y : Fin (2*n),y.val < r0+d → n ≤ (σ y).val:=fun y hy=>by
    have vr:y ∈ Lhi ∪ Lmid:=by rw [hw];simp only [mf,mu,ta];exact hy
    simp only [mem_union,Lhi,Lmid,mf,mu,ta] at vr;rcases vr with h | h
    · omega
    · exact hh y h.1 h.2.1 h.2.2
  have hπ_L0A:∀ (y:Fin (2*n)) (_hy1:r0+d ≤ y.val) (_hy2:y.val < n - m),
      (π ⟨y.val - (r0+d),by omega⟩).val=(σ y).val:=fun y hy1 hy2=>by
    rw [hπ_val,if_neg (by dsimp;omega)]
    have he:eπ ⟨y.val - (r0+d),by omega⟩=y:=by
      unfold eπ;rw [dif_pos (by dsimp;omega)];exact fe (by dsimp;omega)
    rw [he]
  have hπ_R0:∀ (y:Fin (2*n)) (_hy1:2*n - r0 ≤ y.val),
      (π ⟨a - (Fin.rev y).val,by simp only [Fin.val_rev];omega⟩).val=(σ y).val:=fun y hy1=>by
    rw [hπ_val,if_neg (by simp only [Fin.val_rev];omega)]
    have he:eπ ⟨a - (Fin.rev y).val,by simp only [Fin.val_rev];omega⟩=y:=by
      unfold eπ;rw [dif_neg (by simp only [Fin.val_rev];omega),dif_neg (by simp only [Fin.val_rev];omega)]
      exact fe (by simp only [Fin.val_rev];have:=y.isLt;omega)
    rw [he]
  have hσpM':(σ ⟨2*n - 1 - p0,by omega⟩).val=2*n - 1:=by
    have : (⟨2*n - 1 - p0,by omega⟩ : Fin (2*n))=hn:=fe (by simp only [hn,h4,Fin.val_rev];omega);rw [this];exact hσpM
  rcases kg hB h6 vt vs v3 hW ve hZ hs hσpM'
      vu vv hC hd hf ha hY hR hπ_symm_a hπ_L0A hπ_R0
    with ⟨k,v4,ρ,hρAv,hpsi⟩
  exact ⟨π,hπAv,hπInd,k,v4,ρ,hρAv,hpsi⟩
lemma kd {n:ℕ} (hn:1 ≤ n) {σ:Pm (Fin (2*n))}
    (hA:RCInvariant σ) (hK:Avoids2413 σ) (hV:b3 σ) :
    ∃ (a m : ℕ) (_ha:1 ≤ a) (π:Pm (Fin (a+1))) (_hπAv:Avoids2413 π) (_hπInd:b3 π)
      (C:Pm (Fin (2*m))) (hg:RCInvariant C) (_hCAv:Avoids2413 C) (_hCInd:cu C)
      (k:Fin (a3 C - 1) → ℕ) (hx:a+m + ∑ r,k r=n)
      (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r))) (_hρAv : ∀ r,Avoids2413 (ρ r)),
      au π hg k hx ρ=σ:=by
  have h6:∀ x : Fin (2*n),(σ (Fin.rev x)).val=2*n - 1 - (σ x).val:=fun x=>by
    have h:=congrArg Fin.val (hA x);rw [Fin.val_rev] at h;have:=(σ x).isLt;omega
  set ha:=σ.symm ⟨0,by omega⟩;set p0:=ha.val;have hD:p0 < n:=(gm hn hA hK).mp hV;have hσp0:(σ ha).val=0:=by simp [ha]
  set hk:=Fin.rev ha;set pM:=hk.val;have hX:pM=2*n - 1 - p0:=by simp [pM,hk,p0,Fin.val_rev];omega
  have hσpM:(σ hk).val=2*n - 1:=by rw [h6 ha,hσp0];omega
  set h3:=n - (p0+1);let h4:Fin (2*h3) → Fin (2*n):=fun i=>⟨p0+1 + i.val,by omega⟩;have hy:StrictMono h4:=fun i j h=>by change p0+1 + i.val < p0+1 + j.val;exact Nat.add_lt_add_left h _
  have hf:∀ i : Fin (2*h3),h4 (Fin.rev i)=Fin.rev (h4 i):=fun i=>by
    apply fe;simp only [h4,Fin.val_rev];omega
  have hb:FI (fun i=>(σ (h4 i)).val):=fun _ _ h=>hy.injective (σ.injective (fe h));let Mperm:=dn (fun i=>(σ (h4 i)).val) hb;have hE:RCInvariant Mperm:=gd hA hy hf;let Prefs:=(range (h3+1)).filter (fun t=>∀ i : Fin (2*h3),i.val < t → (Mperm i).val < t);have hF:Prefs.Nonempty:=⟨0,by simp [Prefs]⟩;set la:=Prefs.max' hF;have hh:la ∈ Prefs:=max'_mem Prefs hF;simp only [Prefs,mf,mr] at hh;rcases hh with ⟨hla_le,hla_cut⟩;have hp:=dr Mperm (by omega) hla_cut;set m:=h3 - la;have v4:p0+1 + la=n - m:=by omega
  let eC:Fin (2*m) → Fin (2*n):=fun i=>⟨n - m+i.val,by omega⟩;have hG:StrictMono eC:=fun i j h=>by change n - m+i.val < n - m+j.val;exact Nat.add_lt_add_left h _
  have hq:∀ i : Fin (2*m),eC (Fin.rev i)=Fin.rev (eC i):=fun i=>by
    apply fe;simp only [eC,Fin.val_rev];omega
  have hr:FI (fun i=>(σ (eC i)).val):=fun _ _ h=>hG.injective (σ.injective (fe h));let C:=dn (fun i=>(σ (eC i)).val) hr;have hg:RCInvariant C:=gd hA hG hq;have hR:Avoids2413 C:=d6 hK hG
  have hs:∀ i : Fin (2*h3),i.val < 2*h3 - la ↔ (Mperm i).val < 2*h3 - la:=by
    by_cases hS:la=0
    · intro i;simp [hS,i.isLt,(Mperm i).isLt]
    · by_cases v3:la=h3
      · intro i
        have h2:2*h3 - la=la:=by omega
        rw [h2];exact hp i
      · exact dr Mperm (by omega) (e9 hE ⟨by omega,by omega,hla_cut⟩).2.2
  have hj:∀ j : Fin (2*m),(Mperm ⟨la+j.val,by omega⟩).val=la+(C j).val:=fun j=>by
    have v5:la ≤ (Mperm ⟨la+j.val,by omega⟩).val:=by
      by_contra hd;have:=(hp ⟨la+j.val,by omega⟩).mpr (by omega);dsimp at this;omega
    have hd:(Mperm ⟨la+j.val,by omega⟩).val < la+2*m:=by
      have:=(hs ⟨la+j.val,by omega⟩).mp (by dsimp;omega);omega
    have hL:(C j).val=(univ.filter (fun u : Fin (2*m)=>(σ (eC u)).val < (σ (eC j)).val)).card:=rfl
    have hM:(Mperm ⟨la+j.val,by omega⟩).val =
        (univ.filter (fun u : Fin (2*h3)=>(Mperm u).val < (Mperm ⟨la+j.val,by omega⟩).val)).card :=
      (fu Mperm ⟨la+j.val,by omega⟩).symm
    have hH:(univ.filter (fun u : Fin (2*h3)=>(Mperm u).val < (Mperm ⟨la+j.val,by omega⟩).val)) =
        univ.filter (fun u : Fin (2*h3)=>u.val < la) ∪
        (univ.filter (fun u : Fin (2*m)=>(σ (eC u)).val < (σ (eC j)).val)).image
          (fun u=>(⟨la+u.val,by omega⟩ : Fin (2*h3))):=by
      ext u;simp only [mf,mu,ta,mem_union,mem_image];constructor
      · intro hu
        by_cases h1:u.val < la
        · exact Or.inl h1
        · have v2:u.val < 2*h3 - la:=(hs u).mpr (by omega)
          refine Or.inr ⟨⟨u.val - la,by omega⟩,?_,fe (by dsimp;omega)⟩
          have he:=(cj hb u ⟨la+j.val,by omega⟩).mp hu;have hI:eC ⟨u.val - la,by omega⟩=h4 u:=fe (by dsimp [eC,h4];omega);have hJ:eC j=h4 ⟨la+j.val,by omega⟩:=fe (by dsimp [eC,h4];omega);rw [hI,hJ];exact he
      · rintro (hu | ⟨v,hv,rfl⟩)
        · have:=hla_cut u hu;show (Mperm u).val < (Mperm _).val;omega
        · exact (cj hb ⟨la+v.val,by omega⟩ ⟨la+j.val,by omega⟩).mpr (by
            have hI:h4 ⟨la+v.val,by omega⟩=eC v:=fe (by dsimp [eC,h4];omega);have hJ:h4 ⟨la+j.val,by omega⟩=eC j:=fe (by dsimp [eC,h4];omega);rw [hI,hJ];exact hv)
    have hN:Disjoint (univ.filter (fun u : Fin (2*h3)=>u.val < la))
        ((univ.filter (fun u : Fin (2*m)=>(σ (eC u)).val < (σ (eC j)).val)).image
          (fun u=>(⟨la+u.val,by omega⟩ : Fin (2*h3)))):=by
      refine disjoint_left.mpr fun u h1 h2 => ?_
      simp only [mf,mu,ta] at h1;rcases mem_image.mp h2 with ⟨v,_,rfl⟩;dsimp at h1;omega
    rw [hM,hH,card_union_of_disjoint hN,c8 (by omega),
      card_image_of_injective _ (fun _ _ h=>fe (by have:=Fin.mk.inj h;omega)),← hL]
  have hz:cu C:=by
    intro c hc
    have hY:∃ c',1 ≤ c' ∧ c' ≤ m ∧ g3 C c':=by
      by_cases hP:c ≤ m
      · exact ⟨c,hc.1,hP,hc⟩
      · exact ⟨2*m - c,by have:=hc.2.1;omega,by omega,e9 hg hc⟩
    rcases hY with ⟨c',hc1,hcm',⟨_,_,hcut⟩⟩
    have hT:la+c' ∈ Prefs:=by
      simp only [Prefs,mf,mr];refine ⟨by omega,fun i hi => ?_⟩
      by_cases h1:i.val < la
      · have:=hla_cut i h1;omega
      · have hZ:(⟨la+(i.val - la),by omega⟩ : Fin (2*h3))=i:=fe (by dsimp;omega)
        rw [← hZ,hj ⟨i.val - la,by omega⟩];have:=hcut ⟨i.val - la,by omega⟩ (by dsimp;omega);omega
    have:=le_max' Prefs (la+c') hT;omega
  let a:ℕ:=if hm : m=0 then n else (σ (eC (C.symm ⟨0,by omega⟩))).val
  have ht:1 ≤ a:=by
    by_cases hm:m=0
    · simp only [a,dif_pos hm];omega
    · simp only [a,dif_neg hm]
      by_contra h0;have v0:eC (C.symm ⟨0,by omega⟩)=ha:=σ.injective (fe (by rw [hσp0];omega));have:=congrArg Fin.val v0;dsimp [eC,p0] at this;omega
  have h5:∀ i : Fin (2*m),a ≤ (σ (eC i)).val ∧ (σ (eC i)).val < 2*n - a:=fun i=>by
    have hm:m ≠ 0:=fun h=>by have:=i.isLt;omega
    simp only [a,dif_neg hm]
    have hP:(σ (eC (C.symm ⟨0,by omega⟩))).val ≤ (σ (eC i)).val:=by
      by_contra hd;push Not at hd;have h1:(C i).val < (C (C.symm ⟨0,by omega⟩)).val:=(cj hr i (C.symm ⟨0,by omega⟩)).mpr hd;rw [Equiv.apply_symm_apply] at h1;exact Nat.not_lt_zero (C i).val h1
    have hB:(σ (eC (C.symm ⟨0,by omega⟩))).val ≤ (σ (eC (Fin.rev i))).val:=by
      by_contra hd;push Not at hd
      have h1:(C (Fin.rev i)).val < (C (C.symm ⟨0,by omega⟩)).val :=
        (cj hr (Fin.rev i) (C.symm ⟨0,by omega⟩)).mpr hd
      rw [Equiv.apply_symm_apply] at h1;exact Nat.not_lt_zero (C (Fin.rev i)).val h1
    rw [hq,h6] at hB;have:=(σ (eC i)).isLt;omega
  have hw:a+m ≤ n:=by
    by_cases hm:m=0
    · simp only [a,dif_pos hm];omega
    · have hU:(univ:Finset (Fin (2*m))).image (fun i=>(σ (eC i)).val) ⊆ Ico a (2*n - a):=by
        intro v hv;rcases mem_image.mp hv with ⟨i,_,rfl⟩;exact mem_Ico.mpr (h5 i)
      have hO:=card_le_card hU;rw [card_image_of_injective _ hr,card_univ,Fintype.card_fin,Nat.card_Ico] at hO;omega
  have hC:∀ i : Fin (2*n),p0 < i.val → i.val < n - m → (σ i).val < a:=fun i h1 h2=>by
    let u:Fin (2*h3):=⟨i.val - (p0+1),by omega⟩;have hQ:h4 u=i:=fe (by dsimp [h4,u];omega);have v6:(Mperm u).val < la:=hla_cut u (by dsimp [u];omega);by_cases hm:m=0
    · simp only [a,dif_pos hm]
      have hW:la ≤ (Mperm (Fin.rev u)).val:=by
        rw [hE,Fin.val_rev];omega
      have hd:(Mperm u).val < (Mperm (Fin.rev u)).val:=by omega
      have he:=(cj hb u (Fin.rev u)).mp hd;rw [hf,hQ,h6] at he;omega
    · simp only [a,dif_neg hm]
      let v:Fin (2*h3):=⟨la+(C.symm ⟨0,by omega⟩).val,by have:=(C.symm ⟨0,by omega⟩).isLt;omega⟩;have v7:la ≤ (Mperm v).val:=by rw [hj];omega
      have he:=(cj hb u v).mp (by show (Mperm u).val < (Mperm v).val;omega);have v1:h4 v=eC (C.symm ⟨0,by omega⟩):=fe (by dsimp [h4,eC,v];omega);rw [hQ,v1] at he;exact he
  have hσp0':(σ ⟨p0,by omega⟩).val=0:=hσp0
  rcases kc hK h6 hD (by omega) hσp0' ht hw
      (fun hm=>by simp only [a,dif_pos hm]) hg hz (fun j=>rfl) (fun u v=>cj hr u v)
      h5 (fun hm=>by simp only [a,dif_neg hm];rfl) hC
    with ⟨π,hπAv,hπInd,k,hx,ρ,hρAv,hpsi⟩
  exact ⟨a,m,ht,π,hπAv,hπInd,C,hg,hR,hz,k,hx,ρ,hρAv,hpsi⟩
lemma fm {n a m : ℕ} (ha:1 ≤ a) {π:Pm (Fin (a+1))}
    (hπAv:Avoids2413 π) (hπInd:b3 π)
    {C:Pm (Fin (2*m))} (h3:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h4:a+m + ∑ r,k r=n) (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    {g:ℕ} (hg:g ≤ a) :
    an (au π h3 k h4 ρ) g ↔ an π g:=by
  set σ:=au π h3 k h4 ρ;have hx:=bt ha hπAv hπInd;set pa:=(π.symm ⟨a,by omega⟩).val;have hv:pa ≤ a:=by have:=(π.symm ⟨a,by omega⟩).isLt;omega
  set r0:=a - pa;set d:=∑ r,k r;constructor
  · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
    have hs:(σ p).val < a:=by omega
    have ht:(σ r).val < a:=by have : (σ r).val < (σ p).val:=hrp;omega
    rcases (a7 π h3 k h4 ρ p).mp hs with ⟨hp1,hp2⟩ | hp3
    · have hp_π:(σ p).val=(π ⟨p.val - (r0+d),by omega⟩).val:=bx π h3 k h4 ρ p hp1 hp2
      rcases (a7 π h3 k h4 ρ r).mp ht with ⟨hr1,hr2⟩ | hk
      · have hf:r0+d ≤ q.val:=by have : p.val < q.val:=hpq;omega
        have hh:q.val < n - m:=by have : q.val < r.val:=hqr;omega
        have hq_π:(σ q).val=(π ⟨q.val - (r0+d),by omega⟩).val:=bx π h3 k h4 ρ q hf hh;have hr_π:(σ r).val=(π ⟨r.val - (r0+d),by omega⟩).val:=bx π h3 k h4 ρ r hr1 hr2
        refine ⟨⟨p.val - (r0+d),by omega⟩,⟨q.val - (r0+d),by omega⟩,⟨r.val - (r0+d),by omega⟩,
          by show p.val - (r0+d) < q.val - (r0+d);have : p.val < q.val:=hpq;omega,
          by show q.val - (r0+d) < r.val - (r0+d);have : q.val < r.val:=hqr;omega,
          by show (π _).val < (π _).val;have : (σ r).val < (σ p).val:=hrp;omega,by omega,by omega⟩
      · have hr_π:(σ r).val=(π ⟨a - (Fin.rev r).val,by simp only [Fin.val_rev];omega⟩).val:=d3 π h3 k h4 ρ r hk
        by_cases hu:(σ q).val < a
        · rcases (a7 π h3 k h4 ρ q).mp hu with ⟨hf,hh⟩ | hi
          · have hq_π:(σ q).val=(π ⟨q.val - (r0+d),by omega⟩).val:=bx π h3 k h4 ρ q hf hh
            refine ⟨⟨p.val - (r0+d),by omega⟩,⟨q.val - (r0+d),by omega⟩,⟨a - (Fin.rev r).val,by simp only [Fin.val_rev];omega⟩,
              by show p.val - (r0+d) < q.val - (r0+d);have : p.val < q.val:=hpq;omega,
              by show q.val - (r0+d) < a - (Fin.rev r).val;simp only [Fin.val_rev];omega,
              by show (π _).val < (π _).val;have : (σ r).val < (σ p).val:=hrp;omega,by omega,by omega⟩
          · have hq_π:(σ q).val=(π ⟨a - (Fin.rev q).val,by simp only [Fin.val_rev];omega⟩).val:=d3 π h3 k h4 ρ q hi
            refine ⟨⟨p.val - (r0+d),by omega⟩,⟨a - (Fin.rev q).val,by simp only [Fin.val_rev];omega⟩,
              ⟨a - (Fin.rev r).val,by simp only [Fin.val_rev];omega⟩,
              by show p.val - (r0+d) < a - (Fin.rev q).val;simp only [Fin.val_rev];omega,
              by show a - (Fin.rev q).val < a - (Fin.rev r).val;simp only [Fin.val_rev];have : q.val < r.val:=hqr;omega,
              by show (π _).val < (π _).val;have : (σ r).val < (σ p).val:=hrp;omega,by omega,by omega⟩
        ·
          refine ⟨⟨p.val - (r0+d),by omega⟩,π.symm ⟨a,by omega⟩,⟨a - (Fin.rev r).val,by simp only [Fin.val_rev];omega⟩,
            by show p.val - (r0+d) < pa;omega,
            by show pa < a - (Fin.rev r).val;simp only [Fin.val_rev];omega,
            by show (π _).val < (π _).val;have : (σ r).val < (σ p).val:=hrp;omega,by omega,by simp [hg]⟩
    · have hi:2*n - r0 ≤ q.val:=by have : p.val < q.val:=hpq;omega
      have hk:2*n - r0 ≤ r.val:=by have : q.val < r.val:=hqr;omega
      have hp_π:(σ p).val=(π ⟨a - (Fin.rev p).val,by simp only [Fin.val_rev];omega⟩).val:=d3 π h3 k h4 ρ p hp3;have hq_π:(σ q).val=(π ⟨a - (Fin.rev q).val,by simp only [Fin.val_rev];omega⟩).val:=d3 π h3 k h4 ρ q hi;have hr_π:(σ r).val=(π ⟨a - (Fin.rev r).val,by simp only [Fin.val_rev];omega⟩).val:=d3 π h3 k h4 ρ r hk
      refine ⟨⟨a - (Fin.rev p).val,by simp only [Fin.val_rev];omega⟩,
        ⟨a - (Fin.rev q).val,by simp only [Fin.val_rev];omega⟩,
        ⟨a - (Fin.rev r).val,by simp only [Fin.val_rev];omega⟩,
        by show a - (Fin.rev p).val < a - (Fin.rev q).val;simp only [Fin.val_rev];have : p.val < q.val:=hpq;omega,
        by show a - (Fin.rev q).val < a - (Fin.rev r).val;simp only [Fin.val_rev];have : q.val < r.val:=hqr;omega,
        by show (π _).val < (π _).val;have : (σ r).val < (σ p).val:=hrp;omega,by omega,by omega⟩
  · rintro ⟨p',q',r',hpq',hqr',hrp',hp',hq'⟩
    let h5:Fin (a+1) → Fin (2*n):=fun j =>
      if h1 : j.val < pa then ⟨r0+d + j.val,by omega⟩
      else if h2 : j.val=pa then Fin.rev ⟨r0+d + (π.symm ⟨0,by omega⟩).val,by omega⟩
      else ⟨2*n - 1 - (a - j.val),by omega⟩
    have hb:StrictMono h5:=fun j₁ j₂ h=>by
      have : j₁.val < j₂.val:=h;show (h5 j₁).val < (h5 j₂).val;unfold h5;split_ifs <;> simp only [Fin.val_rev] <;> omega
    have h6:∀ j : Fin (a+1),j.val ≠ pa → (σ (h5 j)).val=(π j).val:=fun j hj=>by
      unfold h5
      by_cases h1:j.val < pa
      · rw [dif_pos h1,bx π h3 k h4 ρ _ (by dsimp;omega) (by dsimp;omega)]
        congr 2;exact fe (by dsimp;omega)
      · rw [dif_neg h1,dif_neg hj,d3 π h3 k h4 ρ _ (by dsimp;omega)]
        congr 2;exact fe (by simp only [Fin.val_rev];omega)
    have he:∀ j : Fin (a+1),j.val=pa → (σ (h5 j)).val=2*n - 1:=fun j hj=>by
      unfold h5;rw [dif_neg (by omega),dif_pos hj]
      have hw:(π.symm ⟨0,by omega⟩).val=(π.symm 0).val:=rfl;have hr:=congrArg Fin.val (bk π h3 k h4 ρ ⟨r0+d + (π.symm ⟨0,by omega⟩).val,by omega⟩);rw [Fin.val_rev] at hr
      rw [show (σ (Fin.rev ⟨r0+d + (π.symm ⟨0,by omega⟩).val,by omega⟩)).val = _ from hr,
          bx π h3 k h4 ρ _ (by dsimp [r0,d,pa];omega) (by dsimp [r0,d,pa];omega)]
      have h0:(⟨r0+d + (π.symm ⟨0,by omega⟩).val - (r0+d),by omega⟩ : Fin (a+1))=π.symm ⟨0,by omega⟩ :=
        fe (by dsimp;omega)
      rw [h0];simp
    have hc:p'.val ≠ pa:=fun h=>by
      have h1:(π p').val < g:=hp';have hm:p'=π.symm ⟨a,by omega⟩:=fe h;rw [hm,Equiv.apply_symm_apply] at h1;dsimp at h1;omega
    have hn:r'.val ≠ pa:=fun h=>by
      have hm:r'=π.symm ⟨a,by omega⟩:=fe h;have h1:(π r').val < (π p').val:=hrp';rw [hm,Equiv.apply_symm_apply] at h1;dsimp at h1;have:=(π p').isLt;omega
    refine ⟨h5 p',h5 q',h5 r',hb hpq',hb hqr',
      by show (σ (h5 r')).val < (σ (h5 p')).val;rw [h6 r' hn,h6 p' hc];exact hrp',
      by rw [h6 p' hc];exact hp',?_⟩
    by_cases hd:q'.val=pa
    · rw [he q' hd];omega
    · rw [h6 q' hd];exact hq'
lemma ef {n a m : ℕ} (ha:1 ≤ a) {π:Pm (Fin (a+1))}
    (hπAv:Avoids2413 π) (hπInd:b3 π)
    {C:Pm (Fin (2*m))} (h0:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h1:a+m + ∑ r,k r=n) (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r))) :
    ((ba (au π h0 k h1 ρ)).filter (fun g=>g ≤ a)).card=ad π - 1:=by
  have h3:(ba (au π h0 k h1 ρ)).filter (fun g=>g ≤ a)=(ap π).erase (a+1):=by
    ext g;simp only [ba,ap,mf,mr,mem_erase];constructor
    · rintro ⟨⟨_,hnc⟩,h2⟩
      exact ⟨by omega,by omega,fun hc=>hnc ((fm ha hπAv hπInd h0 k h1 ρ h2).mpr hc)⟩
    · rintro ⟨hne,hlt,hnc⟩
      have h2:g ≤ a:=by omega
      exact ⟨⟨by omega,fun hc=>hnc ((fm ha hπAv hπInd h0 k h1 ρ h2).mp hc)⟩,h2⟩
  rw [h3,card_erase_of_mem (g0 π)];rfl
lemma gq {n a m : ℕ} (ha:1 ≤ a) {π:Pm (Fin (a+1))}
    (hπAv:Avoids2413 π) (hπInd:b3 π)
    (hh:(π.symm ⟨a,by omega⟩).val < a)
    {C:Pm (Fin (2*m))} (h1:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h2:a+m + ∑ r,k r=n) (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r))) :
    a3 (au π h1 k h2 ρ)=ad π - 1:=by
  set σ:=au π h1 k h2 ρ;have hd:=bt ha hπAv hπInd;set pa:=(π.symm ⟨a,by omega⟩).val;set r0:=a - pa;set d:=∑ r,k r
  have h3:ba σ=(ba σ).filter (fun g=>g ≤ a):=by
    ext g;simp only [ba,mf,mr];refine ⟨fun ⟨hg,hnc⟩=>⟨⟨hg,hnc⟩,?_⟩,fun h=>h.1⟩
    by_contra hgt;push Not at hgt
    have hm:1 ≤ m:=by
      by_contra h0;push Not at h0;have h6:m=0:=by omega
      subst h6
      have he:a3 C - 1=0:=by
        have hb:C=1:=by ext i;exact Fin.elim0 i
        rw [hb,f0]
      have hf:∑ r : Fin (a3 C - 1),k r=0:=sz fun r _ => by have:=r.isLt;omega
      omega
    let p:Fin (2*n):=⟨n - m+(C.symm ⟨0,by omega⟩).val,by have:=(C.symm ⟨0,by omega⟩).isLt;omega⟩;let q:Fin (2*n):=Fin.rev ⟨r0+d + (π.symm ⟨0,by omega⟩).val,by omega⟩;let r:Fin (2*n):=⟨2*n - 1,by omega⟩
    have hσp:(σ p).val=a:=by
      rw [show (σ p).val = _ from ac π h1 k h2 ρ p (by dsimp [p];omega) (by dsimp [p];have:=(C.symm ⟨0,by omega⟩).isLt;omega)]
      have h5:(⟨p.val - (n - m),by dsimp [p];have:=(C.symm ⟨0,by omega⟩).isLt;omega⟩ : Fin (2*m))=C.symm ⟨0,by omega⟩ :=
        fe (by dsimp [p];omega)
      rw [h5,Equiv.apply_symm_apply,kj];rfl
    have hσq:(σ q).val=2*n - 1:=by
      have hc:(π.symm ⟨0,by omega⟩).val=(π.symm 0).val:=rfl;have h4:=congrArg Fin.val (bk π h1 k h2 ρ ⟨r0+d + (π.symm ⟨0,by omega⟩).val,by omega⟩);rw [Fin.val_rev] at h4;rw [show (σ q).val = _ from h4,bx π h1 k h2 ρ _ (by dsimp [r0,d,pa];omega) (by dsimp [r0,d,pa];omega)]
      have h0:(⟨r0+d + (π.symm ⟨0,by omega⟩).val - (r0+d),by omega⟩ : Fin (a+1))=π.symm ⟨0,by omega⟩ :=
        fe (by dsimp;omega)
      rw [h0];simp
    have hσr:(σ r).val < a:=(a7 π h1 k h2 ρ r).mpr (Or.inr (by dsimp [r];omega))
    exact hnc ⟨p,q,r,by show p.val < q.val;simp only [p,q,Fin.val_rev];have:=(C.symm ⟨0,by omega⟩).isLt;omega,
      by show q.val < r.val;simp only [q,r,Fin.val_rev];omega,
      by show (σ r).val < (σ p).val;omega,by omega,by omega⟩
  unfold a3;rw [h3];exact ef ha hπAv hπInd h1 k h2 ρ
lemma ij {n a m : ℕ} (ha:1 ≤ a) {π:Pm (Fin (a+1))}
    (hπAv:Avoids2413 π) (hπInd:b3 π)
    (h5:(π.symm ⟨a,by omega⟩).val=a)
    {C:Pm (Fin (2*m))} (h0:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h2:a+m + ∑ r,k r=n) (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    (hh : ∀ r,k r=0) :
    a3 (au π h0 k h2 ρ)=(ad π - 1)+(a3 C - 1):=by
  set σ:=au π h0 k h2 ρ;have h6:∑ r,k r=0:=sz fun r _ => hh r;have hA:a+m=n:=by omega
  have h4:∀ v,c7 C k v=0:=fun v=>by unfold c7;simp [hh]
  have h3:∀ h,1 ≤ h → h ≤ m → (an σ (a+h) ↔ an C h):=fun h hh1 hh2=>by
    constructor
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      have hb:r.val < n+m:=by
        by_contra hge;have hw:(Fin.rev r).val < a:=by simp only [Fin.val_rev];omega
        have hB:(σ (Fin.rev r)).val < a:=(a7 π h0 k h2 ρ (Fin.rev r)).mpr (Or.inl ⟨by rw [h5,h6];omega,by omega⟩);have he:=congrArg Fin.val (bk π h0 k h2 ρ (Fin.rev r));rw [Fin.rev_rev,Fin.val_rev] at he;have hx:(σ r).val=2*n - ((σ (Fin.rev r)).val+1):=he;have : (σ r).val < (σ p).val:=hrp;omega
      have hd:q.val < n+m:=by have : q.val < r.val:=hqr;omega
      have ht:a ≤ p.val:=by
        by_contra hlt;have hy:(σ p).val < a:=(a7 π h0 k h2 ρ p).mpr (Or.inl ⟨by rw [h5,h6];omega,by omega⟩);have hi:(σ r).val < a:=by have : (σ r).val < (σ p).val:=hrp;omega
        rcases (a7 π h0 k h2 ρ r).mp hi with ⟨_,hr2⟩ | hr3
        · have hz:(σ q).val < a:=(a7 π h0 k h2 ρ q).mpr (Or.inl ⟨by rw [h5,h6];omega,by have : q.val < r.val:=hqr;omega⟩)
          omega
        · rw [h5] at hr3;have:=r.isLt;omega
      have hu:a ≤ q.val:=by have : p.val < q.val:=hpq;omega
      have hv:a ≤ r.val:=by have : q.val < r.val:=hqr;omega
      have h1:(σ r).val < (σ p).val:=hrp
      rw [show (σ r).val = _ from ac π h0 k h2 ρ r (by omega) hb,
          show (σ p).val = _ from ac π h0 k h2 ρ p (by omega) (by have : p.val < q.val:=hpq;omega)] at h1
      rw [show (σ p).val = _ from ac π h0 k h2 ρ p (by omega) (by have : p.val < q.val:=hpq;omega)] at hp;rw [show (σ q).val = _ from ac π h0 k h2 ρ q (by omega) hd] at hq;simp only [h4,add_zero] at h1 hp hq
      exact ⟨⟨p.val - (n - m),by have : p.val < q.val:=hpq;omega⟩,⟨q.val - (n - m),by omega⟩,⟨r.val - (n - m),by omega⟩,
        by show p.val - (n - m) < q.val - (n - m);have : p.val < q.val:=hpq;omega,
        by show q.val - (n - m) < r.val - (n - m);have : q.val < r.val:=hqr;omega,
        by show (C _).val < (C _).val;omega,by omega,by omega⟩
    · rintro ⟨p',q',r',hpq',hqr',hrp',hf,hq'⟩
      refine ⟨⟨n - m+p'.val,by omega⟩,⟨n - m+q'.val,by omega⟩,⟨n - m+r'.val,by omega⟩,
        by show n - m+p'.val < n - m+q'.val;have : p'.val < q'.val:=hpq';omega,
        by show n - m+q'.val < n - m+r'.val;have : q'.val < r'.val:=hqr';omega,?_,?_,?_⟩
      · show (σ ⟨n - m+r'.val,by omega⟩).val < (σ ⟨n - m+p'.val,by omega⟩).val
        rw [show (σ _).val = _ from ac π h0 k h2 ρ _ (by dsimp;omega) (by dsimp;omega),
            show (σ _).val = _ from ac π h0 k h2 ρ _ (by dsimp;omega) (by dsimp;omega)]
        simp only [h4,add_zero];have hm:(⟨n - m+r'.val - (n - m),by omega⟩ : Fin (2*m))=r':=fe (by dsimp;omega);have hf:(⟨n - m+p'.val - (n - m),by omega⟩ : Fin (2*m))=p':=fe (by dsimp;omega);rw [hm,hf];have : (C r').val < (C p').val:=hrp';omega
      · rw [show (σ _).val = _ from ac π h0 k h2 ρ _ (by dsimp;omega) (by dsimp;omega)]
        simp only [h4,add_zero];have hj:(⟨n - m+p'.val - (n - m),by omega⟩ : Fin (2*m))=p':=fe (by dsimp;omega);rw [hj];omega
      · rw [show (σ _).val = _ from ac π h0 k h2 ρ _ (by dsimp;omega) (by dsimp;omega)]
        simp only [h4,add_zero];have hk:(⟨n - m+q'.val - (n - m),by omega⟩ : Fin (2*m))=q':=fe (by dsimp;omega);rw [hk];omega
  unfold a3
  rw [← card_filter_add_card_filter_not (s:=ba σ) (p:=fun g=>g ≤ a),
      ef ha hπAv hπInd h0 k h2 ρ]
  congr 1
  have hn:(ba σ).filter (fun g=>¬ g ≤ a)=(cx C).image (fun h=>a+h):=by
    ext g;simp only [ba,cx,mf,mr,mem_image,mem_erase];constructor
    · rintro ⟨⟨hg,hnc⟩,hgt⟩
      refine ⟨g - a,⟨by omega,by omega,fun hc=>hnc ?_⟩,by omega⟩
      have hs:a+(g - a)=g:=by omega
      rw [← hs];exact (h3 (g - a) (by omega) (by omega)).mpr hc
    · rintro ⟨h,⟨hh0,hhm,hnc⟩,rfl⟩
      exact ⟨⟨by omega,fun hc=>hnc ((h3 h (by omega) (by omega)).mp hc)⟩,by omega⟩
  rw [hn,card_image_of_injective _ (fun _ _ h=>by omega),et];rfl
lemma ig {n a m : ℕ} (ha:1 ≤ a) {π:Pm (Fin (a+1))}
    (hπAv:Avoids2413 π) (hπInd:b3 π)
    (hb:(π.symm ⟨a,by omega⟩).val=a)
    {C:Pm (Fin (2*m))} (h6:RCInvariant C) (k:Fin (a3 C - 1) → ℕ)
    (h5:a+m + ∑ r,k r=n) (ρ:(r : Fin (a3 C - 1)) → Pm (Fin (k r)))
    (h4:Fin (a3 C - 1)) (vm:0 < k h4) (hu : ∀ s : Fin (a3 C - 1),s < h4 → k s=0) :
    a3 (au π h6 k h5 ρ)=(ad π - 1)+h4.val+ad (ρ h4):=by
  set σ:=au π h6 k h5 ρ;have vr:=bt ha hπAv hπInd;set d:=∑ r,k r;have he:a0 k h4=0:=sz fun s hs=>hu s (mf.mp hs).2
  have hh:∀ v < af C h4,c7 C k v=0:=fun v hv=>by
    have:=fw C k h4 hv;omega
  have hC:∀ x : Fin (2*n),2*n - d ≤ x.val → a+af C h4 ≤ (σ x).val:=fun x hx=>by
    rw [show (σ x).val = _ from bg π h6 k h5 ρ x (by rw [hb];dsimp [d] at hx ⊢;omega) (by rw [hb];have:=x.isLt;omega)];set jx:Fin d:=⟨(Fin.rev x).val - (a - (π.symm ⟨a,by omega⟩).val),by simp only [Fin.val_rev];rw [hb];omega⟩;set rx:=aj k rfl jx;have hM:a0 k rx ≤ jx.val ∧ jx.val < a0 k rx+k rx:=a9 k rfl jx;have v1:h4 ≤ rx:=by by_contra h;push Not at h;have:=hu rx h;omega
    have:=(bl C).monotone v1;change a+af C h4 ≤ a+af C rx+a0 k rx+(ρ rx (Fin.rev ⟨jx.val - a0 k rx,by omega⟩)).val;omega
  have hj:∀ x : Fin (2*n),n+m ≤ x.val → x.val < 2*n - d → 2*n - a ≤ (σ x).val:=fun x hx1 hx2=>by
    have vd:(σ (Fin.rev x)).val < a :=
      (a7 π h6 k h5 ρ (Fin.rev x)).mpr (Or.inl ⟨by simp only [Fin.val_rev];rw [hb];omega,by simp only [Fin.val_rev];omega⟩)
    have hI:=congrArg Fin.val (bk π h6 k h5 ρ (Fin.rev x));rw [Fin.rev_rev,Fin.val_rev] at hI;have vn:(σ x).val=2*n - ((σ (Fin.rev x)).val+1):=hI;omega
  have hP:∀ g,a+af C h4+k h4 < g → g ≤ n → an σ g:=fun g hg1 hg2=>by
    have vj:af C h4 < m:=by
      by_contra hi;have vo:af C h4=m:=le_antisymm (ar C h4).2.1 (by omega)
      have v2:∀ s : Fin (a3 C - 1),s ≠ h4 → k s=0:=fun s hs=>by
        rcases lt_or_gt_of_ne hs with h | h
        · exact hu s h
        · exfalso;have:=bl C h;have:=(ar C s).2.1;omega
      have vk:d=k h4:=by
        rw [show d=∑ s,k s from rfl,sum_eq_single h4 (fun s _ h=>v2 s h) (fun h=>absurd (mu _) h)]
      omega
    have v3:c7 C k (af C h4)=k h4:=by
      unfold c7
      have h2:∑ s : Fin (a3 C - 1),(if 2*m - af C s ≤ af C h4 then k s else 0)=0 :=
        sz fun s _ => by have:=(ar C s).2.1;rw [if_neg (by omega)]
      rw [h2,add_zero,sum_eq_single h4]
      · simp
      · intro s _ hs
        rcases lt_or_gt_of_ne hs with h | h
        · simp [hu s h]
        · have:=bl C h;rw [if_neg (by omega)]
      · intro h;exact absurd (mu _) h
    let v:Fin (2*m):=⟨af C h4,by omega⟩;let p:Fin (2*n):=⟨n - m+(C.symm v).val,by have:=(C.symm v).isLt;omega⟩;let q:Fin (2*n):=Fin.rev ⟨d+(π.symm ⟨0,by omega⟩).val,by omega⟩;let r:Fin (2*n):=⟨2*n - 1,by omega⟩
    have hσp:(σ p).val=a+af C h4+k h4:=by
      rw [show (σ p).val = _ from ac π h6 k h5 ρ p (by dsimp [p];omega) (by dsimp [p];have:=(C.symm v).isLt;omega)]
      have v4:(⟨p.val - (n - m),by dsimp [p];have:=(C.symm v).isLt;omega⟩ : Fin (2*m))=C.symm v :=
        fe (by dsimp [p];omega)
      rw [v4,Equiv.apply_symm_apply];dsimp [v];rw [v3]
    have hσq:(σ q).val=2*n - 1:=by
      have vp:(π.symm ⟨0,by omega⟩).val=(π.symm 0).val:=rfl;have hI:=congrArg Fin.val (bk π h6 k h5 ρ ⟨d+(π.symm ⟨0,by omega⟩).val,by omega⟩);rw [Fin.val_rev] at hI;rw [show (σ q).val = _ from hI,bx π h6 k h5 ρ _ (by rw [hb];dsimp [d];omega) (by dsimp [d];omega)]
      have h0:(⟨d+(π.symm ⟨0,by omega⟩).val - ((a - (π.symm ⟨a,by omega⟩).val)+∑ s,k s),
          by have:=(π.symm ⟨a,by omega⟩).isLt;omega⟩ : Fin (a+1))=π.symm ⟨0,by omega⟩ :=
        fe (by dsimp [d];rw [hb];omega)
      rw [h0];simp
    have hσr:(σ r).val < a+af C h4+k h4:=by
      have hT:0 < d:=by have:=aa k h4;omega
      rw [show (σ r).val = _ from bg π h6 k h5 ρ r (by rw [hb];dsimp [r,d];omega) (by rw [hb];dsimp [r];omega)];set jr:Fin d:=⟨(Fin.rev r).val - (a - (π.symm ⟨a,by omega⟩).val),by simp only [r,Fin.val_rev];rw [hb];omega⟩
      have hU:aj k rfl jr=h4 :=
        d7 k rfl jr (by simp only [jr,r,Fin.val_rev];rw [hb,he];omega)
          (by simp only [jr,r,Fin.val_rev];rw [hb,he];omega)
      have hV:∀ (r':Fin (a3 C - 1)) (hX:r'=h4) (pf:jr.val - a0 k r' < k r'),
          a+af C r'+a0 k r'+(ρ r' (Fin.rev ⟨jr.val - a0 k r',pf⟩)).val < a+af C h4+k h4:=by
        rintro r' rfl pf;have:=(ρ r' (Fin.rev ⟨jr.val - a0 k r',pf⟩)).isLt;have:=he;omega
      exact hV (aj k rfl jr) hU _
    have hT:0 < d:=by have:=aa k h4;omega
    exact ⟨p,q,r,by show p.val < q.val;simp only [p,q,Fin.val_rev];have:=(C.symm v).isLt;omega,
      by show q.val < r.val;simp only [q,r,Fin.val_rev];omega,by show (σ r).val < (σ p).val;omega,
      by omega,by omega⟩
  have hm:∀ g,a < g → g < a+af C h4 →
      (¬ an σ g ↔ ∃ s : Fin (a3 C - 1),s < h4 ∧ g=a+af C s):=fun g hg1 hg2=>by
    have hW:an σ g ↔ an C (g - a):=by
      constructor
      · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
        have hN:(σ p).val < a+af C h4:=by omega
        have ve:(σ r).val < a+af C h4:=by have : (σ r).val < (σ p).val:=hrp;omega
        have hk:r.val < n+m:=by
          by_contra hi;by_cases h1:r.val < 2*n - d
          · have:=hj r (by omega) h1;have:=(ar C h4).2.1;omega
          · have:=hC r (by omega);omega
        have hf:n - m ≤ p.val:=by
          by_contra hlt;by_cases h1:p.val < d
          · have hi:=(bi π C k h5 ρ (i:=p.val) (by omega) (by rw [hb];omega) (by rw [hb];dsimp [d] at h1 ⊢;omega)).1
            have hD:(σ p).val=(c0 π C k h5 ρ p.val (by omega)).val:=by
              change (ay π C k h5 ρ p).val = _;unfold ay;rw [dif_pos (by omega)]
            have:=(ar C h4).2.1;omega
          · have v5:(σ p).val < a:=(a7 π h6 k h5 ρ p).mpr (Or.inl ⟨by rw [hb];omega,by omega⟩)
            have hK:(σ r).val < a:=by have : (σ r).val < (σ p).val:=hrp;omega
            rcases (a7 π h6 k h5 ρ r).mp hK with ⟨_,hr2⟩ | hr3
            · have v6:(σ q).val < a:=(a7 π h6 k h5 ρ q).mpr (Or.inl ⟨by rw [hb];have : p.val < q.val:=hpq;omega,by have : q.val < r.val:=hqr;omega⟩)
              omega
            · rw [hb] at hr3;have:=r.isLt;omega
        have hn:p.val < n+m:=by have : p.val < r.val:=lt_trans hpq hqr;omega
        have hA:n - m ≤ q.val:=by have : p.val < q.val:=hpq;omega
        have hH:q.val < n+m:=by have : q.val < r.val:=hqr;omega
        have hB:n - m ≤ r.val:=by have : q.val < r.val:=hqr;omega
        have h1:(σ r).val < (σ p).val:=hrp
        rw [show (σ r).val = _ from ac π h6 k h5 ρ r hB hk,
            show (σ p).val = _ from ac π h6 k h5 ρ p hf hn] at h1
        rw [show (σ p).val = _ from ac π h6 k h5 ρ p hf hn] at hp;rw [show (σ q).val = _ from ac π h6 k h5 ρ q hA hH] at hq
        have hE:(C ⟨p.val - (n - m),by omega⟩).val < af C h4:=by
          by_contra hi;have:=eo C k h4 (v:=(C ⟨p.val - (n - m),by omega⟩).val) (by omega);omega
        have hF:(C ⟨r.val - (n - m),by omega⟩).val < (C ⟨p.val - (n - m),by omega⟩).val:=by
          by_contra hi;have:=d8 C k (Nat.le_of_not_lt hi);omega
        have hG:g - a ≤ (C ⟨q.val - (n - m),by omega⟩).val:=by
          by_contra hlt';have vq:c7 C k (C ⟨q.val - (n - m),by omega⟩).val=0:=hh _ (by omega);omega
        rw [hh _ hE] at hp
        exact ⟨⟨p.val - (n - m),by omega⟩,⟨q.val - (n - m),by omega⟩,⟨r.val - (n - m),by omega⟩,
          by show p.val - (n - m) < q.val - (n - m);have : p.val < q.val:=hpq;omega,
          by show q.val - (n - m) < r.val - (n - m);have : q.val < r.val:=hqr;omega,
          hF,by omega,hG⟩
      · rintro ⟨p',q',r',hpq',hqr',hrp',hp',hq'⟩
        refine ⟨⟨n - m+p'.val,by omega⟩,⟨n - m+q'.val,by omega⟩,⟨n - m+r'.val,by omega⟩,
          by show n - m+p'.val < n - m+q'.val;have : p'.val < q'.val:=hpq';omega,
          by show n - m+q'.val < n - m+r'.val;have : q'.val < r'.val:=hqr';omega,?_,?_,?_⟩
        · show (σ ⟨n - m+r'.val,by omega⟩).val < (σ ⟨n - m+p'.val,by omega⟩).val
          rw [show (σ _).val = _ from ac π h6 k h5 ρ _ (by dsimp;omega) (by dsimp;omega),
              show (σ _).val = _ from ac π h6 k h5 ρ _ (by dsimp;omega) (by dsimp;omega)]
          have hX:(⟨n - m+r'.val - (n - m),by omega⟩ : Fin (2*m))=r':=fe (by dsimp;omega);have hL:(⟨n - m+p'.val - (n - m),by omega⟩ : Fin (2*m))=p':=fe (by dsimp;omega);rw [hX,hL];have : (C r').val < (C p').val:=hrp';have:=d8 C k (le_of_lt this);omega
        · rw [show (σ _).val = _ from ac π h6 k h5 ρ _ (by dsimp;omega) (by dsimp;omega)]
          have hL:(⟨n - m+p'.val - (n - m),by omega⟩ : Fin (2*m))=p':=fe (by dsimp;omega);rw [hL,hh (C p').val (by omega)];omega
        · rw [show (σ _).val = _ from ac π h6 k h5 ρ _ (by dsimp;omega) (by dsimp;omega)]
          have v7:(⟨n - m+q'.val - (n - m),by omega⟩ : Fin (2*m))=q':=fe (by dsimp;omega);rw [v7];omega
    rw [hW];constructor
    · intro hJ
      have v8:g - a ∈ cx C:=by
        simp only [cx,ba,mem_erase,mf,mr];exact ⟨by omega,by have:=(ar C h4).2.1;omega,hJ⟩
      rcases g9 C v8 with ⟨s,hs⟩;exact ⟨s,(bl C).lt_iff_lt.mp (by omega),by omega⟩
    · rintro ⟨s,_,rfl⟩
      have : a+af C s - a=af C s:=by omega
      rw [this];exact (ar C s).2.2
  have hy:∀ t ≤ k h4,(an σ (a+af C h4+t) ↔ an (ρ h4) t):=fun t ht=>by
    have hz:∀ x : Fin (2*n),a+af C h4 ≤ (σ x).val →
        (σ x).val < a+af C h4+k h4 → 2*n - k h4 ≤ x.val:=fun x hx1 hx2=>by
      by_contra hlt;push Not at hlt;by_cases h1:x.val < n - m
      · by_cases vf:x.val < d
        · have hi:=(bi π C k h5 ρ h1 (by rw [hb];omega) (by rw [hb];dsimp [d] at vf ⊢;omega)).1
          have hD:(σ x).val=(c0 π C k h5 ρ x.val h1).val:=by
            change (ay π C k h5 ρ x).val = _;unfold ay;rw [dif_pos h1]
          have:=(ar C h4).2.1;have:=aa k h4;omega
        · have : (σ x).val < a:=(a7 π h6 k h5 ρ x).mpr (Or.inl ⟨by rw [hb];omega,h1⟩);omega
      · by_cases h2:x.val < n+m
        · rw [show (σ x).val = _ from ac π h6 k h5 ρ x (by omega) h2] at hx1 hx2
          by_cases hv:(C ⟨x.val - (n - m),by omega⟩).val < af C h4
          · rw [hh _ hv] at hx1;omega
          · have:=eo C k h4 (v:=(C ⟨x.val - (n - m),by omega⟩).val) (by omega);omega
        · by_cases h3:x.val < 2*n - d
          · have:=hj x (by omega) h3
            have:=(ar C h4).2.1;have:=aa k h4;omega
          · rw [show (σ x).val = _ from bg π h6 k h5 ρ x (by rw [hb];omega) (by rw [hb];have:=x.isLt;omega)] at hx2
            set jx:Fin d:=⟨(Fin.rev x).val - (a - (π.symm ⟨a,by omega⟩).val),by simp only [Fin.val_rev];rw [hb];omega⟩;set rx:=aj k rfl jx;have hM:a0 k rx ≤ jx.val ∧ jx.val < a0 k rx+k rx:=a9 k rfl jx
            have hO:h4 < rx:=by
              by_contra hle;push Not at hle;rcases eq_or_lt_of_le hle with hD | hlt'
              · rw [hD] at hM;simp only [jx,Fin.val_rev] at hM;rw [hb,he] at hM;omega
              · have:=hu rx hlt';omega
            have:=bl C hO;have:=ao k hO;change a+af C rx+a0 k rx+(ρ rx (Fin.rev ⟨jx.val - a0 k rx,by omega⟩)).val < a+af C h4+k h4 at hx2;omega
    have hd:∀ (u:Fin (k h4)),
        (σ ⟨2*n - k h4+u.val,by have:=aa k h4;omega⟩).val =
        a+af C h4+(ρ h4 u).val:=fun u=>by
      have hT:k h4 ≤ d:=by have:=aa k h4;omega
      rw [show (σ _).val = _ from bg π h6 k h5 ρ _ (by rw [hb];dsimp [d];omega) (by rw [hb];dsimp;omega)]
      set jx:Fin d:=⟨(Fin.rev (⟨2*n - k h4+u.val,by omega⟩ : Fin (2*n))).val - (a - (π.symm ⟨a,by omega⟩).val),
        by simp only [Fin.val_rev];rw [hb];omega⟩
      have hw:jx.val=k h4 - 1 - u.val:=by simp only [jx,Fin.val_rev];rw [hb];omega
      have hU:aj k rfl jx=h4 :=
        d7 k rfl jx (by rw [hw,he];omega) (by rw [hw,he];omega)
      have hV:∀ (r':Fin (a3 C - 1)) (hX:r'=h4) (pf:jx.val - a0 k r' < k r'),
          a+af C r'+a0 k r'+(ρ r' (Fin.rev ⟨jx.val - a0 k r',pf⟩)).val =
          a+af C h4+(ρ h4 u).val:=by
        rintro r' rfl pf
        have hQ:(⟨jx.val - a0 k r',pf⟩ : Fin (k r'))=Fin.rev u:=by
          apply fe;simp only [Fin.val_rev,hw,he];omega
        rw [hQ,Fin.rev_rev,he,add_zero]
      exact hV (aj k rfl jx) hU _
    constructor
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      by_cases hN:(σ p).val < a+af C h4
      · exfalso
        have hk:r.val < n+m:=by
          by_contra hi;have : (σ r).val < (σ p).val:=hrp;by_cases h1:r.val < 2*n - d
          · have:=hj r (by omega) h1;have:=(ar C h4).2.1;omega
          · have:=hC r (by omega);omega
        have hf:n - m ≤ p.val:=by
          by_contra hlt;by_cases h1:p.val < d
          · have hi:=(bi π C k h5 ρ (i:=p.val) (by omega) (by rw [hb];omega) (by rw [hb];dsimp [d] at h1 ⊢;omega)).1
            have hD:(σ p).val=(c0 π C k h5 ρ p.val (by omega)).val:=by
              change (ay π C k h5 ρ p).val = _;unfold ay;rw [dif_pos (by omega)]
            have:=(ar C h4).2.1;omega
          · have v5:(σ p).val < a:=(a7 π h6 k h5 ρ p).mpr (Or.inl ⟨by rw [hb];omega,by omega⟩)
            have hK:(σ r).val < a:=by have : (σ r).val < (σ p).val:=hrp;omega
            rcases (a7 π h6 k h5 ρ r).mp hK with ⟨_,hr2⟩ | hr3
            · have v6:(σ q).val < a:=(a7 π h6 k h5 ρ q).mpr (Or.inl ⟨by rw [hb];have : p.val < q.val:=hpq;omega,by have : q.val < r.val:=hqr;omega⟩)
              omega
            · rw [hb] at hr3;have:=r.isLt;omega
        have hA:n - m ≤ q.val:=by have : p.val < q.val:=hpq;omega
        have hH:q.val < n+m:=by have : q.val < r.val:=hqr;omega
        have hB:n - m ≤ r.val:=by have : q.val < r.val:=hqr;omega
        have hn:p.val < n+m:=by have : p.val < r.val:=lt_trans hpq hqr;omega
        have h1:(σ r).val < (σ p).val:=hrp
        rw [show (σ r).val = _ from ac π h6 k h5 ρ r hB hk,
            show (σ p).val = _ from ac π h6 k h5 ρ p hf hn] at h1
        rw [show (σ p).val = _ from ac π h6 k h5 ρ p hf hn] at hN;rw [show (σ q).val = _ from ac π h6 k h5 ρ q hA hH] at hq
        have hE:(C ⟨p.val - (n - m),by omega⟩).val < af C h4:=by
          by_contra hi;have:=eo C k h4 (v:=(C ⟨p.val - (n - m),by omega⟩).val) (by omega);omega
        have hF:(C ⟨r.val - (n - m),by omega⟩).val < (C ⟨p.val - (n - m),by omega⟩).val:=by
          by_contra hi;have:=d8 C k (Nat.le_of_not_lt hi);omega
        have hG:af C h4 ≤ (C ⟨q.val - (n - m),by omega⟩).val:=by
          by_contra hlt';rw [hh _ (by omega)] at hq;omega
        exact (ar C h4).2.2 ⟨⟨p.val - (n - m),by omega⟩,⟨q.val - (n - m),by omega⟩,
          ⟨r.val - (n - m),by omega⟩,
          by show p.val - (n - m) < q.val - (n - m);have : p.val < q.val:=hpq;omega,
          by show q.val - (n - m) < r.val - (n - m);have : q.val < r.val:=hqr;omega,
          hF,hE,hG⟩
      · have vl:2*n - k h4 ≤ p.val:=hz p (by omega) (by omega)
        have hA:2*n - k h4 ≤ q.val:=by have : p.val < q.val:=hpq;omega
        have hB:2*n - k h4 ≤ r.val:=by have : q.val < r.val:=hqr;omega
        let p':Fin (k h4):=⟨p.val - (2*n - k h4),by have:=p.isLt;omega⟩;let q':Fin (k h4):=⟨q.val - (2*n - k h4),by have:=q.isLt;omega⟩;let r':Fin (k h4):=⟨r.val - (2*n - k h4),by have:=r.isLt;omega⟩;have v9:(⟨2*n - k h4+p'.val,by have:=aa k h4;omega⟩ : Fin (2*n))=p:=fe (by dsimp [p'];omega);have va:(⟨2*n - k h4+q'.val,by have:=aa k h4;omega⟩ : Fin (2*n))=q:=fe (by dsimp [q'];omega);have vb:(⟨2*n - k h4+r'.val,by have:=aa k h4;omega⟩ : Fin (2*n))=r:=fe (by dsimp [r'];omega);have vg:=hd p';rw [v9] at vg;have vh:=hd q';rw [va] at vh;have vi:=hd r';rw [vb] at vi;have h1:(σ r).val < (σ p).val:=hrp
        exact ⟨p',q',r',by show p'.val < q'.val;dsimp [p',q'];have : p.val < q.val:=hpq;omega,
          by show q'.val < r'.val;dsimp [q',r'];have : q.val < r.val:=hqr;omega,
          by show (ρ h4 r').val < (ρ h4 p').val;omega,by omega,by omega⟩
    · rintro ⟨p',q',r',hpq',hqr',hrp',hp',hq'⟩
      have hT:k h4 ≤ d:=by have:=aa k h4;omega
      refine ⟨⟨2*n - k h4+p'.val,by omega⟩,⟨2*n - k h4+q'.val,by omega⟩,
        ⟨2*n - k h4+r'.val,by omega⟩,
        by show 2*n - k h4+p'.val < 2*n - k h4+q'.val;have : p'.val < q'.val:=hpq';omega,
        by show 2*n - k h4+q'.val < 2*n - k h4+r'.val;have : q'.val < r'.val:=hqr';omega,
        by show (σ _).val < (σ _).val;rw [hd r',hd p'];have : (ρ h4 r').val < (ρ h4 p').val:=hrp';omega,
        by rw [hd p'];omega,by rw [hd q'];omega⟩
  have hY:Disjoint ((ba σ).filter (fun g=>g ≤ a))
      ((univ.filter (fun s : Fin (a3 C - 1)=>s < h4)).image (fun s=>a+af C s)) :=
    disjoint_left.mpr fun g h1 h2=>by
      simp only [mf,mem_image,mu,ta] at h1 h2;rcases h2 with ⟨s,_,rfl⟩;have:=(ar C s).1;omega
  have hZ:Disjoint ((ba σ).filter (fun g=>g ≤ a) ∪
        (univ.filter (fun s : Fin (a3 C - 1)=>s < h4)).image (fun s=>a+af C s))
      ((ap (ρ h4)).image (fun t=>a+af C h4+t)) :=
    disjoint_left.mpr fun g h1 h2=>by
      simp only [mem_union,mf,mem_image,mu,ta] at h1 h2;rcases h2 with ⟨t,_,rfl⟩;rcases h1 with ⟨_,hga⟩ | ⟨s,hs,hD⟩
      · have:=(ar C h4).1;omega
      · have:=bl C hs;omega
  have v0:ba σ =
      ((ba σ).filter (fun g=>g ≤ a) ∪
       (univ.filter (fun s : Fin (a3 C - 1)=>s < h4)).image (fun s=>a+af C s)) ∪
      (ap (ρ h4)).image (fun t=>a+af C h4+t):=by
    ext g;simp only [mem_union,mf,mem_image,mu,ta];constructor
    · intro hg
      have hR:g ≤ n:=by simp only [ba,mf,mr] at hg;omega
      have hJ:¬ an σ g:=(mf.mp hg).2;by_cases h1:g ≤ a
      · exact Or.inl (Or.inl ⟨hg,h1⟩)
      · by_cases h2:g < a+af C h4
        · rcases (hm g (by omega) h2).mp hJ with ⟨s,hs,rfl⟩
          exact Or.inl (Or.inr ⟨s,hs,rfl⟩)
        · have h3:g ≤ a+af C h4+k h4:=by
            by_contra hgt;exact hJ (hP g (by omega) hR)
          refine Or.inr ⟨g - (a+af C h4),?_,by omega⟩
          simp only [ap,mf,mr];refine ⟨by omega,fun hc=>hJ ?_⟩
          have hD:a+af C h4+(g - (a+af C h4))=g:=by omega
          rw [← hD];exact (hy _ (by omega)).mpr hc
    · rintro ((⟨hg,_⟩ | ⟨s,hs,rfl⟩) | ⟨t,ht,rfl⟩)
      · exact hg
      · simp only [ba,mf,mr]
        have:=bl C hs;have:=(ar C s).1;have:=(ar C s).2.1;exact ⟨by omega,(hm _ (by omega) (by omega)).mpr ⟨s,hs,rfl⟩⟩
      · simp only [ap,mf,mr] at ht
        simp only [ba,mf,mr];have:=(ar C h4).2.1;have:=aa k h4;exact ⟨by omega,fun hc=>ht.2 ((hy t (by omega)).mp hc)⟩
  have hS:(univ.filter (fun s : Fin (a3 C - 1)=>s < h4)).card=h4.val:=by
    have vc:univ.filter (fun s : Fin (a3 C - 1)=>s < h4) =
        univ.filter (fun s : Fin (a3 C - 1)=>s.val < h4.val):=by
      ext s;simp only [mf,mu,ta];rfl
    rw [vc,c8 (le_of_lt h4.isLt)]
  unfold a3
  rw [v0,card_union_of_disjoint hZ,card_union_of_disjoint hY,
      ef ha hπAv hπInd h6 k h5 ρ,
      card_image_of_injective _ (fun _ _ h=>(bl C).injective (by omega)),
      card_image_of_injective _ (fun _ _ h=>by omega),hS]
  rfl
lemma km {a:ℕ} (L:Pm (Fin a)) :
    ad (al L (1:Pm (Fin 1)))=ad L+1:=by
  have h5:∀ g ≤ a,an (al L (1:Pm (Fin 1))) g ↔ an L g:=fun g hg=>by
    constructor
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      have h0:r.val < a:=by
        by_contra hge;have hd:r.val=a:=by have:=r.isLt;omega
        have he:(al L (1:Pm (Fin 1)) r).val=a:=by
          rw [aq L (1:Pm (Fin 1)) r (by omega)];simp
        have : (al L (1:Pm (Fin 1)) r).val < (al L (1:Pm (Fin 1)) p).val:=hrp;omega
      have h2:q.val < a:=lt_trans hqr h0;have h3:p.val < a:=lt_trans hpq h2;have h1:(al L (1:Pm (Fin 1)) r).val < (al L (1:Pm (Fin 1)) p).val:=hrp;rw [ag L _ r h0,ag L _ p h3] at h1;rw [ag L _ p h3] at hp;rw [ag L _ q h2] at hq;exact ⟨⟨p.val,h3⟩,⟨q.val,h2⟩,⟨r.val,h0⟩,hpq,hqr,h1,hp,hq⟩
    · rintro ⟨p,q,r,hpq,hqr,hrp,hp,hq⟩
      refine ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,⟨r.val,by omega⟩,hpq,hqr,?_,?_,?_⟩
      · show (al L _ ⟨r.val,by omega⟩).val < (al L _ ⟨p.val,by omega⟩).val
        rw [ag L _ _ r.isLt,ag L _ _ p.isLt];exact hrp
      · rw [ag L _ _ p.isLt];exact hp
      · rw [ag L _ _ q.isLt];exact hq
  have ha:ap (al L (1:Pm (Fin 1)))=insert (a+1) (ap L):=by
    ext g;simp only [ap,mem_insert,mf,mr];constructor
    · rintro ⟨hg,hnc⟩
      by_cases hb:g=a+1
      · exact Or.inl hb
      · exact Or.inr ⟨by omega,fun hc=>hnc ((h5 g (by omega)).mpr hc)⟩
    · rintro (rfl | ⟨hg,hnc⟩)
      · have h6:=g0 (al L (1:Pm (Fin 1)))
        simp only [ap,mf,mr] at h6;exact h6
      · exact ⟨by omega,fun hc=>hnc ((h5 g (by omega)).mp hc)⟩
  have h4:a+1 ∉ ap L:=by simp [ap]
  unfold ad;rw [ha,card_insert_of_notMem h4]
lemma d5 {m:ℕ} {C:Pm (Fin (2*m))} (h:C ∈ cb m) : RCInvariant C :=
  (mf.mp (mf.mp h).1).2.1
lemma lx {m:ℕ} {C:Pm (Fin (2*m))} (h:C ∈ cb m) : Avoids2413 C :=
  (mf.mp (mf.mp h).1).2.2
lemma lg {m:ℕ} {C:Pm (Fin (2*m))} (h:C ∈ cb m) : cu C :=
  (mf.mp h).2
lemma g1 {a:ℕ} (ha:1 ≤ a) :
    ∑ π ∈ (ax (a+1)).filter (fun π=>(π.symm ⟨a,by omega⟩).val=a),
      PX ^ (ad π - 1)=coeff a (ai - Cy):=by
  have hf:a ≠ 0:=by omega
  have hR:coeff a (ai - Cy)=∑ L ∈ ab a,PX ^ (ad L):=by
    simp [ai,Cy,coeff_C,hf]
  rw [hR]
  symm
  refine sum_bij (fun L _ => al L (1:Pm (Fin 1))) ?_ ?_ ?_ ?_
  · intro L hL
    have h3:Avoids2413 L:=(mf.mp hL).2
    have hc:Avoids2413 (1:Pm (Fin 1)):=by
      rintro ⟨p,q,_,_,hpq,_,_,_,_,_⟩;have:=p.isLt;have:=q.isLt;have : p.val < q.val:=hpq;omega
    have h6:Avoids2413 (al L (1:Pm (Fin 1))):=ei h3 hc
    have h2:al L (1:Pm (Fin 1)) ⟨a,by omega⟩=⟨a,by omega⟩ :=
      fe (by rw [aq L _ _ (by dsimp;omega)];simp)
    have h1:((al L (1:Pm (Fin 1))).symm ⟨a,by omega⟩).val=a:=by
      have:=congrArg (al L (1:Pm (Fin 1))).symm h2;rw [Equiv.symm_apply_apply] at this;exact (congrArg Fin.val this).symm
    have hd:b3 (al L (1:Pm (Fin 1))):=by
      rw [c6 (by omega) h6]
      have h0:al L (1:Pm (Fin 1)) ⟨(L.symm ⟨0,by omega⟩).val,by have:=(L.symm ⟨0,by omega⟩).isLt;omega⟩=⟨0,by omega⟩ :=
        fe (by rw [ag L _ _ (L.symm ⟨0,by omega⟩).isLt];simp)
      have h4:=congrArg (al L (1:Pm (Fin 1))).symm h0;rw [Equiv.symm_apply_apply] at h4
      have hj:((al L (1:Pm (Fin 1))).symm ⟨0,by omega⟩).val=(L.symm ⟨0,by omega⟩).val :=
        (congrArg Fin.val h4).symm
      have hb:=(L.symm ⟨0,by omega⟩).isLt;have hk:((al L (1:Pm (Fin 1))).symm ⟨a+1 - 1,by omega⟩).val=a:=h1;omega
    simp only [ax,ab,mf,mu,ta];exact ⟨⟨h6,hd⟩,h1⟩
  · intro L₁ _ L₂ _ h
    ext i;have hv:=congrArg (fun τ=>(τ ⟨i.val,by omega⟩).val) h;rw [ag L₁ _ _ i.isLt,ag L₂ _ _ i.isLt] at hv;exact hv
  · intro π hπ
    simp only [ax,ab,mf,mu,ta] at hπ;rcases hπ with ⟨⟨hπAv,_⟩,h1⟩
    have h2:π ⟨a,by omega⟩=⟨a,by omega⟩:=by
      have he:π.symm ⟨a,by omega⟩=⟨a,by omega⟩:=fe h1
      calc π ⟨a,by omega⟩ = π (π.symm ⟨a,by omega⟩):=congrArg π he.symm
        _ = ⟨a,by omega⟩:=Equiv.apply_symm_apply π _
    have hb:∀ i : Fin a,(π ⟨i.val,by omega⟩).val < a:=fun i=>by
      have hm:(π ⟨i.val,by omega⟩).val ≠ a:=fun h=>by
        have:=congrArg Fin.val (π.injective (fe (h.trans (congrArg Fin.val h2).symm)));dsimp at this;have:=i.isLt;omega
      have:=(π ⟨i.val,by omega⟩).isLt;omega
    let fL:Fin a → Fin a:=fun i=>⟨(π ⟨i.val,by omega⟩).val,hb i⟩
    have hg:FI fL:=fun i₁ i₂ h=>by
      have hv:(fL i₁).val=(fL i₂).val:=congrArg Fin.val h;change (π ⟨i₁.val,by omega⟩).val=(π ⟨i₂.val,by omega⟩).val at hv;have:=congrArg Fin.val (π.injective (fe hv));dsimp at this;exact fe this
    let L:Pm (Fin a):=Equiv.ofBijective fL (Finite.injective_iff_bijective.mp hg)
    have h3:Avoids2413 L:=by
      rintro ⟨p,q,r,s,hpq,hqr,hrs,hrp,hps,hsq⟩
      exact hπAv ⟨⟨p.val,by omega⟩,⟨q.val,by omega⟩,⟨r.val,by omega⟩,⟨s.val,by omega⟩,
        hpq,hqr,hrs,hrp,hps,hsq⟩
    refine ⟨L,by simp [ab,h3],?_⟩
    ext i;by_cases hi:i.val < a
    · rw [ag L _ i hi];rfl
    · have h5:i.val=a:=by have:=i.isLt;omega
      have hh:i=⟨a,by omega⟩:=fe h5;rw [hh,aq L _ _ (by dsimp;omega),h2];simp
  · intro L _
    rw [km L];simp
lemma ho {a:ℕ} (ha:1 ≤ a) :
    ∑ π ∈ (ax (a+1)).filter (fun π=>(π.symm ⟨a,by omega⟩).val < a),
      PX ^ (ad π) =
      coeff (a+1) (bb - SX*Cy*ai):=by
  have h0 :
      ∑ π ∈ ax (a+1),PX ^ (ad π) =
      (∑ π ∈ (ax (a+1)).filter (fun π=>(π.symm ⟨a,by omega⟩).val=a),
        PX ^ (ad π)) +
      (∑ π ∈ (ax (a+1)).filter (fun π=>(π.symm ⟨a,by omega⟩).val < a),
        PX ^ (ad π)):=by
    rw [← sum_filter_add_sum_filter_not (ax (a+1)) (fun π=>(π.symm ⟨a,by omega⟩).val=a)];congr 1;refine cg ?_ fun _ _ => rfl
    ext π;simp only [mf];constructor
    · rintro ⟨h1,h2⟩;have:=(π.symm ⟨a,by omega⟩).isLt;exact ⟨h1,by omega⟩
    · rintro ⟨h1,h2⟩;exact ⟨h1,by omega⟩
  have h1:∑ π ∈ (ax (a+1)).filter (fun π=>(π.symm ⟨a,by omega⟩).val=a),
      PX ^ (ad π)=coeff (a+1) (SX*Cy*ai):=by
    have h3:∑ π ∈ (ax (a+1)).filter (fun π=>(π.symm ⟨a,by omega⟩).val=a),
        PX ^ (ad π) =
      PX*∑ π ∈ (ax (a+1)).filter (fun π=>(π.symm ⟨a,by omega⟩).val=a),
        PX ^ (ad π - 1):=by
      rw [mul_sum];refine cg rfl fun π _ => ?_
      have h4:=ld π;rw [← pow_succ',Nat.sub_add_cancel h4]
    rw [h3,g1 ha,mul_assoc,coeff_succ_X_mul];change PX*coeff a (ai - Cy)=coeff a (SC PX*ai);rw [coeff_C_mul];simp [ai,Cy,coeff_C,show a ≠ 0 by omega]
  have hL:coeff (a+1) bb =
      ∑ π ∈ ax (a+1),PX ^ (ad π):=by simp [bb]
  rw [map_sub,hL,h0,h1];ring
lemma ff :
    coeff 1 (bb - SX*Cy*ai)=0:=by
  rw [map_sub,mul_assoc,coeff_succ_X_mul];change coeff 1 bb - coeff 0 (SC PX*ai)=0;rw [coeff_C_mul,c9]
  have h2:coeff 1 bb=PX ^ 2:=by
    simp only [bb,coeff_mk,show (1:ℕ) ≠ 0 by omega,↓reduceIte]
    have h0:ax 1={1}:=by
      ext σ;simp only [ax,ab,mf,mu,ta,mem_singleton];constructor
      · intro _;ext i;exact congrArg Fin.val (Subsingleton.elim (σ i) ((1:Pm (Fin 1)) i))
      · rintro rfl;refine ⟨?_,?_⟩
        · rintro ⟨p,q,_,_,hpq,_,_,_,_,_⟩;have:=p.isLt;have:=q.isLt;have : p.val < q.val:=hpq;omega
        · intro c ⟨hc1,hc2,_⟩;omega
    rw [h0,sum_singleton]
    have h1:ad (1:Pm (Fin 1))=2:=by
      unfold ad
      have h0:ap (1:Pm (Fin 1))={0,1}:=by
        ext g;simp only [ap,mf,mr,mem_insert,mem_singleton];constructor
        · intro ⟨hg,_⟩;omega
        · rintro (rfl | rfl) <;> refine ⟨by omega,fun ⟨p,q,_,hpq,_,_,_,_⟩ => ?_⟩ <;>
            (have:=p.isLt;have:=q.isLt;have : p.val < q.val:=hpq;omega)
      rw [h0];decide
    rw [h1]
  rw [h2];ring
abbrev mz (n:ℕ) :=
  Σ (a:Fin n),{ π : Pm (Fin (a.val+1 + 1)) // π ∈ ax (a.val+1 + 1) }
abbrev my (rem:ℕ) :=
  Σ (m:Fin (rem+1)),{ C : Pm (Fin (2*m.val)) // C ∈ cb m.val }
abbrev mx (c d : ℕ) :=
  Σ (k:{ k : Fin c → Fin (d+1) // ∑ r,(k r).val=d }),
    ((r:Fin c) → { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val })
abbrev ka (n:ℕ) :=
  Σ (L:mz n) (M:my (n - (L.1.val+1))),
    mx (a3 M.2.val - 1) (n - (L.1.val+1) - M.1.val)
lemma gi {n:ℕ} (d:ka n) :
    d.1.1.val+1 + d.2.1.1.val+∑ r,(d.2.2.1.val r).val=n:=by
  rw [d.2.2.1.property];have:=d.1.1.isLt;have:=d.2.1.1.isLt;omega
lemma mw {n:ℕ} (d:ka n)
    (h0:d.1.1.val+1 + d.2.1.1.val+∑ r,(d.2.2.1.val r).val=n) :
    au d.1.2.val (d5 d.2.1.2.property) (fun r=>(d.2.2.1.val r).val) h0 (fun r=>(d.2.2.2 r).val) ∈ f6 n:=by
  have hπ:=mf.mp d.1.2.property;have hρAv:∀ r,Avoids2413 (d.2.2.2 r).val:=fun r=>(mf.mp (d.2.2.2 r).property).2;simp only [f6,cw,mf,mu,ta]
  exact ⟨⟨bk d.1.2.val (d5 d.2.1.2.property) _ h0 _,
    gy (by omega) (mf.mp hπ.1).2 (d5 d.2.1.2.property) (lx d.2.1.2.property) _ h0 hρAv⟩,
    kr (by omega) (mf.mp hπ.1).2 hπ.2 (d5 d.2.1.2.property) (lx d.2.1.2.property) _ h0 hρAv⟩
noncomputable def kt {n:ℕ} (d:ka n) : { σ : Pm (Fin (2*n)) // σ ∈ f6 n } :=
  ⟨au d.1.2.val (d5 d.2.1.2.property) (fun r=>(d.2.2.1.val r).val) (gi d) (fun r=>(d.2.2.2 r).val),
   mw d (gi d)⟩
lemma lp {n:ℕ} (d:ka n) :
    (kt d).val=au d.1.2.val (d5 d.2.1.2.property) (fun r=>(d.2.2.1.val r).val) (gi d) (fun r=>(d.2.2.2 r).val):=rfl
lemma lc {n:ℕ} : FI (@kt n):=by
  intro d₁ d₂ heq;have h0:=(lp d₁).symm.trans ((congrArg Subtype.val heq).trans (lp d₂));have hπ₁':=mf.mp d₁.1.2.property;have hπ₂':=mf.mp d₂.1.2.property
  rcases kl (by omega) (by omega) (mf.mp hπ₁'.1).2 hπ₁'.2
      (mf.mp hπ₂'.1).2 hπ₂'.2
      (d5 d₁.2.1.2.property) (lg d₁.2.1.2.property)
      (d5 d₂.2.1.2.property) (lg d₂.2.1.2.property)
      (gi d₁) (gi d₂) h0 with
    ⟨hmeq,hCeq,haeq,hπeq,hkeq,hρeq⟩
  clear heq h0 hπ₁' hπ₂';rcases d₁ with ⟨⟨⟨a₁,ha₁⟩,⟨π₁,hπ₁⟩⟩,⟨⟨m₁,hm₁⟩,⟨C₁,hC₁⟩⟩,⟨⟨k₁,hk₁⟩,ρ₁⟩⟩;rcases d₂ with ⟨⟨⟨a₂,ha₂⟩,⟨π₂,hπ₂⟩⟩,⟨⟨m₂,hm₂⟩,⟨C₂,hC₂⟩⟩,⟨⟨k₂,hk₂⟩,ρ₂⟩⟩;dsimp only at hm₁ hk₁ hm₂ hk₂ hmeq hCeq haeq hπeq hkeq hρeq;have h1:a₁=a₂:=by omega
  subst h1;subst hmeq;have hπ_eq:π₁=π₂:=by ext i;exact hπeq i
  subst hπ_eq;have h2:C₁=C₂:=by ext i;exact hCeq i
  subst h2;have h3:k₁=k₂:=funext fun r=>fe (hkeq r).2;subst h3;have hρ_eq:ρ₁=ρ₂:=funext fun r=>Subtype.ext (by ext t;exact hρeq r r.isLt t.val t.isLt t.isLt);subst hρ_eq;rfl
lemma l7 {n:ℕ} (hn:1 ≤ n) : Function.Surjective (@kt n):=by
  rintro ⟨σ,hσ⟩;have hσ_f:=mf.mp hσ;have hσ_rc:=(mf.mp hσ_f.1).2
  rcases kd hn hσ_rc.1 hσ_rc.2 hσ_f.2 with
    ⟨a,m,ha,π,hπAv,hπInd,C,hCRC,hCAv,hCInd,k,hsum,ρ,hρAv,hpsi⟩
  have h5:a - 1 < n:=by omega
  have h2:a - 1+1=a:=by omega
  let h0:Fin n:=⟨a - 1,h5⟩;let π':Pm (Fin (h0.val+1 + 1)):=h2.symm ▸ π;let h1:Fin (n - (h0.val+1)+1):=⟨m,by dsimp [h0];omega⟩
  let h3:Fin (a3 C - 1) → Fin (n - (h0.val+1) - h1.val+1):=fun r =>
    ⟨k r,by
      have : k r ≤ ∑ s : Fin (a3 C - 1),k s :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mu r)
      dsimp [h0,h1];omega⟩
  have h6:∑ r,(h3 r).val=n - (h0.val+1) - h1.val:=by
    show ∑ r,k r = _;dsimp [h0,h1];omega
  have hπ'_mem:π' ∈ ax (h0.val+1 + 1):=by
    have hc:∀ (a':ℕ) (h:a'=a),(h.symm ▸ π : Pm (Fin (a'+1))) ∈ ax (a'+1):=by
      rintro _ rfl;simp [ax,ab,hπAv,hπInd]
    exact hc (h0.val+1) h2
  have h4:C ∈ cb h1.val:=by simp [cb,cw,hCRC,hCAv,hCInd,h1]
  refine ⟨⟨⟨h0,⟨π',hπ'_mem⟩⟩,⟨h1,⟨C,h4⟩⟩,⟨⟨h3,h6⟩,
    fun r=>⟨ρ r,by simp [ab,hρAv r]⟩⟩⟩,?_⟩
  apply Subtype.ext;dsimp [kt]
  have hπ_tr:∀ (a':ℕ) (hd:a'=a) (π'':Pm (Fin (a'+1)))
      (hb:a'+m + ∑ r,k r=n),
      π''=(hd.symm ▸ π) → au π'' hCRC k hb ρ=au π hCRC k hsum ρ:=by
    rintro _ rfl _ _ rfl;rfl
  exact (hπ_tr (h0.val+1) h2 π' _ rfl).trans hpsi
lemma kp {M:Type*} [AddCommMonoid M] {n:ℕ} (hn:1 ≤ n)
    (W:Pm (Fin (2*n)) → M) :
    ∑ σ ∈ f6 n,W σ =
      ∑ a : Fin n,
        ∑ π : { π : Pm (Fin (a.val+1 + 1)) // π ∈ ax (a.val+1 + 1) },
          ∑ m : Fin (n - (a.val+1)+1),
            ∑ C : { C : Pm (Fin (2*m.val)) // C ∈ cb m.val },
              ∑ k : { k : Fin (a3 C.val - 1) → Fin (n - (a.val+1) - m.val+1) //
                  ∑ r,(k r).val=n - (a.val+1) - m.val },
                ∑ ρ : ((r:Fin (a3 C.val - 1)) →
                    { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val }),
                  W (au π.val (d5 C.property)
                    (fun r=>(k.val r).val) (by rw [k.property];have:=a.isLt;have:=m.isLt;omega)
                    (fun r=>(ρ r).val)):=by
  have h1:∑ d : ka n,W (kt d).val=∑ σ : { σ : Pm (Fin (2*n)) // σ ∈ f6 n },W σ.val :=
    Fintype.sum_equiv (Equiv.ofBijective (@kt n) ⟨lc,l7 hn⟩) _ _ (fun _ => rfl)
  rw [← sum_coe_sort (f6 n) W,← h1];dsimp only [ka,kt];rw [Fintype.sum_sigma];rw [Fintype.sum_sigma];refine cg rfl fun a _ => cg rfl fun π _ => ?_
  rw [Fintype.sum_sigma];rw [Fintype.sum_sigma];refine cg rfl fun m _ => cg rfl fun C _ => ?_
  rw [Fintype.sum_sigma]
noncomputable def e7 : PS (PQ) :=
  PowerSeries.mk fun n =>
    ∑ m ∈ range (n+1),if m=0 then 0 else
      ∑ C ∈ cb m,coeff (n - m)
        (∑ j ∈ range (a3 C - 1),Cy ^ j*(a8 G1) ^ (a3 C - 2 - j))
lemma gj :
    Cy*(Cy - a8 G1)*e7=ci - Cy*a8 c3:=by
  have h3:(Cy - a8 G1)*e7 =
      PowerSeries.mk fun n =>
        (∑ m ∈ range (n+1),if m=0 then 0 else
          ∑ C ∈ cb m,coeff (n - m) (Cy ^ (a3 C - 1))) -
        (∑ m ∈ range (n+1),if m=0 then 0 else
          ∑ C ∈ cb m,coeff (n - m) ((a8 G1) ^ (a3 C - 1))):=by
    refine PowerSeries.ext fun n => ?_
    rw [coeff_mul,coeff_mk]
    have hL :
        ∑ p ∈ AD n,
          coeff p.1 (Cy - a8 G1)*coeff p.2 e7 =
        ∑ p ∈ AD n,
          ∑ m ∈ range (p.2+1),
            coeff p.1 (Cy - a8 G1) *
              (if m=0 then 0 else ∑ C ∈ cb m,coeff (p.2 - m)
                (∑ j ∈ range (a3 C - 1),Cy ^ j*(a8 G1) ^ (a3 C - 2 - j))):=by
      refine cg rfl fun p _ => by simp only [e7,coeff_mk,mul_sum]
    rw [hL,dl n (fun a=>coeff a (Cy - a8 G1))
      (fun m r=>if m=0 then 0 else ∑ C ∈ cb m,coeff r
        (∑ j ∈ range (a3 C - 1),Cy ^ j*(a8 G1) ^ (a3 C - 2 - j)))]
    rw [← sum_sub_distrib];refine cg rfl fun m _ => ?_
    by_cases hm:m=0
    · simp [hm]
    · simp only [if_neg hm]
      have h1:∀ q : ℕ × ℕ,
          coeff q.1 (Cy - a8 G1) *
            (∑ C ∈ cb m,coeff q.2
              (∑ j ∈ range (a3 C - 1),Cy ^ j*(a8 G1) ^ (a3 C - 2 - j))) =
          ∑ C ∈ cb m,
            coeff q.1 (Cy - a8 G1) *
              coeff q.2
                (∑ j ∈ range (a3 C - 1),Cy ^ j*(a8 G1) ^ (a3 C - 2 - j)) :=
        fun _ => mul_sum _ _ _
      simp_rw [h1];rw [sum_comm,← sum_sub_distrib];refine cg rfl fun C _ => ?_
      rw [← coeff_mul,← map_sub]
      have h4:(Cy - a8 G1)*∑ j ∈ range (a3 C - 1),
          Cy ^ j*(a8 G1) ^ (a3 C - 1 - 1 - j) =
          Cy ^ (a3 C - 1) - (a8 G1) ^ (a3 C - 1):=by
        have:=geom_sum₂_mul Cy (a8 G1) (a3 C - 1);rw [mul_comm] at this;exact this
      have h2:∀ j,a3 C - 2 - j=a3 C - 1 - 1 - j:=fun j=>by omega
      simp_rw [h2];rw [h4]
  rw [mul_assoc,h3];refine PowerSeries.ext fun n => ?_
  change coeff n (SC PX * _) = _;rw [coeff_C_mul,coeff_mk,map_sub,mul_sub];refine congrArg₂ (· - ·) ?_ ?_
  · rw [sum_eq_single n]
    · by_cases hn:n=0
      · simp [hn,ci]
      · simp only [if_neg hn,Nat.sub_self,ci,coeff_mk,mul_sum]
        refine cg rfl fun C _ => ?_
        have h5:=ki C;simp only [Cy,← map_pow,coeff_C,↓reduceIte,← pow_succ',Nat.sub_add_cancel h5]
    · intro m hm hmn
      rw [mr] at hm;by_cases h0:m=0
      · simp [h0]
      · simp only [if_neg h0]
        refine sz fun C _ => ?_
        simp only [Cy,← map_pow,coeff_C,if_neg (show n - m ≠ 0 by omega)]
    · intro h;simp at h
  · change PX * _ = coeff n (SC PX*a8 c3)
    rw [coeff_C_mul];congr 1;simp only [a8,c3,coeff_map,coeff_mk,map_sum];refine cg rfl fun m _ => ?_
    by_cases h0:m=0
    · simp [h0]
    · simp only [if_neg h0,map_sum]
      refine cg rfl fun C _ => ?_
      rw [← map_pow (PowerSeries.map PC),coeff_map]
lemma iv {n av m : ℕ} (hu:1 ≤ av) (hw:av+m < n)
    {π:Pm (Fin (av+1))} (hπAv:Avoids2413 π) (hπInd:b3 π)
    (hv:(π.symm ⟨av,by omega⟩).val=av)
    {C:Pm (Fin (2*m))} (h5:RCInvariant C) :
    ∑ k : { k : Fin (a3 C - 1) → Fin (n - av - m+1) // ∑ r,(k r).val=n - av - m },
      ∑ ρ : ((r:Fin (a3 C - 1)) → { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val }),
        PX*PX ^ (a3 (au (n:=n) π h5
          (fun r=>(k.val r).val) (by rw [k.property];omega) (fun r=>(ρ r).val))) =
    PX ^ (ad π - 1) *
      coeff (n - av - m)
        (Cy*(ai - Cy)*∑ j ∈ range (a3 C - 1),Cy ^ j*(a8 G1) ^ (a3 C - 2 - j)):=by
  set d:=n - av - m;have h6:d ≠ 0:=by omega
  set c:=a3 C - 1
  let h0 (k:{ k : Fin c → Fin (d+1) // ∑ r,(k r).val=d }) : Fin c :=
    (univ.filter (fun r : Fin c=>0 < (k.val r).val)).min' (di h6 k)
  have h2:∀ (k:{ k : Fin c → Fin (d+1) // ∑ r,(k r).val=d }),0 < (k.val (h0 k)).val:=fun k =>
    (mf.mp (min'_mem _ (di h6 k))).2
  have h1:∀ (k:{ k : Fin c → Fin (d+1) // ∑ r,(k r).val=d }) (s:Fin c),s < h0 k → (k.val s).val=0:=fun k s hs=>by
    by_contra hne
    have hf:s ∈ univ.filter (fun r : Fin c=>0 < (k.val r).val):=by
      simp only [mf,mu,ta];omega
    exact not_lt_of_ge (min'_le _ s hf) hs
  have h4 :
      ∑ k : { k : Fin c → Fin (d+1) // ∑ r,(k r).val=d },
        ∑ ρ : ((r:Fin c) → { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val }),
          PX*PX ^ (a3 (au (n:=n) π h5
            (fun r=>(k.val r).val) (by rw [k.property];omega) (fun r=>(ρ r).val))) =
      PX ^ (ad π - 1) *
      ∑ j : Fin c,
        ∑ k ∈ univ.filter (fun k : { k : Fin c → Fin (d+1) // ∑ r,(k r).val=d }=>h0 k=j),
          ∑ ρ : ((r:Fin c) → { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val }),
            PX ^ (j.val+1)*PX ^ (ad (ρ j).val):=by
    rw [← sum_fiberwise_of_maps_to (g:=h0) (t:=univ) (fun _ _ => mu _),
      mul_sum]
    refine cg rfl fun j _ => ?_
    rw [mul_sum];refine cg rfl fun k hk => ?_
    rw [mul_sum];refine cg rfl fun ρ _ => ?_
    have h3:h0 k=j:=(mf.mp hk).2
    rw [ig hu hπAv hπInd hv h5 _ _ _ j
      (h3 ▸ h2 k) (fun s hs=>h1 k s (h3.symm ▸ hs))]
    ring
  rw [h4];congr 1;rw [mul_sum,map_sum,← Fin.sum_univ_eq_sum_range];refine cg rfl fun j _ => ?_
  have ha :
      coeff d (Cy*(ai - Cy)*(Cy ^ j.val*(a8 G1) ^ (a3 C - 2 - j.val))) =
      ∑ p ∈ (AD d).filter (fun p=>1 ≤ p.1),
        PX ^ (j.val+1) *
          (∑ τ ∈ ab p.1,PX ^ (ad τ)) *
          (∑ m' ∈ (univ:Finset (Fin (c - 1 - j.val) → Fin (p.2+1))).filter (fun m'=>∑ r,(m' r).val=p.2),
            ∏ r : Fin (c - 1 - j.val),((ab (m' r).val).card : PQ)):=by
    have hg:a3 C - 2 - j.val=c - 1 - j.val:=by omega
    rw [hg]
    have hb:Cy*(ai - Cy)*(Cy ^ j.val*(a8 G1) ^ (c - 1 - j.val)) =
        SC (PX ^ (j.val+1))*((ai - Cy)*(a8 G1) ^ (c - 1 - j.val)):=by
      have : SC (PX ^ (j.val+1))=Cy*Cy ^ j.val:=by
        simp [Cy,pow_succ,mul_comm]
      rw [this];ring
    rw [hb,coeff_C_mul,coeff_mul,mul_sum];rw [← sum_filter_add_sum_filter_not (AD d) (fun p=>1 ≤ p.1)]
    have hz:∑ p ∈ (AD d).filter (fun p=>¬ 1 ≤ p.1),
        PX ^ (j.val+1)*(coeff p.1 (ai - Cy)*coeff p.2 ((a8 G1) ^ (c - 1 - j.val)))=0:=by
      refine sz fun p hp => ?_
      have hc:p.1=0:=by have:=(mf.mp hp).2;omega
      have hn:coeff 0 (ai - Cy)=0:=by rw [map_sub,c9];simp [Cy]
      rw [hc,hn,zero_mul,mul_zero]
    rw [hz,add_zero];refine cg rfl fun p hp => ?_
    have hc:p.1 ≠ 0:=by have:=(mf.mp hp).2;omega
    rw [dz (a8 G1) (c - 1 - j.val) p.2]
    simp only [map_sub,ai,Cy,coeff_mk,coeff_C,if_neg hc,sub_zero,
      en,mul_assoc]
  rw [ha]
  have hd :
      ∑ k ∈ univ.filter (fun k : { k : Fin c → Fin (d+1) // ∑ r,(k r).val=d }=>h0 k=j),
        ∑ ρ : ((r:Fin c) → { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val }),
          PX ^ (j.val+1)*PX ^ (ad (ρ j).val) =
      ∑ k ∈ univ.filter (fun k : { k : Fin c → Fin (d+1) // ∑ r,(k r).val=d }=>h0 k=j),
        (PX ^ (j.val+1) *
          ∑ τ ∈ ab (k.val j).val,PX ^ (ad τ)) *
        ∏ r ∈ univ.filter (fun r : Fin c=>j < r),((ab (k.val r).val).card : PQ):=by
    refine cg rfl fun k hk => ?_
    have h3:h0 k=j:=(mf.mp hk).2
    have he :
        ∑ ρ : ((r:Fin c) → { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val }),
          PX ^ (j.val+1)*PX ^ (ad (ρ j).val) =
        ∏ r : Fin c,
          ∑ τ : { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val },
            if r=j then PX ^ (j.val+1)*PX ^ (ad τ.val) else 1:=by
      rw [Fintype.prod_sum];refine cg rfl fun ρ _ => ?_
      rw [prod_eq_single j (fun r _ hr=>by simp [hr]) (fun h=>absurd (mem_univ j) h)];simp
    rw [he,← prod_filter_mul_prod_filter_not univ (fun r : Fin c=>r=j)];have hq:univ.filter (fun r : Fin c=>r=j)={j}:=by ext r;simp
    rw [hq,prod_singleton];simp only [↓reduceIte,← mul_sum];rw [sum_coe_sort (ab (k.val j).val) (fun τ=>PX ^ (ad τ))];congr 1;rw [← prod_filter_mul_prod_filter_not (univ.filter (fun r : Fin c=>r ≠ j)) (fun r : Fin c=>j < r)]
    have hh:∏ r ∈ (univ.filter (fun r : Fin c=>r ≠ j)).filter (fun r : Fin c=>¬ j < r),
        ∑ τ : { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val },
          (if r=j then PX ^ (j.val+1)*PX ^ (ad τ.val) else 1)=1:=by
      refine prod_eq_one fun r hr => ?_
      simp only [mf,mu,ta] at hr;have hi:r < j:=lt_of_le_of_ne (not_lt.mp hr.2) hr.1;have ht:(k.val r).val=0:=h1 k r (h3.symm ▸ hi);simp only [if_neg hr.1,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one];rw [ht]
      have hj:ab 0={1}:=by
        ext τ;simp only [ab,mf,mu,ta,mem_singleton];exact ⟨fun _ => by ext i;exact Fin.elim0 i,fun _ ⟨p,_⟩=>Fin.elim0 p⟩
      rw [hj,card_singleton,Nat.cast_one]
    rw [hh,mul_one]
    refine prod_congr (by ext r;simp only [mf,mu,ta];exact ⟨fun h=>h.2,fun h=>⟨ne_of_gt h,h⟩⟩)
      fun r hr => ?_
    have hm:r ≠ j:=by simp only [mf,mu,ta] at hr;exact ne_of_gt hr
    simp only [if_neg hm,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one]
  rw [hd]
  exact gv h6 j
    (fun u=>PX ^ (j.val+1)*∑ τ ∈ ab u,PX ^ (ad τ))
    (fun u=>((ab u).card : PQ))
lemma g5 {n av : ℕ} (h3:1 ≤ av) (h4:av ≤ n)
    {π:Pm (Fin (av+1))} (hπAv:Avoids2413 π) (hπInd:b3 π)
    (h5:(π.symm ⟨av,by omega⟩).val < av) :
    ∑ m : Fin (n - av+1),
      ∑ C : { C : Pm (Fin (2*m.val)) // C ∈ cb m.val },
        ∑ k : { k : Fin (a3 C.val - 1) → Fin (n - av - m.val+1) // ∑ r,(k r).val=n - av - m.val },
          ∑ ρ : ((r:Fin (a3 C.val - 1)) → { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val }),
            PX*PX ^ (a3 (au (n:=n) π (d5 C.property)
              (fun r=>(k.val r).val) (by rw [k.property];have:=m.isLt;omega) (fun r=>(ρ r).val))) =
    PX ^ (ad π)*coeff (n - av) (1+a8 c3):=by
  have h1:coeff (n - av) (1+a8 c3) =
      ∑ m : Fin (n - av+1),
        ∑ C : { C : Pm (Fin (2*m.val)) // C ∈ cb m.val },
          coeff (n - av - m.val) ((a8 G1) ^ (a3 C.val - 1)):=by
    rw [map_add,Fin.sum_univ_eq_sum_range
      (fun m=>∑ C : { C : Pm (Fin (2*m)) // C ∈ cb m },coeff (n - av - m) ((a8 G1) ^ (a3 C.val - 1))) (n - av+1),
      sum_range_succ']
    rw [add_comm];refine congrArg₂ (· + ·) ?_ ?_
    · simp only [a8,c3,coeff_map,coeff_mk,sum_range_succ']
      simp only [↓reduceIte,add_zero,map_sum];refine cg rfl fun m _ => ?_
      simp only [Nat.succ_ne_zero,↓reduceIte,map_sum];rw [sum_coe_sort (cb (m+1)) (fun C=>coeff (n - av - (m+1)) ((PowerSeries.map PC) G1 ^ (a3 C - 1)))];refine cg rfl fun C _ => ?_
      rw [← map_pow (PowerSeries.map PC),coeff_map]
    · rw [sum_coe_sort (cb 0) (fun C=>coeff (n - av - 0) ((a8 G1) ^ (a3 C - 1))),
        l6,sum_singleton,f0,Nat.sub_self,pow_zero,Nat.sub_zero]
  rw [h1,mul_sum];refine cg rfl fun m _ => ?_
  rw [mul_sum];refine cg rfl fun C _ => ?_
  let d:=n - av - m.val
  have h0 :
      ∑ k : { k : Fin (a3 C.val - 1) → Fin (d+1) // ∑ r,(k r).val=d },
        ∑ ρ : ((r:Fin (a3 C.val - 1)) → { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val }),
          PX*PX ^ (a3 (au (n:=n) π (d5 C.property)
            (fun r=>(k.val r).val) (by rw [k.property];have:=m.isLt;omega) (fun r=>(ρ r).val))) =
      PX ^ (ad π) *
      ∑ k : { k : Fin (a3 C.val - 1) → Fin (d+1) // ∑ r,(k r).val=d },
        ∏ r : Fin (a3 C.val - 1),((ab (k.val r).val).card : PQ):=by
    rw [mul_sum];refine cg rfl fun k _ => ?_
    have h2 :
        ∑ ρ : ((r:Fin (a3 C.val - 1)) → { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val }),
          PX*PX ^ (a3 (au (n:=n) π (d5 C.property)
            (fun r=>(k.val r).val) (by rw [k.property];have:=m.isLt;omega) (fun r=>(ρ r).val))) =
        ∑ _ρ : ((r:Fin (a3 C.val - 1)) → { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val }),
          PX ^ (ad π):=by
      refine cg rfl fun ρ _ => ?_
      rw [gq h3 hπAv hπInd h5 (d5 C.property) _ _ _,
        ← pow_succ',Nat.sub_add_cancel (ld π)]
    rw [h2,sum_const,card_univ,Fintype.card_pi,nsmul_eq_mul,mul_comm];congr 1;simp [Fintype.card_coe]
  rw [h0];congr 1;rw [dz (a8 G1) (a3 C.val - 1) d]
  refine sum_bij (fun k _ => k.val)
    (fun k _ => by simp only [mf,mu,ta];exact k.property)
    (fun _ _ _ _ h=>Subtype.ext h)
    (fun k hk=>⟨⟨k,(mf.mp hk).2⟩,mu _,rfl⟩)
    (fun k _ => prod_congr rfl fun r _ => (en (k.val r).val).symm)
lemma jh :
    Cy*SX*dc =
      SX*(ai - Cy)*(Cy+ci) +
      SX*Cy*(ai - Cy) ^ 2*e7 +
      (bb - SX*Cy*ai)*(1+a8 c3):=by
  refine PowerSeries.ext fun N => ?_
  cases N with
  | zero =>
    have h1:coeff 0 (Cy*SX*dc)=0:=by
      rw [mul_comm Cy SX,mul_assoc,coeff_zero_X_mul]
    have h2:coeff 0 (SX*(ai - Cy)*(Cy+ci))=0:=by
      rw [mul_assoc SX,coeff_zero_X_mul]
    have h3:coeff 0 (SX*Cy*(ai - Cy) ^ 2*e7)=0:=by
      rw [mul_assoc SX,mul_assoc SX,coeff_zero_X_mul]
    have h4:coeff 0 ((bb - SX*Cy*ai)*(1+a8 c3))=0:=by
      rw [cz,map_mul,map_sub];have hc:constantCoeff bb=0:=by simp [bb]
      have hq:constantCoeff (SX*Cy*ai)=0:=by
        rw [mul_assoc SX,← cz,coeff_zero_X_mul]
      rw [hc,hq,sub_zero,zero_mul]
    rw [h1,map_add,map_add,h2,h3,h4,add_zero,add_zero]
  | succ n =>
    cases n with
    | zero =>
      have h1:coeff 1 (Cy*SX*dc)=0:=by
        rw [mul_comm Cy SX,mul_assoc,coeff_succ_X_mul];change coeff 0 (SC PX*dc)=0;rw [coeff_C_mul];simp [dc]
      have h2:coeff 1 (SX*(ai - Cy)*(Cy+ci))=0:=by
        rw [mul_assoc SX,coeff_succ_X_mul,cz,map_mul]
        have h5:constantCoeff (ai - Cy)=0:=by
          rw [← cz,map_sub,c9];simp [Cy]
        rw [h5,zero_mul]
      have h3:coeff 1 (SX*Cy*(ai - Cy) ^ 2*e7)=0:=by
        rw [mul_assoc SX,mul_assoc SX,coeff_succ_X_mul,
          cz,map_mul,map_mul,map_pow]
        have h5:constantCoeff (ai - Cy)=0:=by
          rw [← cz,map_sub,c9];simp [Cy]
        rw [h5,zero_pow (by omega),mul_zero,zero_mul]
      have h4:coeff 1 ((bb - SX*Cy*ai)*(1+a8 c3))=0:=by
        rw [coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>coeff i (bb - SX*Cy*ai)*coeff j (1+a8 c3)) 1,
          sum_range_succ,sum_range_one]
        have hc:coeff 0 (bb - SX*Cy*ai)=0:=by
          rw [map_sub,mul_assoc SX,coeff_zero_X_mul];simp [bb]
        rw [hc,ff];simp
      rw [h1,map_add,map_add,h2,h3,h4,add_zero,add_zero]
    | succ n0 =>
      set n:=n0+1;have hn:1 ≤ n:=by omega
      have hp:coeff (n+1) (Cy*SX*dc) =
          ∑ σ ∈ f6 n,PX*PX ^ (a3 σ):=by
        rw [mul_comm Cy SX,mul_assoc,coeff_succ_X_mul];change coeff n (SC PX*dc) = _;rw [coeff_C_mul];simp only [dc,coeff_mk,show n ≠ 0 by omega,↓reduceIte,mul_sum]
      rw [hp,kp hn (fun σ=>PX*PX ^ (a3 σ))]
      have hr:coeff (n+1) (SX*(ai - Cy)*(Cy+ci)) =
          ∑ a : Fin n,coeff (a.val+1) (ai - Cy) *
            coeff (n - (a.val+1)) (Cy+ci):=by
        rw [mul_assoc SX,coeff_succ_X_mul,coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>coeff i (ai - Cy)*coeff j (Cy+ci)) n,
          sum_range_succ']
        have h5:coeff 0 (ai - Cy)=0:=by rw [map_sub,c9];simp [Cy]
        rw [h5,zero_mul,add_zero,← Fin.sum_univ_eq_sum_range]
      have hs:coeff (n+1) (SX*Cy*(ai - Cy) ^ 2*e7) =
          ∑ a : Fin n,coeff (a.val+1) (ai - Cy) *
            coeff (n - (a.val+1)) (Cy*(ai - Cy)*e7):=by
        have hd:SX*Cy*(ai - Cy) ^ 2*e7 =
            SX*((ai - Cy)*(Cy*(ai - Cy)*e7)):=by ring
        rw [hd,coeff_succ_X_mul,coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>coeff i (ai - Cy)*coeff j (Cy*(ai - Cy)*e7)) n,
          sum_range_succ']
        have h5:coeff 0 (ai - Cy)=0:=by rw [map_sub,c9];simp [Cy]
        rw [h5,zero_mul,add_zero,← Fin.sum_univ_eq_sum_range]
      have ht:coeff (n+1) ((bb - SX*Cy*ai)*(1+a8 c3)) =
          ∑ a : Fin n,coeff (a.val+1 + 1) (bb - SX*Cy*ai) *
            coeff (n - (a.val+1)) (1+a8 c3):=by
        rw [coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j=>coeff i (bb - SX*Cy*ai)*coeff j (1+a8 c3)) (n+1),
          sum_range_succ',sum_range_succ']
        have h0:coeff 0 (bb - SX*Cy*ai)=0:=by
          rw [map_sub,mul_assoc SX,coeff_zero_X_mul];simp [bb]
        rw [h0,ff,zero_mul,zero_mul,add_zero,add_zero,← Fin.sum_univ_eq_sum_range];refine cg rfl fun a _ => ?_
        have : n+1 - (a.val+1 + 1)=n - (a.val+1):=by omega
        rw [this]
      rw [map_add,map_add,hr,hs,ht,← sum_add_distrib,← sum_add_distrib];refine cg rfl fun a _ => ?_
      let av:=a.val+1;have ha:1 ≤ av:=by omega
      rw [sum_coe_sort (ax (av+1)) (fun π =>
          ∑ m : Fin (n - av+1),
            ∑ C : { C : Pm (Fin (2*m.val)) // C ∈ cb m.val },
              ∑ k : { k : Fin (a3 C.val - 1) → Fin (n - av - m.val+1) // ∑ r,(k r).val=n - av - m.val },
                ∑ ρ : ((r:Fin (a3 C.val - 1)) → { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val }),
                  PX*PX ^ (a3 (au π (d5 C.property)
                    (fun r=>(k.val r).val) (by rw [k.property];have:=a.isLt;have:=m.isLt;omega) (fun r=>(ρ r).val)))),
          ← sum_filter_add_sum_filter_not (ax (av+1)) (fun π=>(π.symm ⟨av,by omega⟩).val=av)]
      refine congrArg₂ (· + ·) ?_ ?_
      ·
        have hh :
            ∑ π ∈ (ax (av+1)).filter (fun π=>(π.symm ⟨av,by omega⟩).val=av),
              ∑ m : Fin (n - av+1),
                ∑ C : { C : Pm (Fin (2*m.val)) // C ∈ cb m.val },
                  ∑ k : { k : Fin (a3 C.val - 1) → Fin (n - av - m.val+1) // ∑ r,(k r).val=n - av - m.val },
                    ∑ ρ : ((r:Fin (a3 C.val - 1)) → { τ : Pm (Fin (k.val r).val) // τ ∈ ab (k.val r).val }),
                      PX*PX ^ (a3 (au (n:=n) π (d5 C.property)
                        (fun r=>(k.val r).val) (by rw [k.property];have:=a.isLt;have:=m.isLt;omega) (fun r=>(ρ r).val))) =
            (∑ π ∈ (ax (av+1)).filter (fun π=>(π.symm ⟨av,by omega⟩).val=av),
              PX ^ (ad π - 1)) *
            (coeff (n - av) (Cy+ci)+coeff (n - av) (Cy*(ai - Cy)*e7)):=by
          rw [sum_mul];refine cg rfl fun π hπ => ?_
          simp only [ax,ab,mf,mu,ta] at hπ;rcases hπ with ⟨⟨hπAv,hπInd⟩,hR0⟩
          have he:coeff (n - av) (Cy*(ai - Cy)*e7) =
              ∑ m ∈ range (n - av+1),if m=0 then 0 else
                ∑ C ∈ cb m,coeff (n - av - m)
                  (Cy*(ai - Cy)*∑ j ∈ range (a3 C - 1),Cy ^ j*(a8 G1) ^ (a3 C - 2 - j)):=by
            rw [coeff_mul]
            have h1 :
                ∑ p ∈ AD (n - av),
                  coeff p.1 (Cy*(ai - Cy))*coeff p.2 e7 =
                ∑ p ∈ AD (n - av),
                  ∑ m ∈ range (p.2+1),
                    coeff p.1 (Cy*(ai - Cy)) *
                      (if m=0 then 0 else ∑ C ∈ cb m,coeff (p.2 - m)
                        (∑ j ∈ range (a3 C - 1),Cy ^ j*(a8 G1) ^ (a3 C - 2 - j))):=by
              refine cg rfl fun p _ => by simp only [e7,coeff_mk,mul_sum]
            rw [h1,dl (n - av) (fun u=>coeff u (Cy*(ai - Cy)))
              (fun m r=>if m=0 then 0 else ∑ C ∈ cb m,coeff r
                (∑ j ∈ range (a3 C - 1),Cy ^ j*(a8 G1) ^ (a3 C - 2 - j)))]
            refine cg rfl fun m _ => ?_
            by_cases h6:m=0
            · simp [h6]
            · simp only [if_neg h6]
              have h2:∀ q : ℕ × ℕ,
                  coeff q.1 (Cy*(ai - Cy)) *
                    (∑ C ∈ cb m,coeff q.2
                      (∑ j ∈ range (a3 C - 1),Cy ^ j*(a8 G1) ^ (a3 C - 2 - j))) =
                  ∑ C ∈ cb m,
                    coeff q.1 (Cy*(ai - Cy)) *
                      coeff q.2
                        (∑ j ∈ range (a3 C - 1),Cy ^ j*(a8 G1) ^ (a3 C - 2 - j)) :=
                fun _ => mul_sum _ _ _
              simp_rw [h2];rw [sum_comm];refine cg rfl fun C _ => by rw [coeff_mul]
          have hf:coeff (n - av) (Cy+ci) =
              ∑ m ∈ range (n - av+1),if m=n - av then
                ∑ C ∈ cb m,PX ^ (a3 C) else 0:=by
            rw [sum_eq_single (n - av)]
            · simp only [↓reduceIte,map_add]
              by_cases h0:n - av=0
              · rw [h0,l6,sum_singleton,f0];simp [Cy,ci]
              · simp [Cy,ci,coeff_C,h0]
            · intro m _ hm;rw [if_neg hm]
            · intro h;simp at h
          rw [hf,he,← sum_add_distrib,← Fin.sum_univ_eq_sum_range,mul_sum];refine cg rfl fun m _ => ?_
          set d:=n - av - m.val;by_cases hk:d=0
          ·
            have hg:m.val=n - av:=by have:=m.isLt;omega
            rw [if_pos hg]
            have hu:(if m.val=0 then (0:PQ) else
                ∑ C ∈ cb m.val,coeff d
                  (Cy*(ai - Cy)*∑ j ∈ range (a3 C - 1),Cy ^ j*(a8 G1) ^ (a3 C - 2 - j)))=0:=by
              by_cases h6:m.val=0
              · simp [h6]
              · rw [if_neg h6];refine sz fun C _ => ?_
                rw [hk,cz,map_mul,map_mul]
                have h5:constantCoeff (ai - Cy)=0:=by
                  rw [← cz,map_sub,c9];simp [Cy]
                rw [h5,mul_zero,zero_mul]
            rw [hu,add_zero,← sum_coe_sort (cb m.val),mul_sum];refine cg rfl fun C _ => ?_
            let k0:{ k : Fin (a3 C.val - 1) → Fin (d+1) // ∑ r,(k r).val=d } :=
              ⟨fun _ => ⟨0,by omega⟩,by simp [hk]⟩
            have hb:∀ k : { k : Fin (a3 C.val - 1) → Fin (d+1) // ∑ r,(k r).val=d },k=k0:=fun k=>by
              apply Subtype.ext;funext r;ext;dsimp [k0]
              have hx:(k.val r).val ≤ ∑ s,(k.val s).val :=
                single_le_sum (f:=fun s : Fin (a3 C.val - 1)=>(k.val s).val) (fun _ _ => Nat.zero_le _) (mu r)
              omega
            rw [sum_eq_single k0]
            · let ρ0:(r:Fin (a3 C.val - 1)) → { τ : Pm (Fin (k0.val r).val) // τ ∈ ab (k0.val r).val } :=
                fun r=>⟨1,by simp only [k0,ab,mf,mu,ta];rintro ⟨p,_⟩;exact Fin.elim0 p⟩
              have huniq_ρ:∀ ρ : ((r:Fin (a3 C.val - 1)) → { τ : Pm (Fin (k0.val r).val) // τ ∈ ab (k0.val r).val }),ρ=ρ0:=fun ρ=>by
                funext r;apply Subtype.ext;ext i;exact Fin.elim0 i
              rw [sum_eq_single ρ0]
              · rw [ij ha hπAv hπInd hR0 (d5 C.property) _ _ _ (fun _ => rfl)]
                have hi:=ki C.val;rw [pow_add,← mul_assoc,mul_comm PX,mul_assoc,← pow_succ',Nat.sub_add_cancel hi]
              · intro ρ _ hne;exact absurd (huniq_ρ ρ) hne
              · intro h;exact absurd (mu ρ0) h
            · intro k _ hne;exact absurd (hb k) hne
            · intro h;exact absurd (mu k0) h
          ·
            have hg:m.val ≠ n - av:=by have:=m.isLt;omega
            rw [if_neg hg,zero_add];by_cases h6:m.val=0
            · rw [if_pos h6,mul_zero]
              refine sz fun C _ => ?_
              have hy:a3 C.val - 1=0:=by
                have : a3 C.val=1:=by
                  have hv:∀ (m':ℕ) (hz:m'=0) (C':Pm (Fin (2*m'))),a3 C'=1:=by
                    rintro _ rfl C';have : C'=1:=by ext i;exact Fin.elim0 i
                    rw [this,f0]
                  exact hv m.val h6 C.val
                omega
              refine sz fun k _ => ?_
              exfalso
              have hw:∑ r : Fin (a3 C.val - 1),(k.val r).val=0 :=
                sz fun r _ => by have:=r.isLt;omega
              have:=k.property;omega
            · rw [if_neg h6,← sum_coe_sort (cb m.val),mul_sum]
              refine cg rfl fun C _ => ?_
              exact iv ha (by have:=a.isLt;have:=m.isLt;omega) hπAv hπInd hR0 (d5 C.property)
        rw [hh,g1 ha];ring
      ·
        have hj:(ax (av+1)).filter (fun π=>¬ (π.symm ⟨av,by omega⟩).val=av) =
            (ax (av+1)).filter (fun π=>(π.symm ⟨av,by omega⟩).val < av):=by
          ext π;simp only [mf];constructor
          · rintro ⟨h1,h2⟩;have:=(π.symm ⟨av,by omega⟩).isLt;exact ⟨h1,by omega⟩
          · rintro ⟨h1,h2⟩;exact ⟨h1,by omega⟩
        rw [hj,← ho ha,sum_mul];refine cg rfl fun π hπ => ?_
        simp only [ax,ab,mf,mu,ta] at hπ;rcases hπ with ⟨⟨hπAv,hπInd⟩,hR0⟩;exact g5 ha (by have:=a.isLt;omega) hπAv hπInd hR0
lemma gx :
    (Cy - a8 G1)*Cy*SX*dc =
      (Cy - a8 G1)*SX*(ai - Cy)*(Cy+ci) +
      SX*(ai - Cy) ^ 2*(ci - Cy*a8 c3) +
      (Cy - a8 G1)*(bb - SX*Cy*ai)*(1+a8 c3):=by
  have h1:=jh;have h2:=gj;linear_combination (Cy - a8 G1)*h1+SX*(ai - Cy) ^ 2*h2
lemma eb : (1 - am : PS ℚ) ≠ 0:=by
  intro h;have h0:=congrArg constantCoeff h;simp only [map_sub,map_one,es,sub_zero,map_zero,one_ne_zero] at h0
lemma fi : (1 - 2*am : PS ℚ) ≠ 0:=by
  intro h;have h0:=congrArg constantCoeff h;simp only [map_sub,map_one,map_mul,map_ofNat,es,mul_zero,sub_zero,map_zero,one_ne_zero] at h0
lemma go : (1 - 3*am : PS ℚ) ≠ 0:=by
  intro h;have h0:=congrArg constantCoeff h;simp only [map_sub,map_one,map_mul,map_ofNat,es,mul_zero,sub_zero,map_zero,one_ne_zero] at h0
lemma jt : (1 - G1 : PS ℚ) ≠ 0:=by
  intro h;have h1:=congrArg (coeff 1) h;simp only [map_sub,coeff_one,G1,map_add,gs,map_zero] at h1;norm_num at h1
lemma jm : SX*fl=(cl - SX)*(1+c3):=by
  have h:=congrArg (bj 1) gx
  simp only [map_add,map_sub,map_mul,map_pow,map_one,f2,i7,e5,
    fd,g7,gw,gz,jv] at h
  have h1:(1 - G1)*(SX*fl - (cl - SX)*(1+c3))=0:=by
    linear_combination h
  rcases mul_eq_zero.mp h1 with h0 | h0
  · exact absurd h0 jt
  · linear_combination h0
lemma ls : Y1 - G1=Y1*(Y1 - 1) ^ 2:=by
  have h1:=db;have h2:=dj
  have h3:(1 - am) ^ 3*(Y1 - G1 - Y1*(Y1 - 1) ^ 2)=0:=by
    have ha:(1 - am) ^ 3*Y1=(1 - am) ^ 2:=by linear_combination (1 - am) ^ 2*h1
    have hb:(1 - am)*(Y1 - 1)=am:=by linear_combination h1
    have hc:(1 - am) ^ 3*(Y1*(Y1 - 1) ^ 2)=am ^ 2:=by
      linear_combination (1 - am) ^ 2*(Y1 - 1) ^ 2*h1+((1 - am)*(Y1 - 1)+am)*hb
    linear_combination ha - h2 - hc
  rcases mul_eq_zero.mp h3 with h0 | h0
  · exact absurd h0 (pow_ne_zero 3 eb)
  · linear_combination h0
lemma gf : (1 - 3*am)*c3=am:=by
  have h3:=congrArg (bj Y1) gx;have hc:=congrArg (bj Y1) ko;have hI:=congrArg (bj Y1) jo
  simp only [map_add,map_sub,map_mul,map_pow,map_one,f2,i7,e5,
    fp] at h3 hc hI
  rw [ls,hI] at h3
  have h4:Y1*(Y1 - 1) ^ 2*SX*(Y1*bj Y1 dc) =
      Y1*(Y1 - 1) ^ 2*SX*(Y1 ^ 2 - Y1)*(Y1+bj Y1 ci) +
      SX*(Y1 ^ 2 - Y1) ^ 2*(bj Y1 ci - Y1*c3) +
      Y1*(Y1 - 1) ^ 2*((Y1 ^ 2 - Y1)*(1 - Y1*cl) - SX*Y1*Y1 ^ 2)*(1+c3):=by
    linear_combination h3
  rw [hc] at h4
  have h2 :
      -(Y1 ^ 2*(Y1 - 1) ^ 2*Y1*(Y1 - 1))*(SX*fl) =
      Y1 ^ 2*(Y1 - 1) ^ 2 *
        (SX*Y1*(Y1 - 1) - SX*Y1*c3 +
          ((Y1 - 1)*(1 - Y1*cl) - SX*Y1 ^ 2)*(1+c3)):=by
    linear_combination h4
  rw [jm] at h2
  have he:Y1 ^ 2*(Y1 - 1) ^ 2 *
      (SX*Y1 ^ 2*(1+2*c3) - (Y1 - 1)*(1+c3))=0:=by
    linear_combination h2
  have h1:=db;have hX:=fx;have h5:(1 - am)*(Y1 - 1)=am:=by linear_combination h1
  have hd:(1 - am) ^ 2*Y1 ^ 2=1:=by linear_combination (Y1*(1 - am)+1)*h1
  have h6:(1 - am) ^ 2*(Y1 - 1) ^ 2=am ^ 2:=by linear_combination ((1 - am)*(Y1 - 1)+am)*h5
  have hA:(1 - am) ^ 2*(SX*Y1 ^ 2*(1+2*c3) - (Y1 - 1)*(1+c3)) =
      am*((1 - 3*am)*c3 - am):=by
    have hf:(1 - am) ^ 2*(SX*Y1 ^ 2*(1+2*c3)) =
        SX*(1+2*c3):=by
      calc (1 - am) ^ 2*(SX*Y1 ^ 2*(1+2*c3))
          = ((1 - am) ^ 2*Y1 ^ 2)*(SX*(1+2*c3)):=by ring
        _ = SX*(1+2*c3):=by rw [hd,one_mul]
    have ha:(1 - am) ^ 2*((Y1 - 1)*(1+c3))=am*(1 - am)*(1+c3):=by
      calc (1 - am) ^ 2*((Y1 - 1)*(1+c3))
          = ((1 - am)*(Y1 - 1))*((1 - am)*(1+c3)):=by ring
        _ = am*(1 - am)*(1+c3):=by rw [h5];ring
    rw [mul_sub,hf,ha,hX];ring
  have hb:am ^ 3*((1 - 3*am)*c3 - am)=0:=by
    calc am ^ 3*((1 - 3*am)*c3 - am)
        = 1*am ^ 2*(am*((1 - 3*am)*c3 - am)):=by ring
      _ = ((1 - am) ^ 2*Y1 ^ 2)*((1 - am) ^ 2*(Y1 - 1) ^ 2) *
            ((1 - am) ^ 2*(SX*Y1 ^ 2*(1+2*c3) - (Y1 - 1)*(1+c3))):=by
            rw [hd,h6,hA]
      _ = (1 - am) ^ 6*(Y1 ^ 2*(Y1 - 1) ^ 2 *
            (SX*Y1 ^ 2*(1+2*c3) - (Y1 - 1)*(1+c3))):=by ring
      _ = 0:=by rw [he,mul_zero]
  rcases mul_eq_zero.mp hb with h0 | h0
  · exact absurd h0 (pow_ne_zero 3 i5)
  · linear_combination h0
lemma h9 : (1 - 2*am)*fl=am:=by
  have hI:(1 - 2*am)*cl=am*(1 - 3*am+am ^ 2):=by
    linear_combination (1 - am) ^ 3*lm - (cl - 1)*dj
  have h2:(1 - 2*am)*(cl - SX)=am ^ 2*(1 - 3*am):=by
    linear_combination hI - (1 - 2*am)*fx
  have h3:(1 - 3*am)*(1+c3)=1 - 2*am:=by
    linear_combination gf
  have h1:am*(1 - 2*am)*(1 - 3*am)*((1 - 2*am)*fl - am)=0:=by
    linear_combination (1 - 2*am)*(1 - 3*am)*jm -
      (1 - 2*am)*(1 - 3*am)*fl*fx +
      (1 - 3*am)*(1+c3)*h2+am ^ 2*(1 - 3*am)*h3
  rcases mul_eq_zero.mp h1 with h0 | h0
  · rcases mul_eq_zero.mp h0 with h0' | h0'
    · rcases mul_eq_zero.mp h0' with h0'' | h0''
      · exact absurd h0'' i5
      · exact absurd h0'' fi
    · exact absurd h0' go
  · linear_combination h0
lemma gh : (1 - am) ^ 2*fa=1:=by
  have hF:fa=G1*(1+fl):=by rw [gu,jv]
  have h2:(1 - 2*am)*(1+fl)=1 - am:=by linear_combination h9
  have h1:(1 - 2*am)*(1 - am)*((1 - am) ^ 2*fa - 1)=0:=by
    linear_combination (1 - 2*am)*(1 - am) ^ 3*hF +
      (1 - 2*am)*(1+fl)*dj +
      (1 - 2*am)*h2
  rcases mul_eq_zero.mp h1 with h0 | h0
  · rcases mul_eq_zero.mp h0 with h0' | h0'
    · exact absurd h0' fi
    · exact absurd h0' eb
  · linear_combination h0
noncomputable def ds : PS ℚ:=am*Y1
lemma k3 : constantCoeff ds=0:=by
  simp [ds,es]
lemma g4 : (1 - am)*ds=am:=by
  unfold ds;linear_combination am*db
lemma gr : fa=(1+ds) ^ 2:=by
  have h1:(1 - am)*(1+ds)=1:=by linear_combination g4
  have h2:(1 - am) ^ 2*(fa - (1+ds) ^ 2)=0:=by
    linear_combination gh - ((1 - am)*(1+ds)+1)*h1
  rcases mul_eq_zero.mp h2 with h0 | h0
  · exact absurd h0 (pow_ne_zero 2 eb)
  · linear_combination h0
lemma j9 : c2=ds - ds ^ 2 - ds ^ 3:=by
  have hu:=g4;have h4:G1=1+c2:=rfl
  have h1:(1 - am) ^ 3*(c2 - (ds - ds ^ 2 - ds ^ 3))=0:=by
    have h2:(1 - am) ^ 2*ds ^ 2=am ^ 2:=by linear_combination ((1 - am)*ds+am)*hu
    have h3:(1 - am) ^ 3*ds ^ 3=am ^ 3:=by
      linear_combination ((1 - am) ^ 2*ds ^ 2+(1 - am)*ds*am+am ^ 2)*hu
    linear_combination dj - (1 - am) ^ 3*h4 -
      (1 - am) ^ 2*hu+(1 - am)*h2+h3
  rcases mul_eq_zero.mp h1 with h0 | h0
  · exact absurd h0 (pow_ne_zero 3 eb)
  · linear_combination h0
lemma fz (f g : PS ℚ) (G:PS ℚ) :
    bd (fun k=>coeff k (f+g)) G =
      bd (fun k=>coeff k f) G+bd (fun k=>coeff k g) G:=by
  simpa only [map_add] using j7 (fun k=>coeff k f) (fun k=>coeff k g) G
lemma f7 (f g : PS ℚ) {G:PS ℚ}
    (h0:constantCoeff G=0) :
    bd (fun k=>coeff k (f*g)) G =
      bd (fun k=>coeff k f) G*bd (fun k=>coeff k g) G:=by
  simpa only [coeff_mul] using
    g6 (fun k=>coeff k f) (fun k=>coeff k g) h0
lemma kn (G:PS ℚ) :
    bd (fun k=>coeff k (1:PS ℚ)) G=1:=by
  ext n;rw [bd,coeff_mk,sum_eq_single 0]
  · simp [coeff_one]
  · intro k _ hk;simp [coeff_one,hk]
  · intro h;simp at h
lemma lb {G:PS ℚ} (h0:constantCoeff G=0) :
    bd (fun k=>coeff k (SX:PS ℚ)) G=G:=by
  ext n;cases n with
  | zero =>
    simp [bd,coeff_X,h0]
  | succ m =>
    rw [bd,coeff_mk,sum_eq_single 1]
    · simp [coeff_X]
    · intro k _ hk;simp [coeff_X,hk]
    · intro h;simp only [mr] at h;omega
lemma jg :
    bd (fun k=>coeff k bf) c2=ds:=by
  set w:=bd (fun k=>coeff k bf) c2
  have hB:w=c2+w ^ 2+w ^ 3:=by
    have h1:w=bd (fun k=>coeff k (SX+bf ^ 2+bf ^ 3)) c2:=by
      change bd (fun k=>coeff k bf) c2 = _;congr 1;funext k;rw [← m4]
    conv_lhs =>
      rw [h1,fz,fz,lb cd,
        pow_two bf,pow_three bf,f7 _ _ cd,
        f7 _ _ cd,f7 _ _ cd]
    change c2+w*w+w*(w*w)=c2+w ^ 2+w ^ 3;ring
  have h2:(w - ds)*(1 - (w+ds) - (w ^ 2+w*ds+ds ^ 2))=0:=by
    linear_combination hB+j9
  have h3:constantCoeff w=0:=by
    rw [← cz];simp [w,bd,bf]
  have h4:(1 - (w+ds) - (w ^ 2+w*ds+ds ^ 2) : PS ℚ) ≠ 0:=by
    intro h;have h0:=congrArg constantCoeff h;simp only [map_sub,map_add,map_mul,map_pow,map_one,map_zero,h3,k3] at h0;norm_num at h0
  rcases mul_eq_zero.mp h2 with h0 | h0
  · linear_combination h0
  · exact absurd h0 h4
theorem main_proof : ∀ n : ℕ,
    (univ.filter (fun σ : Pm (Fin (2*n)) =>
      RCInvariant σ ∧ RCSimple n σ ∧ Avoids2413 σ)).card=a n:=by
  have h0:bd (fun k=>((iu k).card : ℚ)) c2=bd (fun k=>(a k : ℚ)) c2:=by
    rw [← ip,gr,← jg]
    have h1:(fun k=>(a k : ℚ))=(fun k=>coeff k ((1+bf) ^ 2)) :=
      funext fun k=>(iw k).symm
    rw [h1,pow_two (1+bf),f7 _ _ cd,
      fz,kn,pow_two]
  have hq:=kq cd (by rw [gs];norm_num) h0;intro n;exact Nat.cast_injective (hq n)
end A400582Proof
theorem OMA.solution : type_of% @OMA.S_oeis_a400582.main := A400582Proof.main_proof
