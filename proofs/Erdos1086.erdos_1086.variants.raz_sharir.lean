import FormalConjectures.ErdosProblems.«1086»

/-!
# Erdős Problem 1086: Raz–Sharir `O(n^(20/9))` Upper Bound

Complete self-contained proof of the Raz–Sharir bound `g(n) = O(n^(20/9))` via:
1. Kuhn triangulation pseudomanifold, Prescott–Su Tucker lemma, Borsuk–Ulam, Stone–Tukey
   ham sandwich theorem, and 2D Guth–Katz polynomial partitioning.
2. Bivariate plane curve algebra (generic shears, Bézout's theorem, resultant excess multiplicity)
   and real algebraic vertical decomposition (complement components `≤ d^2 + 1` and arc partitioning).
3. Szemerédi–Trotter incidence theorem, rich-line bound, and Solymosi–de Zeeuw incidence bound for
   planar projective-transformation graphs.
4. Raz–Sharir reflection duality, projective transformation `T_{p,q}`, Proposition 5 (`K_{2,3}`-free),
   dyadic decomposition, Cauchy–Schwarz, and `ℝ²` area-scaling reduction to `Erdos1086.g`.
-/

namespace Erdos1086Proof
private abbrev R2 := ℝ × ℝ
private abbrev P2 := MvPolynomial (Fin 2) ℝ
private abbrev PP := Polynomial (Polynomial ℝ)
private abbrev evR := Polynomial.evalRingHom (R := ℝ)
section M1
open Finset
def D0 (n m:ℕ):Finset (Fin (n+1)->ℤ):=(Fintype.piFinset fun _:Fin (n+1)=>Finset.Icc (-(m:ℤ)) (m:ℤ)).filter
    fun v=>∑ i:Fin (n+1),|v i|=(m:ℤ)
lemma D1 {n m:ℕ} {v:Fin (n+1)->ℤ}:v∈D0 n m↔∑ i:Fin (n+1),|v i|=(m:ℤ):=by simp only[D0,mem_filter,Fintype.mem_piFinset,mem_Icc,and_iff_right_iff_imp];intro h i;have hle : |v i|<=∑ j:Fin (n+1),|v j|:=single_le_sum (fun j _=>abs_nonneg (v j)) (mem_univ i);rw[h] at hle;exact abs_le.mp hle
lemma D2 {n m:ℕ} {v:Fin (n+1)->ℤ} (hv:v∈D0 n m) : -v∈D0 n m:=by rw[D1] at hv ⊢;simpa using hv
def D3 {n:ℕ} (v:Fin (n+1)->ℤ) (j:Fin (n+1)):ℤ:=∑ i:Fin (n+1),if i<=j then |v i| else 0
lemma D4 {n:ℕ} (v:Fin (n+1)->ℤ):D3 (-v)=D3 v:=by ext j;simp[D3]
lemma D5 {n:ℕ} (v:Fin (n+1)->ℤ) (j:Fin (n+1)):0<=D3 v j:=sum_nonneg fun _ _=>by split_ifs <;> [exact abs_nonneg _;exact le_rfl]
lemma D6 {n:ℕ} (v:Fin (n+1)->ℤ) {j₁ j₂ : Fin (n+1)} (h:j₁<=j₂):D3 v j₁<=D3 v j₂:=by
  apply sum_le_sum;intro i _;split_ifs with h1 h2
  . exact le_rfl
  . exact absurd (h1.trans h) h2
  . exact abs_nonneg _
  . exact le_rfl
lemma D7 {n m:ℕ} {v:Fin (n+1)->ℤ} (hv:v∈D0 n m):D3 v (Fin.last n)=(m:ℤ):=by rw[D1] at hv;simp only[D3,Fin.le_last,↓reduceIte];exact hv
lemma D8 {n m:ℕ} {v:Fin (n+1)->ℤ} (hv:v∈D0 n m)
    {d:ℕ} (hzero:∀ i:Fin (n+1),d < i.val->v i=0)
    {j:Fin (n+1)} (hj:d<=j.val):D3 v j=(m:ℤ):=by
  rw[<- D7 hv];unfold D3;apply sum_congr rfl;intro i _;have a0:i<=Fin.last n:=Fin.le_last i
  by_cases hij:i<=j
  . simp[hij,a0]
  . have hi:d < i.val:=by
      simp only[Fin.le_def] at hij;omega
    simp[hij,a0,hzero i hi]
lemma D9 {n:ℕ} (v:Fin (n+1)->ℤ) (j:Fin (n+1)) : |v j|=D3 v j-if hj:0 < j.val then D3 v ⟨j.val-1,by omega⟩ else 0:=by
  by_cases hj:0 < j.val
  . rw[dif_pos hj];unfold D3;rw[<- sum_sub_distrib];rw[Finset.sum_eq_single j]
    . have h1:¬ (j<=⟨j.val-1,by omega⟩):=by
        simp only[Fin.le_def];omega
      simp[h1]
    . intro i _ hij
      by_cases hi:i<=j
      . have hi':i<=⟨j.val-1,by omega⟩:=by
          simp only[Fin.le_def] at hi ⊢;have:i.val≠j.val:=fun h=>hij (Fin.ext h);omega
        simp[hi,hi']
      . have hi':¬ (i<=⟨j.val-1,by omega⟩):=by
          simp only[Fin.le_def] at hi ⊢;omega
        simp[hi,hi']
    . intro h;exact absurd (mem_univ j) h
  . rw[dif_neg hj,sub_zero];have hj0:j=0:=Fin.ext (by simp only[Fin.val_zero];omega)
    subst hj0;unfold D3;rw[Finset.sum_eq_single 0]
    . simp
    . intro i _ hi0
      have:¬ (i<=(0:Fin (n+1))):=by intro h;exact hi0 (le_antisymm h (Fin.zero_le i))
      simp[this]
    . intro h;exact absurd (mem_univ 0) h
lemma D10 {n:ℕ} (v:Fin (n+1)->ℤ):D3 v 0=|v 0|:=by have h:=D9 v 0;simp at h;exact h.symm
lemma D11 {n:ℕ} (v:Fin (n+1)->ℤ) (j:Fin n):D3 v j.succ=D3 v j.castSucc+|v j.succ|:=by
  have h:=D9 v j.succ;have hj:0 < j.succ.val:=by simp
  rw[dif_pos hj] at h
  have a0:(⟨j.succ.val-1,by omega⟩:Fin (n+1))=j.castSucc:=by ext;simp
  rw[a0] at h;linarith
def D12 {n:ℕ} (u v:Fin (n+1)->ℤ):Prop:=∀ i:Fin (n+1),0<=u i*v i
instance {n:ℕ} (u v:Fin (n+1)->ℤ):Decidable (D12 u v):=inferInstanceAs (Decidable (∀ i:Fin (n+1),0<=u i*v i))
lemma D13 {n:ℕ} (v:Fin (n+1)->ℤ):D12 v v:=fun i=>mul_self_nonneg (v i)
lemma D14 {n:ℕ} {u v:Fin (n+1)->ℤ} (h:D12 u v):D12 v u:=fun i=>by rw[mul_comm];exact h i
lemma D15 {n:ℕ} {u v:Fin (n+1)->ℤ} (h:D12 u v):D12 (-u) (-v):=fun i=>by simp[h i]
lemma D16 {a b c:ℤ} (habs : |a|=|b|) (hc:c≠0)
    (hac:0<=a*c) (hbc:0<=b*c):a=b:=by
  rcases abs_eq_abs.mp habs with h | h
  . exact h
  . have a0:a*c+b*c=0:=by rw[h];ring
    have h0:b*c=0:=by linarith
    have hb0:b=0:=(mul_eq_zero.mp h0).resolve_right hc;rw[h,hb0,neg_zero]
lemma not_signCompat_neg {n m:ℕ} (hm:1<=m) {v:Fin (n+1)->ℤ} (hv:v∈D0 n m):¬ D12 v (-v):=by
  intro h;rw[D1] at hv
  have h0:∀ i,v i=0:=by intro i;have hi:=h i;simp only[Pi.neg_apply,mul_neg] at hi;nlinarith
  have : ∑ i:Fin (n+1),|v i|=0:=sum_eq_zero fun i _=>by simp[h0 i]
  omega
def D17 (n m:ℕ) (σ : Finset (Fin (n+1)->ℤ)):Prop:=σ.Nonempty ∧ (∀ v∈σ,v∈D0 n m) ∧ (∀ u∈σ,∀ v∈σ,D12 u v) ∧ (∀ u∈σ,∀ v∈σ,(∀ j,D3 u j<=D3 v j)\/(∀ j,D3 v j<=D3 u j)) ∧ (∀ u∈σ,∀ v∈σ,∀ j,D3 u j-D3 v j<=1)
instance (n m:ℕ) (σ : Finset (Fin (n+1)->ℤ)):Decidable (D17 n m σ):=by unfold D17;infer_instance
lemma D18 {n m:ℕ} {σ τ : Finset (Fin (n+1)->ℤ)}
    (hs:D17 n m σ) (htne : τ.Nonempty) (hsub : τ⊆σ):D17 n m τ :=
  ⟨htne,fun v hv=>hs.2.1 v (hsub hv),fun u hu v hv=>hs.2.2.1 u (hsub hu) v (hsub hv),fun u hu v hv=>hs.2.2.2.1 u (hsub hu) v (hsub hv),fun u hu v hv=>hs.2.2.2.2 u (hsub hu) v (hsub hv)⟩
lemma D19 {n m:ℕ} {σ : Finset (Fin (n+1)->ℤ)} (hs:D17 n m σ):D17 n m (σ.image (-·)):=by
  refine⟨hs.1.image _,?_,?_,?_,?_⟩
  . intro v hv
    rcases mem_image.mp hv with ⟨u,hu,rfl⟩
    exact D2 (hs.2.1 u hu)
  . intro u hu v hv
    rcases mem_image.mp hu with ⟨u',hu',rfl⟩
    rcases mem_image.mp hv with ⟨v',hv',rfl⟩
    exact D15 (hs.2.2.1 u' hu' v' hv')
  . intro u hu v hv
    rcases mem_image.mp hu with ⟨u',hu',rfl⟩
    rcases mem_image.mp hv with ⟨v',hv',rfl⟩
    simpa[D4] using hs.2.2.2.1 u' hu' v' hv'
  . intro u hu v hv j
    rcases mem_image.mp hu with ⟨u',hu',rfl⟩
    rcases mem_image.mp hv with ⟨v',hv',rfl⟩
    simpa[D4] using hs.2.2.2.2 u' hu' v' hv' j
lemma D20 {n m:ℕ} {σ : Finset (Fin (n+1)->ℤ)} (hs:D17 n m σ)
    {u v:Fin (n+1)->ℤ} (hu:u∈σ) (hv:v∈σ) (i:Fin (n+1)) :
    |u i-v i|<=1:=by
  have hsc:0<=u i*v i:=hs.2.2.1 u hu v hv i
  have a0 : |u i-v i|=|(|u i| - |v i|)|:=by
    rcases le_total 0 (u i) with hu0 | hu0 <;> rcases le_total 0 (v i) with hv0 | hv0
    . rw[abs_of_nonneg hu0,abs_of_nonneg hv0]
    . have a1:u i*v i<=0:=mul_nonpos_of_nonneg_of_nonpos hu0 hv0
      rcases mul_eq_zero.mp (le_antisymm a1 hsc) with h | h <;> simp[h]
    . have a1:u i*v i<=0:=mul_nonpos_of_nonpos_of_nonneg hu0 hv0
      rcases mul_eq_zero.mp (le_antisymm a1 hsc) with h | h <;> simp[h]
    . rw[abs_of_nonpos hu0,abs_of_nonpos hv0,show -u i - -v i=-(u i-v i) by ring,abs_neg]
  rw[a0];have h1:=hs.2.2.2.1 u hu v hv;have h2:=hs.2.2.2.2 u hu v hv;have h3:=hs.2.2.2.2 v hv u hu;rw[D9 u i,D9 v i]
  by_cases hi:0 < i.val
  . rw[dif_pos hi,dif_pos hi];set j:Fin (n+1):=⟨i.val-1,by omega⟩
    rcases h1 with hle | hle
    . have ha:=hle i;have hb:=hle j;have hc:=h3 i;have hd:=h3 j;rw[abs_le];constructor <;> omega
    . have ha:=hle i;have hb:=hle j;have hc:=h2 i;have hd:=h2 j;rw[abs_le];constructor <;> omega
  . rw[dif_neg hi,dif_neg hi,sub_zero,sub_zero];have hc:=h2 i;have hd:=h3 i;rw[abs_le];constructor <;> omega
lemma D21 {n m:ℕ} {σ : Finset (Fin (n+1)->ℤ)} (hs:D17 n m σ)
    {u v:Fin (n+1)->ℤ} (hu:u∈σ) (hv:v∈σ) (heq:D3 u=D3 v):u=v:=by
  ext i
  have a0 : |u i|=|v i|:=by rw[D9 u i,D9 v i,heq]
  have hsc:0<=u i*v i:=hs.2.2.1 u hu v hv i
  rcases abs_eq_abs.mp a0 with h | h
  . exact h
  . rw[h] at hsc;nlinarith
lemma D22 {n m:ℕ} {σ : Finset (Fin (n+1)->ℤ)} (hs:D17 n m σ)
    {u v:Fin (n+1)->ℤ} (hu:u∈σ) (hv:v∈σ) (hne:u≠v)
    (hle:∀ j,D3 u j<=D3 v j) :
    ∑ j:Fin n,D3 u j.castSucc < ∑ j:Fin n,D3 v j.castSucc:=by
  have a0:D3 u≠D3 v:=fun h=>hne (D21 hs hu hv h)
  have hex:∃ j:Fin n,D3 u j.castSucc < D3 v j.castSucc:=by
    by_contra hall;push Not at hall;apply a0;ext j
    by_cases hj:j.val < n
    . exact le_antisymm (hle j) (hall ⟨j.val,hj⟩)
    . have a1:j=Fin.last n:=Fin.ext (by simp only[Fin.val_last];omega)
      rw[a1,D7 (hs.2.1 u hu),D7 (hs.2.1 v hv)]
  obtain⟨j,hj⟩:=hex;exact Finset.sum_lt_sum (fun k _=>hle k.castSucc) ⟨j,mem_univ j,hj⟩
def D23 {n:ℕ} (v:Fin (n+1)->ℤ):ℤ:=∑ j:Fin n,D3 v j.castSucc
lemma D24 {n m:ℕ} {σ : Finset (Fin (n+1)->ℤ)} (hs:D17 n m σ):Set.InjOn D23 (σ : Set (Fin (n+1)->ℤ)):=by
  intro u hu v hv hW;by_contra hne
  rcases hs.2.2.2.1 u hu v hv with h | h
  . exact ne_of_lt (D22 hs hu hv hne h) hW
  . exact ne_of_gt (D22 hs hv hu (Ne.symm hne) h) hW
lemma D25 {n m:ℕ} {σ : Finset (Fin (n+1)->ℤ)}
    (hs:D17 n m σ) {u v:Fin (n+1)->ℤ} (hu:u∈σ) (hv:v∈σ)
    (hW:D23 u<=D23 v):∀ j,D3 u j<=D3 v j:=by
  rcases hs.2.2.2.1 u hu v hv with h | h
  . exact h
  . by_cases heq:u=v
    . subst heq;intro j;exact le_rfl
    . exact absurd (D22 hs hv hu (Ne.symm heq) h) (not_lt.mpr hW)
lemma D26 {n m:ℕ} {σ : Finset (Fin (n+1)->ℤ)} (hs:D17 n m σ) : σ.card<=n+1:=by
  obtain⟨u0,hu0,a0⟩:=exists_min_image σ D23 hs.1
  have a1 : σ.image D23⊆Finset.Icc (D23 u0) (D23 u0+n):=by
    intro x hx
    rcases mem_image.mp hx with ⟨v,hv,rfl⟩
    rw[mem_Icc];refine⟨a0 v hv,?_⟩
    have:D23 v-D23 u0<=n:=by
      calc D23 v-D23 u0
          = ∑ j:Fin n,(D3 v j.castSucc-D3 u0 j.castSucc):=by simp[D23,sum_sub_distrib]
        _<=∑ _j:Fin n,(1:ℤ):=sum_le_sum fun j _=>hs.2.2.2.2 v hv u0 hu0 j.castSucc
        _=n:=by simp
    omega
  calc σ.card=(σ.image D23).card:=(Finset.card_image_of_injOn (D24 hs)).symm
    _<=(Finset.Icc (D23 u0) (D23 u0+n)).card:=card_le_card a1
    _=n+1:=by rw[Int.card_Icc];omega
def D27 {n:ℕ} (σ : Finset (Fin (n+1)->ℤ)):ℕ:=((Finset.univ:Finset (Fin (n+1))).filter fun i=>∃ v∈σ,v i≠0).sup Fin.val
lemma D28 {n:ℕ} (σ : Finset (Fin (n+1)->ℤ)):D27 σ<=n:=by unfold D27;exact Finset.sup_le fun i _=>Nat.le_of_lt_succ i.isLt
lemma eq_zero_of_carrierDim_lt {n:ℕ} {σ : Finset (Fin (n+1)->ℤ)} {v:Fin (n+1)->ℤ}
    (hv:v∈σ) {i:Fin (n+1)} (hi:D27 σ < i.val):v i=0:=by
  by_contra hne;have a0:i∈(Finset.univ:Finset (Fin (n+1))).filter fun j=>∃ u∈σ,u j≠0:=mem_filter.mpr ⟨mem_univ i,v,hv,hne⟩;have hle:i.val<=D27 σ:=Finset.le_sup (f:=Fin.val) a0;omega
lemma D29 {n m:ℕ} (hm:1<=m) {σ : Finset (Fin (n+1)->ℤ)}
    (hs:D17 n m σ) :
    ∃ v∈σ,v ⟨D27 σ,Nat.lt_succ_of_le (D28 σ)⟩≠0:=by
  obtain⟨v0,hv0⟩:=hs.1
  have hne:((Finset.univ:Finset (Fin (n+1))).filter fun i=>∃ v∈σ,v i≠0).Nonempty:=by
    by_contra hemp;rw[Finset.not_nonempty_iff_eq_empty] at hemp
    have a0:∀ i,v0 i=0:=by intro i;by_contra h;have:i∈(Finset.univ:Finset (Fin (n+1))).filter fun j=>∃ v∈σ,v j≠0:=mem_filter.mpr ⟨mem_univ i,v0,hv0,h⟩;rw[hemp] at this;exact Finset.notMem_empty _ this
    have a1:=D1.mp (hs.2.1 v0 hv0);have : ∑ i:Fin (n+1),|v0 i|=0:=sum_eq_zero fun i _=>by simp[a0 i]
    omega
  obtain⟨i,a2,a3⟩:=Finset.exists_mem_eq_sup _ hne Fin.val;have heq:i=⟨D27 σ,Nat.lt_succ_of_le (D28 σ)⟩:=Fin.ext a3.symm;rw[<- heq];exact (mem_filter.mp a2).2
lemma carrierDim_neg {n:ℕ} (σ : Finset (Fin (n+1)->ℤ)):D27 (σ.image (-·))=D27 σ:=by
  unfold D27;congr 1;ext i;simp only[mem_filter,mem_univ,true_and,mem_image];constructor
  . rintro⟨_,⟨v,hv,rfl⟩,hne⟩;exact⟨v,hv,by simpa using hne⟩
  . rintro⟨v,hv,hne⟩;exact⟨-v,⟨v,hv,rfl⟩,by simpa using hne⟩
def D30 {n:ℕ} (σ : Finset (Fin (n+1)->ℤ)):Bool:=decide (∃ v∈σ,0 < v ⟨D27 σ,Nat.lt_succ_of_le (D28 σ)⟩)
lemma carrierSign_neg {n m:ℕ} (hm:1<=m) {σ : Finset (Fin (n+1)->ℤ)}
    (hs:D17 n m σ) :
    D30 (σ.image (-·))=!(D30 σ):=by
  obtain⟨v0,hv0,a0⟩:=D29 hm hs;set idx:Fin (n+1):=⟨D27 σ,Nat.lt_succ_of_le (D28 σ)⟩;have a1:D27 (σ.image (-·))=D27 σ:=carrierDim_neg σ;unfold D30;simp only[a1,mem_image,exists_exists_and_eq_and,Pi.neg_apply,Left.neg_pos_iff]
  by_cases hpos:0 < v0 idx
  . have h1:∃ v∈σ,0 < v idx:=⟨v0,hv0,hpos⟩
    have h2:¬ ∃ u∈σ,u idx < 0:=by rintro⟨u,hu,a2⟩;have hsc:=hs.2.2.1 u hu v0 hv0 idx;nlinarith
    rw[decide_eq_false h2,decide_eq_true h1];rfl
  . have a3:v0 idx < 0:=lt_of_le_of_ne (not_lt.mp hpos) a0
    have h1:¬ ∃ u∈σ,0 < u idx:=by rintro⟨u,hu,a4⟩;have hsc:=hs.2.2.1 u hu v0 hv0 idx;nlinarith
    have h2:∃ u∈σ,u idx < 0:=⟨v0,hv0,a3⟩;rw[decide_eq_true h2,decide_eq_false h1];rfl
lemma D31 {n:ℕ} {σ : Finset (Fin (n+1)->ℤ)} {d:ℕ}
    (hzero:∀ v∈σ,∀ i:Fin (n+1),d < i.val->v i=0):D27 σ<=d:=by
  unfold D27;refine Finset.sup_le fun i hi=>?_
  obtain⟨v,hv,hne⟩:=(mem_filter.mp hi).2;by_contra hlt;exact hne (hzero v hv i (by omega))
lemma D32 {n m:ℕ} {σ : Finset (Fin (n+1)->ℤ)}
    (hs:D17 n m σ) {d:ℕ} (hd:d<=n)
    (hzero:∀ v∈σ,∀ i:Fin (n+1),d < i.val->v i=0) :
    σ.card<=d+1:=by
  obtain⟨u0,hu0,a0⟩:=exists_min_image σ D23 hs.1
  have a1 : σ.image D23⊆Finset.Icc (D23 u0) (D23 u0+d):=by
    intro x hx
    rcases mem_image.mp hx with ⟨v,hv,rfl⟩
    rw[mem_Icc];refine⟨a0 v hv,?_⟩
    have a2:D23 v-D23 u0=∑ j:Fin n,(D3 v j.castSucc-D3 u0 j.castSucc):=by simp[D23,sum_sub_distrib]
    have a3:∀ j:Fin n,D3 v j.castSucc-D3 u0 j.castSucc ≤
        if j.val < d then 1 else 0:=by
      intro j;split_ifs with hj
      . exact hs.2.2.2.2 v hv u0 hu0 j.castSucc
      . rw[D8 (hs.2.1 v hv) (hzero v hv) (by simp;omega),D8 (hs.2.1 u0 hu0) (hzero u0 hu0) (by simp;omega),sub_self]
    have a4 : ∑ j:Fin n,(D3 v j.castSucc-D3 u0 j.castSucc) ≤
        ∑ j:Fin n,(if j.val < d then (1:ℤ) else 0) :=
      sum_le_sum fun j _=>a3 j
    have a5 : ∑ j:Fin n,(if j.val < d then (1:ℤ) else 0)=(d:ℤ):=by
      rw[<- sum_filter,sum_const,nsmul_eq_mul,mul_one]
      norm_cast
      have:(Finset.univ.filter fun j:Fin n=>j.val < d)=(Finset.range d).attach.image fun k=>⟨k.1,Nat.lt_of_lt_of_le (mem_range.mp k.2) hd⟩:=by
        ext j;simp only[mem_filter,mem_univ,true_and,mem_image,Finset.mem_attach,true_and,Subtype.exists,mem_range];constructor
        . intro hj;exact⟨j.val,hj,Fin.ext rfl⟩
        . rintro⟨k,hk,rfl⟩;exact hk
      rw[this,card_image_of_injective]
      . simp
      . intro a b hab;exact Subtype.ext (congrArg Fin.val hab)
    omega
  calc σ.card=(σ.image D23).card:=(Finset.card_image_of_injOn (D24 hs)).symm
    _<=(Finset.Icc (D23 u0) (D23 u0+d)).card:=card_le_card a1
    _=d+1:=by rw[Int.card_Icc];omega
def D33 {n m d:ℕ} (z:Fin d->ℤ) (i:Fin (n+1)):ℤ:=if hi:i.val < d then
    z ⟨i.val,hi⟩-if hi0:0 < i.val then z ⟨i.val-1,by omega⟩ else 0
  else if i.val=d then
    (m:ℤ)-if hd:0 < d then z ⟨d-1,by omega⟩ else 0
  else 0
def D34 {n m d:ℕ} (z:Fin d->ℤ) (sgn:Fin (n+1)->ℤ):Fin (n+1)->ℤ:=fun i=>sgn i*D33 (n:=n) (m:=m) z i
lemma D35 {n m d:ℕ} (z:Fin d->ℤ)
    (hz0:∀ j:Fin d,0<=z j)
    (hzmono:∀ j₁ j₂ : Fin d,j₁<=j₂->z j₁<=z j₂)
    (hzm:∀ j:Fin d,z j<=m) (i:Fin (n+1)) :
    0<=D33 (n:=n) (m:=m) z i:=by
  unfold D33
  by_cases hi:i.val < d
  . rw[dif_pos hi]
    by_cases hi0:0 < i.val
    . rw[dif_pos hi0];have:=hzmono ⟨i.val-1,by omega⟩ ⟨i.val,hi⟩ (by simp[Fin.le_def])
      omega
    . rw[dif_neg hi0,sub_zero];exact hz0 ⟨i.val,hi⟩
  . rw[dif_neg hi]
    by_cases heq:i.val=d
    . rw[if_pos heq]
      by_cases hd0:0 < d
      . rw[dif_pos hd0];have:=hzm ⟨d-1,by omega⟩;omega
      . rw[dif_neg hd0,sub_zero];omega
    . rw[if_neg heq]
lemma D36 {n m d:ℕ} (z:Fin d->ℤ) (sgn:Fin (n+1)->ℤ)
    (hsgn:∀ i,|sgn i|=1)
    (hz0:∀ j:Fin d,0<=z j)
    (hzmono:∀ j₁ j₂ : Fin d,j₁<=j₂->z j₁<=z j₂)
    (hzm:∀ j:Fin d,z j<=m) (i:Fin (n+1)) :
    |D34 (n:=n) (m:=m) z sgn i|=D33 (n:=n) (m:=m) z i:=by
  rw[D34,abs_mul,hsgn i,one_mul,abs_of_nonneg (D35 z hz0 hzmono hzm i)]
lemma D37 {n m d:ℕ} (hd:d<=n) (z:Fin d->ℤ) (sgn:Fin (n+1)->ℤ)
    (hsgn:∀ i,|sgn i|=1)
    (hz0:∀ j:Fin d,0<=z j)
    (hzmono:∀ j₁ j₂ : Fin d,j₁<=j₂->z j₁<=z j₂)
    (hzm:∀ j:Fin d,z j<=m) :
    let w:=D34 (n:=n) (m:=m) z sgn
    w∈D0 n m ∧
    (∀ i:Fin (n+1),d < i.val->w i=0) ∧
    (∀ j:Fin d,D3 w ⟨j.val,by omega⟩=z j) ∧
    (∀ j:Fin (n+1),d<=j.val->D3 w j=m):=by
  intro w;have a0:∀ i,|w i|=D33 (n:=n) (m:=m) z i:=D36 z sgn hsgn hz0 hzmono hzm
  have a1:∀ i:Fin (n+1),d < i.val->w i=0:=by
    intro i hi;have h1:¬ (i.val < d):=by omega
    have h2:i.val≠d:=by omega
    simp[w,D34,D33,h1,h2]
  have a2:∀ (k:ℕ) (hk:k < d),D3 w ⟨k,by omega⟩=z ⟨k,hk⟩:=by
    intro k
    induction k with
    | zero =>
      intro hk;rw[show (⟨0,by omega⟩:Fin (n+1))=0 from Fin.ext rfl,D10,a0]
      simp[D33,hk]
    | succ k ih =>
      intro hk;have a3:(⟨k+1,by omega⟩:Fin (n+1))=(⟨k,by omega⟩:Fin n).succ:=by ext;simp
      rw[a3,D11];have a4:(⟨k,by omega⟩:Fin n).castSucc=⟨k,by omega⟩:=by ext;simp
      rw[a4,ih (by omega),a0]
      simp[D33,hk]
  have a5:D3 w ⟨d,by omega⟩=m:=by
    by_cases hd0:0 < d
    . have a3:(⟨d,by omega⟩:Fin (n+1))=(⟨d-1,by omega⟩:Fin n).succ:=by
        ext;simp;omega
      rw[a3,D11];have a4:(⟨d-1,by omega⟩:Fin n).castSucc=⟨d-1,by omega⟩:=by ext;simp
      rw[a4,a2 (d-1) (by omega),a0]
      unfold D33;have h1:¬ ((⟨d-1,by omega⟩:Fin n).succ.val < d):=by simp;omega
      have h2:(⟨d-1,by omega⟩:Fin n).succ.val=d:=by simp;omega
      rw[dif_neg h1,if_pos h2,dif_pos hd0];ring
    . have a6:d=0:=by omega
      subst a6;rw[show (⟨0,by omega⟩:Fin (n+1))=0 from Fin.ext rfl,D10,a0]
      simp[D33]
  have a7:w∈D0 n m:=by
    rw[D1]
    have a8 : ∑ i:Fin (n+1),|w i|=D3 w ⟨d,by omega⟩:=by
      unfold D3;apply sum_congr rfl;intro i _;split_ifs with hle
      . rfl
      . have hgt:d < i.val:=by simp only[Fin.le_def] at hle;omega
        simp[a1 i hgt]
    rw[a8,a5]
  refine⟨a7,a1,fun j=>a2 j.val j.isLt,fun j hj =>
    D8 a7 a1 hj⟩
def D38 (n m d:ℕ) (τ : Finset (Fin (n+1)->ℤ)):Finset (Fin (n+1)->ℤ):=(D0 n m).filter fun w =>
    w ∉ τ/\(∀ i:Fin (n+1),d < i.val->w i=0)/\D17 n m (insert w τ)
lemma D39 {d:ℕ} (hd:1<=d) (E:Fin d->Finset (Fin d))
    (hdisj:Pairwise fun a b=>Disjoint (E a) (E b))
    (hunion:Finset.univ.biUnion E=Finset.univ)
    (hne:∀ r:Fin d,0 < r.val->(E r).Nonempty) :
    ((E ⟨0,hd⟩).card=1/\∀ r:Fin d,0 < r.val->(E r).card=1) ∨
    (E ⟨0,hd⟩=∅/\∃ r:Fin d,0 < r.val/\(E r).card=2 ∧
      ∀ s:Fin d,0 < s.val->s≠r->(E s).card=1):=by
  have a0 : ∑ r:Fin d,(E r).card=d:=by rw[<- Finset.card_biUnion (fun a _ b _ hab=>hdisj hab),hunion,card_univ,Fintype.card_fin]
  have a1:∀ r:Fin d,0 < r.val->1<=(E r).card:=fun r hr=>card_pos.mpr (hne r hr)
  have a2 : ∑ r∈Finset.univ.erase ⟨0,hd⟩,(E r).card+(E ⟨0,hd⟩).card=d:=by rw[sum_erase_add _ _ (mem_univ _),a0]
  have a3:d-1<=∑ r∈Finset.univ.erase ⟨0,hd⟩,(E r).card:=by
    calc d-1=(Finset.univ.erase (⟨0,hd⟩:Fin d)).card:=by simp
      _=∑ _r∈Finset.univ.erase (⟨0,hd⟩:Fin d),1:=by simp
      _<=∑ r∈Finset.univ.erase (⟨0,hd⟩:Fin d),(E r).card:=sum_le_sum fun r hr=>a1 r (by
            have a4:r≠⟨0,hd⟩:=Finset.ne_of_mem_erase hr;have:r.val≠0:=fun h=>a4 (Fin.ext h);omega)
  by_cases h0:(E ⟨0,hd⟩).card=0
  . right;refine⟨card_eq_zero.mp h0,?_⟩
    have a5 : ∑ r∈Finset.univ.erase (⟨0,hd⟩:Fin d),((E r).card-1)=1:=by
      have a6:∀ r∈Finset.univ.erase (⟨0,hd⟩:Fin d),1<=(E r).card:=fun r hr =>
        a1 r (by
          have a4:r≠⟨0,hd⟩:=Finset.ne_of_mem_erase hr;have:r.val≠0:=fun h=>a4 (Fin.ext h);omega)
      have a7:=Finset.sum_tsub_distrib (Finset.univ.erase (⟨0,hd⟩:Fin d))
        (f:=fun r=>(E r).card) (g:=fun _=>1) a6
      rw[a7];simp only[sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,mul_one];omega
    have hex:∃ r∈Finset.univ.erase (⟨0,hd⟩:Fin d),0 < (E r).card-1:=by by_contra hall;push Not at hall;have : ∑ r∈Finset.univ.erase (⟨0,hd⟩:Fin d),((E r).card-1)=0:=sum_eq_zero fun r hr=>Nat.eq_zero_of_le_zero (hall r hr);omega
    obtain⟨r,a8,a9⟩:=hex
    have b0:0 < r.val:=by have a4:r≠⟨0,hd⟩:=Finset.ne_of_mem_erase a8;have:r.val≠0:=fun h=>a4 (Fin.ext h);omega
    have b1:(E r).card-1<=1:=by have:=single_le_sum (f:=fun s=>(E s).card-1) (fun _ _=>Nat.zero_le _) a8;omega
    have b2:(E r).card=2:=by have:=a1 r b0;omega
    refine⟨r,b0,b2,fun s hs hsr=>?_⟩
    have b3:s∈Finset.univ.erase (⟨0,hd⟩:Fin d):=mem_erase.mpr ⟨fun h=>by rw[h] at hs;simp at hs,mem_univ _⟩
    have b4:({r,s}:Finset (Fin d))⊆Finset.univ.erase ⟨0,hd⟩:=by
      intro x hx;rcases mem_insert.mp hx with rfl | hx
      . exact a8
      . rw[mem_singleton.mp hx];exact b3
    have b5:((E r).card-1)+((E s).card-1)<=1 :=
      calc ((E r).card-1)+((E s).card-1)
          = ∑ x∈({r,s}:Finset (Fin d)),((E x).card-1):=(Finset.sum_pair (f:=fun x=>(E x).card-1) hsr.symm).symm
        _<=∑ x∈Finset.univ.erase (⟨0,hd⟩:Fin d),((E x).card-1):=Finset.sum_le_sum_of_subset (f:=fun x=>(E x).card-1) b4
        _=1:=a5
    have:=a1 s hs;omega
  . left;have b6:(E ⟨0,hd⟩).card=1:=by omega
    refine⟨b6,fun r hr=>?_⟩
    have a8:r∈Finset.univ.erase (⟨0,hd⟩:Fin d):=mem_erase.mpr ⟨fun h=>by rw[h] at hr;simp at hr,mem_univ _⟩
    have b7 : ∑ s∈Finset.univ.erase (⟨0,hd⟩:Fin d),((E s).card-1)=0:=by
      have a6:∀ s∈Finset.univ.erase (⟨0,hd⟩:Fin d),1<=(E s).card:=fun s hs =>
        a1 s (by
          have a4:s≠⟨0,hd⟩:=Finset.ne_of_mem_erase hs;have:s.val≠0:=fun h=>a4 (Fin.ext h);omega)
      have a7:=Finset.sum_tsub_distrib (Finset.univ.erase (⟨0,hd⟩:Fin d))
        (f:=fun s=>(E s).card) (g:=fun _=>1) a6
      rw[a7];simp only[sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,mul_one];omega
    have b8:(E r).card-1=0:=(Finset.sum_eq_zero_iff.mp b7) r a8;have:=a1 r hr;omega
def D40 {n:ℕ} (τ : Finset (Fin (n+1)->ℤ)) (defaultPos:Bool) (i:Fin (n+1)):ℤ:=if ∃ u∈τ,0 < u i then 1
  else if ∃ u∈τ,u i < 0 then -1
  else if defaultPos then 1 else -1
lemma D41 {n:ℕ} (τ : Finset (Fin (n+1)->ℤ)) (b:Bool) (i:Fin (n+1)) : |D40 τ b i|=1:=by unfold D40;split_ifs <;> simp
lemma D42 {n m d:ℕ}
    {τ : Finset (Fin (n+1)->ℤ)} (ht:D17 n m τ)
    (z:Fin d->ℤ) (b:Bool)
    (hz0:∀ j:Fin d,0<=z j)
    (hzmono:∀ j₁ j₂ : Fin d,j₁<=j₂->z j₁<=z j₂)
    (hzm:∀ j:Fin d,z j<=m) :
    ∀ u∈τ,D12 (D34 (n:=n) (m:=m) z (D40 τ b)) u:=by
  intro u hu i;have a0:=D35 (n:=n) (m:=m) z hz0 hzmono hzm i
  have hsu:0<=D40 τ b i*u i:=by
    unfold D40;split_ifs with hp hn
    . rcases hp with ⟨u',hu',hu'p⟩
      have hsc:=ht.2.2.1 u' hu' u hu i;nlinarith
    . rcases hn with ⟨u',hu',hu'n⟩
      have hsc:=ht.2.2.1 u' hu' u hu i;nlinarith
    . have h0:u i=0:=by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        . exact hn ⟨u,hu,hlt⟩
        . exact hp ⟨u,hu,hgt⟩
      simp[h0]
    . have h0:u i=0:=by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        . exact hn ⟨u,hu,hlt⟩
        . exact hp ⟨u,hu,hgt⟩
      simp[h0]
  rw[D34,mul_assoc,mul_left_comm];exact mul_nonneg a0 hsu
lemma D43 {n m d:ℕ} (hd:d<=n)
    {τ : Finset (Fin (n+1)->ℤ)} (ht:D17 n m τ)
    {w:Fin (n+1)->ℤ} (hw_mem:w∈D0 n m)
    (hw_zero:∀ i:Fin (n+1),d < i.val->w i=0)
    (hw_sc:∀ u∈τ,D12 w u)
    (z:Fin d->ℤ)
    (hw_cs:∀ j:Fin d,D3 w ⟨j.val,by omega⟩=z j)
    (i0:Fin (n+1))
    (huniq:∀ i:Fin (n+1),i≠i0->w i≠0->∃ u∈τ,u i≠0) :
    w=D34 (n:=n) (m:=m) z (D40 τ (decide (0<=w i0))):=by
  have hz0:∀ j:Fin d,0<=z j:=fun j=>by rw[<- hw_cs j];exact D5 w _
  have a0:∀ j₁ j₂ : Fin d,j₁<=j₂->z j₁<=z j₂:=fun j₁ j₂ h=>by rw[<- hw_cs j₁,<- hw_cs j₂];exact D6 w (Fin.le_def.mpr h)
  have hzm:∀ j:Fin d,z j<=m:=fun j=>by rw[<- hw_cs j,<- D7 hw_mem];exact D6 w (Fin.le_last _)
  set w':=D34 (n:=n) (m:=m) z (D40 τ (decide (0<=w i0)))
  have hw':=D37 hd z (D40 τ (decide (0<=w i0)))
    (D41 τ _) hz0 a0 hzm
  ext i
  have a1:D3 w=D3 w':=by
    ext j
    by_cases hj:j.val < d
    . rw[show j=⟨j.val,by omega⟩ from rfl,hw_cs ⟨j.val,hj⟩,hw'.2.2.1 ⟨j.val,hj⟩]
    . rw[D8 hw_mem hw_zero (by omega),hw'.2.2.2 j (by omega)]
  have a2 : |w i|=|w' i|:=by rw[D9 w i,D9 w' i,a1]
  by_cases hwi:w i=0
  . rw[hwi,abs_zero] at a2;rw[hwi,(abs_eq_zero.mp a2.symm)]
  . by_cases hi:i=i0
    . subst hi
      by_cases hex:∃ u∈τ,u i≠0
      . obtain⟨u,hu,a3⟩:=hex
        exact D16 a2 a3 (hw_sc u hu i)
          (D42 ht z _ hz0 a0 hzm u hu i)
      . push Not at hex
        have a4:D40 τ (decide (0<=w i)) i=if 0<=w i then 1 else -1:=by
          unfold D40;have h1:¬ ∃ u∈τ,0 < u i:=by rintro⟨u,hu,h⟩;exact ne_of_gt h (hex u hu)
          have h2:¬ ∃ u∈τ,u i < 0:=by rintro⟨u,hu,h⟩;exact ne_of_lt h (hex u hu)
          simp[h1,h2]
        have a5:w' i=D40 τ (decide (0<=w i)) i * |w' i|:=by rw[D36 z _ (D41 τ _) hz0 a0 hzm i];rfl
        rw[a5,a4,<- a2];split_ifs with h0
        . rw[one_mul,abs_of_nonneg h0]
        . rw[abs_of_neg (lt_of_not_ge h0)];ring
    . obtain⟨u,hu,a3⟩:=huniq i hi hwi
      exact D16 a2 a3 (hw_sc u hu i)
        (D42 ht z _ hz0 a0 hzm u hu i)
lemma D44 {n m d:ℕ} (hd:d<=n)
    {τ : Finset (Fin (n+1)->ℤ)} (ht:D17 n m τ)
    (hzero:∀ u∈τ,∀ i:Fin (n+1),d < i.val->u i=0)
    {w:Fin (n+1)->ℤ} (hw_mem:w∈D0 n m)
    (hw_zero:∀ i:Fin (n+1),d < i.val->w i=0)
    (hw_sc:∀ u∈τ,D12 w u)
    (hw_ord:∀ u∈τ,(∀ j:Fin d,D3 w ⟨j.val,by omega⟩<=D3 u ⟨j.val,by omega⟩) ∨ (∀ j:Fin d,D3 u ⟨j.val,by omega⟩<=D3 w ⟨j.val,by omega⟩))
    (hw_diff1:∀ u∈τ,∀ j:Fin d,D3 w ⟨j.val,by omega⟩-D3 u ⟨j.val,by omega⟩<=1)
    (hw_diff2:∀ u∈τ,∀ j:Fin d,D3 u ⟨j.val,by omega⟩-D3 w ⟨j.val,by omega⟩<=1) :
    D17 n m (insert w τ):=by
  have a0:∀ u∈τ,(∀ j:Fin (n+1),D3 w j<=D3 u j) ∨ (∀ j:Fin (n+1),D3 u j<=D3 w j):=by
    intro u hu
    rcases hw_ord u hu with h | h
    . left;intro j
      by_cases hj:j.val < d
      . exact h ⟨j.val,hj⟩
      . rw[D8 hw_mem hw_zero (by omega),D8 (ht.2.1 u hu) (hzero u hu) (by omega)]
    . right;intro j
      by_cases hj:j.val < d
      . exact h ⟨j.val,hj⟩
      . rw[D8 hw_mem hw_zero (by omega),D8 (ht.2.1 u hu) (hzero u hu) (by omega)]
  have a1:∀ u∈τ,∀ j:Fin (n+1),D3 w j-D3 u j<=1:=by
    intro u hu j
    by_cases hj:j.val < d
    . exact hw_diff1 u hu ⟨j.val,hj⟩
    . rw[D8 hw_mem hw_zero (by omega),D8 (ht.2.1 u hu) (hzero u hu) (by omega)];omega
  have a2:∀ u∈τ,∀ j:Fin (n+1),D3 u j-D3 w j<=1:=by
    intro u hu j
    by_cases hj:j.val < d
    . exact hw_diff2 u hu ⟨j.val,hj⟩
    . rw[D8 hw_mem hw_zero (by omega),D8 (ht.2.1 u hu) (hzero u hu) (by omega)];omega
  refine⟨Finset.insert_nonempty w τ,?_,?_,?_,?_⟩
  . intro u hu;rcases mem_insert.mp hu with rfl | hu
    . exact hw_mem
    . exact ht.2.1 u hu
  . intro u hu v hv
    rcases mem_insert.mp hu with hwu | hu <;> rcases mem_insert.mp hv with hwv | hv
    . rw[hwu,hwv];exact D13 _
    . rw[hwu];exact hw_sc v hv
    . rw[hwv];exact D14 (hw_sc u hu)
    . exact ht.2.2.1 u hu v hv
  . intro u hu v hv
    rcases mem_insert.mp hu with hwu | hu <;> rcases mem_insert.mp hv with hwv | hv
    . rw[hwu,hwv];left;intro j;exact le_rfl
    . rw[hwu];exact a0 v hv
    . rw[hwv];exact (a0 u hu).symm
    . exact ht.2.2.2.1 u hu v hv
  . intro u hu v hv j
    rcases mem_insert.mp hu with hwu | hu <;> rcases mem_insert.mp hv with hwv | hv
    . rw[hwu,hwv];omega
    . rw[hwu];exact a1 v hv j
    . rw[hwv];exact a2 u hu j
    . exact ht.2.2.2.2 u hu v hv j
lemma D45 {n m d:ℕ} (hd:d<=n)
    {u v:Fin (n+1)->ℤ} (hu:u∈D0 n m) (hv:v∈D0 n m)
    (hzu:∀ i:Fin (n+1),d < i.val->u i=0)
    (hzv:∀ i:Fin (n+1),d < i.val->v i=0) :
    D23 v-D23 u=∑ j:Fin d,(D3 v ⟨j.val,by omega⟩-D3 u ⟨j.val,by omega⟩):=by
  unfold D23;rw[<- sum_sub_distrib]
  have a0 : ∑ j:Fin n,(D3 v j.castSucc-D3 u j.castSucc)=∑ j∈(Finset.univ:Finset (Fin n)).filter (fun j=>j.val < d),(D3 v j.castSucc-D3 u j.castSucc):=by
    rw[sum_filter];apply sum_congr rfl;intro j _;split_ifs with hj
    . rfl
    . rw[D8 hv hzv (by simp;omega),D8 hu hzu (by simp;omega),sub_self]
  rw[a0];refine sum_bij (fun j hj=>(⟨j.val,(mem_filter.mp hj).2⟩:Fin d)) ?_ ?_ ?_ ?_
  . intro j hj;exact mem_univ _
  . intro j₁ _ j₂ _ h;exact Fin.ext (Fin.mk.inj h)
  . intro b _;refine⟨⟨b.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,b.isLt⟩,by ext;rfl⟩
  . intro j _;rfl
lemma D46 {d:ℕ} (f:Fin d->ℤ)
    (h0:∀ j,0<=f j) (hsum : ∑ j:Fin d,f j=1) :
    ∃ a:Fin d,∀ j:Fin d,f j=if j=a then 1 else 0:=by
  have hex:∃ a:Fin d,0 < f a:=by by_contra hall;push Not at hall;have : ∑ j:Fin d,f j=0:=sum_eq_zero fun j _=>le_antisymm (hall j) (h0 j);omega
  obtain⟨a,ha⟩:=hex;refine⟨a,fun j=>?_⟩
  have a0:f a+∑ k∈Finset.univ.erase a,f k=1:=by rw[Finset.add_sum_erase _ _ (mem_univ a),hsum]
  have a1:0<=∑ k∈Finset.univ.erase a,f k:=sum_nonneg fun k _=>h0 k;have hfa:f a=1:=by omega
  have a2 : ∑ k∈Finset.univ.erase a,f k=0:=by omega
  by_cases hja:j=a
  . subst hja;simp[hfa]
  . simp only[if_neg hja];have a3:j∈Finset.univ.erase a:=mem_erase.mpr ⟨hja,mem_univ j⟩;have a4:f j<=∑ k∈Finset.univ.erase a,f k:=single_le_sum (fun k _=>h0 k) a3;have:=h0 j;omega
set_option maxHeartbeats 800000 in
theorem card_cofacets_eq_two {n m d:ℕ} (hm:1<=m) (hd1:1<=d) (hdn:d<=n)
    {τ : Finset (Fin (n+1)->ℤ)} (ht:D17 n m τ) (hcard : τ.card=d)
    (hzero:∀ u∈τ,∀ i:Fin (n+1),d < i.val->u i=0) :
    (D38 n m d τ).card=2 ∧
    (D27 τ=d->∀ w∈D38 n m d τ,D27 (insert w τ)=d/\D30 (insert w τ)=D30 τ) ∧
    (D27 τ < d->∃ w1_ w2_,D38 n m d τ={w1_,w2_}/\w1_≠w2_ ∧ D27 (insert w1_ τ)=d/\D30 (insert w1_ τ)=true ∧
      D27 (insert w2_ τ)=d/\D30 (insert w2_ τ)=false):=by
  classical
  have a0:(τ.image D23).card=d:=by rw[Finset.card_image_of_injOn (D24 ht),hcard]
  let emb:Fin d ↪o ℤ:=(τ.image D23).orderEmbOfFin a0
  have a1:∀ k:Fin d,emb k∈τ.image D23:=fun k =>
    orderEmbOfFin_mem (τ.image D23) a0 k
  let v:Fin d->(Fin (n+1)->ℤ):=fun k=>(mem_image.mp (a1 k)).choose;have a2:∀ k:Fin d,v k∈τ:=fun k=>(mem_image.mp (a1 k)).choose_spec.1;have a3:∀ k:Fin d,D23 (v k)=emb k:=fun k=>(mem_image.mp (a1 k)).choose_spec.2
  have a4:∀ u∈τ,∃ k:Fin d,v k=u:=by
    intro u hu;have a5:D23 u∈τ.image D23:=mem_image_of_mem _ hu
    have a6:D23 u∈Set.range emb:=by rw[range_orderEmbOfFin];exact a5
    rcases a6 with ⟨k,hk⟩
    exact⟨k,D24 ht (a2 k) hu (by rw[a3 k,hk])⟩
  have a7:∀ k1_ k2_:Fin d,k1_ < k2_->D23 (v k1_) < D23 (v k2_):=by intro k1_ k2_ h;rw[a3,a3];exact emb.strictMono h
  have a8:∀ k1_ k2_:Fin d,k1_<=k2_->∀ j:Fin (n+1),D3 (v k1_) j<=D3 (v k2_) j:=by
    intro k1_ k2_ h
    exact D25 ht (a2 k1_) (a2 k2_)
      (by rw[a3,a3];exact emb.monotone h)
  let z:Fin d->Fin d->ℤ:=fun k j=>D3 (v k) ⟨j.val,by omega⟩
  have a9:∀ k1_ k2_:Fin d,k1_<=k2_->∀ j:Fin d,z k1_ j<=z k2_ j:=fun k1_ k2_ h j=>a8 k1_ k2_ h ⟨j.val,by omega⟩
  have b0:∀ k1_ k2_:Fin d,∀ j:Fin d,z k1_ j-z k2_ j<=1:=fun k1_ k2_ j=>ht.2.2.2.2 (v k1_) (a2 k1_) (v k2_) (a2 k2_) ⟨j.val,by omega⟩
  have b1:∀ k (j₁ j₂ : Fin d),j₁<=j₂->z k j₁<=z k j₂:=fun k j₁ j₂ h=>D6 (v k) (Fin.le_def.mpr (Fin.le_def.mp h));have b2:∀ k (j:Fin d),0<=z k j:=fun k j=>D5 (v k) ⟨j.val,by omega⟩
  have b3:∀ k (j:Fin d),z k j<=m:=fun k j=>by
    change D3 (v k) ⟨j.val,by omega⟩<=m
    rw[<- D7 (ht.2.1 _ (a2 k))];exact D6 (v k) (Fin.le_last _)
  let k0:Fin d:=⟨0,hd1⟩;let b4:Fin d:=⟨d-1,by omega⟩
  have b5:k0.val=0:=rfl;have b6:b4.val=d-1:=rfl;have b7:∀ k:Fin d,k0<=k:=fun k=>by simp[k0,Fin.le_def]
  have b8:∀ k:Fin d,k<=b4:=fun k=>by simp[b4,Fin.le_def];omega
  let E:Fin d->Finset (Fin d):=fun r =>
    if hr:0 < r.val then
      Finset.univ.filter fun j=>z r j=z ⟨r.val-1,by omega⟩ j+1
    else
      Finset.univ.filter fun j=>z b4 j=z k0 j
  have b9:Pairwise fun a b=>Disjoint (E a) (E b):=by
    intro a b hab;rw[disjoint_left];intro j hja hjb
    by_cases ha:0 < a.val <;> by_cases hb:0 < b.val
    . simp only[E,dif_pos ha,dif_pos hb,mem_filter,mem_univ,true_and] at hja hjb;have hne:a.val≠b.val:=fun h=>hab (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      . have h1:=a9 k0 ⟨a.val-1,by omega⟩ (b7 _) j
        have h2:=a9 a ⟨b.val-1,by omega⟩ (by simp[Fin.le_def];omega) j
        have h3:=a9 b b4 (b8 b) j;have h4:=b0 b4 k0 j;omega
      . have h1:=a9 k0 ⟨b.val-1,by omega⟩ (b7 _) j
        have h2:=a9 b ⟨a.val-1,by omega⟩ (by simp[Fin.le_def];omega) j
        have h3:=a9 a b4 (b8 a) j;have h4:=b0 b4 k0 j;omega
    . simp only[E,dif_pos ha,dif_neg hb,mem_filter,mem_univ,true_and] at hja hjb;have h1:=a9 k0 ⟨a.val-1,by omega⟩ (b7 _) j
      have h2:=a9 a b4 (b8 a) j;omega
    . simp only[E,dif_neg ha,dif_pos hb,mem_filter,mem_univ,true_and] at hja hjb;have h1:=a9 k0 ⟨b.val-1,by omega⟩ (b7 _) j
      have h2:=a9 b b4 (b8 b) j;omega
    . exact hab (Fin.ext (by omega))
  have c0:Finset.univ.biUnion E=Finset.univ:=by
    ext j;simp only[mem_biUnion,mem_univ,true_and,iff_true]
    by_cases hconst:z b4 j=z k0 j
    . refine⟨k0,?_⟩
      simp[E,b5,hconst]
    . have c1:z b4 j=z k0 j+1:=by
        have:=a9 k0 b4 (b7 b4) j;have:=b0 b4 k0 j;omega
      have hex:∃ r:ℕ,∃ hr:r < d,z ⟨r,hr⟩ j=z k0 j+1:=⟨d-1,by omega,c1⟩
      let r0:=Nat.find hex;have c2:=Nat.find_spec hex;obtain⟨c3,c4⟩:=c2
      have c5:0 < r0:=by
        by_contra h0;have:r0=0:=by omega
        have heq:(⟨r0,c3⟩:Fin d)=k0:=Fin.ext this;rw[heq] at c4;omega
      have c6:¬ (z ⟨r0-1,by omega⟩ j=z k0 j+1):=by
        intro heq;have:=Nat.find_min hex (show r0-1 < r0 by omega)
        exact this ⟨by omega,heq⟩
      have c7:z ⟨r0-1,by omega⟩ j=z k0 j:=by
        have:=a9 k0 ⟨r0-1,by omega⟩ (b7 _) j
        have:=b0 ⟨r0-1,by omega⟩ k0 j
        omega
      refine⟨⟨r0,c3⟩,?_⟩
      simp only[E,dif_pos c5,mem_filter,mem_univ,true_and];change z ⟨r0,c3⟩ j=z ⟨r0-1,by omega⟩ j+1
      rw[c4,c7]
  have c8:∀ (r:Fin d) (hr:0 < r.val),D23 (v r)-D23 (v ⟨r.val-1,by omega⟩)=(E r).card:=by
    intro r hr;rw[D45 hdn (ht.2.1 _ (a2 _)) (ht.2.1 _ (a2 _)) (hzero _ (a2 _)) (hzero _ (a2 _))]
    have c9:∀ j:Fin d,z r j-z ⟨r.val-1,by omega⟩ j=if j∈E r then 1 else 0:=by
      intro j;simp only[E,dif_pos hr,mem_filter,mem_univ,true_and];have h1:=a9 ⟨r.val-1,by omega⟩ r (by simp[Fin.le_def]) j
      have h2:=b0 r ⟨r.val-1,by omega⟩ j
      split_ifs with heq <;> omega
    calc ∑ j:Fin d,(z r j-z ⟨r.val-1,by omega⟩ j)
        = ∑ j:Fin d,(if j∈E r then (1:ℤ) else 0):=sum_congr rfl fun j _=>c9 j
      _=((E r).card:ℤ):=by rw[<- sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter];simp
  have d0:∀ r:Fin d,0 < r.val->(E r).Nonempty:=by
    intro r hr;have hlt:D23 (v ⟨r.val-1,by omega⟩) < D23 (v r):=a7 _ _ (by simp[Fin.lt_def];omega)
    have d1:=c8 r hr;exact card_pos.mp (by omega)
  have d2:D27 τ=d->∀ w∈D38 n m d τ,D27 (insert w τ)=d/\D30 (insert w τ)=D30 τ:=by
    intro d3 w hw;have hw':=mem_filter.mp hw
    have d4:∀ u∈insert w τ,∀ i:Fin (n+1),d < i.val->u i=0:=by
      intro u hu i hi
      rcases mem_insert.mp hu with rfl | hu
      . exact hw'.2.2.1 i hi
      . exact hzero u hu i hi
    have hle:D27 (insert w τ)<=d:=D31 d4
    have hge:d<=D27 (insert w τ):=by
      obtain⟨u0,hu0,d5⟩:=D29 hm ht
      have d6:u0 ⟨d,Nat.lt_succ_of_le hdn⟩≠0:=by convert d5 using 2;exact Fin.ext d3.symm
      have a5:(⟨d,Nat.lt_succ_of_le hdn⟩:Fin (n+1))∈(Finset.univ:Finset (Fin (n+1))).filter fun i=>∃ u∈insert w τ,u i≠0:=mem_filter.mpr ⟨mem_univ _,u0,mem_insert_of_mem hu0,d6⟩;exact Finset.le_sup (f:=Fin.val) a5
    have d7:D27 (insert w τ)=d:=le_antisymm hle hge;refine⟨d7,?_⟩
    obtain⟨u0,hu0,d5⟩:=D29 hm ht;set idx:Fin (n+1):=⟨d,Nat.lt_succ_of_le hdn⟩
    have d6:u0 idx≠0:=by convert d5 using 2;exact Fin.ext d3.symm
    unfold D30;simp only[d7,d3]
    by_cases hpos:0 < u0 idx
    . have h1:∃ u∈insert w τ,0 < u idx:=⟨u0,mem_insert_of_mem hu0,hpos⟩;have h2:∃ u∈τ,0 < u idx:=⟨u0,hu0,hpos⟩;rw[decide_eq_true h1,decide_eq_true h2]
    . have d8:u0 idx < 0:=lt_of_le_of_ne (not_lt.mp hpos) d6
      have h1:¬ ∃ u∈insert w τ,0 < u idx:=by rintro⟨u,hu,d9⟩;have hsc:=hw'.2.2.2.2.2.1 u hu u0 (mem_insert_of_mem hu0) idx;nlinarith
      have h2:¬ ∃ u∈τ,0 < u idx:=fun ⟨u,hu,hp⟩=>h1 ⟨u,mem_insert_of_mem hu,hp⟩;rw[decide_eq_false h1,decide_eq_false h2]
  rcases D39 hd1 E b9 c0 d0 with ⟨hE0_card,hEr_card⟩ | ⟨hE0_empty,r,hr_pos,hEr_card,hEs_card⟩
  ·
    obtain⟨a,hEa⟩:=Finset.card_eq_one.mp hE0_card
    have e0:∀ k:Fin d,z k a=z k0 a:=by
      intro k;have e1:a∈E k0:=by rw[hEa];exact Finset.mem_singleton_self a
      simp only[E,b5,lt_self_iff_false,↓reduceDIte,mem_filter,mem_univ,true_and] at e1;have h1:=a9 k0 k (b7 k) a;have h2:=a9 k b4 (b8 k) a;omega
    have e2:∀ j:Fin d,j≠a->z b4 j=z k0 j+1:=by
      intro j hja;have e3:j ∉ E k0:=by rw[hEa];exact Finset.notMem_singleton.mpr hja
      simp only[E,b5,lt_self_iff_false,↓reduceDIte,mem_filter,mem_univ,true_and] at e3;have h1:=a9 k0 b4 (b7 b4) j;have h2:=b0 b4 k0 j;omega
    have e4:∀ k:Fin d,D23 (v k)=D23 (v k0)+(k.val:ℤ):=by
      intro k;obtain⟨kv,hkv⟩:=k
      induction kv with
      | zero =>
        have:(⟨0,hkv⟩:Fin d)=k0:=Fin.ext rfl;rw[this];simp
      | succ kv ih =>
        have d1:=c8 ⟨kv+1,hkv⟩ (by simp)
        have hc1:=hEr_card ⟨kv+1,hkv⟩ (by simp)
        have e5:=ih (by omega)
        simp only[hc1,Nat.cast_one] at d1;simp only[Nat.cast_add,Nat.cast_one] at e5 ⊢;have e6:(⟨(⟨kv+1,hkv⟩:Fin d).val-1,by omega⟩:Fin d)=⟨kv,by omega⟩:=by ext;simp
        rw[e6] at d1;omega
    let e7:Fin d->ℤ:=fun j=>if j=a then z b4 j+1 else z b4 j;let e8:Fin d->ℤ:=fun j=>if j=a then z k0 j-1 else z k0 j
    have e9:∀ w∈D38 n m d τ,(∀ j:Fin d,D3 w ⟨j.val,by omega⟩=e7 j) ∨ (∀ j:Fin d,D3 w ⟨j.val,by omega⟩=e8 j):=by
      intro w hw;have hw':=mem_filter.mp hw;have f0:D17 n m (insert w τ):=hw'.2.2.2
      have f1:∀ k:Fin d,D23 w≠D23 (v k):=by
        intro k heq
        have:=D24 f0 (mem_insert_self w τ)
          (mem_insert_of_mem (a2 k)) heq
        exact hw'.2.1 (this ▸ a2 k)
      have f2:D23 (v b4)-D23 w<=d:=by
        rw[D45 hdn hw'.1 (ht.2.1 _ (a2 b4)) hw'.2.2.1 (hzero _ (a2 b4))]
        calc ∑ j:Fin d,(D3 (v b4) ⟨j.val,by omega⟩-D3 w ⟨j.val,by omega⟩)
            <= ∑ _j:Fin d,(1:ℤ):=sum_le_sum fun j _ =>
              f0.2.2.2.2 (v b4) (mem_insert_of_mem (a2 b4)) w (mem_insert_self w τ) _
          _=d:=by simp
      have f3:D23 w-D23 (v k0)<=d:=by
        rw[D45 hdn (ht.2.1 _ (a2 k0)) hw'.1 (hzero _ (a2 k0)) hw'.2.2.1]
        calc ∑ j:Fin d,(D3 w ⟨j.val,by omega⟩-D3 (v k0) ⟨j.val,by omega⟩)
            <= ∑ _j:Fin d,(1:ℤ):=sum_le_sum fun j _ =>
              f0.2.2.2.2 w (mem_insert_self w τ) (v k0) (mem_insert_of_mem (a2 k0)) _
          _=d:=by simp
      have f4:D23 (v b4)=D23 (v k0)+(d-1:ℤ):=by have:=e4 b4;rw[b6] at this;omega
      have f5:D23 w=D23 (v k0)-1\/D23 w=D23 (v b4)+1:=by
        by_contra hneither;have hlo:D23 (v k0)<=D23 w:=by omega
        have hhi:D23 w<=D23 (v b4):=by omega
        have f6:(D23 w-D23 (v k0)).toNat < d:=by omega
        have f7:=e4 ⟨(D23 w-D23 (v k0)).toNat,f6⟩;apply f1 ⟨(D23 w-D23 (v k0)).toNat,f6⟩;dsimp only at f7;omega
      rcases f5 with hlo | hhi
      . right
        have hle:=D25 f0 (mem_insert_self w τ)
          (mem_insert_of_mem (a2 k0)) (by omega)
        have f8 : ∑ j:Fin d,(z k0 j-D3 w ⟨j.val,by omega⟩)=1:=by
          have:=D45 hdn hw'.1 (ht.2.1 _ (a2 k0)) hw'.2.2.1 (hzero _ (a2 k0));change D23 (v k0)-D23 w=∑ j:Fin d,(z k0 j-D3 w ⟨j.val,by omega⟩) at this
          omega
        obtain⟨b,hb⟩:=D46
          (fun j:Fin d=>z k0 j-D3 w ⟨j.val,by omega⟩)
          (fun j=>by have:D3 w ⟨j.val,by omega⟩<=z k0 j:=hle ⟨j.val,by omega⟩;omega) f8
        have hba:b=a:=by
          by_contra hne;have h1:=e2 b hne;have h2:=hb b;simp only[↓reduceIte] at h2
          have h3:z b4 b-D3 w ⟨b.val,by omega⟩<=1:=f0.2.2.2.2 (v b4) (mem_insert_of_mem (a2 b4)) w
              (mem_insert_self w τ) ⟨b.val,by omega⟩
          omega
        subst b;intro j;have hj:=hb j;simp only[e8];split_ifs at hj ⊢ <;> omega
      . left
        have hle:=D25 f0 (mem_insert_of_mem (a2 b4))
          (mem_insert_self w τ) (by omega)
        have f8 : ∑ j:Fin d,(D3 w ⟨j.val,by omega⟩-z b4 j)=1:=by
          have:=D45 hdn (ht.2.1 _ (a2 b4)) hw'.1 (hzero _ (a2 b4)) hw'.2.2.1;change D23 w-D23 (v b4)=∑ j:Fin d,(D3 w ⟨j.val,by omega⟩-z b4 j) at this
          omega
        obtain⟨b,hb⟩:=D46
          (fun j:Fin d=>D3 w ⟨j.val,by omega⟩-z b4 j)
          (fun j=>by have:z b4 j<=D3 w ⟨j.val,by omega⟩:=hle ⟨j.val,by omega⟩;omega) f8
        have hba:b=a:=by
          by_contra hne;have h1:=e2 b hne;have h2:=hb b;simp only[↓reduceIte] at h2
          have h3:D3 w ⟨b.val,by omega⟩-z k0 b<=1:=f0.2.2.2.2 w (mem_insert_self w τ) (v k0)
              (mem_insert_of_mem (a2 k0)) ⟨b.val,by omega⟩
          omega
        subst b;intro j;have hj:=hb j;simp only[e7];split_ifs at hj ⊢ <;> omega
    have f9:∀ j₁ j₂ : Fin d,j₁<=j₂->e7 j₁<=e7 j₂:=by
      intro j₁ j₂ h12;simp only[e7];split_ifs with h1 h2 h2
      . subst j₁;subst j₂;exact le_rfl
      . subst j₁;have c1:=e2 j₂ h2;have g0:z k0 a<=z k0 j₂:=b1 k0 a j₂ h12;have hca:=e0 b4;omega
      . subst j₂;have g1:=b1 b4 j₁ a h12;omega
      . exact b1 b4 j₁ j₂ h12
    have g2:∀ j:Fin d,0<=e7 j:=by intro j;simp only[e7];have:=b2 b4 j;split_ifs <;> omega
    have g3:∀ j:Fin d,e8 j<=m:=by intro j;simp only[e8];have:=b3 k0 j;split_ifs <;> omega
    have g4:∀ j₁ j₂ : Fin d,j₁<=j₂->e8 j₁<=e8 j₂:=by
      intro j₁ j₂ h12;simp only[e8];split_ifs with h1 h2 h2
      . subst j₁;subst j₂;exact le_rfl
      . subst j₁;have g1:=b1 k0 a j₂ h12;omega
      . subst j₂;have c1:=e2 j₁ h1;have g5:=b1 b4 j₁ a h12;have hca:=e0 b4;omega
      . exact b1 k0 j₁ j₂ h12
    have g6:z k0 a < m->∀ j:Fin d,e7 j<=m:=by
      intro hlt j;simp only[e7];have hle:=b3 b4 j;split_ifs with hja
      . subst j;rw[e0 b4];omega
      . exact hle
    have g7:0 < z k0 a->∀ j:Fin d,0<=e8 j:=by
      intro hpos j;simp only[e8];have h0:=b2 k0 j;split_ifs with hja
      . subst j;omega
      . exact h0
    have g8:∀ (hzm:∀ j:Fin d,e7 j<=m) (b:Bool),D34 (n:=n) (m:=m) e7 (D40 τ b)∈D38 n m d τ:=by
      intro hzm b;set w:=D34 (n:=n) (m:=m) e7 (D40 τ b);have hw:=D37 hdn e7 (D40 τ b) (D41 τ b) g2 f9 hzm;have hsc:=D42 ht e7 b g2 f9 hzm
      have g9:w ∉ τ:=by
        intro a5;obtain⟨k,hk⟩:=a4 w a5
        have h1:z k a=e7 a:=by
          change D3 (v k) ⟨a.val,by omega⟩=e7 a
          rw[hk];exact hw.2.2.1 a
        simp only[e7,↓reduceIte] at h1;have h2:=e0 k;have h3:=e0 b4;omega
      have f0:D17 n m (insert w τ):=by
        refine D44 hdn ht hzero hw.1 hw.2.1 hsc ?_ ?_ ?_
        . intro u hu;obtain⟨k,rfl⟩:=a4 u hu;right;intro j;rw[hw.2.2.1 j];change z k j<=e7 j;simp only[e7];have:=a9 k b4 (b8 k) j;split_ifs <;> omega
        . intro u hu j;obtain⟨k,rfl⟩:=a4 u hu;rw[hw.2.2.1 j];change e7 j-z k j<=1;simp only[e7];have h1:=b0 b4 k j;have h2:=e0 k;have h3:=e0 b4;split_ifs with hja
          . subst j;omega
          . exact h1
        . intro u hu j;obtain⟨k,rfl⟩:=a4 u hu;rw[hw.2.2.1 j];change z k j-e7 j<=1;simp only[e7];have:=a9 k b4 (b8 k) j;split_ifs <;> omega
      exact mem_filter.mpr ⟨hw.1,g9,hw.2.1,f0⟩
    have h5:∀ (hz0:∀ j:Fin d,0<=e8 j) (b:Bool),D34 (n:=n) (m:=m) e8 (D40 τ b)∈D38 n m d τ:=by
      intro hz0 b;set w:=D34 (n:=n) (m:=m) e8 (D40 τ b);have hw:=D37 hdn e8 (D40 τ b) (D41 τ b) hz0 g4 g3;have hsc:=D42 ht e8 b hz0 g4 g3
      have g9:w ∉ τ:=by
        intro a5;obtain⟨k,hk⟩:=a4 w a5
        have h1:z k a=e8 a:=by
          change D3 (v k) ⟨a.val,by omega⟩=e8 a
          rw[hk];exact hw.2.2.1 a
        simp only[e8,↓reduceIte] at h1;have h2:=e0 k;omega
      have f0:D17 n m (insert w τ):=by
        refine D44 hdn ht hzero hw.1 hw.2.1 hsc ?_ ?_ ?_
        . intro u hu;obtain⟨k,rfl⟩:=a4 u hu;left;intro j;rw[hw.2.2.1 j];change e8 j<=z k j;simp only[e8];have:=a9 k0 k (b7 k) j;split_ifs <;> omega
        . intro u hu j;obtain⟨k,rfl⟩:=a4 u hu;rw[hw.2.2.1 j];change e8 j-z k j<=1;simp only[e8];have:=a9 k0 k (b7 k) j;split_ifs <;> omega
        . intro u hu j;obtain⟨k,rfl⟩:=a4 u hu;rw[hw.2.2.1 j];change z k j-e8 j<=1;simp only[e8];have h1:=b0 k k0 j;have h2:=e0 k;split_ifs with hja
          . subst j;omega
          . exact h1
      exact mem_filter.mpr ⟨hw.1,g9,hw.2.1,f0⟩
    have h6:∀ w∈D38 n m d τ,(∀ j:Fin d,D3 w ⟨j.val,by omega⟩=e7 j) →
        ∀ i:Fin (n+1),i≠⟨a.val,by omega⟩->w i≠0->∃ u∈τ,u i≠0:=by
      intro w hw hcs i hia hwi;have hw':=mem_filter.mp hw;have h7:i.val<=d:=by by_contra hgt;exact hwi (hw'.2.2.1 i (by omega))
      refine⟨v b4,a2 b4,?_⟩
      intro h8;have h9 : |v b4 i|=0:=by simp[h8]
      have i0:0 < |w i|:=abs_pos.mpr hwi;rw[D9 w i] at i0;rw[D9 (v b4) i] at h9
      by_cases hilt:i.val < d
      . have i1:(⟨i.val,hilt⟩:Fin d)≠a:=fun h=>hia (Fin.ext (congrArg Fin.val h:i.val=a.val))
        have hci:D3 w i=D3 (v b4) i:=by have:=hcs ⟨i.val,hilt⟩;simp only[e7,if_neg i1] at this;exact this
        by_cases hi0:0 < i.val
        . rw[dif_pos hi0] at i0 h9;have e5:=hcs ⟨i.val-1,by omega⟩
          simp only[e7] at e5;have i2:D3 (v b4) ⟨i.val-1,by omega⟩=z b4 ⟨i.val-1,by omega⟩:=rfl
          split_ifs at e5 <;> omega
        . rw[dif_neg hi0] at i0 h9;omega
      . have hid:i.val=d:=by omega
        have hci:D3 w i=D3 (v b4) i:=by rw[D8 hw'.1 hw'.2.2.1 (by omega),D8 (ht.2.1 _ (a2 b4)) (hzero _ (a2 b4)) (by omega)]
        have hi0:0 < i.val:=by omega
        rw[dif_pos hi0] at i0 h9;have e5:=hcs ⟨d-1,by omega⟩
        simp only[e7] at e5;have c7:(⟨i.val-1,by omega⟩:Fin (n+1))=⟨d-1,by omega⟩:=by ext;simp;omega
        rw[c7] at i0 h9;have i2:D3 (v b4) ⟨d-1,by omega⟩=z b4 ⟨d-1,by omega⟩:=rfl
        split_ifs at e5 <;> omega
    have i3:∀ w∈D38 n m d τ,(∀ j:Fin d,D3 w ⟨j.val,by omega⟩=e8 j) →
        ∀ i:Fin (n+1),i≠⟨a.val+1,by omega⟩->w i≠0->∃ u∈τ,u i≠0:=by
      intro w hw hcs i hia hwi;have hw':=mem_filter.mp hw;have h7:i.val<=d:=by by_contra hgt;exact hwi (hw'.2.2.1 i (by omega))
      refine⟨v k0,a2 k0,?_⟩
      intro h8;have i4 : |v k0 i|=0:=by simp[h8]
      have i0:0 < |w i|:=abs_pos.mpr hwi;rw[D9 w i] at i0;rw[D9 (v k0) i] at i4
      by_cases hilt:i.val < d
      . have hci:D3 w i<=D3 (v k0) i:=by
          have:=hcs ⟨i.val,hilt⟩;simp only[e8] at this;have i5:D3 w i=D3 w ⟨i.val,by omega⟩:=rfl
          have i6:D3 (v k0) i=z k0 ⟨i.val,hilt⟩:=rfl;split_ifs at this <;> omega
        by_cases hi0:0 < i.val
        . rw[dif_pos hi0] at i0 i4;have i7:i.val≠a.val+1:=fun he=>hia (Fin.ext he)
          have i1:(⟨i.val-1,by omega⟩:Fin d)≠a:=fun h =>
            i7 (by have:i.val-1=a.val:=congrArg Fin.val h;omega)
          have e5:=hcs ⟨i.val-1,by omega⟩
          simp only[e8,if_neg i1] at e5;have i8:D3 (v k0) ⟨i.val-1,by omega⟩=z k0 ⟨i.val-1,by omega⟩:=rfl
          omega
        . rw[dif_neg hi0] at i0 i4;omega
      . have hid:i.val=d:=by omega
        have hci:D3 w i=D3 (v k0) i:=by rw[D8 hw'.1 hw'.2.2.1 (by omega),D8 (ht.2.1 _ (a2 k0)) (hzero _ (a2 k0)) (by omega)]
        have hi0:0 < i.val:=by omega
        rw[dif_pos hi0] at i0 i4;have c7:(⟨i.val-1,by omega⟩:Fin (n+1))=⟨d-1,by omega⟩:=by ext;simp;omega
        rw[c7] at i0 i4;have i7:i.val≠a.val+1:=fun he=>hia (Fin.ext he)
        have i1:(⟨d-1,by omega⟩:Fin d)≠a:=fun h =>
          i7 (by have:d-1=a.val:=congrArg Fin.val h;omega)
        have e5:=hcs ⟨d-1,by omega⟩
        simp only[e8,if_neg i1] at e5;have i8:D3 (v k0) ⟨d-1,by omega⟩=z k0 ⟨d-1,by omega⟩:=rfl
        omega
    by_cases hzm_eq:z k0 a=m
    ·
      have i9:a=b4:=by by_contra hne;have h1:=e2 b4 (Ne.symm hne);have h2:=b1 k0 a b4 (b8 a);have h3:=b3 b4 b4;omega
      have j0:∀ u∈τ,u ⟨d,Nat.lt_succ_of_le hdn⟩=0:=by
        intro u hu;obtain⟨k,rfl⟩:=a4 u hu
        have j1 : |v k ⟨d,Nat.lt_succ_of_le hdn⟩|=0:=by
          rw[D9,dif_pos (by simp;omega)]
          have h1:=D8 (ht.2.1 _ (a2 k)) (hzero _ (a2 k))
            (j:=⟨d,Nat.lt_succ_of_le hdn⟩) le_rfl
          have h2:D3 (v k) ⟨d-1,by omega⟩=z k b4:=rfl
          have h3:=e0 k;rw[i9] at h3 hzm_eq;have j2:(⟨(⟨d,Nat.lt_succ_of_le hdn⟩:Fin (n+1)).val-1,by omega⟩:Fin (n+1))=⟨d-1,by omega⟩:=by ext;rfl
          rw[h1,j2,h2];omega
        exact abs_eq_zero.mp j1
      have j3:D27 τ < d:=by
        have hle:=D31 hzero;by_contra hge;have j4:D27 τ=d:=by omega
        obtain⟨u,hu,j5⟩:=D29 hm ht
        have j6:u ⟨d,Nat.lt_succ_of_le hdn⟩≠0:=by convert j5 using 2;exact Fin.ext j4.symm
        exact j6 (j0 u hu)
      have j7:∀ j:Fin d,0<=e8 j:=g7 (by omega)
      set w1:=D34 (n:=n) (m:=m) e8 (D40 τ true);set w2:=D34 (n:=n) (m:=m) e8 (D40 τ false);have j8:w1∈D38 n m d τ:=h5 j7 true;have j9:w2∈D38 n m d τ:=h5 j7 false
      have k1:w1 ⟨d,Nat.lt_succ_of_le hdn⟩=1:=by
        have hs:D40 τ true ⟨d,Nat.lt_succ_of_le hdn⟩=1:=by
          unfold D40
          have h1:¬ ∃ u∈τ,0 < u ⟨d,Nat.lt_succ_of_le hdn⟩:=by rintro⟨u,hu,hp⟩;exact ne_of_gt hp (j0 u hu)
          have h2:¬ ∃ u∈τ,u ⟨d,Nat.lt_succ_of_le hdn⟩ < 0:=by rintro⟨u,hu,hn⟩;exact ne_of_lt hn (j0 u hu)
          simp[h1,h2]
        have k2:(⟨d-1,by omega⟩:Fin d)=a:=i9.symm
        have k3:0 < d:=by omega
        simp only[w1,D34,hs,one_mul,D33,lt_self_iff_false,↓reduceDIte,↓reduceIte,dif_pos k3,k2,e8];omega
      have k4:w2 ⟨d,Nat.lt_succ_of_le hdn⟩=-1:=by
        have hs:D40 τ false ⟨d,Nat.lt_succ_of_le hdn⟩=-1:=by
          unfold D40
          have h1:¬ ∃ u∈τ,0 < u ⟨d,Nat.lt_succ_of_le hdn⟩:=by rintro⟨u,hu,hp⟩;exact ne_of_gt hp (j0 u hu)
          have h2:¬ ∃ u∈τ,u ⟨d,Nat.lt_succ_of_le hdn⟩ < 0:=by rintro⟨u,hu,hn⟩;exact ne_of_lt hn (j0 u hu)
          simp[h1,h2]
        have k2:(⟨d-1,by omega⟩:Fin d)=a:=i9.symm
        have k3:0 < d:=by omega
        simp only[w2,D34,hs,D33,lt_self_iff_false,↓reduceDIte,↓reduceIte,dif_pos k3,k2,e8];omega
      have k5:w1≠w2:=fun h=>by have:=congrFun h ⟨d,Nat.lt_succ_of_le hdn⟩;omega
      have k6:D38 n m d τ={w1,w2}:=by
        ext w;constructor
        . intro hw
          rcases e9 w hw with hcs | hcs
          . exfalso;have hw':=mem_filter.mp hw
            have hle:D3 w ⟨a.val,by omega⟩<=m:=by rw[<- D7 hw'.1];exact D6 w (Fin.le_last _)
            have heq:=hcs a;simp only[e7,↓reduceIte,e0 b4] at heq;omega
          . have hw':=mem_filter.mp hw
            have heq:=D43 hdn ht hw'.1 hw'.2.2.1
              (fun u hu=>hw'.2.2.2.2.2.1 w (mem_insert_self w τ) u (mem_insert_of_mem hu))
              e8 hcs ⟨a.val+1,by omega⟩ (i3 w hw hcs)
            cases hb:decide (0<=w ⟨a.val+1,by omega⟩)
            . rw[hb] at heq;rw[mem_insert,mem_singleton];right;exact heq
            . rw[hb] at heq;rw[mem_insert,mem_singleton];left;exact heq
        . intro hw;rcases mem_insert.mp hw with rfl | hw
          . exact j8
          . rw[mem_singleton.mp hw];exact j9
      have k7:∀ w∈({w1,w2}:Finset _),w ⟨d,Nat.lt_succ_of_le hdn⟩≠0 →
          D27 (insert w τ)=d:=by
        intro w hw hne;have hw':=mem_filter.mp (k6 ▸ hw);apply le_antisymm
        . refine D31 fun u hu i hi=>?_
          rcases mem_insert.mp hu with rfl | hu
          . exact hw'.2.2.1 i hi
          . exact hzero u hu i hi
        . have a5:(⟨d,Nat.lt_succ_of_le hdn⟩:Fin (n+1))∈(Finset.univ:Finset (Fin (n+1))).filter fun i=>∃ u∈insert w τ,u i≠0:=mem_filter.mpr ⟨mem_univ _,w,mem_insert_self w τ,hne⟩;exact Finset.le_sup (f:=Fin.val) a5
      have k8:D27 (insert w1 τ)=d:=k7 w1 (mem_insert_self _ _) (by omega)
      have k9:D27 (insert w2 τ)=d:=k7 w2 (mem_insert_of_mem (Finset.mem_singleton_self _)) (by omega)
      have l0:D30 (insert w1 τ)=true:=by unfold D30;simp only[k8];exact decide_eq_true ⟨w1,mem_insert_self _ _,by omega⟩
      have l1:D30 (insert w2 τ)=false:=by
        unfold D30;simp only[k9];refine decide_eq_false ?_
        rintro⟨u,hu,hp⟩
        rcases mem_insert.mp hu with rfl | hu
        . omega
        . exact ne_of_gt hp (j0 u hu)
      refine⟨by rw[k6,card_pair k5],fun h=>absurd h (ne_of_lt j3),fun _=>⟨w1,w2,k6,k5,k8,l0,k9,l1⟩⟩
    ·
      have l2:z k0 a < m:=by have:=b3 k0 a;omega
      have l3:D27 τ=d:=by
        apply le_antisymm (D31 hzero)
        have l4 : |v k0 ⟨d,Nat.lt_succ_of_le hdn⟩| > 0:=by
          rw[D9,dif_pos (by simp;omega)]
          have h1:=D8 (ht.2.1 _ (a2 k0)) (hzero _ (a2 k0))
            (j:=⟨d,Nat.lt_succ_of_le hdn⟩) le_rfl
          have j2:(⟨(⟨d,Nat.lt_succ_of_le hdn⟩:Fin (n+1)).val-1,by omega⟩:Fin (n+1))=⟨d-1,by omega⟩:=by ext;rfl
          rw[h1,j2];change (m:ℤ)-z k0 b4 > 0
          by_cases hak:a=b4
          . rw[<- hak];exact Int.sub_pos.mpr l2
          . have c1:=e2 b4 (Ne.symm hak);have hle:=b3 b4 b4;have:z k0 b4 < m:=by omega
            exact Int.sub_pos.mpr this
        have hne:v k0 ⟨d,Nat.lt_succ_of_le hdn⟩≠0:=abs_pos.mp l4;have a5:(⟨d,Nat.lt_succ_of_le hdn⟩:Fin (n+1))∈(Finset.univ:Finset (Fin (n+1))).filter fun i=>∃ u∈τ,u i≠0:=mem_filter.mpr ⟨mem_univ _,v k0,a2 k0,hne⟩;exact Finset.le_sup (f:=Fin.val) a5
      have l5:∀ j:Fin d,e7 j<=m:=g6 l2
      by_cases hza0:z k0 a=0
      ·
        have ha0:a=k0:=by by_contra hne;have h1:=e2 k0 (Ne.symm hne);have h2:=b1 b4 k0 a (b7 a);have h3:=b2 k0 k0;have h4:=e0 b4;omega
        have l6:∀ u∈τ,u 0=0:=by intro u hu;obtain⟨k,rfl⟩:=a4 u hu;have h1:=e0 k;have:D3 (v k) 0=z k k0:=rfl;rw[ha0] at h1 hza0;rw[D10] at this;exact abs_eq_zero.mp (by omega)
        set w1:=D34 (n:=n) (m:=m) e7 (D40 τ true);set w2:=D34 (n:=n) (m:=m) e7 (D40 τ false);have j8:w1∈D38 n m d τ:=g8 l5 true;have j9:w2∈D38 n m d τ:=g8 l5 false
        have l7:w1 0=1:=by
          have hs:D40 τ true 0=1:=by
            unfold D40;have h1:¬ ∃ u∈τ,0 < u 0:=by rintro⟨u,hu,hp⟩;exact ne_of_gt hp (l6 u hu)
            have h2:¬ ∃ u∈τ,u 0 < 0:=by rintro⟨u,hu,hn⟩;exact ne_of_lt hn (l6 u hu)
            simp[h1,h2]
          have h0a:(⟨0,by omega⟩:Fin d)=a:=ha0.symm
          have k3:0 < d:=by omega
          simp only[w1,D34,hs,one_mul,D33,Fin.val_zero,dif_pos k3,lt_self_iff_false,↓reduceDIte,sub_zero,h0a,e7,↓reduceIte,e0 b4,hza0,zero_add]
        have l8:w2 0=-1:=by
          have hs:D40 τ false 0=-1:=by
            unfold D40;have h1:¬ ∃ u∈τ,0 < u 0:=by rintro⟨u,hu,hp⟩;exact ne_of_gt hp (l6 u hu)
            have h2:¬ ∃ u∈τ,u 0 < 0:=by rintro⟨u,hu,hn⟩;exact ne_of_lt hn (l6 u hu)
            simp[h1,h2]
          have h0a:(⟨0,by omega⟩:Fin d)=a:=ha0.symm
          have k3:0 < d:=by omega
          simp only[w2,D34,hs,D33,Fin.val_zero,dif_pos k3,lt_self_iff_false,↓reduceDIte,sub_zero,h0a,e7,↓reduceIte,e0 b4,hza0,zero_add,mul_one]
        have k5:w1≠w2:=fun h=>by have:=congrFun h 0;omega
        have k6:D38 n m d τ={w1,w2}:=by
          ext w;constructor
          . intro hw
            rcases e9 w hw with hcs | hcs
            . have hw':=mem_filter.mp hw
              have heq:=D43 hdn ht hw'.1 hw'.2.2.1
                (fun u hu=>hw'.2.2.2.2.2.1 w (mem_insert_self w τ) u (mem_insert_of_mem hu))
                e7 hcs ⟨a.val,by omega⟩ (h6 w hw hcs)
              cases hb:decide (0<=w ⟨a.val,by omega⟩)
              . rw[hb] at heq;rw[mem_insert,mem_singleton];right;exact heq
              . rw[hb] at heq;rw[mem_insert,mem_singleton];left;exact heq
            . exfalso;have h0:=D5 w ⟨a.val,by omega⟩
              have heq:=hcs a;simp only[e8,↓reduceIte] at heq;omega
          . intro hw;rcases mem_insert.mp hw with rfl | hw
            . exact j8
            . rw[mem_singleton.mp hw];exact j9
        exact⟨by rw[k6,card_pair k5],d2,fun h=>absurd l3 (ne_of_lt h)⟩
      ·
        have l9:0 < z k0 a:=by have:=b2 k0 a;omega
        have j7:∀ j:Fin d,0<=e8 j:=g7 l9;set w1:=D34 (n:=n) (m:=m) e7 (D40 τ true);set w2:=D34 (n:=n) (m:=m) e8 (D40 τ true);have j8:w1∈D38 n m d τ:=g8 l5 true;have j9:w2∈D38 n m d τ:=h5 j7 true
        have k5:w1≠w2:=by
          intro h;have m0:=(D37 hdn e7 (D40 τ true) (D41 τ true) g2 f9 l5).2.2.1 a;have m1:=(D37 hdn e8 (D40 τ true) (D41 τ true) j7 g4 g3).2.2.1 a;change D3 w1 ⟨a.val,by omega⟩=e7 a at m0
          change D3 w2 ⟨a.val,by omega⟩=e8 a at m1
          rw[h] at m0;simp only[e7,e8,↓reduceIte,e0 b4] at m0 m1;omega
        have m2:∃ u∈τ,u ⟨a.val,by omega⟩≠0:=by
          refine⟨v k0,a2 k0,?_⟩
          intro h0;have j1 : |v k0 ⟨a.val,by omega⟩|=0:=by simp[h0]
          rw[D9] at j1
          by_cases ha0:0 < a.val
          . rw[dif_pos ha0] at j1;have c1:=e2 ⟨a.val-1,by omega⟩ (fun h=>by have:a.val-1=a.val:=congrArg Fin.val h;omega)
            have g1:=b1 b4 ⟨a.val-1,by omega⟩ a (by simp[Fin.le_def])
            have hca:=e0 b4;have j2:(⟨(⟨a.val,by omega⟩:Fin (n+1)).val-1,by omega⟩:Fin (n+1))=⟨a.val-1,by omega⟩:=by ext;rfl
            rw[j2] at j1;change z k0 a-z k0 ⟨a.val-1,by omega⟩=0 at j1
            omega
          . rw[dif_neg ha0,sub_zero] at j1;change z k0 a=0 at j1;omega
        have m3:∃ u∈τ,u ⟨a.val+1,by omega⟩≠0:=by
          refine⟨v b4,a2 b4,?_⟩
          intro h0;have j1 : |v b4 ⟨a.val+1,by omega⟩|=0:=by simp[h0]
          rw[D9,dif_pos (by simp)] at j1
          have j2:(⟨(⟨a.val+1,by omega⟩:Fin (n+1)).val-1,by omega⟩:Fin (n+1))=⟨a.val,by omega⟩:=by ext;simp
          rw[j2] at j1
          by_cases ha1:a.val+1 < d
          . have c1:=e2 ⟨a.val+1,ha1⟩ (fun h=>by have:a.val+1=a.val:=congrArg Fin.val h;omega)
            have g1:=b1 k0 a ⟨a.val+1,ha1⟩ (by simp[Fin.le_def])
            have hca:=e0 b4;change z b4 ⟨a.val+1,ha1⟩-z b4 a=0 at j1;omega
          . have hid:a.val+1=d:=by omega
            have h1:=D8 (ht.2.1 _ (a2 b4)) (hzero _ (a2 b4))
              (j:=⟨a.val+1,by omega⟩) (by simp;omega)
            have hca:=e0 b4;rw[h1] at j1;change (m:ℤ)-z b4 a=0 at j1;omega
        have m4:∀ (i:Fin (n+1)) (b:Bool),(∃ u∈τ,u i≠0) →
            D40 τ b i=D40 τ true i:=by
          intro i b ⟨u,hu,j5⟩;unfold D40
          rcases lt_or_gt_of_ne j5 with hlt | hgt
          . have h2:∃ u∈τ,u i < 0:=⟨u,hu,hlt⟩;split_ifs <;> rfl
          . have h1:∃ u∈τ,0 < u i:=⟨u,hu,hgt⟩;simp[h1]
        have k6:D38 n m d τ={w1,w2}:=by
          ext w;constructor
          . intro hw;have hw':=mem_filter.mp hw
            rcases e9 w hw with hcs | hcs
            . have heq:=D43 hdn ht hw'.1 hw'.2.2.1
                (fun u hu=>hw'.2.2.2.2.2.1 w (mem_insert_self w τ) u (mem_insert_of_mem hu))
                e7 hcs ⟨a.val,by omega⟩ (h6 w hw hcs)
              rw[mem_insert,mem_singleton];left;rw[heq];ext i
              by_cases hwi:w i=0
              . have hm0:D33 (n:=n) (m:=m) e7 i=0:=by
                  have h1:=D36 (n:=n) (m:=m) e7 (D40 τ (decide (0<=w ⟨a.val,by omega⟩)))
                    (D41 τ _) g2 f9 l5 i
                  rw[<- heq,hwi,abs_zero] at h1;exact h1.symm
                simp[w1,D34,hm0]
              . have m5:∃ u∈τ,u i≠0:=by
                  by_cases hia:i=⟨a.val,by omega⟩
                  . subst hia;exact m2
                  . exact h6 w hw hcs i hia hwi
                simp[w1,D34,m4 i _ m5]
            . have heq:=D43 hdn ht hw'.1 hw'.2.2.1
                (fun u hu=>hw'.2.2.2.2.2.1 w (mem_insert_self w τ) u (mem_insert_of_mem hu))
                e8 hcs ⟨a.val+1,by omega⟩ (i3 w hw hcs)
              rw[mem_insert,mem_singleton];right;rw[heq];ext i
              by_cases hwi:w i=0
              . have hm0:D33 (n:=n) (m:=m) e8 i=0:=by
                  have h1:=D36 (n:=n) (m:=m) e8 (D40 τ (decide (0<=w ⟨a.val+1,by omega⟩)))
                    (D41 τ _) j7 g4 g3 i
                  rw[<- heq,hwi,abs_zero] at h1;exact h1.symm
                simp[w2,D34,hm0]
              . have m5:∃ u∈τ,u i≠0:=by
                  by_cases hia:i=⟨a.val+1,by omega⟩
                  . subst hia;exact m3
                  . exact i3 w hw hcs i hia hwi
                simp[w2,D34,m4 i _ m5]
          . intro hw;rcases mem_insert.mp hw with rfl | hw
            . exact j8
            . rw[mem_singleton.mp hw];exact j9
        exact⟨by rw[k6,card_pair k5],d2,fun h=>absurd l3 (ne_of_lt h)⟩
  ·
    obtain⟨a0_,b0_,m6,m7⟩:=Finset.card_eq_two.mp hEr_card;have m8:a0_ < b0_\/b0_ < a0_:=lt_or_gt_of_ne m6
    obtain⟨a,b,hab,hEr_eq⟩:∃ a b:Fin d,a < b/\E r={a,b}:=by
      rcases m8 with h | h
      . exact⟨a0_,b0_,h,m7⟩
      . exact⟨b0_,a0_,h,by rw[m7,Finset.pair_comm]⟩
    have m9:∀ j:Fin d,z b4 j=z k0 j+1:=by
      intro j;have e3:j ∉ E k0:=by rw[hE0_empty];exact Finset.notMem_empty j
      simp only[E,b5,lt_self_iff_false,↓reduceDIte,mem_filter,mem_univ,true_and] at e3;have:=a9 k0 b4 (b7 b4) j;have:=b0 b4 k0 j;omega
    have l3:D27 τ=d:=by
      apply le_antisymm (D31 hzero)
      have n0:z k0 b4 < m:=by have h1:=m9 b4;have h2:=b3 b4 b4;omega
      have l4 : |v k0 ⟨d,Nat.lt_succ_of_le hdn⟩| > 0:=by
        rw[D9,dif_pos (by simp;omega)]
        have h1:=D8 (ht.2.1 _ (a2 k0)) (hzero _ (a2 k0))
          (j:=⟨d,Nat.lt_succ_of_le hdn⟩) le_rfl
        have j2:(⟨(⟨d,Nat.lt_succ_of_le hdn⟩:Fin (n+1)).val-1,by omega⟩:Fin (n+1))=⟨d-1,by omega⟩:=by ext;rfl
        rw[h1,j2];change (m:ℤ)-z k0 b4 > 0;exact Int.sub_pos.mpr n0
      have a5:(⟨d,Nat.lt_succ_of_le hdn⟩:Fin (n+1))∈(Finset.univ:Finset (Fin (n+1))).filter fun i=>∃ u∈τ,u i≠0:=mem_filter.mpr ⟨mem_univ _,v k0,a2 k0,abs_pos.mp l4⟩;exact Finset.le_sup (f:=Fin.val) a5
    let n1:Fin d:=⟨r.val-1,by omega⟩
    have n2:n1.val=r.val-1:=rfl;have n3:n1 < r:=by simp only[Fin.lt_def,n2];omega
    have n4:∀ k:Fin d,D23 (v k)=D23 (v k0)+(k.val:ℤ)+if r.val<=k.val then 1 else 0:=by
      intro k;obtain⟨kv,hkv⟩:=k
      induction kv with
      | zero =>
        have n5:¬ (r.val<=0):=by omega
        have n6:(⟨0,hkv⟩:Fin d)=k0:=Fin.ext rfl;rw[n6];simp[b5,n5]
      | succ kv ih =>
        have d1:=c8 ⟨kv+1,hkv⟩ (by simp)
        have e6:(⟨(⟨kv+1,hkv⟩:Fin d).val-1,by omega⟩:Fin d)=⟨kv,by omega⟩:=by ext;simp
        rw[e6] at d1;have e5:=ih (by omega)
        dsimp only at d1 e5 ⊢
        by_cases hkr:kv+1=r.val
        . have heq:(⟨kv+1,hkv⟩:Fin d)=r:=Fin.ext hkr;have n7:(E ⟨kv+1,hkv⟩).card=2:=by rw[heq];exact hEr_card
          rw[n7] at d1;have h1:r.val<=kv+1:=by omega
          have h2:¬ (r.val<=kv):=by omega
          simp only[h1,h2,↓reduceIte,Nat.cast_add,Nat.cast_one] at e5 ⊢;omega
        . have hne:(⟨kv+1,hkv⟩:Fin d)≠r:=fun h=>hkr (congrArg Fin.val h);rw[hEs_card ⟨kv+1,hkv⟩ (by simp) hne] at d1
          split_ifs at e5 ⊢ <;> omega
    let zA:Fin d->ℤ:=fun j=>if j=a then z n1 j+1 else z n1 j;let zB:Fin d->ℤ:=fun j=>if j=b then z n1 j+1 else z n1 j
    have n8:∀ j:Fin d,z r j=if j=a\/j=b then z n1 j+1 else z n1 j:=by
      intro j;have h1:=a9 n1 r (le_of_lt n3) j;have h2:=b0 r n1 j;have a5:j∈E r↔j=a\/j=b:=by rw[hEr_eq];simp
      simp only[E,dif_pos hr_pos,mem_filter,mem_univ,true_and] at a5;have n9:z r j=z n1 j+1↔j=a\/j=b:=a5;split_ifs with h
      . exact n9.mpr h
      . by_contra hne;exact h (n9.mp (by omega))
    have e9:∀ w∈D38 n m d τ,(∀ j:Fin d,D3 w ⟨j.val,by omega⟩=zA j) ∨ (∀ j:Fin d,D3 w ⟨j.val,by omega⟩=zB j):=by
      intro w hw;have hw':=mem_filter.mp hw;have f0:D17 n m (insert w τ):=hw'.2.2.2
      have f1:∀ k:Fin d,D23 w≠D23 (v k):=by intro k heq;exact hw'.2.1 ((D24 f0 (mem_insert_self w τ) (mem_insert_of_mem (a2 k)) heq) ▸ a2 k)
      have f4:D23 (v b4)=D23 (v k0)+d:=by
        have:=n4 b4;rw[b6] at this;have o0:r.val<=d-1:=by omega
        simp only[o0,↓reduceIte] at this;omega
      have o1:D23 (v k0)<=D23 w:=by
        have o2:D23 (v b4)-D23 w<=d:=by
          rw[D45 hdn hw'.1 (ht.2.1 _ (a2 b4)) hw'.2.2.1 (hzero _ (a2 b4))]
          calc ∑ j:Fin d,(D3 (v b4) ⟨j.val,by omega⟩-D3 w ⟨j.val,by omega⟩)
              <= ∑ _j:Fin d,(1:ℤ):=sum_le_sum fun j _ =>
                f0.2.2.2.2 (v b4) (mem_insert_of_mem (a2 b4)) w (mem_insert_self w τ) _
            _=d:=by simp
        omega
      have o3:D23 w<=D23 (v b4):=by
        have o2:D23 w-D23 (v k0)<=d:=by
          rw[D45 hdn (ht.2.1 _ (a2 k0)) hw'.1 (hzero _ (a2 k0)) hw'.2.2.1]
          calc ∑ j:Fin d,(D3 w ⟨j.val,by omega⟩-D3 (v k0) ⟨j.val,by omega⟩)
              <= ∑ _j:Fin d,(1:ℤ):=sum_le_sum fun j _ =>
                f0.2.2.2.2 w (mem_insert_self w τ) (v k0) (mem_insert_of_mem (a2 k0)) _
            _=d:=by simp
        omega
      have o4:D23 w=D23 (v n1)+1:=by
        have o5:D23 (v n1)=D23 (v k0)+(r.val-1:ℤ):=by
          have:=n4 n1;rw[n2] at this;have n5:¬ (r.val<=r.val-1):=by omega
          simp only[n5,↓reduceIte] at this;omega
        by_contra hne;let off:=(D23 w-D23 (v k0)).toNat
        by_cases hlt:off < r.val
        . have hk:=n4 ⟨off,by omega⟩
          dsimp only at hk;have n5:¬ (r.val<=off):=by omega
          simp only[n5,↓reduceIte] at hk;exact f1 ⟨off,by omega⟩ (by omega)
        . have hgt:r.val < off:=by omega
          have hk:=n4 ⟨off-1,by omega⟩
          dsimp only at hk;have hle:r.val<=off-1:=by omega
          simp only[hle,↓reduceIte] at hk;exact f1 ⟨off-1,by omega⟩ (by omega)
      have o6:=D25 f0 (mem_insert_of_mem (a2 n1))
        (mem_insert_self w τ) (by omega)
      have hWr:D23 (v r)=D23 (v n1)+2:=by have:=c8 r hr_pos;rw[hEr_card] at this;change D23 (v r)-D23 (v n1)=(2:ℤ) at this;omega
      have o7:=D25 f0 (mem_insert_self w τ)
        (mem_insert_of_mem (a2 r)) (by omega)
      have f8 : ∑ j:Fin d,(D3 w ⟨j.val,by omega⟩-z n1 j)=1:=by
        have:=D45 hdn (ht.2.1 _ (a2 n1)) hw'.1 (hzero _ (a2 n1)) hw'.2.2.1;change D23 w-D23 (v n1)=∑ j:Fin d,(D3 w ⟨j.val,by omega⟩-z n1 j) at this
        omega
      obtain⟨c,hc⟩:=D46
        (fun j:Fin d=>D3 w ⟨j.val,by omega⟩-z n1 j)
        (fun j=>by have:z n1 j<=D3 w ⟨j.val,by omega⟩:=o6 ⟨j.val,by omega⟩;omega) f8
      have o8:c=a\/c=b:=by
        by_contra n5;have h1:=n8 c;simp only[n5,↓reduceIte] at h1;have h2:=hc c;simp only[↓reduceIte] at h2;have h3:D3 w ⟨c.val,by omega⟩<=z r c:=o7 ⟨c.val,by omega⟩
        omega
      rcases o8 with rfl | rfl
      . left;intro j;have:=hc j;simp only[zA];split_ifs at this ⊢ <;> omega
      . right;intro j;have:=hc j;simp only[zB];split_ifs at this ⊢ <;> omega
    have o9:∀ j:Fin d,0<=zB j:=by intro j;simp only[zB];have:=b2 n1 j;split_ifs <;> omega
    have p0:∀ j:Fin d,zB j<=m:=by
      intro j
      have hle:zB j<=z r j:=by simp only[zB,n8 j];split_ifs <;> omega
      have hrm:=b3 r j;omega
    have p1:∀ j₁ j₂ : Fin d,j₁<=j₂->zB j₁<=zB j₂:=by
      intro j₁ j₂ h12;simp only[zB];split_ifs with h1 h2 h2
      . subst j₁;subst j₂;exact le_rfl
      . subst j₁;have hgt:b < j₂:=lt_of_le_of_ne h12 (Ne.symm h2);have p2:j₂≠a:=fun h=>by subst h;exact not_lt.mpr (le_of_lt hab) hgt
        have d1:=n8 j₂;have n5:¬ (j₂=a\/j₂=b):=by tauto
        simp only[n5,↓reduceIte] at d1;have hrb:=n8 b;simp only[or_true,↓reduceIte] at hrb;have g1:=b1 r b j₂ h12;omega
      . subst j₂;have:=b1 n1 j₁ b h12;omega
      . exact b1 n1 j₁ j₂ h12
    have p3:∀ b_sgn:Bool,D34 (n:=n) (m:=m) zB (D40 τ b_sgn)∈D38 n m d τ:=by
      intro bs;set w:=D34 (n:=n) (m:=m) zB (D40 τ bs);have hw:=D37 hdn zB (D40 τ bs) (D41 τ bs) o9 p1 p0;have hsc:=D42 ht zB bs o9 p1 p0
      have g9:w ∉ τ:=by
        intro a5;obtain⟨k,hk⟩:=a4 w a5
        have hW:D23 w=D23 (v n1)+1:=by
          rw[show D23 w=D23 (v n1)+(D23 w-D23 (v n1)) by ring,D45 hdn (ht.2.1 _ (a2 n1)) hw.1 (hzero _ (a2 n1)) hw.2.1]
          have : ∑ j:Fin d,(D3 w ⟨j.val,by omega⟩-z n1 j)=1:=by
            trans ∑ j:Fin d,(if j=b then (1:ℤ) else 0)
            . apply sum_congr rfl;intro j _;rw[hw.2.2.1 j];simp[zB];split_ifs <;> omega
            . simp
          change D23 (v n1)+∑ j:Fin d,(D3 w ⟨j.val,by omega⟩-z n1 j)=D23 (v n1)+1
          linarith
        have hWk:=n4 k;have p4:=n4 n1;rw[n2] at p4;have n5:¬ (r.val<=r.val-1):=by omega
        simp only[n5,↓reduceIte] at p4;rw[<- hk] at hW;split_ifs at hWk <;> omega
      have f0:D17 n m (insert w τ):=by
        refine D44 hdn ht hzero hw.1 hw.2.1 hsc ?_ ?_ ?_
        . intro u hu;obtain⟨k,rfl⟩:=a4 u hu
          by_cases hkr:k < r
          . right;intro j;rw[hw.2.2.1 j];change z k j<=zB j;simp only[zB]
            have p5:k<=n1:=by simp only[Fin.le_def,n2];simp only[Fin.lt_def] at hkr;omega
            have:=a9 k n1 p5 j;split_ifs <;> omega
          . left;intro j;rw[hw.2.2.1 j];change zB j<=z k j;simp only[zB];have h1:=a9 r k (not_lt.mp hkr) j;have h2:=n8 j;split_ifs at h2 ⊢ <;> omega
        . intro u hu j;obtain⟨k,rfl⟩:=a4 u hu;rw[hw.2.2.1 j];change zB j-z k j<=1;have h1:zB j<=z r j:=by simp only[zB,n8 j];split_ifs <;> omega
          have h2:=b0 r k j;omega
        . intro u hu j;obtain⟨k,rfl⟩:=a4 u hu;rw[hw.2.2.1 j];change z k j-zB j<=1;have h1:z n1 j<=zB j:=by simp only[zB];split_ifs <;> omega
          have h2:=b0 k n1 j;omega
      exact mem_filter.mpr ⟨hw.1,g9,hw.2.1,f0⟩
    have p6:∀ w∈D38 n m d τ,(∀ j:Fin d,D3 w ⟨j.val,by omega⟩=zB j) →
        ∀ i:Fin (n+1),i≠⟨b.val,by omega⟩->w i≠0->∃ u∈τ,u i≠0:=by
      intro w hw hcs i hib hwi;have hw':=mem_filter.mp hw;have h7:i.val<=d:=by by_contra hgt;exact hwi (hw'.2.2.1 i (by omega))
      refine⟨v n1,a2 n1,?_⟩
      intro h8;have p7 : |v n1 i|=0:=by simp[h8]
      have i0:0 < |w i|:=abs_pos.mpr hwi;rw[D9 w i] at i0;rw[D9 (v n1) i] at p7
      by_cases hilt:i.val < d
      . have p8:(⟨i.val,hilt⟩:Fin d)≠b:=fun h=>hib (Fin.ext (congrArg Fin.val h:i.val=b.val))
        have hci:D3 w i=D3 (v n1) i:=by have:=hcs ⟨i.val,hilt⟩;simp only[zB,if_neg p8] at this;exact this
        by_cases hi0:0 < i.val
        . rw[dif_pos hi0] at i0 p7;have e5:=hcs ⟨i.val-1,by omega⟩
          simp only[zB] at e5;have p9:D3 (v n1) ⟨i.val-1,by omega⟩=z n1 ⟨i.val-1,by omega⟩:=rfl
          split_ifs at e5 <;> omega
        . rw[dif_neg hi0] at i0 p7;omega
      . have hid:i.val=d:=by omega
        have hci:D3 w i=D3 (v n1) i:=by rw[D8 hw'.1 hw'.2.2.1 (by omega),D8 (ht.2.1 _ (a2 n1)) (hzero _ (a2 n1)) (by omega)]
        have hi0:0 < i.val:=by omega
        rw[dif_pos hi0] at i0 p7;have c7:(⟨i.val-1,by omega⟩:Fin (n+1))=⟨d-1,by omega⟩:=by ext;simp;omega
        rw[c7] at i0 p7;have e5:=hcs ⟨d-1,by omega⟩
        simp only[zB] at e5;have p9:D3 (v n1) ⟨d-1,by omega⟩=z n1 ⟨d-1,by omega⟩:=rfl
        split_ifs at e5 <;> omega
    have q0:∀ w∈D38 n m d τ,(∀ j:Fin d,D3 w ⟨j.val,by omega⟩=zA j) →
        ∀ i:Fin (n+1),w i≠0->∃ u∈τ,u i≠0:=by
      intro w hw hcs i hwi;have hw':=mem_filter.mp hw;have h7:i.val<=d:=by by_contra hgt;exact hwi (hw'.2.2.1 i (by omega))
      by_cases hia:i=⟨a.val,by omega⟩
      . rw[hia];refine⟨v r,a2 r,?_⟩
        intro h8;have q1 : |v r ⟨a.val,by omega⟩|=0:=by simp[h8]
        rw[D9] at q1;have hra:=n8 a;simp only[true_or,↓reduceIte] at hra
        by_cases ha0:0 < a.val
        . rw[dif_pos ha0] at q1;have j2:(⟨(⟨a.val,by omega⟩:Fin (n+1)).val-1,by omega⟩:Fin (n+1))=⟨a.val-1,by omega⟩:=by ext;rfl
          rw[j2] at q1
          have q2:¬ ((⟨a.val-1,by omega⟩:Fin d)=a\/(⟨a.val-1,by omega⟩:Fin d)=b):=by
            intro h;have q3:a.val < b.val:=Fin.lt_def.mp hab
            rcases h with h | h <;> have:a.val-1=_:=congrArg Fin.val h <;> omega
          have hrp:=n8 ⟨a.val-1,by omega⟩
          simp only[q2,↓reduceIte] at hrp;have g1:=b1 n1 ⟨a.val-1,by omega⟩ a (by simp[Fin.le_def])
          change z r a-z r ⟨a.val-1,by omega⟩=0 at q1
          omega
        . rw[dif_neg ha0,sub_zero] at q1;have:=b2 n1 a;change z r a=0 at q1;omega
      . refine⟨v n1,a2 n1,?_⟩
        intro h8;have p7 : |v n1 i|=0:=by simp[h8]
        have i0:0 < |w i|:=abs_pos.mpr hwi;rw[D9 w i] at i0;rw[D9 (v n1) i] at p7
        by_cases hilt:i.val < d
        . have i1:(⟨i.val,hilt⟩:Fin d)≠a:=fun h=>hia (Fin.ext (congrArg Fin.val h:i.val=a.val))
          have hci:D3 w i=D3 (v n1) i:=by have:=hcs ⟨i.val,hilt⟩;simp only[zA,if_neg i1] at this;exact this
          by_cases hi0:0 < i.val
          . rw[dif_pos hi0] at i0 p7;have e5:=hcs ⟨i.val-1,by omega⟩
            simp only[zA] at e5;have p9:D3 (v n1) ⟨i.val-1,by omega⟩=z n1 ⟨i.val-1,by omega⟩:=rfl
            split_ifs at e5 <;> omega
          . rw[dif_neg hi0] at i0 p7;omega
        . have hid:i.val=d:=by omega
          have hci:D3 w i=D3 (v n1) i:=by rw[D8 hw'.1 hw'.2.2.1 (by omega),D8 (ht.2.1 _ (a2 n1)) (hzero _ (a2 n1)) (by omega)]
          have hi0:0 < i.val:=by omega
          rw[dif_pos hi0] at i0 p7;have c7:(⟨i.val-1,by omega⟩:Fin (n+1))=⟨d-1,by omega⟩:=by ext;simp;omega
          rw[c7] at i0 p7;have e5:=hcs ⟨d-1,by omega⟩
          simp only[zA] at e5;have p9:D3 (v n1) ⟨d-1,by omega⟩=z n1 ⟨d-1,by omega⟩:=rfl
          split_ifs at e5 <;> omega
    by_cases hflat:b.val=a.val+1/\z n1 a=z n1 b
    ·
      obtain⟨q4,q5⟩:=hflat
      have q6:∀ u∈τ,u ⟨b.val,by omega⟩=0:=by
        intro u hu;obtain⟨k,rfl⟩:=a4 u hu
        have q7:z k a=z k b:=by
          have e1:a∈E r:=by rw[hEr_eq];simp
          have q8:b∈E r:=by rw[hEr_eq];simp
          have q9:∀ s:Fin d,0 < s.val->s≠r->a ∉ E s/\b ∉ E s:=by intro s _ hsr;exact⟨fun h=>disjoint_left.mp (b9 hsr) h e1,fun h=>disjoint_left.mp (b9 hsr) h q8⟩
          have r1:∀ (s:ℕ) (hs:s < r.val),z ⟨s,by omega⟩ a=z k0 a/\z ⟨s,by omega⟩ b=z k0 b:=by
            intro s
            induction s with
            | zero =>
              intro _;have n6:(⟨0,by omega⟩:Fin d)=k0:=Fin.ext rfl
              rw[n6];exact⟨rfl,rfl⟩
            | succ s ih =>
              intro hs;have hne:(⟨s+1,by omega⟩:Fin d)≠r:=fun h=>by have:s+1=r.val:=congrArg Fin.val h;omega
              obtain⟨hna,hnb⟩:=q9 ⟨s+1,by omega⟩ (by simp) hne
              simp only[E,dif_pos (show 0 < s+1 by omega),mem_filter,mem_univ,true_and] at hna hnb
              have r2:(⟨(⟨s+1,by omega⟩:Fin d).val-1,by omega⟩:Fin d)=⟨s,by omega⟩:=by ext;simp
              rw[r2] at hna hnb;have h1a:=a9 ⟨s,by omega⟩ ⟨s+1,by omega⟩ (by simp[Fin.le_def]) a
              have h2a:=b0 ⟨s+1,by omega⟩ ⟨s,by omega⟩ a
              have h1b:=a9 ⟨s,by omega⟩ ⟨s+1,by omega⟩ (by simp[Fin.le_def]) b
              have h2b:=b0 ⟨s+1,by omega⟩ ⟨s,by omega⟩ b
              obtain⟨iha,ihb⟩:=ih (by omega)
              exact⟨by omega,by omega⟩
          have r3:∀ (s:ℕ) (hs:r.val<=s) (hsd:s < d),z ⟨s,hsd⟩ a=z r a/\z ⟨s,hsd⟩ b=z r b:=by
            intro s hs hsd;have h1a:=a9 r ⟨s,hsd⟩ (by simp[Fin.le_def];omega) a
            have h2a:=a9 ⟨s,hsd⟩ b4 (b8 _) a;have h1b:=a9 r ⟨s,hsd⟩ (by simp[Fin.le_def];omega) b
            have h2b:=a9 ⟨s,hsd⟩ b4 (b8 _) b;have hja:=m9 a;have hjb:=m9 b;have hra:=n8 a;simp only[true_or,↓reduceIte] at hra;have hrb:=n8 b;simp only[or_true,↓reduceIte] at hrb;obtain⟨h0a,h0b⟩:=r1 (r.val-1) (by omega)
            have r4:(⟨r.val-1,by omega⟩:Fin d)=n1:=rfl
            rw[r4] at h0a h0b;exact⟨by omega,by omega⟩
          by_cases hkr:k.val < r.val
          . obtain⟨hka,hkb⟩:=r1 k.val hkr;obtain⟨r5,r6⟩:=r1 (r.val-1) (by omega)
            have r4:(⟨r.val-1,by omega⟩:Fin d)=n1:=rfl
            rw[r4] at r5 r6;have n6:(⟨k.val,by omega⟩:Fin d)=k:=Fin.ext rfl
            rw[n6] at hka hkb;omega
          . obtain⟨hka,hkb⟩:=r3 k.val (by omega) k.isLt
            have n6:(⟨k.val,k.isLt⟩:Fin d)=k:=Fin.ext rfl;rw[n6] at hka hkb;have hra:=n8 a;simp only[true_or,↓reduceIte] at hra;have hrb:=n8 b;simp only[or_true,↓reduceIte] at hrb;omega
        have j1 : |v k ⟨b.val,by omega⟩|=0:=by
          rw[D9,dif_pos (by simp;omega)]
          have j2:(⟨(⟨b.val,by omega⟩:Fin (n+1)).val-1,by omega⟩:Fin (n+1))=⟨a.val,by omega⟩:=by ext;simp;omega
          rw[j2];change z k b-z k a=0;exact sub_eq_zero.mpr q7.symm
        exact abs_eq_zero.mp j1
      set w1:=D34 (n:=n) (m:=m) zB (D40 τ true);set w2:=D34 (n:=n) (m:=m) zB (D40 τ false);have j8:w1∈D38 n m d τ:=p3 true;have j9:w2∈D38 n m d τ:=p3 false
      have r7:w1 ⟨b.val,by omega⟩=1:=by
        have hs:D40 τ true ⟨b.val,by omega⟩=1:=by
          unfold D40
          have h1:¬ ∃ u∈τ,0 < u ⟨b.val,by omega⟩:=by rintro⟨u,hu,hp⟩;exact ne_of_gt hp (q6 u hu)
          have h2:¬ ∃ u∈τ,u ⟨b.val,by omega⟩ < 0:=by rintro⟨u,hu,hn⟩;exact ne_of_lt hn (q6 u hu)
          simp[h1,h2]
        have e5:(⟨b.val-1,by omega⟩:Fin d)=a:=Fin.ext (by simp;omega)
        have r8:(⟨b.val,b.isLt⟩:Fin d)=b:=Fin.ext rfl;simp only[w1,D34,hs,one_mul,D33,b.isLt,↓reduceDIte,show 0 < b.val by omega,e5,r8,zB,↓reduceIte,if_neg (ne_of_lt hab)]
        omega
      have r9:w2 ⟨b.val,by omega⟩=-1:=by
        have hs:D40 τ false ⟨b.val,by omega⟩=-1:=by
          unfold D40
          have h1:¬ ∃ u∈τ,0 < u ⟨b.val,by omega⟩:=by rintro⟨u,hu,hp⟩;exact ne_of_gt hp (q6 u hu)
          have h2:¬ ∃ u∈τ,u ⟨b.val,by omega⟩ < 0:=by rintro⟨u,hu,hn⟩;exact ne_of_lt hn (q6 u hu)
          simp[h1,h2]
        have e5:(⟨b.val-1,by omega⟩:Fin d)=a:=Fin.ext (by simp;omega)
        have r8:(⟨b.val,b.isLt⟩:Fin d)=b:=Fin.ext rfl;simp only[w2,D34,hs,D33,b.isLt,↓reduceDIte,show 0 < b.val by omega,e5,r8,zB,↓reduceIte,if_neg (ne_of_lt hab)]
        omega
      have k5:w1≠w2:=fun h=>by have:=congrFun h ⟨b.val,by omega⟩;omega
      have k6:D38 n m d τ={w1,w2}:=by
        ext w;constructor
        . intro hw;have hw':=mem_filter.mp hw
          rcases e9 w hw with hcs | hcs
          . exfalso
            have g1:=D6 w (j₁:=⟨a.val,by omega⟩) (j₂:=⟨b.val,by omega⟩)
              (by simp only[Fin.le_def];omega)
            have h1:=hcs a;have h2:=hcs b;simp only[zA,↓reduceIte,if_neg (ne_of_gt hab)] at h1 h2;omega
          . have heq:=D43 hdn ht hw'.1 hw'.2.2.1
              (fun u hu=>hw'.2.2.2.2.2.1 w (mem_insert_self w τ) u (mem_insert_of_mem hu))
              zB hcs ⟨b.val,by omega⟩ (p6 w hw hcs)
            cases hb:decide (0<=w ⟨b.val,by omega⟩)
            . rw[hb] at heq;rw[mem_insert,mem_singleton];right;exact heq
            . rw[hb] at heq;rw[mem_insert,mem_singleton];left;exact heq
        . intro hw;rcases mem_insert.mp hw with rfl | hw
          . exact j8
          . rw[mem_singleton.mp hw];exact j9
      exact⟨by rw[k6,card_pair k5],d2,fun h=>absurd l3 (ne_of_lt h)⟩
    ·
      have s0:∀ j:Fin d,0<=zA j:=by intro j;simp only[zA];have:=b2 n1 j;split_ifs <;> omega
      have s1:∀ j:Fin d,zA j<=m:=by
        intro j;have hle:zA j<=z r j:=by simp only[zA,n8 j];split_ifs <;> omega
        have hrm:=b3 r j;omega
      have s2:∀ j₁ j₂ : Fin d,j₁<=j₂->zA j₁<=zA j₂:=by
        intro j₁ j₂ h12;simp only[zA];split_ifs with h1 h2 h2
        . subst j₁;subst j₂;exact le_rfl
        . subst j₁
          by_cases hjb:j₂=b
          . subst j₂
            by_cases hsucc:b.val=a.val+1
            . have s3:z n1 a≠z n1 b:=fun h=>hflat ⟨hsucc,h⟩;have g1:=b1 n1 a b h12;omega
            . have s4:a.val+1 < b.val:=by have:=Fin.lt_def.mp hab;omega
              let mid:Fin d:=⟨a.val+1,by omega⟩
              have s5:¬ (mid=a\/mid=b):=by intro h;rcases h with h | h <;> have:a.val+1=_:=congrArg Fin.val h <;> omega
              have d1:=n8 mid;simp only[s5,↓reduceIte] at d1;have hra:=n8 a;simp only[true_or,↓reduceIte] at hra;have h1:=b1 r a mid (by simp[mid,Fin.le_def])
              have h2:=b1 n1 mid b (by simp[mid,Fin.le_def];omega)
              omega
          . have s5:¬ (j₂=a\/j₂=b):=by tauto
            have d1:=n8 j₂;simp only[s5,↓reduceIte] at d1;have hra:=n8 a;simp only[true_or,↓reduceIte] at hra;have h1:=b1 r a j₂ h12;omega
        . subst j₂;have:=b1 n1 j₁ a h12;omega
        . exact b1 n1 j₁ j₂ h12
      set w1:=D34 (n:=n) (m:=m) zA (D40 τ true);set w2:=D34 (n:=n) (m:=m) zB (D40 τ true);have j9:w2∈D38 n m d τ:=p3 true
      have j8:w1∈D38 n m d τ:=by
        have hw:=D37 hdn zA (D40 τ true) (D41 τ true) s0 s2 s1;have hsc:=D42 ht zA true s0 s2 s1
        have g9:w1 ∉ τ:=by
          intro a5;obtain⟨k,hk⟩:=a4 w1 a5
          have hW:D23 w1=D23 (v n1)+1:=by
            rw[show D23 w1=D23 (v n1)+(D23 w1-D23 (v n1)) by ring,D45 hdn (ht.2.1 _ (a2 n1)) hw.1 (hzero _ (a2 n1)) hw.2.1]
            have : ∑ j:Fin d,(D3 w1 ⟨j.val,by omega⟩-z n1 j)=1:=by
              trans ∑ j:Fin d,(if j=a then (1:ℤ) else 0)
              . apply sum_congr rfl;intro j _;rw[hw.2.2.1 j];simp[zA];split_ifs <;> omega
              . simp
            change D23 (v n1)+∑ j:Fin d,(D3 w1 ⟨j.val,by omega⟩-z n1 j)=D23 (v n1)+1
            linarith
          have hWk:=n4 k;have p4:=n4 n1;rw[n2] at p4;have n5:¬ (r.val<=r.val-1):=by omega
          simp only[n5,↓reduceIte] at p4;rw[<- hk] at hW;split_ifs at hWk <;> omega
        have f0:D17 n m (insert w1 τ):=by
          refine D44 hdn ht hzero hw.1 hw.2.1 hsc ?_ ?_ ?_
          . intro u hu;obtain⟨k,rfl⟩:=a4 u hu
            by_cases hkr:k < r
            . right;intro j;rw[hw.2.2.1 j];change z k j<=zA j;simp only[zA]
              have p5:k<=n1:=by simp only[Fin.le_def,n2];simp only[Fin.lt_def] at hkr;omega
              have:=a9 k n1 p5 j;split_ifs <;> omega
            . left;intro j;rw[hw.2.2.1 j];change zA j<=z k j;simp only[zA];have h1:=a9 r k (not_lt.mp hkr) j;have h2:=n8 j;split_ifs at h2 ⊢ <;> omega
          . intro u hu j;obtain⟨k,rfl⟩:=a4 u hu;rw[hw.2.2.1 j];change zA j-z k j<=1;have h1:zA j<=z r j:=by simp only[zA,n8 j];split_ifs <;> omega
            have h2:=b0 r k j;omega
          . intro u hu j;obtain⟨k,rfl⟩:=a4 u hu;rw[hw.2.2.1 j];change z k j-zA j<=1;have h1:z n1 j<=zA j:=by simp only[zA];split_ifs <;> omega
            have h2:=b0 k n1 j;omega
        exact mem_filter.mpr ⟨hw.1,g9,hw.2.1,f0⟩
      have k5:w1≠w2:=by
        intro h;have m0:=(D37 hdn zA (D40 τ true) (D41 τ true) s0 s2 s1).2.2.1 a;have m1:=(D37 hdn zB (D40 τ true) (D41 τ true) o9 p1 p0).2.2.1 a;change D3 w1 ⟨a.val,by omega⟩=zA a at m0
        change D3 w2 ⟨a.val,by omega⟩=zB a at m1
        rw[h] at m0;simp only[zA,zB,↓reduceIte,if_neg (ne_of_lt hab)] at m0 m1;omega
      have s6:∃ u∈τ,u ⟨b.val,by omega⟩≠0:=by
        by_cases hsucc:b.val=a.val+1
        . refine⟨v n1,a2 n1,?_⟩
          intro h0;have j1 : |v n1 ⟨b.val,by omega⟩|=0:=by simp[h0]
          rw[D9,dif_pos (by simp;omega)] at j1
          have j2:(⟨(⟨b.val,by omega⟩:Fin (n+1)).val-1,by omega⟩:Fin (n+1))=⟨a.val,by omega⟩:=by ext;simp;omega
          rw[j2] at j1;change z n1 b-z n1 a=0 at j1;exact hflat ⟨hsucc,by omega⟩
        . refine⟨v r,a2 r,?_⟩
          intro h0;have j1 : |v r ⟨b.val,by omega⟩|=0:=by simp[h0]
          rw[D9,dif_pos (by simp;omega)] at j1
          have c6:b.val-1 < d:=by omega
          have q3:a.val < b.val:=Fin.lt_def.mp hab
          have s5:¬ ((⟨b.val-1,c6⟩:Fin d)=a\/(⟨b.val-1,c6⟩:Fin d)=b):=by intro h;rcases h with h | h <;> have:b.val-1=_:=congrArg Fin.val h <;> omega
          have d1:=n8 ⟨b.val-1,c6⟩;simp only[s5,↓reduceIte] at d1;have hrb:=n8 b;simp only[or_true,↓reduceIte] at hrb;have j2:(⟨(⟨b.val,by omega⟩:Fin (n+1)).val-1,by omega⟩:Fin (n+1))=⟨b.val-1,by omega⟩:=by ext;rfl
          rw[j2] at j1;have g1:=b1 n1 ⟨b.val-1,c6⟩ b (by simp[Fin.le_def])
          change z r b-z r ⟨b.val-1,c6⟩=0 at j1;omega
      have m4:∀ (i:Fin (n+1)) (bs:Bool),(∃ u∈τ,u i≠0) →
          D40 τ bs i=D40 τ true i:=by
        intro i bs ⟨u,hu,j5⟩;unfold D40
        rcases lt_or_gt_of_ne j5 with hlt | hgt
        . have h2:∃ u∈τ,u i < 0:=⟨u,hu,hlt⟩;split_ifs <;> rfl
        . have h1:∃ u∈τ,0 < u i:=⟨u,hu,hgt⟩;simp[h1]
      have k6:D38 n m d τ={w1,w2}:=by
        ext w;constructor
        . intro hw;have hw':=mem_filter.mp hw
          rcases e9 w hw with hcs | hcs
          . have heq:=D43 hdn ht hw'.1 hw'.2.2.1
              (fun u hu=>hw'.2.2.2.2.2.1 w (mem_insert_self w τ) u (mem_insert_of_mem hu))
              zA hcs 0 (fun i _ hwi=>q0 w hw hcs i hwi)
            rw[mem_insert,mem_singleton];left;rw[heq];ext i
            by_cases hwi:w i=0
            . have hm0:D33 (n:=n) (m:=m) zA i=0:=by
                have h1:=D36 (n:=n) (m:=m) zA (D40 τ (decide (0<=w 0)))
                  (D41 τ _) s0 s2 s1 i
                rw[<- heq,hwi,abs_zero] at h1;exact h1.symm
              simp[w1,D34,hm0]
            . simp[w1,D34,m4 i _ (q0 w hw hcs i hwi)]
          . have heq:=D43 hdn ht hw'.1 hw'.2.2.1
              (fun u hu=>hw'.2.2.2.2.2.1 w (mem_insert_self w τ) u (mem_insert_of_mem hu))
              zB hcs ⟨b.val,by omega⟩ (p6 w hw hcs)
            rw[mem_insert,mem_singleton];right;rw[heq];ext i
            by_cases hwi:w i=0
            . have hm0:D33 (n:=n) (m:=m) zB i=0:=by
                have h1:=D36 (n:=n) (m:=m) zB (D40 τ (decide (0<=w ⟨b.val,by omega⟩)))
                  (D41 τ _) o9 p1 p0 i
                rw[<- heq,hwi,abs_zero] at h1;exact h1.symm
              simp[w2,D34,hm0]
            . have m5:∃ u∈τ,u i≠0:=by
                by_cases hib:i=⟨b.val,by omega⟩
                . subst hib;exact s6
                . exact p6 w hw hcs i hib hwi
              simp[w2,D34,m4 i _ m5]
        . intro hw;rcases mem_insert.mp hw with rfl | hw
          . exact j8
          . rw[mem_singleton.mp hw];exact j9
      exact⟨by rw[k6,card_pair k5],d2,fun h=>absurd l3 (ne_of_lt h)⟩
end M1
section M1b
open Finset
open scoped Classical
structure KuhnProperties (n m : ℕ) : Prop where
  hm:1<=m
  isKuhn_subset:∀ {σ τ : Finset (Fin (n+1)->ℤ)},D17 n m σ->τ.Nonempty->τ⊆σ->D17 n m τ
  isKuhn_neg:∀ {σ : Finset (Fin (n+1)->ℤ)},D17 n m σ->D17 n m (σ.image (-·))
  not_signCompat_neg:∀ {v:Fin (n+1)->ℤ},v∈D0 n m->¬ D12 v (-v)
  dist_le_one:∀ {σ : Finset (Fin (n+1)->ℤ)},D17 n m σ->∀ u∈σ,∀ v∈σ,∀ i,|u i-v i|<=1
  card_le_carrierDim_add_one:∀ {σ : Finset (Fin (n+1)->ℤ)},D17 n m σ->∀ {d},d<=n →
    (∀ v∈σ,∀ i:Fin (n+1),d < i.val->v i=0)->σ.card<=d+1
  eq_zero_of_carrierDim_lt:∀ {σ : Finset (Fin (n+1)->ℤ)} {v:Fin (n+1)->ℤ},v∈σ->∀ i:Fin (n+1),D27 σ < i.val->v i=0
  carrierDim_neg:∀ σ : Finset (Fin (n+1)->ℤ),D27 (σ.image (-·))=D27 σ
  carrierSign_neg:∀ {σ : Finset (Fin (n+1)->ℤ)},D17 n m σ->D30 (σ.image (-·))=!(D30 σ)
  card_cofacets_eq_two:∀ {d},1<=d->d<=n->∀ {τ},D17 n m τ->τ.card=d →
    (∀ u∈τ,∀ i:Fin (n+1),d < i.val->u i=0) →
    (D38 n m d τ).card=2 ∧
    (D27 τ=d->∀ w∈D38 n m d τ,D27 (insert w τ)=d/\D30 (insert w τ)=D30 τ) ∧
    (D27 τ < d->∃ w₁ w₂,D38 n m d τ={w₁,w₂}/\w₁≠w₂ ∧ D27 (insert w₁ τ)=d/\D30 (insert w₁ τ)=true ∧ D27 (insert w₂ τ)=d/\D30 (insert w₂ τ)=false)
lemma D47 (n m:ℕ) (_hn:1<=n) (hm:1<=m):KuhnProperties n m where
  hm:=hm
  isKuhn_subset:=D18
  isKuhn_neg:=D19
  not_signCompat_neg:=not_signCompat_neg hm
  dist_le_one:=fun hs _ hu _ hv=>D20 hs hu hv
  card_le_carrierDim_add_one:=D32
  eq_zero_of_carrierDim_lt:=fun hv _ hi=>eq_zero_of_carrierDim_lt hv hi
  carrierDim_neg:=carrierDim_neg
  carrierSign_neg:=carrierSign_neg hm
  card_cofacets_eq_two:=fun {_} hd1 hdn {_} ht hc hz=>card_cofacets_eq_two hm hd1 hdn ht hc hz
def D48 {α : Type*} (lab : α->ℤ) (σ : Finset α) (b:Bool):Prop:=σ.Nonempty ∧ (∀ u∈σ,∀ v∈σ,|lab u|=|lab v|->u=v) ∧ (∀ u∈σ,decide (0 < lab u)=xor b (decide (Odd (σ.filter fun w=>|lab w| < |lab u|).card)))
lemma D49 {α : Type*} {lab : α->ℤ} {σ : Finset α} {b1 b2:Bool}
    (h1:D48 lab σ b1) (h2:D48 lab σ b2):b1=b2:=by
  obtain⟨u,hu⟩:=h1.1;have e1:=h1.2.2 u hu;have e2:=h2.2.2 u hu;rw[e1] at e2
  cases b1 <;> cases b2 <;> cases decide (Odd (σ.filter fun w=>|lab w| < |lab u|).card) <;> simp_all
lemma D50 {n:ℕ} {lab:(Fin (n+1)->ℤ)->ℤ}
    {σ : Finset (Fin (n+1)->ℤ)} {b:Bool}
    (hodd:∀ v∈σ,lab (-v)=-lab v) (hnz:∀ v∈σ,lab v≠0) :
    D48 lab (σ.image (-·)) (!b)↔D48 lab σ b:=by
  have a0:Function.Injective (fun v:Fin (n+1)->ℤ=>-v):=neg_injective
  have a1:∀ u∈σ,((σ.image (-·)).filter fun w=>|lab w| < |lab (-u)|).card=(σ.filter fun w=>|lab w| < |lab u|).card:=by
    intro u hu
    have heq:((σ.image (-·)).filter fun w=>|lab w| < |lab (-u)|)=(σ.filter fun w=>|lab w| < |lab u|).image (-·):=by
      ext w;simp only[mem_filter,mem_image];constructor
      . rintro⟨⟨v,hv,rfl⟩,hlt⟩;rw[hodd v hv,hodd u hu,abs_neg,abs_neg] at hlt;exact⟨v,⟨hv,hlt⟩,rfl⟩
      . rintro⟨v,⟨hv,hlt⟩,rfl⟩;refine⟨⟨v,hv,rfl⟩,?_⟩
        rw[hodd v hv,hodd u hu,abs_neg,abs_neg];exact hlt
    rw[heq,card_image_of_injective _ a0]
  have a2:∀ u∈σ,decide (0 < lab (-u))=!(decide (0 < lab u)):=by
    intro u hu;rw[hodd u hu];have hne:=hnz u hu
    rcases lt_or_gt_of_ne hne with hlt | hgt
    . have h1:0 < -lab u:=neg_pos.mpr hlt;have h2:¬ (0 < lab u):=not_lt.mpr hlt.le;rw[decide_eq_true h1,decide_eq_false h2];rfl
    . have h1:¬ (0 < -lab u):=not_lt.mpr (neg_nonpos.mpr hgt.le);rw[decide_eq_false h1,decide_eq_true hgt];rfl
  constructor
  . intro h;refine⟨Nonempty.of_image h.1,?_,?_⟩
    . intro u hu v hv a3
      have h1:=h.2.1 (-u) (mem_image_of_mem _ hu) (-v) (mem_image_of_mem _ hv)
        (by rw[hodd u hu,hodd v hv,abs_neg,abs_neg];exact a3)
      exact neg_injective h1
    . intro u hu;have h1:=h.2.2 (-u) (mem_image_of_mem _ hu);rw[a2 u hu,a1 u hu] at h1;generalize hbu:decide (0 < lab u)=bu at h1 ⊢;generalize hbo:decide (Odd (σ.filter fun w=>|lab w| < |lab u|).card)=bo at h1 ⊢
      cases b <;> cases bu <;> cases bo <;> simp at h1 ⊢
  . intro h;refine⟨h.1.image _,?_,?_⟩
    . intro x hx y hy a3
      rcases mem_image.mp hx with ⟨u,hu,rfl⟩
      rcases mem_image.mp hy with ⟨v,hv,rfl⟩
      rw[hodd u hu,hodd v hv,abs_neg,abs_neg] at a3;rw[h.2.1 u hu v hv a3]
    . intro x hx
      rcases mem_image.mp hx with ⟨u,hu,rfl⟩
      rw[a2 u hu,a1 u hu,h.2.2 u hu]
      cases b <;> cases decide (Odd (σ.filter fun w=>|lab w| < |lab u|).card) <;> rfl
lemma D51 {α : Type*} [DecidableEq α] (lab : α->ℤ) (σ : Finset α) (u v : α) (hu:u∈σ):((σ.erase u).filter fun w=>|lab w| < |lab v|).card+(if |lab u| < |lab v| then 1 else 0)=(σ.filter fun w=>|lab w| < |lab v|).card:=by
  by_cases hlt : |lab u| < |lab v|
  . rw[if_pos hlt];have a0:u∈σ.filter fun w=>|lab w| < |lab v|:=mem_filter.mpr ⟨hu,hlt⟩
    have heq:(σ.erase u).filter (fun w=>|lab w| < |lab v|)=(σ.filter fun w=>|lab w| < |lab v|).erase u:=by ext w;simp only[mem_filter,mem_erase];tauto
    rw[heq,card_erase_add_one a0]
  . rw[if_neg hlt,add_zero];congr 1;ext w;simp only[mem_filter,mem_erase];constructor
    . rintro⟨⟨_,hw⟩,h⟩;exact⟨hw,h⟩
    . rintro⟨hw,h⟩;refine⟨⟨fun hwu=>hlt (hwu ▸ h),hw⟩,h⟩
lemma D52 {α : Type*} [DecidableEq α] {lab : α->ℤ} {σ : Finset α} {b:Bool}
    (halt:D48 lab σ b) (hcard:2<=σ.card) (c:Bool) :
    (σ.filter fun u=>D48 lab (σ.erase u) c).card=1:=by
  obtain⟨u_min,a0,a1⟩:=exists_min_image σ (fun w=>|lab w|) halt.1;obtain⟨u_max,a2,a3⟩:=exists_max_image σ (fun w=>|lab w|) halt.1
  have a4:u_min≠u_max:=by
    intro heq
    have h1 : σ.card<=1:=card_le_one.mpr fun x hx y hy=>by have hax : |lab x|=|lab u_min|:=le_antisymm (heq ▸ a3 x hx) (a1 x hx);have hay : |lab y|=|lab u_min|:=le_antisymm (heq ▸ a3 y hy) (a1 y hy);exact halt.2.1 x hx y hy (hax.trans hay.symm)
    omega
  have a5:D48 lab (σ.erase u_max) b:=by
    refine⟨⟨u_min,mem_erase.mpr ⟨a4,a0⟩⟩,fun x hx y hy=>halt.2.1 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy),?_⟩
    intro v hv;have a6:=mem_of_mem_erase hv;have a7:¬ (|lab u_max| < |lab v|):=not_lt.mpr (a3 v a6);have hfc:=D51 lab σ u_max v a2;rw[if_neg a7,add_zero] at hfc;rw[hfc];exact halt.2.2 v a6
  have a8:D48 lab (σ.erase u_min) (!b):=by
    refine⟨⟨u_max,mem_erase.mpr ⟨a4.symm,a2⟩⟩,fun x hx y hy=>halt.2.1 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy),?_⟩
    intro v hv;have a6:=mem_of_mem_erase hv;have hne:v≠u_min:=Finset.ne_of_mem_erase hv;have hlt : |lab u_min| < |lab v|:=lt_of_le_of_ne (a1 v a6) fun h=>hne (halt.2.1 u_min a0 v a6 h).symm;have hfc:=D51 lab σ u_min v a0;rw[if_pos hlt] at hfc
    have a9:decide (Odd ((σ.erase u_min).filter fun w=>|lab w| < |lab v|).card)=!(decide (Odd (σ.filter fun w=>|lab w| < |lab v|).card)):=by
      rw[<- hfc]
      by_cases ho:Odd ((σ.erase u_min).filter fun w=>|lab w| < |lab v|).card
      . have a7:¬ Odd (((σ.erase u_min).filter fun w=>|lab w| < |lab v|).card+1):=by
          rcases ho with ⟨k,hk⟩;intro ⟨j,hj⟩;omega
        rw[decide_eq_true ho,decide_eq_false a7];rfl
      . have b0:Odd (((σ.erase u_min).filter fun w=>|lab w| < |lab v|).card+1):=by
          rw[Nat.not_odd_iff_even] at ho;rcases ho with ⟨k,hk⟩;exact⟨k,by omega⟩
        rw[decide_eq_false ho,decide_eq_true b0];rfl
    rw[a9,halt.2.2 v a6]
    cases b <;> cases decide (Odd (σ.filter fun w=>|lab w| < |lab v|).card) <;> rfl
  have b3:∀ u∈σ,u≠u_min->u≠u_max->¬ D48 lab (σ.erase u) c:=by
    intro u hu hum huM hc;have b4:u_min∈σ.erase u:=mem_erase.mpr ⟨hum.symm,a0⟩;have b5:u_max∈σ.erase u:=mem_erase.mpr ⟨huM.symm,a2⟩;have h1:=hc.2.2 u_min b4;have b6:=halt.2.2 u_min a0;have b7:=D51 lab σ u u_min hu;rw[if_neg (not_lt.mpr (a1 u hu)),add_zero] at b7;rw[b7,b6] at h1
    have hcb:c=b:=by
      cases c <;> cases b <;> cases decide (Odd (σ.filter fun w=>|lab w| < |lab u_min|).card) <;> simp_all
    subst hcb;have h2:=hc.2.2 u_max b5;have b8:=halt.2.2 u_max a2;have b9 : |lab u| < |lab u_max|:=lt_of_le_of_ne (a3 u hu) fun h=>huM (halt.2.1 u hu u_max a2 h);have c0:=D51 lab σ u u_max hu;rw[if_pos b9] at c0;rw[b8] at h2
    have c1:decide (Odd ((σ.erase u).filter fun w=>|lab w| < |lab u_max|).card)=decide (Odd (σ.filter fun w=>|lab w| < |lab u_max|).card):=by
      generalize hb1:decide (Odd ((σ.erase u).filter fun w=>|lab w| < |lab u_max|).card)=b1 at h2 ⊢;generalize hb2:decide (Odd (σ.filter fun w=>|lab w| < |lab u_max|).card)=b2 at h2 ⊢
      cases c <;> cases b1 <;> cases b2 <;> simp_all
    rw[<- c0] at c1
    by_cases ho:Odd ((σ.erase u).filter fun w=>|lab w| < |lab u_max|).card
    . have a7:¬ Odd (((σ.erase u).filter fun w=>|lab w| < |lab u_max|).card+1):=by
        rcases ho with ⟨k,hk⟩;intro ⟨j,hj⟩;omega
      rw[decide_eq_true ho,decide_eq_false a7] at c1;exact Bool.noConfusion c1
    . have b0:Odd (((σ.erase u).filter fun w=>|lab w| < |lab u_max|).card+1):=by
        rw[Nat.not_odd_iff_even] at ho;rcases ho with ⟨k,hk⟩;exact⟨k,by omega⟩
      rw[decide_eq_false ho,decide_eq_true b0] at c1;exact Bool.noConfusion c1
  by_cases hcb:c=b
  . subst hcb
    have c2:(σ.filter fun u=>D48 lab (σ.erase u) c)={u_max}:=by
      ext u;simp only[mem_filter,mem_singleton];constructor
      . rintro⟨hu,c3⟩;by_contra huM
        by_cases hum:u=u_min
        . subst hum;have c4:=D49 c3 a8
          cases c <;> exact Bool.noConfusion c4
        . exact b3 u hu hum huM c3
      . rintro rfl;exact⟨a2,a5⟩
    rw[c2,card_singleton]
  . have c5:c=!b:=by cases c <;> cases b <;> simp_all
    subst c5
    have c2:(σ.filter fun u=>D48 lab (σ.erase u) (!b))={u_min}:=by
      ext u;simp only[mem_filter,mem_singleton];constructor
      . rintro⟨hu,c3⟩;by_contra hum
        by_cases huM:u=u_max
        . subst huM;have c4:=D49 c3 a5
          cases b <;> exact Bool.noConfusion c4
        . exact b3 u hu hum huM c3
      . rintro rfl;exact⟨a0,a8⟩
    rw[c2,card_singleton]
lemma D53 {α : Type*} {lab : α->ℤ} {τ : Finset α} {b:Bool}
    (halt:D48 lab τ b) {x y : α} (hx:x∈τ) (hy:y∈τ)
    (hxy : |lab x| < |lab y|) (hbetween:∀ w∈τ,¬ (|lab x| < |lab w|/\|lab w| < |lab y|)) :
    decide (0 < lab x)≠decide (0 < lab y):=by
  have a0:(τ.filter fun w=>|lab w| < |lab y|)=insert x (τ.filter fun w=>|lab w| < |lab x|):=by
    ext w;simp only[mem_filter,mem_insert];constructor
    . rintro⟨hw,hwy⟩
      by_cases hwx : |lab w| < |lab x|
      . right;exact⟨hw,hwx⟩
      . left
        have heq : |lab w|=|lab x|:=by by_contra hne;exact hbetween w hw ⟨lt_of_le_of_ne (not_lt.mp hwx) (Ne.symm hne),hwy⟩
        exact halt.2.1 w hw x hx heq
    . rintro (rfl | ⟨hw,hwx⟩)
      . exact⟨hx,hxy⟩
      . exact⟨hw,hwx.trans hxy⟩
  have a1:x ∉ τ.filter fun w=>|lab w| < |lab x|:=by simp
  have a2:(τ.filter fun w=>|lab w| < |lab y|).card=(τ.filter fun w=>|lab w| < |lab x|).card+1:=by rw[a0,card_insert_of_notMem a1]
  rw[halt.2.2 x hx,halt.2.2 y hy,a2]
  by_cases ho:Odd (τ.filter fun w=>|lab w| < |lab x|).card
  . have a3:¬ Odd ((τ.filter fun w=>|lab w| < |lab x|).card+1):=by
      rcases ho with ⟨k,hk⟩;intro ⟨j,hj⟩;omega
    rw[decide_eq_true ho,decide_eq_false a3];cases b <;> decide
  . have a4:Odd ((τ.filter fun w=>|lab w| < |lab x|).card+1):=by
      rw[Nat.not_odd_iff_even] at ho;rcases ho with ⟨k,hk⟩;exact⟨k,by omega⟩
    rw[decide_eq_false ho,decide_eq_true a4];cases b <;> decide
lemma D54 {α : Type*} [DecidableEq α] {lab : α->ℤ} {σ : Finset α} {c:Bool}
    (hnocomp:∀ u∈σ,∀ v∈σ,lab u+lab v≠0)
    (hnot_alt:¬ ∃ b,D48 lab σ b)
    {u0 : α} (hu0:u0∈σ) (halt0:D48 lab (σ.erase u0) c) :
    (σ.filter fun u=>D48 lab (σ.erase u) c).card=2 ∧
    (∀ u∈σ,∀ c',D48 lab (σ.erase u) c'->c'=c):=by
  set τ:=σ.erase u0;have a0:insert u0 τ=σ:=insert_erase hu0;have a1:u0 ∉ τ:=Finset.notMem_erase u0 σ
  have a2:∀ v0∈τ,decide (0 < lab u0)=decide (0 < lab v0) →
      (∀ w∈σ,¬ (|lab u0| < |lab w|/\|lab w| < |lab v0|)) →
      (∀ w∈σ,¬ (|lab v0| < |lab w|/\|lab w| < |lab u0|)) →
      (∀ w∈τ,w≠v0->|lab w|≠|lab u0|) →
      (σ.filter fun u=>D48 lab (σ.erase u) c).card=2 ∧
      (∀ u∈σ,∀ c',D48 lab (σ.erase u) c'->c'=c):=by
    intro v0 hv0 a3 a4 a5 a6;have a7:v0∈σ:=mem_of_mem_erase hv0;have a8:u0≠v0:=fun h=>a1 (h ▸ hv0)
    have a9:D48 lab (σ.erase v0) c:=by
      have b0 : σ.erase v0=insert u0 (τ.erase v0):=by
        ext w;simp only[mem_erase,mem_insert,τ]
        by_cases h1:w=u0 <;> by_cases h2:w=v0 <;> simp_all
      refine⟨⟨u0,mem_erase.mpr ⟨a8,hu0⟩⟩,?_,?_⟩
      . intro x hx y hy b4;rw[b0] at hx hy
        rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
        . rfl
        . exfalso;exact a6 y (mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy) b4.symm
        . exfalso;exact a6 x (mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) b4
        . exact halt0.2.1 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) b4
      ·
        have b5:∀ w∈τ.erase v0,|lab w| < |lab u0|↔|lab w| < |lab v0|:=by
          intro w hw;have b6:=mem_of_mem_erase hw;have b7:=mem_of_mem_erase b6;have b8:=Finset.ne_of_mem_erase hw;have b9 : |lab w|≠|lab u0|:=a6 w b6 b8;have c0 : |lab w|≠|lab v0|:=fun h=>b8 (halt0.2.1 w b6 v0 hv0 h);constructor <;> intro hlt
          . by_contra hge;have hgt : |lab v0| < |lab w|:=lt_of_le_of_ne (not_lt.mp hge) c0.symm;exact a5 w b7 ⟨hgt,hlt⟩
          . by_contra hge;have hgt : |lab u0| < |lab w|:=lt_of_le_of_ne (not_lt.mp hge) b9.symm;exact a4 w b7 ⟨hgt,hlt⟩
        have c1:∀ w∈τ.erase v0,|lab u0| < |lab w|↔|lab v0| < |lab w|:=by
          intro w hw;have b6:=mem_of_mem_erase hw;have b7:=mem_of_mem_erase b6;have b8:=Finset.ne_of_mem_erase hw;have b9 : |lab w|≠|lab u0|:=a6 w b6 b8;have c0 : |lab w|≠|lab v0|:=fun h=>b8 (halt0.2.1 w b6 v0 hv0 h);constructor <;> intro hlt
          . by_contra hge;have c2 : |lab w| < |lab v0|:=lt_of_le_of_ne (not_lt.mp hge) c0;exact a4 w b7 ⟨hlt,c2⟩
          . by_contra hge;have c3 : |lab w| < |lab u0|:=lt_of_le_of_ne (not_lt.mp hge) b9;exact a5 w b7 ⟨hlt,c3⟩
        intro x hx;rw[b0] at hx
        rcases mem_insert.mp hx with hx0 | hx
        . rw[hx0]
          have hfc:((σ.erase v0).filter fun w=>|lab w| < |lab u0|)=(τ.filter fun w=>|lab w| < |lab v0|):=by
            ext w;rw[b0];simp only[mem_filter,mem_insert,mem_erase];constructor
            . rintro⟨rfl | ⟨hwv,b6⟩,hlt⟩
              . exact absurd hlt (lt_irrefl _)
              . exact⟨b6,(b5 w (mem_erase.mpr ⟨hwv,b6⟩)).mp hlt⟩
            . rintro⟨b6,hlt⟩;have hwv:w≠v0:=fun h=>absurd (h ▸ hlt) (lt_irrefl _);exact⟨Or.inr ⟨hwv,b6⟩,(b5 w (mem_erase.mpr ⟨hwv,b6⟩)).mpr hlt⟩
          rw[hfc,a3];exact halt0.2.2 v0 hv0
        . have c4:=mem_of_mem_erase hx;have c5:=D51 lab (σ.erase v0) u0 x (by rw[b0];exact mem_insert_self _ _)
          have c6:=D51 lab τ v0 x hv0
          have c7:(σ.erase v0).erase u0=τ.erase v0:=by rw[b0,erase_insert (fun h=>a1 (mem_of_mem_erase h))]
          simp only[c7,c1 x hx] at c5;have c8:((σ.erase v0).filter fun w=>|lab w| < |lab x|).card=(τ.filter fun w=>|lab w| < |lab x|).card:=by omega
          rw[c8];exact halt0.2.2 x c4
    have c9:∀ w∈σ,w≠u0->w≠v0->∀ c',¬ D48 lab (σ.erase w) c':=by
      intro w _ hwu hwv c' d0;have d1:u0∈σ.erase w:=mem_erase.mpr ⟨hwu.symm,hu0⟩;have d2:v0∈σ.erase w:=mem_erase.mpr ⟨hwv.symm,a7⟩
      rcases lt_trichotomy |lab u0| |lab v0| with hlt | heq | hgt
      . exact D53 d0 d1 d2 hlt
          (fun z hz=>a4 z (mem_of_mem_erase hz)) a3
      . exact a8 (d0.2.1 u0 d1 v0 d2 heq)
      . exact D53 d0 d2 d1 hgt
          (fun z hz=>a5 z (mem_of_mem_erase hz)) a3.symm
    have d3:(σ.filter fun u=>D48 lab (σ.erase u) c)={u0,v0}:=by
      ext u;simp only[mem_filter,mem_insert,mem_singleton];constructor
      . rintro⟨hu,d4⟩;by_contra hnot;push Not at hnot;exact c9 u hu hnot.1 hnot.2 c d4
      . rintro (rfl | rfl)
        . exact⟨hu0,halt0⟩
        . exact⟨a7,a9⟩
    refine⟨by rw[d3,card_pair a8],fun u hu c' d4=>?_⟩
    by_cases h1:u=u0
    . subst h1;exact D49 d4 halt0
    . by_cases h2:u=v0
      . subst h2;exact D49 d4 a9
      . exact absurd d4 (c9 u hu h1 h2 c')
  by_cases hdup:∃ v0∈τ,|lab v0|=|lab u0|
  . obtain⟨v0,hv0,b4⟩:=hdup;have a7:v0∈σ:=mem_of_mem_erase hv0
    have d5:lab u0=lab v0:=by
      rcases abs_eq_abs.mp b4.symm with h | h
      . exact h
      . exfalso;exact hnocomp u0 hu0 v0 a7 (by omega)
    refine a2 v0 hv0 (by rw[d5])
      (fun _ _ h=>by omega) (fun _ _ h=>by omega)
      (fun w hw hne habsw=>hne (halt0.2.1 w hw v0 hv0 (habsw.trans b4.symm)))
  . push Not at hdup
    have d6:∀ x∈σ,∀ y∈σ,|lab x|=|lab y|->x=y:=by
      intro x hx y hy b4;rw[<- a0] at hx hy
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      . rfl
      . exact absurd b4.symm (hdup y hy)
      . exact absurd b4 (hdup x hx)
      . exact halt0.2.1 x hx y hy b4
    let d7:=τ.filter fun w=>|lab w| < |lab u0|
    let d8:=τ.filter fun w=>|lab u0| < |lab w|
    by_cases hbel:d7.Nonempty
    . obtain⟨v_lo,d9,e0⟩:=exists_max_image d7 (fun w=>|lab w|) hbel;have e1:v_lo∈τ:=(mem_filter.mp d9).1;have e2 : |lab v_lo| < |lab u0|:=(mem_filter.mp d9).2
      have e3:∀ w∈σ,¬ (|lab v_lo| < |lab w|/\|lab w| < |lab u0|):=by
        intro w hw ⟨h1,h2⟩;rw[<- a0] at hw
        rcases mem_insert.mp hw with rfl | hw
        . omega
        . have:=e0 w (mem_filter.mpr ⟨hw,h2⟩);omega
      by_cases hsgn_lo:decide (0 < lab u0)=decide (0 < lab v_lo)
      . exact a2 v_lo e1 hsgn_lo (fun _ _ h=>by omega) e3
          (fun w hw _=>hdup w hw)
      ·
        by_cases habv:d8.Nonempty
        . obtain⟨v_hi,e4,e5⟩:=exists_min_image d8 (fun w=>|lab w|) habv;have e6:v_hi∈τ:=(mem_filter.mp e4).1;have e7 : |lab u0| < |lab v_hi|:=(mem_filter.mp e4).2
          have e8:∀ w∈σ,¬ (|lab u0| < |lab w|/\|lab w| < |lab v_hi|):=by
            intro w hw ⟨h1,h2⟩;rw[<- a0] at hw
            rcases mem_insert.mp hw with rfl | hw
            . omega
            . have:=e5 w (mem_filter.mpr ⟨hw,h1⟩);omega
          have e9:∀ w∈τ,¬ (|lab v_lo| < |lab w|/\|lab w| < |lab v_hi|):=by
            intro w hw ⟨h1,h2⟩
            rcases lt_trichotomy |lab w| |lab u0| with hlt | heq | hgt
            . exact e3 w (mem_of_mem_erase hw) ⟨h1,hlt⟩
            . exact hdup w hw heq
            . exact e8 w (mem_of_mem_erase hw) ⟨hgt,h2⟩
          have f0:=D53 halt0 e1 e6 (e2.trans e7) e9
          have f1:decide (0 < lab u0)=decide (0 < lab v_hi):=by
            generalize h1:decide (0 < lab u0)=b1 at hsgn_lo ⊢;generalize h2:decide (0 < lab v_lo)=b2 at hsgn_lo f0;generalize h3:decide (0 < lab v_hi)=b3 at f0 ⊢
            cases b1 <;> cases b2 <;> cases b3 <;> first | rfl | exact absurd rfl hsgn_lo | exact absurd rfl f0
          exact a2 v_hi e6 f1 e8 (fun _ _ h=>by omega)
            (fun w hw _=>hdup w hw)
        ·
          exfalso;apply hnot_alt;refine⟨c,⟨u0,hu0⟩,d6,fun x hx=>?_⟩
          have f2:∀ w∈τ,|lab w| < |lab u0|:=by intro w hw;by_contra hge;exact habv ⟨w,mem_filter.mpr ⟨hw,lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (hdup w hw))⟩⟩
          rw[<- a0] at hx
          rcases mem_insert.mp hx with hx0 | hx
          . rw[hx0]
            have h1:(σ.filter fun w=>|lab w| < |lab u0|)=insert v_lo (τ.filter fun w=>|lab w| < |lab v_lo|):=by
              ext w;simp only[mem_filter,mem_insert];constructor
              . rintro⟨hw,hlt⟩;rw[<- a0] at hw
                rcases mem_insert.mp hw with rfl | hw
                . exact absurd hlt (lt_irrefl _)
                . by_cases hEq:w=v_lo
                  . left;exact hEq
                  . right;have hle:=e0 w (mem_filter.mpr ⟨hw,hlt⟩);exact⟨hw,lt_of_le_of_ne hle fun h=>hEq (halt0.2.1 w hw v_lo e1 h)⟩
              . rintro (rfl | ⟨hw,hlt⟩)
                . exact⟨mem_of_mem_erase e1,e2⟩
                . exact⟨mem_of_mem_erase hw,hlt.trans e2⟩
            have f3:(σ.filter fun w=>|lab w| < |lab u0|).card=(τ.filter fun w=>|lab w| < |lab v_lo|).card+1:=by rw[h1,card_insert_of_notMem (by simp)]
            rw[f3];have f4:=halt0.2.2 v_lo e1
            by_cases ho:Odd (τ.filter fun w=>|lab w| < |lab v_lo|).card
            . have hnot:¬ Odd ((τ.filter fun w=>|lab w| < |lab v_lo|).card+1):=by
                rcases ho with ⟨k,hk⟩;intro ⟨j,hj⟩;omega
              rw[decide_eq_false hnot];rw[decide_eq_true ho] at f4;generalize hbu:decide (0 < lab u0)=bu at hsgn_lo ⊢;generalize hbv:decide (0 < lab v_lo)=bv at hsgn_lo f4
              cases c <;> cases bu <;> cases bv <;> simp at hsgn_lo f4 ⊢
            . have f5:Odd ((τ.filter fun w=>|lab w| < |lab v_lo|).card+1):=by
                rw[Nat.not_odd_iff_even] at ho;rcases ho with ⟨k,hk⟩;exact⟨k,by omega⟩
              rw[decide_eq_true f5];rw[decide_eq_false ho] at f4;generalize hbu:decide (0 < lab u0)=bu at hsgn_lo ⊢;generalize hbv:decide (0 < lab v_lo)=bv at hsgn_lo f4
              cases c <;> cases bu <;> cases bv <;> simp at hsgn_lo f4 ⊢
          . have hfc:=D51 lab σ u0 x hu0;rw[if_neg (not_lt.mpr (f2 x hx).le),add_zero] at hfc;rw[<- hfc];exact halt0.2.2 x hx
    ·
      have f6:∀ w∈τ,|lab u0| < |lab w|:=by intro w hw;by_contra hle;exact hbel ⟨w,mem_filter.mpr ⟨hw,lt_of_le_of_ne (not_lt.mp hle) (hdup w hw)⟩⟩
      obtain⟨v_min,f7,f8⟩:=exists_min_image τ (fun w=>|lab w|) halt0.1
      have f9:∀ w∈σ,¬ (|lab u0| < |lab w|/\|lab w| < |lab v_min|):=by
        intro w hw ⟨_,h2⟩;rw[<- a0] at hw
        rcases mem_insert.mp hw with rfl | hw
        . exact absurd (f6 v_min f7) (by omega)
        . have:=f8 w hw;omega
      by_cases hsgn_min:decide (0 < lab u0)=decide (0 < lab v_min)
      . exact a2 v_min f7 hsgn_min f9
          (fun _ _ h=>absurd (f6 v_min f7) (by omega))
          (fun w hw _=>hdup w hw)
      ·
        exfalso;apply hnot_alt;refine⟨!c,⟨u0,hu0⟩,d6,fun x hx=>?_⟩
        have g0:decide (0 < lab v_min)=c:=by
          have h:=halt0.2.2 v_min f7
          have g1:(τ.filter fun w=>|lab w| < |lab v_min|)=∅:=by rw[filter_eq_empty_iff];intro w hw;exact not_lt.mpr (f8 w hw)
          rw[g1,card_empty] at h;simpa using h
        rw[<- a0] at hx
        rcases mem_insert.mp hx with hx0 | hx
        . rw[hx0]
          have g1:(σ.filter fun w=>|lab w| < |lab u0|)=∅:=by
            rw[filter_eq_empty_iff];intro w hw;rw[<- a0] at hw
            rcases mem_insert.mp hw with rfl | hw
            . exact lt_irrefl _
            . exact not_lt.mpr (f6 w hw).le
          rw[g1,card_empty];rw[g0] at hsgn_min
          generalize hbu:decide (0 < lab u0)=bu at hsgn_min ⊢
          cases c <;> cases bu <;> simp at hsgn_min ⊢
        . have hfc:=D51 lab σ u0 x hu0;rw[if_pos (f6 x hx)] at hfc;rw[<- hfc,halt0.2.2 x hx]
          by_cases ho:Odd (τ.filter fun w=>|lab w| < |lab x|).card
          . have hnot:¬ Odd ((τ.filter fun w=>|lab w| < |lab x|).card+1):=by
              rcases ho with ⟨k,hk⟩;intro ⟨j,hj⟩;omega
            rw[decide_eq_true ho,decide_eq_false hnot];cases c <;> rfl
          . have f5:Odd ((τ.filter fun w=>|lab w| < |lab x|).card+1):=by
              rw[Nat.not_odd_iff_even] at ho;rcases ho with ⟨k,hk⟩;exact⟨k,by omega⟩
            rw[decide_eq_false ho,decide_eq_true f5];cases c <;> rfl
def D55 (n m:ℕ) (lab:(Fin (n+1)->ℤ)->ℤ) (σ : Finset (Fin (n+1)->ℤ)):Prop:=D17 n m σ ∧ ((σ.card=D27 σ/\D48 lab σ (D30 σ)) ∨ (σ.card=D27 σ+1/\¬ (∃ b,D48 lab σ b) ∧ ∃ u∈σ,D48 lab (σ.erase u) (D30 σ)) ∨ (σ.card=D27 σ+1/\∃ b,D48 lab σ b))
def D56 (lab:(Fin (n+1)->ℤ)->ℤ) (τ σ : Finset (Fin (n+1)->ℤ)):Prop:=τ ⊂ σ/\σ.card=τ.card+1/\σ.card=D27 σ+1/\D48 lab τ (D30 σ)
def D57 {n:ℕ} (lab:(Fin (n+1)->ℤ)->ℤ) (σ τ : Finset (Fin (n+1)->ℤ)):Prop:=D56 lab σ τ\/D56 lab τ σ
theorem D58 {n m:ℕ} (hn:1<=n) (hk:KuhnProperties n m)
    (lab:(Fin (n+1)->ℤ)->ℤ)
    (hodd:∀ v∈D0 n m,lab (-v)=-lab v)
    (hrange:∀ v∈D0 n m,1<=|lab v|/\|lab v|<=n) :
    ∃ u v,D17 n m {u,v}/\lab u+lab v=0:=by
  by_contra hnocomp;push Not at hnocomp
  have a1:∀ {σ},D17 n m σ->∀ u∈σ,∀ v∈σ,lab u+lab v≠0:=by
    intro σ hσ u hu v hv
    have a2:({u,v}:Finset _)⊆σ:=by
      intro x hx;rcases mem_insert.mp hx with rfl | hx
      . exact hu
      . rw[mem_singleton.mp hx];exact hv
    exact hnocomp u v (hk.isKuhn_subset hσ (Finset.insert_nonempty _ _) a2)
  have hnz:∀ v∈D0 n m,lab v≠0:=fun v hv h0=>by have:=(hrange v hv).1;rw[h0,abs_zero] at this;omega
  have a3:∀ σ,D17 n m σ->σ.card=n+1->¬ ∃ b,D48 lab σ b:=by
    rintro σ hσ a4 ⟨b,a5⟩
    have a6 : σ.image (fun v=>|lab v|)⊆Finset.Icc (1:ℤ) n:=by
      intro x hx
      rcases mem_image.mp hx with ⟨v,hv,rfl⟩
      exact mem_Icc.mpr (hrange v (hσ.2.1 v hv))
    have hle : σ.card<=(Finset.Icc (1:ℤ) n).card:=by
      calc σ.card=(σ.image (fun v=>|lab v|)).card:=(Finset.card_image_of_injOn fun u hu v hv h=>a5.2.1 u hu v hv h).symm
        _<=(Finset.Icc (1:ℤ) n).card:=card_le_card a6
    rw[Int.card_Icc] at hle;omega
  have a7:∀ σ : Finset (Fin (n+1)->ℤ),(σ.image (-·)).image (-·)=σ:=by intro σ;rw[Finset.image_image];simp
  have a8:∀ σ : Finset (Fin (n+1)->ℤ),(σ.image (-·)).card=σ.card:=fun σ=>card_image_of_injective σ neg_injective
  have a9:∀ {σ},D55 n m lab σ->D55 n m lab (σ.image (-·)):=by
    intro σ ⟨hσ,b0⟩;refine⟨hk.isKuhn_neg hσ,?_⟩
    have b1:∀ v∈σ,lab (-v)=-lab v:=fun v hv=>hodd v (hσ.2.1 v hv);have b2:∀ v∈σ,lab v≠0:=fun v hv=>hnz v (hσ.2.1 v hv);rw[a8,hk.carrierDim_neg,hk.carrierSign_neg hσ]
    rcases b0 with ⟨hc,a5⟩ | ⟨hc,hnot,u,hu,haltu⟩ | ⟨hc,b,a5⟩
    . left;exact⟨hc,(D50 b1 b2).mpr a5⟩
    . right;left;refine⟨hc,?_,-u,mem_image_of_mem _ hu,?_⟩
      . rintro⟨b,hb⟩;have hb':D48 lab (σ.image (-·)) (!(!b)):=by simpa using hb
        exact hnot ⟨!b,(D50 b1 b2).mp hb'⟩
      . have her:(σ.image (-·)).erase (-u)=(σ.erase u).image (-·):=(Finset.image_erase neg_injective σ u).symm;rw[her];exact (D50 (fun v hv=>b1 v (mem_of_mem_erase hv)) (fun v hv=>b2 v (mem_of_mem_erase hv))).mpr haltu
    . right;right;exact⟨hc,!b,(D50 b1 b2).mpr a5⟩
  have b3:∀ {τ σ},D17 n m σ->D56 lab τ σ →
      D56 lab (τ.image (-·)) (σ.image (-·)):=by
    intro τ σ hσ ⟨hss,hc1,hc2,a5⟩;have b4:∀ v∈τ,lab (-v)=-lab v:=fun v hv=>hodd v (hσ.2.1 v (hss.1 hv));have b5:∀ v∈τ,lab v≠0:=fun v hv=>hnz v (hσ.2.1 v (hss.1 hv))
    refine⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_subset_image hss.1,fun heq=>hss.2 (by rw[<- a7 τ,<- a7 σ,heq])⟩,
      by rw[a8,a8];exact hc1,
      by rw[a8,hk.carrierDim_neg];exact hc2,
      by rw[hk.carrierSign_neg hσ];exact (D50 b4 b5).mpr a5⟩
  let b6:=(D0 n m).powerset;let V_G:=b6.filter (D55 n m lab);let V_Q:=V_G.filter fun σ=>D30 σ=true
  have b7:∀ σ,σ∈V_G↔D55 n m lab σ:=fun σ=>by simp only[V_G,b6,mem_filter,Finset.mem_powerset,and_iff_right_iff_imp];intro h v hv;exact h.1.2.1 v hv
  let Q:SimpleGraph {σ // σ∈V_Q} :=
    { Adj:=fun a b=>D57 lab a.1 b.1\/D57 lab a.1 (b.1.image (-·))
      symm:=⟨fun a b hab=>by
        have ha:D55 n m lab a.1:=(b7 a.1).mp (mem_filter.mp a.2).1;have hb:D55 n m lab b.1:=(b7 b.1).mp (mem_filter.mp b.2).1
        rcases hab with (h | h) | (h | h)
        . left;right;exact h
        . left;left;exact h
        . right;right;have h1:=b3 (hk.isKuhn_neg hb.1) h;rwa[a7] at h1
        . right;left;have h1:=b3 ha.1 h;rwa[a7] at h1⟩
      loopless:=⟨fun a ha=>by
        rcases ha with (h | h) | (h | h)
        . exact h.1.2 Subset.rfl
        . exact h.1.2 Subset.rfl
        . have:=h.2.1;rw[a8] at this;omega
        . have:=h.2.1;rw[a8] at this;omega⟩ }
  have b8:∀ {σ},D17 n m σ->Disjoint σ (σ.image (-·)):=by
    intro σ hσ;rw[disjoint_left];intro v hv b9
    rcases mem_image.mp b9 with ⟨u,hu,huv⟩
    have hsc:=hσ.2.2.1 u hu v hv;rw[<- huv] at hsc;exact hk.not_signCompat_neg (hσ.2.1 u hu) hsc
  have c0:∀ a:{σ // σ∈V_Q},Q.degree a=(V_G.filter (D57 lab a.1)).card:=by
    intro a;rw[SimpleGraph.degree];let f:Finset (Fin (n+1)->ℤ)->Finset (Fin (n+1)->ℤ):=fun τ=>if D30 τ then τ else τ.image (-·)
    have c3:∀ τ∈V_G.filter (D57 lab a.1),f τ∈V_Q:=by
      intro τ ht;have c4:=(b7 τ).mp (mem_filter.mp ht).1;simp only[f,V_Q,mem_filter,b7]
      by_cases hs:D30 τ=true
      . simp[hs,c4]
      . have hsf:D30 τ=false:=by cases h:D30 τ <;> simp_all
        simp only[hsf,Bool.false_eq_true,↓reduceIte,hk.carrierSign_neg c4.1];exact⟨a9 c4,rfl⟩
    refine (Finset.card_bij (fun τ ht=>(⟨f τ,c3 τ ht⟩:{σ // σ∈V_Q})) ?_ ?_ ?_).symm
    . intro τ ht;have c5:=(mem_filter.mp ht).2;rw[SimpleGraph.mem_neighborFinset];change D57 lab a.1 (f τ)\/D57 lab a.1 ((f τ).image (-·))
      by_cases hs:D30 τ=true
      . left;simp[f,hs,c5]
      . have hsf:D30 τ=false:=by cases h:D30 τ <;> simp_all
        right;simp[f,hsf,a7,c5]
    . intro t1 ht1 t2 ht2 heq;have c6:f t1=f t2:=congrArg Subtype.val heq;have h1:=(b7 t1).mp (mem_filter.mp ht1).1;have h2:=(b7 t2).mp (mem_filter.mp ht2).1;have ha1:=(b7 a.1).mp (mem_filter.mp a.2).1;have c7:=(mem_filter.mp ht1).2;have c8:=(mem_filter.mp ht2).2
      have c9:t1≠t2.image (-·):=by
        intro b9;subst b9
        have d0:(a.1⊆t2\/t2⊆a.1)/\(a.1⊆t2.image (-·)\/t2.image (-·)⊆a.1):=by
          constructor
          . rcases c8 with h | h;exact Or.inl h.1.1;exact Or.inr h.1.1
          . rcases c7 with h | h;exact Or.inl h.1.1;exact Or.inr h.1.1
        rcases d0 with ⟨h_a_t | h_t_a,h_a_nt | h_nt_a⟩
        . obtain⟨v,hv⟩:=ha1.1.1;exact disjoint_left.mp (b8 h2.1) (h_a_t hv) (h_a_nt hv)
        . have d1:t2.image (-·)⊆t2:=h_nt_a.trans h_a_t;obtain⟨v,hv⟩:=(hk.isKuhn_neg h2.1).1;exact disjoint_left.mp (b8 h2.1) (d1 hv) hv
        . have d1:t2⊆t2.image (-·):=h_t_a.trans h_a_nt;obtain⟨v,hv⟩:=h2.1.1;exact disjoint_left.mp (b8 h2.1) hv (d1 hv)
        . obtain⟨v,hv⟩:=h2.1.1
          exact disjoint_left.mp (b8 ha1.1) (h_t_a hv)
            (by rw[<- neg_neg v];exact mem_image_of_mem _ (h_nt_a (mem_image_of_mem _ hv)))
      dsimp only[f] at c6
      by_cases hs1:D30 t1=true <;> by_cases hs2:D30 t2=true
      . simp only[hs1,hs2,↓reduceIte] at c6;exact c6
      . simp only[hs1,hs2,↓reduceIte] at c6;exact absurd c6 c9
      . have d2:D30 t1=false:=by cases h:D30 t1 <;> simp_all
        simp only[d2,Bool.false_eq_true,hs2,↓reduceIte] at c6;exact absurd (by rw[<- c6,a7]) c9
      . have d2:D30 t1=false:=by cases h:D30 t1 <;> simp_all
        have d3:D30 t2=false:=by cases h:D30 t2 <;> simp_all
        simp only[d2,d3,Bool.false_eq_true,↓reduceIte] at c6;rw[<- a7 t1,c6,a7]
    . intro b hb;rw[SimpleGraph.mem_neighborFinset] at hb;change D57 lab a.1 b.1\/D57 lab a.1 (b.1.image (-·)) at hb;have hbG:=(b7 b.1).mp (mem_filter.mp b.2).1;have hbs:D30 b.1=true:=(mem_filter.mp b.2).2
      rcases hb with h | h
      . refine⟨b.1,mem_filter.mpr ⟨(b7 b.1).mpr hbG,h⟩,?_⟩
        ext1;simp[f,hbs]
      . refine⟨b.1.image (-·),mem_filter.mpr ⟨(b7 _).mpr (a9 hbG),h⟩,?_⟩
        ext1;simp[f,hk.carrierSign_neg hbG.1,hbs,a7]
  let e0:Fin (n+1)->ℤ:=fun i=>if i=0 then (m:ℤ) else 0
  have d4:e0∈D0 n m:=by
    rw[D1];rw[Finset.sum_eq_single (0:Fin (n+1))]
    . simp only[e0,↓reduceIte];exact abs_of_nonneg (Nat.cast_nonneg m)
    . intro i _ hi;simp[e0,hi]
    . intro h;exact absurd (mem_univ 0) h
  have d5:D17 n m {e0}:=by
    refine⟨Finset.singleton_nonempty e0,?_,?_,?_,?_⟩
    . intro v hv;rw[mem_singleton.mp hv];exact d4
    . intro u hu v hv i;rw[mem_singleton.mp hu,mem_singleton.mp hv];exact mul_self_nonneg _
    . intro u hu v hv;rw[mem_singleton.mp hu,mem_singleton.mp hv];left;intro j;exact le_rfl
    . intro u hu v hv j;rw[mem_singleton.mp hu,mem_singleton.mp hv];omega
  have d6:D27 {e0}=0:=by
    apply Nat.eq_zero_of_le_zero;unfold D27;refine Finset.sup_le fun i hi=>?_
    obtain⟨v,hv,hne⟩:=(mem_filter.mp hi).2;rw[mem_singleton.mp hv] at hne
    by_cases hi0:i=0
    . rw[hi0];rfl
    . simp[e0,hi0] at hne
  have d7:D30 {e0}=true:=by
    unfold D30;refine decide_eq_true ⟨e0,Finset.mem_singleton_self _,?_⟩
    have hm1:=hk.hm;have:(⟨D27 {e0},Nat.lt_succ_of_le (D28 {e0})⟩:Fin (n+1))=0:=Fin.ext d6;rw[this];simp only[e0,↓reduceIte];omega
  have d8:D48 lab {e0} (decide (0 < lab e0)):=by
    refine⟨Finset.singleton_nonempty e0,fun u hu v hv _=>by
      rw[mem_singleton.mp hu,mem_singleton.mp hv],fun u hu=>?_⟩
    rw[mem_singleton.mp hu];have d9:(({e0}:Finset _).filter fun w=>|lab w| < |lab e0|)=∅:=by simp
    rw[d9,card_empty];simp
  have e1:({e0}:Finset (Fin (n+1)->ℤ))∈V_Q:=by simp only[V_Q,mem_filter,b7,d7,and_true];exact⟨d5,Or.inr (Or.inr ⟨by rw[card_singleton,d6],_,d8⟩)⟩
  have e2:∀ σ∈V_Q,D27 σ=0->σ={e0}:=by
    intro σ hσ e3;have e4:=(b7 σ).mp (mem_filter.mp hσ).1;have e5:D30 σ=true:=(mem_filter.mp hσ).2
    have e6:∀ v∈σ,∀ i:Fin (n+1),0 < i.val->v i=0:=fun v hv i hi =>
      hk.eq_zero_of_carrierDim_lt hv i (by omega)
    have e7 : σ.card=1:=by have hle:=hk.card_le_carrierDim_add_one e4.1 (Nat.zero_le n) e6;have hge:=card_pos.mpr e4.1.1;omega
    obtain⟨v,rfl⟩:=Finset.card_eq_one.mp e7;have e8:=e4.1.2.1 v (Finset.mem_singleton_self v)
    have e9:0 < v 0:=by unfold D30 at e5;have hex:=of_decide_eq_true e5;obtain⟨u,hu,hp⟩:=hex;rw[mem_singleton.mp hu] at hp;have f0:(⟨D27 {v},Nat.lt_succ_of_le (D28 {v})⟩:Fin (n+1))=0:=Fin.ext e3;rwa[f0] at hp
    have f1:v=e0:=by
      ext i
      by_cases hi0:i=0
      . subst hi0;have f2:=D1.mp e8;rw[Finset.sum_eq_single (0:Fin (n+1))] at f2
        . simp only[e0,↓reduceIte];rw[abs_of_pos e9] at f2;exact f2
        . intro j _ hj;have:0 < j.val:=Nat.pos_of_ne_zero fun h=>hj (Fin.ext h);simp[e6 v (Finset.mem_singleton_self v) j this]
        . intro h;exact absurd (mem_univ 0) h
      . have:0 < i.val:=Nat.pos_of_ne_zero fun h=>hi0 (Fin.ext h);simp[e0,hi0,e6 v (Finset.mem_singleton_self v) i this]
    rw[f1]
  have f3:∀ {σ τ},D17 n m σ->σ.card=D27 σ+1 →
      τ ⊂ σ->σ.card=τ.card+1->D48 lab τ (D30 σ)->τ∈V_G:=by
    intro σ τ hσ f4 hss a4 a5;set d:=D27 σ;have f5:D17 n m τ:=hk.isKuhn_subset hσ a5.1 hss.1
    have f6:∀ u∈τ,∀ i:Fin (n+1),d < i.val->u i=0:=fun u hu i hi =>
      hk.eq_zero_of_carrierDim_lt (hss.1 hu) i hi
    have f7:1<=d:=by have:=card_pos.mpr a5.1;omega
    have f8:D27 τ<=d:=by unfold D27;refine Finset.sup_le fun i hi=>?_;obtain⟨u,hu,hne⟩:=(mem_filter.mp hi).2;by_contra hgt;exact hne (f6 u hu i (by omega))
    have f9:d-1<=D27 τ:=by
      have hle:=hk.card_le_carrierDim_add_one f5 (D28 τ) fun u hu i hi =>
        hk.eq_zero_of_carrierDim_lt hu i hi
      omega
    rw[b7];refine⟨f5,?_⟩
    by_cases hdim_eq:D27 τ=d
    . left
      have ⟨w,hw_not,hw_ins⟩:∃ w,w ∉ τ/\insert w τ=σ:=by
        obtain⟨w,hws,hwt⟩:=Finset.exists_of_ssubset hss;refine⟨w,hwt,Finset.eq_of_subset_of_card_le ?_ ?_⟩
        . exact Finset.insert_subset hws hss.1
        . rw[card_insert_of_notMem hwt];omega
      have g0:w∈D38 n m d τ:=by refine mem_filter.mpr ⟨hσ.2.1 w (hw_ins ▸ mem_insert_self w τ),hw_not,fun i hi=>hk.eq_zero_of_carrierDim_lt (hw_ins ▸ mem_insert_self w τ) i hi,hw_ins.symm ▸ hσ⟩
      have g1:=(hk.card_cofacets_eq_two f7 (D28 σ) f5 (by omega) f6).2.1 hdim_eq w g0
      rw[hw_ins] at g1;exact⟨by omega,by rw[<- g1.2];exact a5⟩
    . right;right;have g2:D27 τ=d-1:=by omega
      exact⟨by omega,D30 σ,a5⟩
  have g3:∀ {d τ w},1<=d->d<=n->D17 n m τ->τ.card=d →
      w∈D38 n m d τ->D27 (insert w τ)=d →
      D48 lab τ (D30 (insert w τ))->insert w τ∈V_G:=by
    intro d τ w _ _ _ a4 hw g4 a5;have hw':=mem_filter.mp hw;rw[b7];refine⟨hw'.2.2.2,?_⟩
    have g5:(insert w τ).card=d+1:=by rw[card_insert_of_notMem hw'.2.1,a4]
    by_cases halt_ins:∃ b,D48 lab (insert w τ) b
    . right;right;exact⟨by omega,halt_ins⟩
    . right;left;refine⟨by omega,halt_ins,w,mem_insert_self w τ,?_⟩
      rwa[erase_insert hw'.2.1]
  have g6:∀ a:{σ // σ∈V_Q},Q.degree a=if a.1={e0} then 1 else 2:=by
    intro a;rw[c0 a];have haG:=(b7 a.1).mp (mem_filter.mp a.2).1
    rcases haG.2 with ⟨hc,a5⟩ | ⟨hc,hnot,u0,hu0,halt0⟩ | ⟨hc,b,a5⟩
    ·
      set d:=D27 a.1;have hd1:1<=d:=by have:=card_pos.mpr a5.1;omega
      have g7:a.1≠{e0}:=fun h=>by
        have h0:D27 a.1=0:=by rw[h,d6]
        omega
      rw[if_neg g7];have e6:∀ u∈a.1,∀ i:Fin (n+1),d < i.val->u i=0:=fun u hu i hi=>hk.eq_zero_of_carrierDim_lt hu i hi;have g8:=hk.card_cofacets_eq_two hd1 (D28 a.1) haG.1 hc e6
      have g9:V_G.filter (D57 lab a.1)=(D38 n m d a.1).image (fun w=>insert w a.1):=by
        ext σ;simp only[mem_filter,mem_image,b7];constructor
        . rintro⟨e4,h3 | h4⟩
          . obtain⟨w,hws,hwa⟩:=Finset.exists_of_ssubset h3.1;have hc1:=h3.2.1;have hc2:=h3.2.2.1
            have h5:insert w a.1=σ:=Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hws h3.1.1) (by rw[card_insert_of_notMem hwa];omega)
            have h6:D27 σ=d:=by omega
            refine⟨w,mem_filter.mpr ⟨e4.1.2.1 w hws,hwa,fun i hi=>hk.eq_zero_of_carrierDim_lt hws i (by omega),h5.symm ▸ e4.1⟩,h5⟩
          ·
            have:=h4.2.2.1;omega
        . rintro⟨w,hw,rfl⟩;have hw':=mem_filter.mp hw;have g1:=g8.2.1 rfl w hw;have h7:D48 lab a.1 (D30 (insert w a.1)):=by rw[g1.2];exact a5
          refine⟨(b7 _).mp (g3 hd1 (D28 a.1) haG.1 hc hw g1.1 h7),Or.inl ⟨Finset.ssubset_insert hw'.2.1,card_insert_of_notMem hw'.2.1,
              by rw[card_insert_of_notMem hw'.2.1,hc,g1.1],h7⟩⟩
      rw[g9,Finset.card_image_of_injOn,g8.1];intro w1 hw1 w2 hw2_ heq;dsimp only at heq;have h1:=(mem_filter.mp hw1).2.1;have h2:=(mem_filter.mp hw2_).2.1;have hm1:w1∈insert w2 a.1:=heq ▸ mem_insert_self w1 a.1
      rcases mem_insert.mp hm1 with h | h
      . exact h
      . exact absurd h h1
    ·
      set d:=D27 a.1;have g7:a.1≠{e0}:=fun h=>hnot ⟨decide (0 < lab e0),h ▸ d8⟩;rw[if_neg g7]
      have g9:V_G.filter (D57 lab a.1)=(a.1.filter fun u=>D48 lab (a.1.erase u) (D30 a.1)).image (fun u=>a.1.erase u):=by
        ext τ;simp only[mem_filter,mem_image,b7];constructor
        . rintro⟨_,h3 | h4⟩
          . exfalso;exact hnot ⟨D30 τ,h3.2.2.2⟩
          . obtain⟨u,hua,hut⟩:=Finset.exists_of_ssubset h4.1;have her:a.1.erase u=τ:=(Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨h4.1.1,hut⟩) (by rw[card_erase_of_mem hua];have:=h4.2.1;omega)).symm
            exact⟨u,⟨hua,her.symm ▸ h4.2.2.2⟩,her⟩
        . rintro⟨u,⟨hua,haltu⟩,rfl⟩;have hss:a.1.erase u ⊂ a.1:=Finset.erase_ssubset hua;have h8:a.1.card=(a.1.erase u).card+1:=(card_erase_add_one hua).symm;exact⟨(b7 _).mp (f3 haG.1 hc hss h8 haltu),Or.inr ⟨hss,h8,hc,haltu⟩⟩
      rw[g9,Finset.card_image_of_injOn]
      . exact (D54 (a1 haG.1) hnot hu0 halt0).1
      . intro u1 hu1 u2 hu2 heq;dsimp only at heq;have h1:=(mem_filter.mp hu1).1;have h2:=(mem_filter.mp hu2).1;by_contra hne;have:u1∈a.1.erase u2:=mem_erase.mpr ⟨hne,h1⟩;rw[<- heq] at this;exact Finset.notMem_erase u1 a.1 this
    ·
      set d:=D27 a.1
      have h9:d < n:=by
        have hle:=D28 a.1;by_contra hge;have i0:d=n:=by omega
        exact a3 a.1 haG.1 (by omega) ⟨b,a5⟩
      let i1:=V_G.filter fun τ=>D56 lab τ a.1;let i2:=V_G.filter fun σ=>D56 lab a.1 σ
      have i3:Disjoint i1 i2:=by rw[disjoint_left];intro x hx1 hx2;have c1:=(mem_filter.mp hx1).2.2.1;have c2:=(mem_filter.mp hx2).2.2.1;omega
      have i4:V_G.filter (D57 lab a.1)=i1∪i2:=by ext x;simp only[mem_filter,mem_union,i1,i2,D57];tauto
      have i5:i2.card=1:=by
        have e6:∀ u∈a.1,∀ i:Fin (n+1),d+1 < i.val->u i=0:=fun u hu i hi=>hk.eq_zero_of_carrierDim_lt hu i (by omega)
        obtain⟨w1,w2,i6,i7,i8,i9,j0,j1⟩:=(hk.card_cofacets_eq_two (show 1<=d+1 by omega) (by omega) haG.1 hc e6).2.2 (by omega)
        set j2:=if b then w1 else w2
        have j3:j2∈D38 n m (d+1) a.1:=by rw[i6];dsimp only[j2];split_ifs <;> simp
        have j4:D27 (insert j2 a.1)=d+1:=by dsimp only[j2];split_ifs <;> assumption
        have j5:D30 (insert j2 a.1)=b:=by dsimp only[j2];cases b <;> simp[i9,j1]
        have j6:i2={insert j2 a.1}:=by
          ext σ;simp only[i2,mem_filter,mem_singleton,b7];constructor
          . rintro⟨e4,h3⟩;obtain⟨w,hws,hwa⟩:=Finset.exists_of_ssubset h3.1;have hc1:=h3.2.1;have hc2:=h3.2.2.1
            have h5:insert w a.1=σ:=Finset.eq_of_subset_of_card_le
              (Finset.insert_subset hws h3.1.1) (by rw[card_insert_of_notMem hwa];omega)
            have h6:D27 σ=d+1:=by omega
            have j7:w∈D38 n m (d+1) a.1:=mem_filter.mpr ⟨e4.1.2.1 w hws,hwa,fun i hi=>hk.eq_zero_of_carrierDim_lt hws i (by omega),h5.symm ▸ e4.1⟩
            have j8:D30 σ=b:=D49 h3.2.2.2 a5;rw[i6] at j7
            rcases mem_insert.mp j7 with rfl | hw2
            . rw[<- h5] at j8;rw[i9] at j8;rw[<- h5];dsimp only[j2];rw[<- j8];simp
            . have j9:w=w2:=mem_singleton.mp hw2;subst j9;rw[<- h5] at j8;rw[j1] at j8;rw[<- h5];dsimp only[j2];rw[<- j8];simp
          . rintro rfl;have hw':=mem_filter.mp j3
            have h7:D48 lab a.1 (D30 (insert j2 a.1)):=by rw[j5];exact a5
            refine⟨(b7 _).mp (g3 (by omega) (by omega) haG.1 hc j3 j4 h7),Finset.ssubset_insert hw'.2.1,card_insert_of_notMem hw'.2.1,
              by rw[card_insert_of_notMem hw'.2.1,hc,j4],h7⟩
        rw[j6,card_singleton]
      by_cases hd0:d=0
      . have k0:a.1={e0}:=e2 a.1 a.2 hd0;rw[if_pos k0,i4,Finset.card_union_of_disjoint i3,i5]
        have k1:i1=∅:=by rw[filter_eq_empty_iff];intro τ _ h3;have h1:=h3.2.1;have k2:=card_pos.mpr h3.2.2.2.1;omega
        rw[k1,card_empty,zero_add]
      . have g7:a.1≠{e0}:=fun h=>hd0 (by change D27 a.1=0;rw[h,d6])
        rw[if_neg g7,i4,Finset.card_union_of_disjoint i3,i5]
        have k3:i1=(a.1.filter fun u=>D48 lab (a.1.erase u) (D30 a.1)).image (fun u=>a.1.erase u):=by
          ext τ;simp only[i1,mem_filter,mem_image,b7];constructor
          . rintro⟨_,h3⟩;obtain⟨u,hua,hut⟩:=Finset.exists_of_ssubset h3.1;have hc1:=h3.2.1;have her:a.1.erase u=τ:=(Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨h3.1.1,hut⟩) (by rw[card_erase_of_mem hua];omega)).symm
            exact⟨u,⟨hua,her.symm ▸ h3.2.2.2⟩,her⟩
          . rintro⟨u,⟨hua,haltu⟩,rfl⟩;have hss:a.1.erase u ⊂ a.1:=Finset.erase_ssubset hua;have h8:a.1.card=(a.1.erase u).card+1:=(card_erase_add_one hua).symm;exact⟨(b7 _).mp (f3 haG.1 hc hss h8 haltu),hss,h8,hc,haltu⟩
        rw[k3,Finset.card_image_of_injOn]
        . rw[D52 a5 (by omega)]
        . intro u1 hu1 u2 hu2 heq;dsimp only at heq;have h1:=(mem_filter.mp hu1).1;have h2:=(mem_filter.mp hu2).1;by_contra hne;have:u1∈a.1.erase u2:=mem_erase.mpr ⟨hne,h1⟩;rw[<- heq] at this;exact Finset.notMem_erase u1 a.1 this
  have k4:=Q.sum_degrees_eq_twice_card_edges;let a0:{σ // σ∈V_Q}:=⟨{e0},e1⟩
  have k5 : ∑ a:{σ // σ∈V_Q},Q.degree a=1+2*(Finset.univ.erase a0).card:=by
    rw[<- Finset.add_sum_erase _ _ (mem_univ a0)];have h0:Q.degree a0=1:=by rw[g6 a0];simp[a0]
    have k6 : ∑ a∈Finset.univ.erase a0,Q.degree a=2*(Finset.univ.erase a0).card:=by
      have k7:∀ a∈Finset.univ.erase a0,Q.degree a=2:=fun a ha=>by rw[g6 a,if_neg];intro heq;exact Finset.ne_of_mem_erase ha (Subtype.ext heq)
      rw[sum_congr rfl k7,sum_const,smul_eq_mul,mul_comm]
    rw[h0,k6]
  omega
def S_L1 (n:ℕ):Set (Fin (n+1)->ℝ):={x | ∑ i:Fin (n+1),|x i|=1}
lemma D59 (n:ℕ):IsCompact (S_L1 n):=by
  have a0:IsClosed (S_L1 n):=by have a1:Continuous (fun x:Fin (n+1)->ℝ=>∑ i:Fin (n+1),|x i|):=continuous_finsetSum _ fun i _=>(continuous_apply i).abs;exact isClosed_eq a1 continuous_const
  have a2:S_L1 n⊆Set.pi Set.univ fun _:Fin (n+1)=>Set.Icc (-1:ℝ) 1:=by intro x hx i _;have hle : |x i|<=∑ j:Fin (n+1),|x j|:=single_le_sum (fun j _=>abs_nonneg (x j)) (mem_univ i);rw[hx] at hle;exact abs_le.mp hle
  exact (isCompact_univ_pi fun _=>isCompact_Icc).of_isClosed_subset a0 a2
lemma D60 (n:ℕ):(S_L1 n).Nonempty:=by
  refine⟨fun i=>if i=0 then 1 else 0,?_⟩
  change ∑ i:Fin (n+1),|if i=0 then (1:ℝ) else 0|=1;rw[Finset.sum_eq_single (0:Fin (n+1))]
  . simp
  . intro i _ hi;simp[hi]
  . intro h;exact absurd (mem_univ 0) h
theorem D61 {n:ℕ} (hn:1<=n) (hk_all:∀ m,1<=m->KuhnProperties n m)
    (f:(Fin (n+1)->ℝ)->(Fin n->ℝ)) (hf_cont:Continuous f)
    (hf_odd:∀ x,f (-x)=-f x) :
    ∃ x∈S_L1 n,f x=0:=by
  by_contra hno;push Not at hno;let g:(Fin (n+1)->ℝ)->ℝ:=fun x=>∑ i:Fin n,|f x i|
  have a0:Continuous g:=continuous_finsetSum _ fun i _=>((continuous_apply i).comp hf_cont).abs;obtain⟨x_min,a1,a2⟩:=(D59 n).exists_isMinOn (D60 n) a0.continuousOn;set a3:=g x_min
  have a4:0 < a3:=by
    have hne:f x_min≠0:=hno x_min a1
    obtain⟨i0,hi0⟩:∃ i:Fin n,f x_min i≠0:=by by_contra hall;push Not at hall;exact hne (funext hall)
    have a5:0 < |f x_min i0|:=abs_pos.mpr hi0;exact lt_of_lt_of_le a5 (single_le_sum (f:=fun j=>|f x_min j|) (fun j _=>abs_nonneg _) (mem_univ i0))
  have a6:(0:ℝ) < n:=Nat.cast_pos.mpr (by omega)
  set eps:=a3/(2*(n:ℝ));have a7:0 < eps:=by positivity
  have a8:∀ x∈S_L1 n,∃ i:Fin n,2*eps<=|f x i|:=by
    intro x hx;by_contra hall;push Not at hall;have a9:g x < ∑ _i:Fin n,(2*eps):=Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0,by omega⟩⟩) fun i _=>hall i
    have hge:a3<=g x:=a2 hx
    have b0 : ∑ _i:Fin n,(2*eps)=a3:=by rw[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];dsimp only[eps];field_simp [a6.ne']
    linarith
  have huc:UniformContinuousOn f (S_L1 n):=IsCompact.uniformContinuousOn_of_continuous (D59 n) hf_cont.continuousOn;rw[Metric.uniformContinuousOn_iff] at huc;obtain⟨d,b1,hd⟩:=huc eps a7;obtain⟨m0,hm0⟩:=exists_nat_gt (1/d);set m:=max 1 m0;have hm1:1<=m:=le_max_left _ _;have b2:(0:ℝ) < m:=Nat.cast_pos.mpr (by omega)
  have b3:(1:ℝ)/m < d:=by rw[div_lt_iff₀ b2];have h1:1/d < (m:ℝ):=lt_of_lt_of_le hm0 (Nat.cast_le.mpr (le_max_right _ _));rw[div_lt_iff₀ b1] at h1;linarith
  let b4:(Fin (n+1)->ℤ)->(Fin (n+1)->ℝ):=fun v k=>(v k:ℝ)/m
  have b5:∀ v∈D0 n m,b4 v∈S_L1 n:=by
    intro v hv;change ∑ k:Fin (n+1),|(v k:ℝ)/m|=1;simp_rw[abs_div,abs_of_pos b2,<- Finset.sum_div]
    have b6 : ∑ k:Fin (n+1),|(v k:ℝ)|=(m:ℝ):=by
      have b7:=D1.mp hv;have b8:((∑ k:Fin (n+1),|v k| : ℤ):ℝ)=(m:ℝ):=by exact_mod_cast b7
      push_cast at b8;exact b8
    rw[b6,div_self b2.ne']
  have b9:∀ v,b4 (-v)=-b4 v:=fun v=>by ext k;simp[b4,neg_div]
  let c0:(Fin (n+1)->ℤ)->ℕ:=fun v =>
    if h:∃ i:ℕ,∃ hi:i < n,2*eps<=|f (b4 v) ⟨i,hi⟩| then Nat.find h else 0
  have c1:∀ v∈D0 n m,∃ hi:c0 v < n,2*eps<=|f (b4 v) ⟨c0 v,hi⟩|:=by intro v hv;obtain⟨i,hi⟩:=a8 (b4 v) (b5 v hv);have hex:∃ k:ℕ,∃ hk:k < n,2*eps<=|f (b4 v) ⟨k,hk⟩|:=⟨i.val,i.isLt,hi⟩;simp only[c0,dif_pos hex];exact Nat.find_spec hex
  have c2:∀ v,c0 (-v)=c0 v:=by
    intro v
    have c3:∀ k:ℕ,(∃ hk:k < n,2*eps<=|f (b4 (-v)) ⟨k,hk⟩|)↔(∃ hk:k < n,2*eps<=|f (b4 v) ⟨k,hk⟩|):=fun k=>by simp[b9,hf_odd]
    dsimp only[c0]
    have c4:(∃ k:ℕ,∃ hk:k < n,2*eps<=|f (b4 (-v)) ⟨k,hk⟩|)↔(∃ k:ℕ,∃ hk:k < n,2*eps<=|f (b4 v) ⟨k,hk⟩|):=by simp[c3]
    split_ifs with h1 h2 h2
    . exact le_antisymm
        (Nat.find_min' h1 ((c3 _).mpr (Nat.find_spec h2)))
        (Nat.find_min' h2 ((c3 _).mp (Nat.find_spec h1)))
    . exact absurd (c4.mp h1) h2
    . exact absurd (c4.mpr h2) h1
    . rfl
  let lab:(Fin (n+1)->ℤ)->ℤ:=fun v =>
    if h:c0 v < n then
      if 0 < f (b4 v) ⟨c0 v,h⟩ then ((c0 v+1:ℕ):ℤ) else -((c0 v+1:ℕ):ℤ)
    else 1
  have c5:∀ v∈D0 n m,1<=|lab v|/\|lab v|<=n:=by intro v hv;obtain⟨hi,_⟩:=c1 v hv;simp only[lab,dif_pos hi];split_ifs <;> simp only[abs_neg,Nat.cast_add,Nat.cast_one] <;> rw[abs_of_nonneg (by positivity:(0:ℤ)<=(c0 v:ℤ)+1)] <;> omega
  have c6:∀ v∈D0 n m,lab (-v)=-lab v:=by
    intro v hv;obtain⟨hi,c7⟩:=c1 v hv;have hi':c0 (-v) < n:=by rw[c2];exact hi
    simp only[lab,dif_pos hi,dif_pos hi']
    have b0:f (b4 (-v)) ⟨c0 (-v),hi'⟩=-f (b4 v) ⟨c0 v,hi⟩:=by have c8:(⟨c0 (-v),hi'⟩:Fin n)=⟨c0 v,hi⟩:=Fin.ext (c2 v);rw[c8,b9,hf_odd];rfl
    rw[b0,c2];have hne:f (b4 v) ⟨c0 v,hi⟩≠0:=fun h0=>by rw[h0,abs_zero] at c7;linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    . rw[if_pos (neg_pos.mpr hlt),if_neg (not_lt.mpr hlt.le),neg_neg]
    . rw[if_neg (not_lt.mpr (neg_nonpos.mpr hgt.le)),if_pos hgt]
  obtain⟨u,v,c9,d0⟩:=D58 hn (hk_all m hm1) lab c6 c5;have d1:u∈D0 n m:=c9.2.1 u (mem_insert_self _ _);have d2:v∈D0 n m:=c9.2.1 v (mem_insert_of_mem (Finset.mem_singleton_self _));obtain⟨hiu,d3⟩:=c1 u d1;obtain⟨hiv,d4⟩:=c1 v d2
  have c8:c0 u=c0 v:=by
    have d5 : |lab u|=|lab v|:=by rw[show lab u=-lab v by omega,abs_neg]
    simp only[lab,dif_pos hiu,dif_pos hiv] at d5;split_ifs at d5 <;> simp only[abs_neg,Int.abs_natCast] at d5 <;> omega
  let i0:Fin n:=⟨c0 u,hiu⟩
  have d6:2*eps<=|f (b4 v) i0|:=by have d7:(⟨c0 v,hiv⟩:Fin n)=i0:=Fin.ext c8.symm;rwa[d7] at d4
  have d8:(0 < f (b4 u) i0/\¬ (0 < f (b4 v) i0)) ∨ (¬ (0 < f (b4 u) i0)/\0 < f (b4 v) i0):=by
    simp only[lab,dif_pos hiu,dif_pos hiv] at d0;have d9:f (b4 v) ⟨c0 v,hiv⟩=f (b4 v) i0:=by congr 1;exact Fin.ext c8.symm
    rw[d9] at d0;split_ifs at d0 with h1 h2 h2
    . omega
    . exact Or.inl ⟨h1,h2⟩
    . exact Or.inr ⟨h1,h2⟩
    . omega
  have e0:4*eps<=|f (b4 u) i0-f (b4 v) i0|:=by
    rcases d8 with ⟨hu_pos,hv_np⟩ | ⟨hu_np,hv_pos⟩
    . have e1:f (b4 v) i0<=0:=not_lt.mp hv_np;rw[abs_of_pos hu_pos] at d3;rw[abs_of_nonpos e1] at d6;rw[abs_of_nonneg (by linarith)]
      linarith
    . have e2:f (b4 u) i0<=0:=not_lt.mp hu_np;rw[abs_of_nonpos e2] at d3;rw[abs_of_pos hv_pos] at d6;rw[abs_of_nonpos (by linarith)]
      linarith
  have e3:dist (b4 u) (b4 v) < d:=by
    refine lt_of_le_of_lt ?_ b3
    rw[dist_pi_le_iff (by positivity)]
    intro k;rw[Real.dist_eq]
    have hdk:=(hk_all m hm1).dist_le_one c9 u (mem_insert_self _ _)
      v (mem_insert_of_mem (Finset.mem_singleton_self _)) k
    have e4 : |(u k:ℝ)-(v k:ℝ)|<=1:=by exact_mod_cast hdk
    simp only[b4,<- sub_div,abs_div,abs_of_pos b2];exact div_le_div_of_nonneg_right e4 b2.le
  have e5:=hd (b4 u) (b5 u d1) (b4 v) (b5 v d2) e3
  have e6 : |f (b4 u) i0-f (b4 v) i0| < eps:=by
    calc |f (b4 u) i0-f (b4 v) i0|=dist (f (b4 u) i0) (f (b4 v) i0):=(Real.dist_eq _ _).symm
      _<=dist (f (b4 u)) (f (b4 v)):=dist_le_pi_dist _ _ i0
      _ < eps:=e5
  linarith
noncomputable def D62 (f:P2) (x y:ℝ):ℝ:=MvPolynomial.eval ![x,y] f
lemma D63 (f:P2):Continuous (fun p:R2=>D62 f p.1 p.2):=by
  induction f using MvPolynomial.induction_on with
  | C r=>simpa[D62] using continuous_const
  | add p q hp hq =>
    have:(fun x:R2=>D62 (p+q) x.1 x.2)=fun x=>D62 p x.1 x.2+D62 q x.1 x.2:=by ext x;simp[D62]
    rw[this];exact hp.add hq
  | mul_X p i hp =>
    have:(fun x:R2=>D62 (p*MvPolynomial.X i) x.1 x.2)=fun x=>D62 p x.1 x.2*(if i=0 then x.1 else x.2):=by ext x;fin_cases i <;> simp[D62]
    rw[this];refine hp.mul ?_
    split_ifs
    . exact continuous_fst
    . exact continuous_snd
theorem D64 (hk_all:∀ n m,1<=n->1<=m->KuhnProperties n m)
    (d k:ℕ) (hd:1<=d) (hdim:k+1<=(d+1)*(d+2)/2)
    (A:Fin k->Finset (R2)) :
    ∃ P:P2,P≠0/\P.totalDegree<=d ∧ ∀ i:Fin k,((A i).filter fun p=>0 < D62 P p.1 p.2).card*2<=(A i).card ∧
        ((A i).filter fun p=>D62 P p.1 p.2 < 0).card*2<=(A i).card:=by
  let a0:Finset (ℕ×ℕ):=(Finset.range (d+1) ×ˢ Finset.range (d+1)).filter fun ab=>ab.1+ab.2<=d
  have a1:a0.card=(d+1)*(d+2)/2:=by
    have a2:a0=(Finset.range (d+1)).biUnion fun a =>
        (Finset.range (d+1-a)).image fun b=>(a,b):=by
      ext ⟨a,b⟩;simp only[a0,mem_filter,mem_product,mem_range,mem_biUnion,mem_image,Prod.mk.injEq];constructor
      . rintro⟨⟨ha,_⟩,hab⟩;exact⟨a,ha,b,by omega,rfl,rfl⟩
      . rintro⟨a',ha',b',hb',rfl,rfl⟩;exact⟨⟨ha',by omega⟩,by omega⟩
    rw[a2,Finset.card_biUnion]
    . have a3 : ∑ a∈Finset.range (d+1),((Finset.range (d+1-a)).image fun b=>(a,b)).card=∑ a∈Finset.range (d+1),(d+1-a):=by
        apply sum_congr rfl;intro a _;rw[card_image_of_injective _ (fun x y h=>(Prod.mk.inj h).2),card_range]
      rw[a3]
      have a4:∀ m:ℕ,∑ a∈Finset.range (m+1),(m+1-a)=(m+1)*(m+2)/2:=by
        intro m
        induction m with
        | zero=>simp
        | succ m ih =>
          rw[Finset.sum_range_succ']
          have a5 : ∑ k∈Finset.range (m+1),(m+1+1-(k+1))=∑ k∈Finset.range (m+1),(m+1-k):=by apply sum_congr rfl;intro k _;omega
          rw[a5,ih];simp only[Nat.sub_zero];have h2:2*((m+1)*(m+2)/2)=(m+1)*(m+2):=Nat.mul_div_cancel' (Nat.even_mul_succ_self (m+1)).two_dvd;have h3:2*((m+1+1)*(m+1+2)/2)=(m+1+1)*(m+1+2):=Nat.mul_div_cancel' (Nat.even_mul_succ_self (m+2)).two_dvd;linarith
      exact a4 d
    . intro a1_ _ a2_ _ hne;change Disjoint _ _;rw[disjoint_left];intro x hx1 hx2
      rcases mem_image.mp hx1 with ⟨_,_,rfl⟩
      rcases mem_image.mp hx2 with ⟨_,_,h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  set N:=a0.card-1
  have hN1:1<=N:=by
    have:3<=(d+1)*(d+2)/2:=by
      have:6<=(d+1)*(d+2):=by nlinarith
      omega
    omega
  have a6:N+1=a0.card:=by omega
  have a7:k<=N:=by omega
  let a8:Fin (N+1) ≃ a0:=(Fintype.equivFinOfCardEq (by simp[a6])).symm
  let mon:Fin (N+1)->ℕ×ℕ:=fun t=>(a8 t).1;have a9:Function.Injective mon:=fun t1 t2 h=>a8.injective (Subtype.ext h)
  have b0:∀ t:Fin (N+1),(mon t).1+(mon t).2<=d:=fun t =>
    (mem_filter.mp (a8 t).2).2
  let b1:(Fin (N+1)->ℝ)->P2:=fun c =>
    ∑ t:Fin (N+1),MvPolynomial.C (c t)*MvPolynomial.X 0^(mon t).1*MvPolynomial.X 1^(mon t).2
  have b2:∀ (c:Fin (N+1)->ℝ) (p:R2),D62 (b1 c) p.1 p.2=∑ t:Fin (N+1),c t*p.1^(mon t).1*p.2^(mon t).2:=by intro c p;simp[b1,D62]
  have b3:∀ c,(b1 c).totalDegree<=d:=fun c=>by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _=>?_)
    have h1:(MvPolynomial.X (0:Fin 2):P2).totalDegree<=1:=(MvPolynomial.totalDegree_X _).le;have h2:(MvPolynomial.X (1:Fin 2):P2).totalDegree<=1:=(MvPolynomial.totalDegree_X _).le;have hp1:((MvPolynomial.X (0:Fin 2):P2)^(mon t).1).totalDegree<=(mon t).1:=(MvPolynomial.totalDegree_pow _ _).trans (by have:=Nat.mul_le_mul_left (mon t).1 h1;omega)
    have hp2:((MvPolynomial.X (1:Fin 2):P2)^(mon t).2).totalDegree<=(mon t).2:=(MvPolynomial.totalDegree_pow _ _).trans (by have:=Nat.mul_le_mul_left (mon t).2 h2;omega)
    have hcm:(MvPolynomial.C (c t)*MvPolynomial.X (0:Fin 2)^(mon t).1).totalDegree<=(mon t).1:=by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw[MvPolynomial.totalDegree_C,zero_add];exact hp1
    exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add hcm hp2).trans (b0 t))
  have b4:∀ c∈S_L1 N,b1 c≠0:=by
    intro c hc h0
    have b5:∃ t:Fin (N+1),c t≠0:=by
      by_contra hall;push Not at hall;have : ∑ t:Fin (N+1),|c t|=0:=sum_eq_zero fun t _=>by simp[hall t]
      have hc1 : ∑ t:Fin (N+1),|c t|=1:=hc;linarith
    obtain⟨t0,ht0⟩:=b5;let b6:Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![(mon t0).1,(mon t0).2];have b7:=congrArg (MvPolynomial.coeff b6) h0;rw[MvPolynomial.coeff_zero,MvPolynomial.coeff_sum] at b7
    have b8:∀ t:Fin (N+1),MvPolynomial.coeff b6 (MvPolynomial.C (c t)*MvPolynomial.X 0^(mon t).1*MvPolynomial.X 1^(mon t).2)=if t=t0 then c t else 0:=by
      intro t;let mt:Fin 2 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![(mon t).1,(mon t).2]
      have b9:MvPolynomial.C (c t)*MvPolynomial.X (0:Fin 2)^(mon t).1*MvPolynomial.X 1^(mon t).2=MvPolynomial.monomial mt (c t):=by
        rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (fun _=>by simp),Fin.prod_univ_two,mul_assoc]
        rfl
      rw[b9,MvPolynomial.coeff_monomial]
      by_cases htt:t=t0
      . subst htt;simp[mt,b6]
      . rw[if_neg htt,if_neg];intro hmt;apply htt;apply a9;ext
        . have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 0) hmt;simpa[mt,b6] using this
        . have:=congrArg (fun f:Fin 2 →₀ ℕ=>f 1) hmt;simpa[mt,b6] using this
    rw[sum_congr rfl fun t _=>b8 t] at b7;simp only[Finset.sum_ite_eq',mem_univ,↓reduceIte] at b7;exact ht0 b7
  let c0:ℝ->ℝ:=fun t=>max (-1) (min 1 t);have c1:Continuous c0:=continuous_const.max (continuous_const.min continuous_id)
  have c2:∀ t,c0 (-t)=-c0 t:=fun t=>by simp only[c0,min_def,max_def];split_ifs <;> linarith
  have c3:∀ s:ℕ,∃ c∈S_L1 N,∀ i:Fin k,∑ p∈A i,c0 (D62 (b1 c) p.1 p.2*(s+1:ℝ))=0:=by
    intro s
    let H:(Fin (N+1)->ℝ)->(Fin N->ℝ):=fun c j =>
      if hj:j.val < k then ∑ p∈A ⟨j.val,hj⟩,c0 (D62 (b1 c) p.1 p.2*(s+1:ℝ)) else 0
    have c4:Continuous H:=by
      refine continuous_pi fun j=>?_
      dsimp only[H];split_ifs with hj
      . refine continuous_finsetSum _ fun p _=>c1.comp ?_
        have c5:Continuous fun c:Fin (N+1)->ℝ=>D62 (b1 c) p.1 p.2:=by simp_rw[b2];exact continuous_finsetSum _ fun t _=>((continuous_apply t).mul continuous_const).mul continuous_const
        exact c5.mul continuous_const
      . exact continuous_const
    have c6:∀ c,H (-c)=-H c:=by
      intro c;ext j;simp only[H,Pi.neg_apply];split_ifs with hj
      . rw[<- Finset.sum_neg_distrib];apply sum_congr rfl;intro p _
        have c7:D62 (b1 (-c)) p.1 p.2=-D62 (b1 c) p.1 p.2:=by simp_rw[b2,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
        rw[c7,neg_mul,c2]
      . simp
    obtain⟨c,c8,c9⟩:=D61 hN1 (fun m hm=>hk_all N m hN1 hm) H c4 c6;refine⟨c,c8,fun i=>?_⟩
    have hj:=congrFun c9 ⟨i.val,lt_of_lt_of_le i.isLt a7⟩;simpa[H,i.isLt] using hj
  choose cseq hcseq_mem hcseq_zero using c3
  obtain⟨c_star,d0,φ,d1,d2⟩:=(D59 N).tendsto_subseq hcseq_mem;refine⟨b1 c_star,b4 c_star d0,b3 c_star,fun i=>?_⟩
  set P:=b1 c_star;let d3:=(A i).filter fun p=>0 < D62 P p.1 p.2;let d4:=(A i).filter fun p=>D62 P p.1 p.2 < 0;let d5:=(A i).filter fun p=>D62 P p.1 p.2=0
  have d6:∀ p:R2,Filter.Tendsto (fun m=>D62 (b1 (cseq (φ m))) p.1 p.2)
      Filter.atTop (nhds (D62 P p.1 p.2)):=by
    intro p
    have d7:Continuous fun c:Fin (N+1)->ℝ=>D62 (b1 c) p.1 p.2:=by simp_rw[b2];exact continuous_finsetSum _ fun t _=>((continuous_apply t).mul continuous_const).mul continuous_const
    exact (d7.tendsto c_star).comp d2
  have d8:∀ p∈d3,∀ᶠ m in Filter.atTop,c0 (D62 (b1 (cseq (φ m))) p.1 p.2*(φ m+1:ℝ))=1:=by
    intro p hp;have hgt:0 < D62 P p.1 p.2:=(mem_filter.mp hp).2;have h1:∀ᶠ m in Filter.atTop,D62 P p.1 p.2/2 < D62 (b1 (cseq (φ m))) p.1 p.2:=(d6 p).eventually (lt_mem_nhds (by linarith))
    have h2:∀ᶠ m in Filter.atTop,(2/D62 P p.1 p.2) < (φ m+1:ℝ):=by
      obtain⟨M,hM⟩:=exists_nat_gt (2/D62 P p.1 p.2);refine Filter.eventually_atTop.mpr ⟨M,fun m hm=>?_⟩
      have hle:(M:ℝ)<=(φ m:ℝ):=Nat.cast_le.mpr (hm.trans (d1.id_le m));linarith
    filter_upwards [h1,h2] with m hm1 hm2
    have d9:1<=D62 (b1 (cseq (φ m))) p.1 p.2*(φ m+1:ℝ):=by
      have e0:0 < D62 P p.1 p.2/2:=by positivity
      have e1:(D62 P p.1 p.2/2)*(2/D62 P p.1 p.2)=1:=by field_simp [hgt.ne']
      nlinarith
    simp[c0,min_eq_left d9]
  have e2:∀ p∈d4,∀ᶠ m in Filter.atTop,c0 (D62 (b1 (cseq (φ m))) p.1 p.2*(φ m+1:ℝ))=-1:=by
    intro p hp;have hlt:D62 P p.1 p.2 < 0:=(mem_filter.mp hp).2;have h1:∀ᶠ m in Filter.atTop,D62 (b1 (cseq (φ m))) p.1 p.2 < D62 P p.1 p.2/2:=(d6 p).eventually (gt_mem_nhds (by linarith))
    have h2:∀ᶠ m in Filter.atTop,(2/(-D62 P p.1 p.2)) < (φ m+1:ℝ):=by
      obtain⟨M,hM⟩:=exists_nat_gt (2/(-D62 P p.1 p.2));refine Filter.eventually_atTop.mpr ⟨M,fun m hm=>?_⟩
      have hle:(M:ℝ)<=(φ m:ℝ):=Nat.cast_le.mpr (hm.trans (d1.id_le m));linarith
    filter_upwards [h1,h2] with m hm1 hm2
    have d9:D62 (b1 (cseq (φ m))) p.1 p.2*(φ m+1:ℝ)<=-1:=by
      have hne : -D62 P p.1 p.2≠0:=by linarith
      have e1:(-D62 P p.1 p.2/2)*(2/(-D62 P p.1 p.2))=1:=by rw[div_mul_div_comm,mul_comm,mul_div_mul_left _ _ (by norm_num:(2:ℝ)≠0),div_self hne]
      nlinarith
    simp[c0,min_eq_right (show D62 (b1 (cseq (φ m))) p.1 p.2*(φ m+1:ℝ)<=1 by linarith),max_eq_left d9]
  have e3:∀ᶠ m in Filter.atTop,(∀ p∈d3,c0 (D62 (b1 (cseq (φ m))) p.1 p.2*(φ m+1:ℝ))=1) ∧ (∀ p∈d4,c0 (D62 (b1 (cseq (φ m))) p.1 p.2*(φ m+1:ℝ))=-1):=(Filter.eventually_all_finset d3 |>.mpr d8).and (Filter.eventually_all_finset d4 |>.mpr e2);obtain⟨m,e4,e5⟩:=e3.exists;have e6:=hcseq_zero (φ m) i
  have e7:A i=d3∪d4∪d5:=by
    ext p;simp only[mem_union,d3,d4,d5,mem_filter];constructor
    . intro hp
      rcases lt_trichotomy (D62 P p.1 p.2) 0 with h | h | h
      . exact Or.inl (Or.inr ⟨hp,h⟩)
      . exact Or.inr ⟨hp,h⟩
      . exact Or.inl (Or.inl ⟨hp,h⟩)
    . rintro ((⟨hp,_⟩ | ⟨hp,_⟩) | ⟨hp,_⟩) <;> exact hp
  have e8:Disjoint d3 d4:=disjoint_left.mpr fun p h1 h2=>by have:=(mem_filter.mp h1).2;have:=(mem_filter.mp h2).2;linarith
  have e9:Disjoint (d3∪d4) d5:=disjoint_left.mpr fun p h1 h2=>by
    have h0:=(mem_filter.mp h2).2
    rcases mem_union.mp h1 with h | h <;> have:=(mem_filter.mp h).2 <;> linarith
  have f0:(A i).card=d3.card+d4.card+d5.card:=by rw[e7,Finset.card_union_of_disjoint e9,Finset.card_union_of_disjoint e8]
  have f1:∀ t:ℝ,-1<=c0 t/\c0 t<=1:=fun t=>by simp only[c0];exact⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  rw[e7,sum_union e9,sum_union e8] at e6;rw[sum_congr rfl e4,sum_congr rfl e5] at e6;simp only[sum_const,nsmul_eq_mul,mul_one,mul_neg] at e6
  have f2 : -(d5.card:ℝ)<=∑ p∈d5,c0 (D62 (b1 (cseq (φ m))) p.1 p.2*(φ m+1:ℝ)):=by
    calc -(d5.card:ℝ)=∑ _p∈d5,(-1:ℝ):=by simp
      _<=_:=sum_le_sum fun p _=>(f1 _).1
  have f3 : ∑ p∈d5,c0 (D62 (b1 (cseq (φ m))) p.1 p.2*(φ m+1:ℝ))<=(d5.card:ℝ):=by
    calc _<=∑ _p∈d5,(1:ℝ):=sum_le_sum fun p _=>(f1 _).2
      _=(d5.card:ℝ):=by simp
  have f4:((A i).card:ℝ)=(d3.card:ℝ)+(d4.card:ℝ)+(d5.card:ℝ):=by exact_mod_cast f0
  have h1:(d3.card:ℝ)*2<=((A i).card:ℝ):=by linarith
  have h2:(d4.card:ℝ)*2<=((A i).card:ℝ):=by linarith
  exact⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
theorem D65 (hk_all:∀ n m,1<=n->1<=m->KuhnProperties n m)
    (A:Finset (R2)) (r:ℕ) (_hr:1<=r) :
    ∃ f:P2,f≠0/\f.totalDegree<=10*r ∧ ∀ U:Set (R2),IsConnected U->(∀ p∈U,D62 f p.1 p.2≠0) →
        (A.filter (·∈U)).card*r^2<=A.card:=by
  have a0:∀ s:ℕ,∃ (f:P2) (buckets:(Fin s->Bool)->Finset (R2)),f≠0/\f.totalDegree<=∑ j∈Finset.range s,2*2^(j/2) ∧ (∀ σ,(buckets σ).card*2^s<=A.card) ∧ (∀ U:Set (R2),IsConnected U->(∀ p∈U,D62 f p.1 p.2≠0) → ∃ σ : Fin s->Bool,A.filter (·∈U)⊆buckets σ):=by
    intro s
    induction s with
    | zero =>
      refine⟨1,fun _=>A,one_ne_zero,by simp,fun _=>by simp,fun U _ _=>⟨Fin.elim0,filter_subset _ _⟩⟩
    | succ s ih =>
      obtain⟨f,buckets,a1,a2,a3,a4⟩:=ih;let d:=2*2^(s/2)
      have hd1:1<=d:=by have:1<=2^(s/2):=Nat.one_le_two_pow;omega
      have a5:2^s+1<=(d+1)*(d+2)/2:=by
        have a6:2^s<=2*(2^(s/2))^2:=by
          rw[<- pow_mul];have hle:s<=2*(s/2)+1:=by omega
          calc 2^s<=2^(2*(s/2)+1):=Nat.pow_le_pow_right (by norm_num) hle
            _=2*2^(s/2*2):=by rw[pow_succ,mul_comm 2 (s/2),mul_comm _ 2]
        have heq:(d+1)*(d+2)/2=(2*2^(s/2)+1)*(2^(s/2)+1):=by
          have:(d+1)*(d+2)=2*((2*2^(s/2)+1)*(2^(s/2)+1)):=by dsimp only[d];ring
          rw[this,Nat.mul_div_right _ (by norm_num)]
        rw[heq];have h1:1<=2^(s/2):=Nat.one_le_two_pow;nlinarith
      let eB:Fin (2^s) ≃ (Fin s->Bool):=(Fintype.equivFinOfCardEq (by simp)).symm
      obtain⟨P,a7,a8,a9⟩:=D64 hk_all d (2^s) hd1 a5 (fun idx=>buckets (eB idx))
      let b0:(Fin (s+1)->Bool)->Finset (R2):=fun σ =>
        if σ (Fin.last s) then
          (buckets (fun i=>σ i.castSucc)).filter fun p=>0 < D62 P p.1 p.2
        else
          (buckets (fun i=>σ i.castSucc)).filter fun p=>D62 P p.1 p.2 < 0
      refine⟨f*P,b0,mul_ne_zero a1 a7,?_,?_,?_⟩
      . rw[Finset.sum_range_succ];exact (MvPolynomial.totalDegree_mul f P).trans (add_le_add a2 a8)
      . intro σ;let b1:Fin s->Bool:=fun i=>σ i.castSucc;have b2:=a9 (eB.symm b1);rw[Equiv.apply_symm_apply] at b2;have b3:=a3 b1;dsimp only[b0];rw[pow_succ];split_ifs
        . calc ((buckets b1).filter fun p=>0 < D62 P p.1 p.2).card*(2^s*2)
              = (((buckets b1).filter fun p=>0 < D62 P p.1 p.2).card*2)*2^s:=by ring
            _<=(buckets b1).card*2^s:=Nat.mul_le_mul_right _ b2.1
            _<=A.card:=b3
        . calc ((buckets b1).filter fun p=>D62 P p.1 p.2 < 0).card*(2^s*2)
              = (((buckets b1).filter fun p=>D62 P p.1 p.2 < 0).card*2)*2^s:=by ring
            _<=(buckets b1).card*2^s:=Nat.mul_le_mul_right _ b2.2
            _<=A.card:=b3
      . intro U b4 b5
        have hUf:∀ p∈U,D62 f p.1 p.2≠0:=fun p hp hf0 =>
          b5 p hp (by unfold D62 at hf0 ⊢;rw[map_mul,hf0,zero_mul])
        have hUP:∀ p∈U,D62 P p.1 p.2≠0:=fun p hp hP0 =>
          b5 p hp (by unfold D62 at hP0 ⊢;rw[map_mul,hP0,mul_zero])
        obtain⟨b1,hs0_⟩:=a4 U b4 hUf
        have b6:(∀ p∈U,0 < D62 P p.1 p.2)\/(∀ p∈U,D62 P p.1 p.2 < 0):=by
          obtain⟨p0,hp0⟩:=b4.1;have b7:=hUP p0 hp0;have b8:IsPreconnected ((fun p:R2=>D62 P p.1 p.2) '' U):=b4.2.image _ (D63 P).continuousOn
          rcases lt_or_gt_of_ne b7 with hlt0 | hgt0
          . right;intro p hp;by_contra hge;have hgt:0 < D62 P p.1 p.2:=lt_of_le_of_ne (not_lt.mp hge) (hUP p hp).symm;have b9:(0:ℝ)∈(fun q:R2=>D62 P q.1 q.2) '' U:=b8.ordConnected.out ⟨p0,hp0,rfl⟩ ⟨p,hp,rfl⟩ ⟨hlt0.le,hgt.le⟩;obtain⟨q,hq,hq0⟩:=b9;exact hUP q hq hq0
          . left;intro p hp;by_contra hle;have hlt:D62 P p.1 p.2 < 0:=lt_of_le_of_ne (not_lt.mp hle) (hUP p hp);have b9:(0:ℝ)∈(fun q:R2=>D62 P q.1 q.2) '' U:=b8.ordConnected.out ⟨p,hp,rfl⟩ ⟨p0,hp0,rfl⟩ ⟨hlt.le,hgt0.le⟩;obtain⟨q,hq,hq0⟩:=b9;exact hUP q hq hq0
        rcases b6 with hpos | hneg
        . refine⟨Fin.snoc b1 true,fun p hp=>?_⟩
          have hp':=mem_filter.mp hp;have c0:=hs0_ hp;simp only[b0,Fin.snoc_last,↓reduceIte,Fin.snoc_castSucc,mem_filter];exact⟨c0,hpos p hp'.2⟩
        . refine⟨Fin.snoc b1 false,fun p hp=>?_⟩
          have hp':=mem_filter.mp hp;have c0:=hs0_ hp;simp only[b0,Fin.snoc_last,Bool.false_eq_true,↓reduceIte,Fin.snoc_castSucc,mem_filter];exact⟨c0,hneg p hp'.2⟩
  have c1:∃ s:ℕ,r^2<=2^s:=⟨2*r,by
    have h1:r<=2^r:=Nat.lt_two_pow_self.le
    calc r^2=r*r:=sq r
      _<=2^r*2^r:=Nat.mul_le_mul h1 h1
      _=2^(2*r):=by rw[<- pow_add,two_mul]⟩
  let s:=Nat.find c1;have c2:r^2<=2^s:=Nat.find_spec c1;obtain⟨f,buckets,a1,a2,a3,a4⟩:=a0 s
  have c3 : ∑ j∈Finset.range s,2*2^(j/2)<=10*r:=by
    by_cases hs0:s=0
    . rw[hs0];simp
    . have c4:2^(s-1) < r^2:=not_le.mp (Nat.find_min c1 (by omega))
      have c5:∀ k:ℕ,∑ j∈Finset.range (2*k),2*2^(j/2)+4=4*2^k:=by
        intro k
        induction k with
        | zero=>simp
        | succ k ih =>
          rw[show 2*(k+1)=2*k+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ]
          have h1:(2*k)/2=k:=by omega
          have h2:(2*k+1)/2=k:=by omega
          rw[h1,h2,pow_succ];omega
      set k:=(s-1)/2
      have c6:(2^k)^2<=2^(s-1):=by rw[<- pow_mul];exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have c7:2^k<=r:=by
        by_contra hgt;have hlt:r < 2^k:=not_le.mp hgt;have:r^2 < (2^k)^2:=Nat.pow_lt_pow_left hlt (by norm_num)
        omega
      have c8:s<=2*(k+1):=by omega
      have c9 : ∑ j∈Finset.range s,2*2^(j/2)<=∑ j∈Finset.range (2*(k+1)),2*2^(j/2):=Finset.sum_le_sum_of_subset (Finset.range_mono c8);have d0:=c5 (k+1);rw[pow_succ] at d0;omega
  refine⟨f,a1,a2.trans c3,fun U b4 hUf=>?_⟩
  obtain⟨σ,hs⟩:=a4 U b4 hUf
  calc (A.filter (·∈U)).card*r^2
      <= (buckets σ).card*r^2:=Nat.mul_le_mul_right _ (card_le_card hs)
    _<=(buckets σ).card*2^s:=Nat.mul_le_mul_left _ c2
    _<=A.card:=a3 σ
end M1b
section M2
open Finset Polynomial
open scoped nonZeroDivisors
noncomputable def D66:P2 →+* PP:=MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X,Polynomial.X]
noncomputable def D67:PP →+* P2:=Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)
lemma D68 (f:P2):D67 (D66 f)=f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp[D66,D67]
  | add p q hp hq=>simp[map_add,hp,hq]
  | mul_X p i hp =>
    simp only[map_mul,hp];fin_cases i <;> simp[D66,D67]
lemma D69 (a:Polynomial ℝ):D66 (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) a)=Polynomial.C a:=by
  induction a using Polynomial.induction_on' with
  | add p q hp hq=>rw[map_add,map_add,hp,hq,map_add]
  | monomial k c =>
    simp only[Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,map_mul,map_pow];have hC:D66 (MvPolynomial.C c)=Polynomial.C (Polynomial.C c):=by simp[D66]
    have hX0:D66 (MvPolynomial.X 0)=Polynomial.C Polynomial.X:=by simp[D66]
    rw[hC,hX0,<- Polynomial.C_pow,<- Polynomial.C_mul,Polynomial.C_mul_X_pow_eq_monomial]
lemma D70 (P:PP):D66 (D67 P)=P:=by
  induction P using Polynomial.induction_on' with
  | add p q hp hq=>simp[map_add,hp,hq]
  | monomial n a =>
    have h1:D67 (Polynomial.monomial n a)=Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0) a*MvPolynomial.X 1^n:=by simp[D67,Polynomial.eval₂_monomial]
    have hX1:D66 (MvPolynomial.X 1)=Polynomial.X:=by simp[D66]
    rw[h1,map_mul,map_pow,D69,hX1,Polynomial.C_mul_X_pow_eq_monomial]
noncomputable def D71:P2 ≃+* PP where
  toFun:=D66
  invFun:=D67
  left_inv:=D68
  right_inv:=D70
  map_mul':=D66.map_mul
  map_add':=D66.map_add
lemma D72 (f:P2) (x y:ℝ):((D66 f).map (evR x)).eval y=D62 f x y:=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp[D66,D62]
  | add p q hp hq=>simp[map_add,Polynomial.map_add,eval_add,D62,hp,hq]
  | mul_X p i hp =>
    simp only[map_mul,Polynomial.map_mul,eval_mul,D62] at hp ⊢;rw[hp];fin_cases i <;> simp[D66]
lemma D73 (m:Fin 2 →₀ ℕ) (c:ℝ):D66 (MvPolynomial.monomial m c)=Polynomial.monomial (m 1) (Polynomial.monomial (m 0) c):=by
  rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype]
  . simp only[Fin.prod_univ_two,map_mul,map_pow];have hC:D66 (MvPolynomial.C c)=Polynomial.C (Polynomial.C c):=by simp[D66]
    have hX0:D66 (MvPolynomial.X 0)=Polynomial.C Polynomial.X:=by simp[D66]
    have hX1:D66 (MvPolynomial.X 1)=Polynomial.X:=by simp[D66]
    rw[hC,hX0,hX1,<- mul_assoc,<- Polynomial.C_pow,<- Polynomial.C_mul,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.C_mul_X_pow_eq_monomial]
  . intro _;simp
lemma D74 (m:Fin 2 →₀ ℕ):(m.sum fun _ e=>e)=m 0+m 1:=by rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two]
lemma D75 (f:P2) {k:ℕ}
    (hk:f.totalDegree < k):(D66 f).coeff k=0:=by
  classical
  conv_lhs=>rw[f.as_sum]
  rw[map_sum,Polynomial.finsetSum_coeff];apply sum_eq_zero;intro m hm
  have hle:m 0+m 1<=f.totalDegree:=by rw[<- D74 m];exact MvPolynomial.le_totalDegree hm
  rw[D73,Polynomial.coeff_monomial,if_neg (by omega)]
lemma D76 (f:P2):(D66 f).natDegree<=f.totalDegree:=natDegree_le_iff_coeff_eq_zero.mpr fun _ hk=>D75 f hk
lemma D77 (f:P2) (k:ℕ):((D66 f).coeff k).natDegree<=f.totalDegree-k:=by
  classical
  conv_lhs=>rw[f.as_sum]
  rw[map_sum,Polynomial.finsetSum_coeff];refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm=>?_
  have hle:m 0+m 1<=f.totalDegree:=by rw[<- D74 m];exact MvPolynomial.le_totalDegree hm
  rw[D73,Polynomial.coeff_monomial];split_ifs with hmk
  . exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  . simp
noncomputable def D78 (t:ℝ):P2 →+* P2:=MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0+MvPolynomial.C t*MvPolynomial.X 1,MvPolynomial.X 1]
lemma D79 (t:ℝ):D78 t (MvPolynomial.X 0)=MvPolynomial.X 0+MvPolynomial.C t*MvPolynomial.X 1:=by simp[D78]
lemma D80 (t:ℝ):D78 t (MvPolynomial.X 1)=MvPolynomial.X 1:=by simp[D78]
lemma D81 (t r:ℝ):D78 t (MvPolynomial.C r)=MvPolynomial.C r:=by simp[D78]
lemma D82 (s t:ℝ) (f:P2):D78 s (D78 t f)=D78 (s+t) f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>rw[D81,D81,D81]
  | add p q hp hq=>rw[map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw[map_mul,map_mul,map_mul,hp];congr 1;fin_cases i
    . change D78 s (D78 t (MvPolynomial.X 0))=D78 (s+t) (MvPolynomial.X 0);rw[D79,map_add,map_mul,D79,D81,D80,D79,map_add];ring
    . change D78 s (D78 t (MvPolynomial.X 1))=D78 (s+t) (MvPolynomial.X 1);rw[D80,D80,D80]
lemma D83 (f:P2):D78 0 f=f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>rw[D81]
  | add p q hp hq=>rw[map_add,hp,hq]
  | mul_X p i hp =>
    rw[map_mul,hp];congr 1;fin_cases i
    . change D78 0 (MvPolynomial.X 0)=MvPolynomial.X 0;rw[D79,map_zero,zero_mul,add_zero]
    . change D78 0 (MvPolynomial.X 1)=MvPolynomial.X 1;rw[D80]
noncomputable def D84 (t:ℝ):P2 ≃+* P2 where
  toFun:=D78 t
  invFun:=D78 (-t)
  left_inv f:=by rw[D82,neg_add_cancel,D83]
  right_inv f:=by rw[D82,add_neg_cancel,D83]
  map_mul':=(D78 t).map_mul
  map_add':=(D78 t).map_add
lemma D85 (t:ℝ) (f:P2) (x y:ℝ):D62 (D78 t f) x y=D62 f (x+t*y) y:=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp[D81,D62]
  | add p q hp hq =>
    unfold D62 at hp hq ⊢;rw[map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    unfold D62 at hp ⊢;rw[map_mul,map_mul,map_mul,hp];congr 1;fin_cases i
    . change MvPolynomial.eval ![x,y] (D78 t (MvPolynomial.X 0))=MvPolynomial.eval ![x+t*y,y] (MvPolynomial.X 0);rw[D79];simp
    . change MvPolynomial.eval ![x,y] (D78 t (MvPolynomial.X 1))=MvPolynomial.eval ![x+t*y,y] (MvPolynomial.X 1);rw[D80];simp
lemma D86 (t:ℝ) (f:P2):(D78 t f).totalDegree<=f.totalDegree:=by
  classical
  have hL:(MvPolynomial.X 0+MvPolynomial.C t*MvPolynomial.X 1:P2).totalDegree<=1:=by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    . exact (MvPolynomial.totalDegree_X (0:Fin 2)).le
    . refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw[MvPolynomial.totalDegree_C,zero_add];exact (MvPolynomial.totalDegree_X (1:Fin 2)).le
  have hX1:(MvPolynomial.X 1:P2).totalDegree<=1:=(MvPolynomial.totalDegree_X (1:Fin 2)).le
  conv_lhs=>rw[f.as_sum]
  rw[map_sum];refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm=>?_)
  have hle:m 0+m 1<=f.totalDegree:=by rw[<- D74 m];exact MvPolynomial.le_totalDegree hm
  rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (fun _=>by simp)]
  simp only[Fin.prod_univ_two,map_mul,map_pow,D81,D79,D80];have hp1:((MvPolynomial.X (0:Fin 2)+MvPolynomial.C t*MvPolynomial.X 1)^m 0).totalDegree<=m 0:=(MvPolynomial.totalDegree_pow _ _).trans (by have:=Nat.mul_le_mul_left (m 0) hL;omega)
  have hp2:((MvPolynomial.X (1:Fin 2):P2)^m 1).totalDegree<=m 1:=(MvPolynomial.totalDegree_pow _ _).trans (by have:=Nat.mul_le_mul_left (m 1) hX1;omega)
  have a0:(MvPolynomial.C (MvPolynomial.coeff m f)*((MvPolynomial.X (0:Fin 2)+MvPolynomial.C t*MvPolynomial.X 1)^m 0*MvPolynomial.X 1^m 1)).totalDegree ≤
      ((MvPolynomial.X (0:Fin 2)+MvPolynomial.C t*MvPolynomial.X 1)^m 0*MvPolynomial.X 1^m 1).totalDegree:=by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw[MvPolynomial.totalDegree_C,zero_add]
  have a1:((MvPolynomial.X (0:Fin 2)+MvPolynomial.C t*MvPolynomial.X 1)^m 0*MvPolynomial.X 1^m 1).totalDegree<=f.totalDegree:=(MvPolynomial.totalDegree_mul _ _).trans ((add_le_add hp1 hp2).trans hle);exact a0.trans a1
lemma totalDegree_shearHom (t:ℝ) (f:P2):(D78 t f).totalDegree=f.totalDegree:=by apply le_antisymm (D86 t f);have h:=D86 (-t) (D78 t f);rw[D82,neg_add_cancel,D83] at h;exact h
noncomputable def D87 (f:P2):Polynomial ℝ:=∑ m∈f.support.filter (fun m=>m 0+m 1=f.totalDegree),Polynomial.monomial (m 0) (MvPolynomial.coeff m f)
lemma D88 {f:P2} (hf:f≠0):D87 f≠0:=by
  classical
  have hex:∃ m∈f.support,m 0+m 1=f.totalDegree:=by
    have hne:f.support.Nonempty:=MvPolynomial.support_nonempty.mpr hf;obtain⟨m,hm,a0⟩:=Finset.exists_mem_eq_sup f.support hne (fun s:Fin 2 →₀ ℕ=>s.sum fun _ e=>e);refine⟨m,hm,?_⟩
    have htd:f.totalDegree=m.sum fun _ e=>e:=by unfold MvPolynomial.totalDegree;exact a0
    rw[htd,D74]
  obtain⟨m0,hm0,a1⟩:=hex;intro h0;have hc:=congrArg (fun P=>P.coeff (m0 0)) h0;simp only[D87,coeff_zero,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial] at hc;rw[Finset.sum_eq_single m0] at hc
  . simp only[↓reduceIte] at hc;exact (MvPolynomial.mem_support_iff.mp hm0) hc
  . intro m hm hne;have hmd:=(mem_filter.mp hm).2;rw[if_neg];intro heq;apply hne;ext i;fin_cases i
    . exact heq
    . dsimp;omega
  . intro a2;exact absurd (mem_filter.mpr ⟨hm0,a1⟩) a2
lemma D89 (t:ℝ) (f:P2):(D66 (D78 t f)).map (evR 0)=MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C t*Polynomial.X,Polynomial.X] f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp[D81,D66]
  | add p q hp hq=>rw[map_add,map_add,Polynomial.map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw[map_mul,map_mul,Polynomial.map_mul,map_mul,hp];congr 1;fin_cases i
    . change (D66 (D78 t (MvPolynomial.X 0))).map (evR 0)=MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C t*Polynomial.X,Polynomial.X] (MvPolynomial.X 0);rw[D79,map_add,map_mul];simp[D66]
    . change (D66 (D78 t (MvPolynomial.X 1))).map (evR 0)=MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C t*Polynomial.X,Polynomial.X] (MvPolynomial.X 1);rw[D80];simp[D66]
lemma D90 (t:ℝ) (f:P2):(D66 (D78 t f)).coeff f.totalDegree=Polynomial.C ((D87 f).eval t):=by
  classical
  set d:=f.totalDegree
  have a0:((D66 (D78 t f)).coeff d).natDegree=0:=by have h1:=D77 (D78 t f) d;rw[totalDegree_shearHom] at h1;omega
  rw[Polynomial.eq_C_of_natDegree_eq_zero a0];congr 1
  have a1:((D66 (D78 t f)).coeff d).coeff 0=((D66 (D78 t f)).map (evR 0)).coeff d:=by
    rw[coeff_map,Polynomial.coe_evalRingHom]
    conv_rhs=>rw[Polynomial.eq_C_of_natDegree_eq_zero a0]
    rw[eval_C]
  rw[a1,D89]
  conv_lhs=>rw[f.as_sum]
  rw[map_sum,Polynomial.finsetSum_coeff];simp only[D87,Polynomial.eval_finsetSum,Polynomial.eval_monomial];rw[sum_filter];apply sum_congr rfl;intro m hm;rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (fun _=>by simp)]
  simp only[Fin.prod_univ_two,map_mul,map_pow,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one];rw[mul_pow,<- Polynomial.C_pow,mul_assoc (Polynomial.C (t^m 0)),<- pow_add,<- mul_assoc (Polynomial.C (MvPolynomial.coeff m f)),<- Polynomial.C_mul,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial]
def D91 (f:P2):Prop:=∃ c:ℝ,c≠0/\(D66 f).coeff f.totalDegree=Polynomial.C c
lemma D91.natDegree_eq {f:P2} (h:D91 f):(D66 f).natDegree=f.totalDegree:=by
  obtain⟨c,hc,a0⟩:=h;apply le_antisymm (D76 f);refine le_natDegree_of_ne_zero ?_
  rw[a0];exact C_ne_zero.mpr hc
lemma D91.leadingCoeff_eq {f:P2} (h:D91 f):∃ c:ℝ,c≠0/\(D66 f).leadingCoeff=Polynomial.C c:=by have a0:=D91.natDegree_eq h;obtain⟨c,hc,a1⟩:=h;exact⟨c,hc,by rw[Polynomial.leadingCoeff,a0,a1]⟩
lemma D91.natDegree_map_eval {f:P2} (h:D91 f) (a:ℝ):((D66 f).map (evR a)).natDegree=f.totalDegree:=by
  obtain⟨c,hc,a0⟩:=h;apply le_antisymm ((natDegree_map_le).trans (D76 f));refine le_natDegree_of_ne_zero ?_
  rw[coeff_map,a0,Polynomial.coe_evalRingHom,eval_C];exact hc
lemma exists_generic_shear (fs:Finset (P2)) (hfs:∀ f∈fs,f≠0)
    (pts:Finset (R2)) :
    ∃ t:ℝ,(∀ f∈fs,D91 (D78 t f)) ∧
      Set.InjOn (fun p:R2=>p.1-t*p.2) (pts:Set (R2)):=by
  classical
  let a0:Finset ℝ:=fs.biUnion fun f=>(D87 f).roots.toFinset;let a1:Finset ℝ:=(pts ×ˢ pts).image fun pq=>(pq.1.1-pq.2.1)/(pq.1.2-pq.2.2);let bad:Finset ℝ:=a0∪a1;obtain⟨t,ht⟩:=Infinite.exists_notMem_finset bad;refine⟨t,?_,?_⟩
  . intro f hf;refine⟨(D87 f).eval t,?_,?_⟩
    . intro a2;apply ht;refine Finset.mem_union_left _ (mem_biUnion.mpr ⟨f,hf,?_⟩)
      exact Multiset.mem_toFinset.mpr ((mem_roots (D88 (hfs f hf))).mpr a2)
    . rw[totalDegree_shearHom,D90]
  . intro p hp q hq heq;dsimp only at heq;by_contra hne
    by_cases hy:p.2=q.2
    . rw[hy] at heq;have hx:p.1=q.1:=by linarith
      exact hne (Prod.ext hx hy)
    . have a3:p.2-q.2≠0:=sub_ne_zero.mpr hy
      have a4:t=(p.1-q.1)/(p.2-q.2):=by rw[eq_div_iff a3];linarith
      apply ht;refine Finset.mem_union_right _ (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,a4.symm⟩)
theorem D92 (F G:PP) (m n:ℕ)
    (hF:∀ k,(F.coeff k).natDegree<=m-k)
    (hG:∀ k,(G.coeff k).natDegree<=n-k) :
    (resultant F G m n).natDegree<=m*n:=by
  classical
  set M:Matrix (Fin (m+n)) (Fin (m+n)) (Polynomial ℝ):=Polynomial.sylvester F G m n;rw[resultant,Matrix.det_apply];refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _=>?_
  have a0:(Equiv.Perm.sign σ • ∏ i:Fin (m+n),M (σ i) i).natDegree ≤
      (∏ i:Fin (m+n),M (σ i) i).natDegree:=by
    cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
    | inl h=>simp[h]
    | inr h=>simp[h]
  refine a0.trans ?_
  by_cases hzero:∃ i:Fin (m+n),M (σ i) i=0
  . obtain⟨i0,hi0⟩:=hzero;have a1:(∏ i:Fin (m+n),M (σ i) i)=0:=Finset.prod_eq_zero (mem_univ i0) hi0;rw[a1,Polynomial.natDegree_zero];exact Nat.zero_le _
  . push Not at hzero
    have a2:(∏ i:Fin (m+n),M (σ i) i).natDegree ≤
        ∑ i:Fin (m+n),(M (σ i) i).natDegree :=
      Polynomial.natDegree_prod_le _ _
    refine a2.trans ?_
    let a3:Fin (m+n)->ℕ:=fun j=>if j.val < m then n+j.val else j.val
    have a4:∀ i:Fin (m+n),(M (σ i) i).natDegree+(σ i).val<=a3 i:=by
      intro i;have hne:M (σ i) i≠0:=hzero i;simp only[M,Polynomial.sylvester,Matrix.of_apply] at hne ⊢
      induction i using Fin.addCases with
      | left j₁ =>
        simp only[Fin.addCases_left,Set.mem_Icc] at hne ⊢
        have a5:j₁.val<=(σ (Fin.castAdd n j₁)).val/\(σ (Fin.castAdd n j₁)).val<=j₁.val+n:=by by_contra hnot;rw[if_neg hnot] at hne;exact hne rfl
        rw[if_pos a5];have a6:=hG ((σ (Fin.castAdd n j₁)).val-j₁.val);have hw:a3 (Fin.castAdd n j₁)=n+j₁.val:=by simp[a3,j₁.isLt]
        rw[hw];omega
      | right j₁ =>
        simp only[Fin.addCases_right,Set.mem_Icc] at hne ⊢
        have a5:j₁.val<=(σ (Fin.natAdd m j₁)).val/\(σ (Fin.natAdd m j₁)).val<=j₁.val+m:=by by_contra hnot;rw[if_neg hnot] at hne;exact hne rfl
        rw[if_pos a5];have a6:=hF ((σ (Fin.natAdd m j₁)).val-j₁.val)
        have hw:a3 (Fin.natAdd m j₁)=m+j₁.val:=by
          have:¬ (m+j₁.val < m):=by omega
          simp[a3,this]
        rw[hw];omega
    have a7 : ∑ i:Fin (m+n),(M (σ i) i).natDegree+∑ i:Fin (m+n),(σ i).val<=∑ i:Fin (m+n),a3 i:=by rw[<- sum_add_distrib];exact sum_le_sum fun i _=>a4 i
    have a8 : ∑ i:Fin (m+n),(σ i).val=∑ i:Fin (m+n),i.val:=Equiv.sum_comp σ (fun i:Fin (m+n)=>i.val)
    have a9 : ∑ i:Fin (m+n),a3 i=∑ i:Fin (m+n),i.val+m*n:=by
      have b0:∀ i:Fin (m+n),a3 i=i.val+if i.val < m then n else 0:=by intro i;simp only[a3];split_ifs <;> omega
      simp_rw[b0,sum_add_distrib];congr 1;rw[<- sum_filter,sum_const,smul_eq_mul];congr 1
      have b1:(Finset.univ.filter fun i:Fin (m+n)=>i.val < m).card=m:=by
        have heq:(Finset.univ.filter fun i:Fin (m+n)=>i.val < m)=Finset.univ.image (Fin.castAdd n):=by
          ext i;simp only[mem_filter,mem_univ,true_and,mem_image];constructor
          . intro hi;exact⟨⟨i.val,hi⟩,Fin.ext rfl⟩
          . rintro⟨j,rfl⟩;exact j.isLt
        rw[heq,card_image_of_injective _ (Fin.castAdd_injective m n),card_univ,Fintype.card_fin]
      exact b1
    omega
lemma D93 {f g:P2}
    (hcop:IsRelPrime f g) (hf_gen:D91 f) :
    IsCoprime ((D66 f).map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))
              ((D66 g).map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)))):=by
  let K:=FractionRing (Polynomial ℝ);let ι:=algebraMap (Polynomial ℝ) K;have hι : Function.Injective ι:=IsFractionRing.injective (Polynomial ℝ) K;rw[<- EuclideanDomain.gcd_isUnit_iff];by_contra hnot_unit;set H_K:=EuclideanDomain.gcd ((D66 f).map ι) ((D66 g).map ι)
  have a0:H_K≠0:=by
    intro h0;have hF0:(D66 f).map ι=0:=(EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hf0:D66 f=0:=by rw[<- Polynomial.map_zero ι] at hF0;exact Polynomial.map_injective ι hι hF0
    obtain⟨c,hc,hlc⟩:=D91.leadingCoeff_eq hf_gen;rw[hf0,Polynomial.leadingCoeff_zero] at hlc;exact C_ne_zero.mpr hc hlc.symm
  set a1:=IsLocalization.integerNormalization (Polynomial ℝ)⁰ H_K;obtain⟨b,a2,a3⟩:=IsLocalization.integerNormalization_spec (Polynomial ℝ)⁰ H_K;have a4:b≠0:=mem_nonZeroDivisors_iff_ne_zero.mp a2
  have h2:a1.map ι=Polynomial.C (ι b)*H_K:=by change (IsLocalization.integerNormalization (Polynomial ℝ)⁰ H_K).map (algebraMap (Polynomial ℝ) K)=_;rw[a3,Algebra.smul_def,IsScalarTower.algebraMap_eq (Polynomial ℝ) K (Polynomial K),RingHom.comp_apply,Polynomial.algebraMap_eq]
  have a5:a1≠0:=by
    intro h0;have a6:Polynomial.C (ι b)*H_K=0:=by rw[<- h2,h0,Polynomial.map_zero]
    have hCb:Polynomial.C (ι b)≠0:=C_ne_zero.mpr fun h=>a4 (hι (by simpa using h))
    exact a0 ((mul_eq_zero.mp a6).resolve_left hCb)
  let a7:=a1.primPart;have a8:a7.IsPrimitive:=Polynomial.isPrimitive_primPart a1
  have a9:Associated (a7.map ι) H_K:=by
    have h1:a1.map ι=Polynomial.C (ι a1.content)*a7.map ι:=by
      conv_lhs=>rw[a1.eq_C_content_mul_primPart]
      rw[Polynomial.map_mul,Polynomial.map_C]
    have b0:a1.content≠0:=mt Polynomial.content_eq_zero_iff.mp a5;have hu1:IsUnit (Polynomial.C (ι a1.content)):=Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h=>b0 (hι (by simpa using h)))
    have hu2:IsUnit (Polynomial.C (ι b)):=Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h=>a4 (hι (by simpa using h)))
    have h3:Associated (a7.map ι) (a1.map ι):=by rw[h1,mul_comm];exact associated_mul_unit_right _ _ hu1
    have h4:Associated H_K (a1.map ι):=by rw[h2,mul_comm];exact associated_mul_unit_right _ _ hu2
    exact h3.trans h4.symm
  have b1:a7 ∣ D66 f:=a8.dvd_of_fraction_map_dvd_fraction_map (a9.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _));have b2:a7 ∣ D66 g:=a8.dvd_of_fraction_map_dvd_fraction_map (a9.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _))
  have b3:IsUnit (D67 a7):=by
    apply hcop
    . rcases b1 with ⟨q,hq⟩
      exact⟨D67 q,by rw[<- map_mul,<- hq,D68]⟩
    . rcases b2 with ⟨q,hq⟩
      exact⟨D67 q,by rw[<- map_mul,<- hq,D68]⟩
  have b4:IsUnit a7:=by have:=b3.map D66;rwa[D70] at this
  have b5:IsUnit H_K:=a9.isUnit_iff.mp (a8.isUnit_iff_isUnit_map.mp b4);exact hnot_unit b5
theorem bezout_2d {f g:P2} (hf:f≠0) (hg:g≠0) (hcop:IsRelPrime f g)
    (S:Finset (R2)) (hS:∀ p∈S,D62 f p.1 p.2=0/\D62 g p.1 p.2=0) :
    S.card<=f.totalDegree*g.totalDegree:=by
  classical
  obtain⟨t,a0,a1⟩:=exists_generic_shear {f,g}
    (fun h hh=>by rcases mem_insert.mp hh with rfl | hh;exact hf;rw[mem_singleton.mp hh];exact hg) S
  set f':=D78 t f;set g':=D78 t g;have a2:D91 f':=a0 f (mem_insert_self _ _);have a3:D91 g':=a0 g (mem_insert_of_mem (Finset.mem_singleton_self _));have a4:f'.totalDegree=f.totalDegree:=totalDegree_shearHom t f;have a5:g'.totalDegree=g.totalDegree:=totalDegree_shearHom t g
  have a6:IsRelPrime f' g':=by
    intro d hdf hdg
    have h1:D78 (-t) d ∣ f:=by
      rcases hdf with ⟨q,hq⟩
      exact⟨D78 (-t) q,by rw[<- map_mul,<- hq,D82,neg_add_cancel,D83]⟩
    have h2:D78 (-t) d ∣ g:=by
      rcases hdg with ⟨q,hq⟩
      exact⟨D78 (-t) q,by rw[<- map_mul,<- hq,D82,neg_add_cancel,D83]⟩
    have hu:=hcop h1 h2;have:=hu.map (D78 t);rwa[D82,add_neg_cancel,D83] at this
  set F:=D66 f';set G:=D66 g';set R:=resultant F G f'.totalDegree g'.totalDegree
  have a7:R.natDegree<=f.totalDegree*g.totalDegree:=by
    rw[<- a4,<- a5]
    exact D92 F G f'.totalDegree g'.totalDegree
      (D77 f') (D77 g')
  have hR_ne:R≠0:=by
    let K:=FractionRing (Polynomial ℝ);let ι:=algebraMap (Polynomial ℝ) K;have hι : Function.Injective ι:=IsFractionRing.injective (Polynomial ℝ) K;intro h0
    have hRK:resultant (F.map ι) (G.map ι)=0:=by
      have a8:(F.map ι).natDegree=f'.totalDegree:=by rw[natDegree_map_eq_of_injective hι,D91.natDegree_eq a2]
      have a9:(G.map ι).natDegree=g'.totalDegree:=by rw[natDegree_map_eq_of_injective hι,D91.natDegree_eq a3]
      change resultant (F.map ι) (G.map ι) (F.map ι).natDegree (G.map ι).natDegree=0;rw[a8,a9,Polynomial.resultant_map_map];change ι R=0;rw[h0,map_zero]
    have b0:=(Polynomial.resultant_eq_zero_iff.mp hRK).2;exact b0 (D93 a6 a2)
  have b1:S.image (fun p:R2=>p.1-t*p.2)⊆R.roots.toFinset:=by
    intro u hu
    rcases mem_image.mp hu with ⟨p,hp,rfl⟩
    rw[Multiset.mem_toFinset,mem_roots hR_ne,IsRoot.def]
    have b2:D62 f' (p.1-t*p.2) p.2=0:=by rw[D85,sub_add_cancel];exact (hS p hp).1
    have b3:D62 g' (p.1-t*p.2) p.2=0:=by rw[D85,sub_add_cancel];exact (hS p hp).2
    let ev:=evR (p.1-t*p.2)
    have b4:R.eval (p.1-t*p.2)=resultant (F.map ev) (G.map ev) f'.totalDegree g'.totalDegree:=by change ev R=_;rw[<- Polynomial.resultant_map_map]
    rw[b4];have b5:(F.map ev).natDegree=f'.totalDegree:=D91.natDegree_map_eval a2 _;have b6:(G.map ev).natDegree=g'.totalDegree:=D91.natDegree_map_eval a3 _;rw[<- b5,<- b6,Polynomial.resultant_eq_zero_iff];refine⟨Or.inl ?_,?_⟩
    . intro h0;obtain⟨c,hc,hlc⟩:=a2;have:=congrArg (fun P=>P.coeff f'.totalDegree) h0;rw[coeff_map,hlc,Polynomial.coe_evalRingHom,eval_C,coeff_zero] at this;exact hc this
    . intro ⟨a,b,hab⟩;have hev:=congrArg (fun P=>P.eval p.2) hab;simp only[eval_add,eval_mul,eval_one] at hev;rw[D72,D72,b2,b3] at hev;norm_num at hev
  calc S.card=(S.image (fun p:R2=>p.1-t*p.2)).card:=(Finset.card_image_of_injOn a1).symm
    _<=R.roots.toFinset.card:=card_le_card b1
    _<=R.roots.card:=Multiset.toFinset_card_le _
    _<=R.natDegree:=card_roots' R
    _<=f.totalDegree*g.totalDegree:=a7
lemma D94 {a b:P2} (ha:a≠0) (hb:b≠0):(a*b).totalDegree=a.totalDegree+b.totalDegree:=by
  apply le_antisymm (MvPolynomial.totalDegree_mul a b)
  obtain⟨t,a0,_⟩:=exists_generic_shear {a,b}
    (fun h hh=>by rcases mem_insert.mp hh with rfl | hh;exact ha;rw[mem_singleton.mp hh];exact hb) ∅
  have a1:D91 (D78 t a):=a0 a (mem_insert_self _ _);have a2:D91 (D78 t b):=a0 b (mem_insert_of_mem (Finset.mem_singleton_self _))
  have ha':D66 (D78 t a)≠0:=fun h0=>by obtain⟨c,hc,hlc⟩:=D91.leadingCoeff_eq a1;rw[h0,Polynomial.leadingCoeff_zero] at hlc;exact C_ne_zero.mpr hc hlc.symm
  have hb':D66 (D78 t b)≠0:=fun h0=>by obtain⟨c,hc,hlc⟩:=D91.leadingCoeff_eq a2;rw[h0,Polynomial.leadingCoeff_zero] at hlc;exact C_ne_zero.mpr hc hlc.symm
  have a3:(D66 (D78 t (a*b))).natDegree=(D66 (D78 t a)).natDegree+(D66 (D78 t b)).natDegree:=by rw[map_mul,map_mul,natDegree_mul ha' hb']
  have h1:(D66 (D78 t (a*b))).natDegree<=(a*b).totalDegree:=by rw[<- totalDegree_shearHom t (a*b)];exact D76 _
  rw[a3,D91.natDegree_eq a1,D91.natDegree_eq a2,totalDegree_shearHom,totalDegree_shearHom] at h1;exact h1
lemma D95 {a b:P2} (hb:b≠0) (hdvd:a ∣ b):a.totalDegree<=b.totalDegree:=by
  rcases hdvd with ⟨q,rfl⟩
  rw[D94 (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)];omega
theorem exists_squarefree_same_zeros {f:P2} (hf:f≠0):∃ g:P2,g≠0/\Squarefree g/\g.totalDegree<=f.totalDegree ∧ (∀ x y:ℝ,D62 g x y=0↔D62 f x y=0):=by
  suffices h:∀ (N:ℕ) (f:P2),f≠0->f.totalDegree<=N →
      ∃ g:P2,g≠0/\Squarefree g/\g.totalDegree<=f.totalDegree ∧ (∀ x y:ℝ,D62 g x y=0↔D62 f x y=0) from
    h f.totalDegree f hf le_rfl
  intro N
  induction N with
  | zero =>
    intro f hf a0
    have a1:Squarefree f:=by
      have a2:f=MvPolynomial.C (MvPolynomial.coeff 0 f):=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero a0);have hc0:MvPolynomial.coeff 0 f≠0:=fun h0=>hf (by rw[a2,h0,map_zero])
      have hu:IsUnit f:=by rw[a2];exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
      intro d hd;exact isUnit_of_mul_isUnit_left (isUnit_of_dvd_unit hd hu)
    exact⟨f,hf,a1,le_rfl,fun _ _=>Iff.rfl⟩
  | succ N ih =>
    intro f hf a3
    by_cases hsf:Squarefree f
    . exact⟨f,hf,hsf,le_rfl,fun _ _=>Iff.rfl⟩
    . unfold Squarefree at hsf;push Not at hsf;obtain⟨d,⟨q,hfq⟩,hnot_unit⟩:=hsf;have a4:d≠0:=fun h0=>hf (by rw[hfq,h0,zero_mul,zero_mul])
      have a5:q≠0:=fun h0=>hf (by rw[hfq,h0,mul_zero])
      have a6:1<=d.totalDegree:=by
        by_contra h0;have hd0:d.totalDegree=0:=by omega
        have a7:d=MvPolynomial.C (MvPolynomial.coeff 0 d):=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0;have hc0:MvPolynomial.coeff 0 d≠0:=fun h=>a4 (by rw[a7,h,map_zero])
        exact hnot_unit (by rw[a7];exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
      set f':=d*q;have a8:f'≠0:=mul_ne_zero a4 a5
      have a9:f.totalDegree=d.totalDegree+f'.totalDegree:=by
        have:f=d*f':=by rw[hfq,mul_assoc]
        rw[this,D94 a4 a8]
      obtain⟨g,b0,b1,b2,b3⟩:=ih f' a8 (by omega)
      refine⟨g,b0,b1,b2.trans (by omega),fun x y=>?_⟩
      rw[b3 x y]
      have b4:D62 f x y=D62 d x y*D62 f' x y:=by
        have:f=d*f':=by rw[hfq,mul_assoc]
        rw[this];simp[D62]
      have b5:D62 f' x y=D62 d x y*D62 q x y:=by simp[f',D62]
      rw[b4,b5,mul_eq_zero,mul_eq_zero,mul_eq_zero];tauto
lemma D96 {g:P2}
    (hg_sf:Squarefree g) (hg_gen:D91 g) :
    IsCoprime ((D66 g).map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))))
              ((D66 g).derivative.map (algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ)))):=by
  let K:=FractionRing (Polynomial ℝ);let ι:=algebraMap (Polynomial ℝ) K;have hι : Function.Injective ι:=IsFractionRing.injective (Polynomial ℝ) K;set G:=D66 g
  have a0:Squarefree G:=by
    intro d hd
    have a1:D67 d*D67 d ∣ g:=by
      rcases hd with ⟨q,hq⟩
      exact⟨D67 q,by rw[<- map_mul,<- map_mul,<- hq,D68]⟩
    have hu:=hg_sf (D67 d) a1;have:=hu.map D66;rwa[D70] at this
  have a2:Squarefree (G.map ι):=by
    intro p hp
    by_cases hp0:p=0
    . exfalso;rw[hp0,zero_mul,zero_dvd_iff] at hp;obtain⟨c,hc,hlc⟩:=D91.leadingCoeff_eq hg_gen;have hG0:G=0:=Polynomial.map_injective ι hι (by rw[hp,Polynomial.map_zero])
      change G.leadingCoeff=Polynomial.C c at hlc;rw[hG0,Polynomial.leadingCoeff_zero] at hlc;exact C_ne_zero.mpr hc hlc.symm
    set a3:=IsLocalization.integerNormalization (Polynomial ℝ)⁰ p;obtain⟨b,a4,a5⟩:=IsLocalization.integerNormalization_spec (Polynomial ℝ)⁰ p;have a6:b≠0:=mem_nonZeroDivisors_iff_ne_zero.mp a4
    have h2:a3.map ι=Polynomial.C (ι b)*p:=by change (IsLocalization.integerNormalization (Polynomial ℝ)⁰ p).map (algebraMap (Polynomial ℝ) K)=_;rw[a5,Algebra.smul_def,IsScalarTower.algebraMap_eq (Polynomial ℝ) K (Polynomial K),RingHom.comp_apply,Polynomial.algebraMap_eq]
    have a7:a3≠0:=by
      intro h0;have a8:Polynomial.C (ι b)*p=0:=by rw[<- h2,h0,Polynomial.map_zero]
      have hCb:Polynomial.C (ι b)≠0:=C_ne_zero.mpr fun h=>a6 (hι (by simpa using h))
      exact hp0 ((mul_eq_zero.mp a8).resolve_left hCb)
    let a9:=a3.primPart;have b0:a9.IsPrimitive:=Polynomial.isPrimitive_primPart a3
    have b1:Associated (a9.map ι) p:=by
      have h1:a3.map ι=Polynomial.C (ι a3.content)*a9.map ι:=by
        conv_lhs=>rw[a3.eq_C_content_mul_primPart]
        rw[Polynomial.map_mul,Polynomial.map_C]
      have b2:a3.content≠0:=mt Polynomial.content_eq_zero_iff.mp a7;have hu1:IsUnit (Polynomial.C (ι a3.content)):=Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h=>b2 (hι (by simpa using h)))
      have hu2:IsUnit (Polynomial.C (ι b)):=Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h=>a6 (hι (by simpa using h)))
      have h3:Associated (a9.map ι) (a3.map ι):=by rw[h1,mul_comm];exact associated_mul_unit_right _ _ hu1
      have h4:Associated p (a3.map ι):=by rw[h2,mul_comm];exact associated_mul_unit_right _ _ hu2
      exact h3.trans h4.symm
    have b3:(a9*a9).IsPrimitive:=b0.mul b0
    have b4:(a9*a9).map ι ∣ G.map ι:=by rw[Polynomial.map_mul];exact (b1.mul_mul b1).dvd_iff_dvd_left.mpr hp
    have b5:a9*a9 ∣ G:=b3.dvd_of_fraction_map_dvd_fraction_map b4;have b6:IsUnit a9:=a0 a9 b5;exact b1.isUnit_iff.mp (b0.isUnit_iff_isUnit_map.mp b6)
  rw[<- derivative_map G ι];rw[<- EuclideanDomain.gcd_isUnit_iff];by_contra hnot_unit;set h:=EuclideanDomain.gcd (G.map ι) (G.map ι).derivative
  have hne:h≠0:=by
    intro h0;have hG0:G.map ι=0:=(EuclideanDomain.gcd_eq_zero_iff.mp h0).1;obtain⟨c,hc,hlc⟩:=D91.leadingCoeff_eq hg_gen;have hG0:G=0:=Polynomial.map_injective ι hι (by rw[hG0,Polynomial.map_zero])
    change G.leadingCoeff=Polynomial.C c at hlc;rw[hG0,Polynomial.leadingCoeff_zero] at hlc;exact C_ne_zero.mpr hc hlc.symm
  obtain⟨q,b7,b8⟩:=WfDvdMonoid.exists_irreducible_factor hnot_unit hne;have b9:q ∣ G.map ι:=b8.trans (EuclideanDomain.gcd_dvd_left _ _);have c0:q ∣ (G.map ι).derivative:=b8.trans (EuclideanDomain.gcd_dvd_right _ _)
  rcases b9 with ⟨r,hr⟩
  have c1:(G.map ι).derivative=q.derivative*r+q*r.derivative:=by rw[hr,derivative_mul]
  have c2:q ∣ q.derivative*r:=by
    have:q.derivative*r=(G.map ι).derivative-q*r.derivative:=by rw[c1];ring
    rw[this];exact dvd_sub c0 (dvd_mul_right q _)
  have c3:0 < q.natDegree:=by
    by_contra h0;have c4:q.natDegree=0:=by omega
    rw[Polynomial.eq_C_of_natDegree_eq_zero c4] at b7;have hc0:q.coeff 0≠0:=fun hc=>b7.ne_zero (by rw[hc,map_zero])
    exact b7.not_isUnit (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  have c5:q.derivative≠0:=by intro h0;have c6:=congrArg (fun P=>P.coeff (q.natDegree-1)) h0;rw[coeff_derivative,coeff_zero,<- Nat.cast_add_one,Nat.sub_add_cancel c3] at c6;have hlc:q.coeff q.natDegree≠0:=leadingCoeff_ne_zero.mpr b7.ne_zero;have c7:((q.natDegree:ℕ):K)≠0:=Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp c3);exact mul_ne_zero hlc c7 c6
  have c8:¬ q ∣ q.derivative:=by intro c9;have hle:=natDegree_le_of_dvd c9 c5;have hlt:q.derivative.natDegree < q.natDegree:=Polynomial.natDegree_derivative_lt (Nat.pos_iff_ne_zero.mp c3);omega
  have d0:Prime q:=UniqueFactorizationMonoid.irreducible_iff_prime.mp b7;have d1:q ∣ r:=(d0.dvd_or_dvd c2).resolve_left c8
  rcases d1 with ⟨s,rfl⟩
  have hq2:q*q ∣ G.map ι:=⟨s,by rw[hr];ring⟩
  exact b7.not_isUnit (a2 q hq2)
theorem D97 {N:ℕ} (M:Matrix (Fin N) (Fin N) (Polynomial ℝ))
    (a:ℝ) :
    (Polynomial.X-Polynomial.C a) ^
      Module.finrank ℝ (LinearMap.ker (M.map (evR a)).mulVecLin) ∣ M.det:=by
  classical
  set Ma:Matrix (Fin N) (Fin N) ℝ:=M.map (evR a);set W:Submodule ℝ (Fin N->ℝ):=LinearMap.ker Ma.mulVecLin
  set r:=Module.finrank ℝ W;obtain⟨W',a0⟩:=Submodule.exists_isCompl W;let b1:=Module.finBasis ℝ W;let b2:=Module.finBasis ℝ W'
  have a1:r+Module.finrank ℝ W'=N:=by have:=Submodule.finrank_add_eq_of_isCompl a0;rwa[Module.finrank_fin_fun] at this
  let a2:Fin r ⊕ Fin (Module.finrank ℝ W') ≃ Fin N:=finSumFinEquiv.trans (finCongr a1);let a3:(W×W') ≃ₗ[ℝ] (Fin N->ℝ):=Submodule.prodEquivOfIsCompl W W' a0;let a4:Module.Basis (Fin r ⊕ Fin (Module.finrank ℝ W')) ℝ (W×W'):=b1.prod b2;let B:Module.Basis (Fin N) ℝ (Fin N->ℝ):=(a4.map a3).reindex a2;let P:Matrix (Fin N) (Fin N) ℝ:=(Pi.basisFun ℝ (Fin N)).toMatrix B
  have a5:P.det≠0:=by have a6:P*B.toMatrix (Pi.basisFun ℝ (Fin N))=1:=Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℝ (Fin N)) B;intro h0;have:=congrArg Matrix.det a6;rw[Matrix.det_mul,h0,zero_mul,Matrix.det_one] at this;exact zero_ne_one this
  have a7:∀ (i j:Fin N),j.val < r->(Ma*P) i j=0:=by
    intro i j hj
    have a8:(Ma*P) i j=(Ma.mulVec (B j)) i:=by
      rw[Matrix.mul_apply,Matrix.mulVec,dotProduct];apply sum_congr rfl;intro k _
      have hPk:P k j=B j k:=by simp[P,Module.Basis.toMatrix_apply,Pi.basisFun_repr]
      rw[hPk]
    rw[a8]
    have a9:B j∈W:=by
      have b0:a2.symm j=Sum.inl ⟨j.val,hj⟩:=by apply a2.injective;rw[Equiv.apply_symm_apply];ext;simp[a2]
      simp only[B,Module.Basis.reindex_apply,b0,Module.Basis.map_apply,a4,Module.Basis.prod_apply,LinearMap.coe_inl,a3];change (b1 ⟨j.val,hj⟩).1+(0:W').1∈W;simp[(b1 ⟨j.val,hj⟩).2]
    have b3:Ma.mulVec (B j)=0:=LinearMap.mem_ker.mp a9;rw[b3];rfl
  set PC:Matrix (Fin N) (Fin N) (Polynomial ℝ):=P.map Polynomial.C
  have b4:∀ (i j:Fin N),j.val < r →
      (Polynomial.X-Polynomial.C a) ∣ (M*PC) i j:=by
    intro i j hj;rw[dvd_iff_isRoot,IsRoot.def]
    have b5:((M*PC).map (evR a)) i j=(Ma*P) i j:=by
      have h1:(M*PC).map (evR a)=M.map (evR a)*PC.map (evR a):=(evR a).mapMatrix.map_mul M PC
      have h2:PC.map (evR a)=P:=by ext u v;simp[PC]
      rw[h1,h2]
    have hev:((M*PC) i j).eval a=((M*PC).map (evR a)) i j:=rfl;rw[hev,b5,a7 i j hj]
  let Q:Matrix (Fin N) (Fin N) (Polynomial ℝ):=Matrix.of fun i j =>
    if hj:j.val < r then (b4 i j hj).choose else (M*PC) i j
  let D:Matrix (Fin N) (Fin N) (Polynomial ℝ):=Matrix.diagonal fun j:Fin N=>if j.val < r then Polynomial.X-Polynomial.C a else 1
  have b6:M*PC=Q*D:=by
    apply Matrix.ext;intro i j;rw[Matrix.mul_diagonal];simp only[Q,Matrix.of_apply];split_ifs with hj
    . rw[mul_comm];exact (b4 i j hj).choose_spec
    . rw[mul_one]
  have b7:M.det*Polynomial.C P.det=Q.det*(Polynomial.X-Polynomial.C a)^r:=by
    have h1:=congrArg Matrix.det b6;rw[Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal] at h1
    have b8:PC.det=Polynomial.C P.det:=by have:PC=Polynomial.C.mapMatrix P:=rfl;rw[this,RingHom.map_det]
    have b9:(∏ j:Fin N,if j.val < r then Polynomial.X-Polynomial.C a else 1)=(Polynomial.X-Polynomial.C a)^r:=by
      rw[<- Finset.prod_filter,Finset.prod_const];congr 1;have c0:r<=N:=by omega
      have heq:(Finset.univ.filter fun j:Fin N=>j.val < r)=Finset.univ.image fun k:Fin r=>(⟨k.val,Nat.lt_of_lt_of_le k.isLt c0⟩:Fin N):=by
        ext j;simp only[mem_filter,mem_univ,true_and,mem_image];constructor
        . intro hj;exact⟨⟨j.val,hj⟩,Fin.ext rfl⟩
        . rintro⟨k,rfl⟩;exact k.isLt
      rw[heq,card_image_of_injective _ (fun x y h=>Fin.ext (Fin.mk.inj h)),card_univ,Fintype.card_fin]
    rw[b8,b9] at h1;exact h1
  refine⟨Polynomial.C P.det⁻¹*Q.det,?_⟩
  have a6:=congrArg (·*Polynomial.C P.det⁻¹) b7;rw[mul_assoc,<- map_mul,mul_inv_cancel₀ a5,map_one,mul_one] at a6;rw[a6];ring
lemma D98 {P:Polynomial ℝ} (hP:P≠0) : ∑ y∈P.roots.toFinset,(P.rootMultiplicity y-1)<=(EuclideanDomain.gcd P P.derivative).natDegree:=by
  classical
  set H:=EuclideanDomain.gcd P P.derivative;have a0:H≠0:=fun h0=>hP (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have a1:∀ y∈P.roots.toFinset,(Polynomial.X-Polynomial.C y)^(P.rootMultiplicity y-1) ∣ H:=by
    intro y _;refine EuclideanDomain.dvd_gcd ?_ ?_
    . exact (pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd P y)
    . cases hm:P.rootMultiplicity y with
      | zero=>simp
      | succ k =>
        simp only[Nat.add_sub_cancel];obtain⟨q,hq⟩:=pow_rootMultiplicity_dvd P y;rw[hm] at hq;rw[hq,derivative_mul,derivative_pow,derivative_X_sub_C,mul_one];refine dvd_add ?_ ?_
        . refine⟨Polynomial.C ((k+1:ℕ):ℝ)*q,by simp;ring⟩
        . refine⟨(Polynomial.X-Polynomial.C y)*q.derivative,by rw[pow_succ];ring⟩
  have a2:(P.roots.toFinset:Set ℝ).Pairwise fun y1 y2 =>
      IsCoprime ((Polynomial.X-Polynomial.C y1)^(P.rootMultiplicity y1-1))
                ((Polynomial.X-Polynomial.C y2)^(P.rootMultiplicity y2-1)):=by
    intro y1 _ y2 _ hne;refine IsCoprime.pow ?_
    refine⟨Polynomial.C ((y2-y1)⁻¹),Polynomial.C (-(y2-y1)⁻¹),?_⟩
    have a3:y2-y1≠0:=sub_ne_zero.mpr hne.symm
    have h1:Polynomial.C (y2-y1)⁻¹*(Polynomial.X-Polynomial.C y1)+Polynomial.C (-(y2-y1)⁻¹)*(Polynomial.X-Polynomial.C y2)=Polynomial.C ((y2-y1)⁻¹*(y2-y1)):=by simp only[map_neg,map_mul,map_sub];ring
    rw[h1,inv_mul_cancel₀ a3,map_one]
  have a4:(∏ y∈P.roots.toFinset,(Polynomial.X-Polynomial.C y)^(P.rootMultiplicity y-1)) ∣ H:=Finset.prod_dvd_of_coprime a2 a1;have hle:=natDegree_le_of_dvd a4 a0
  have a5:(∏ y∈P.roots.toFinset,(Polynomial.X-Polynomial.C y)^(P.rootMultiplicity y-1)).natDegree=∑ y∈P.roots.toFinset,(P.rootMultiplicity y-1):=by rw[natDegree_prod _ _ fun y _=>pow_ne_zero _ (X_sub_C_ne_zero y)];apply sum_congr rfl;intro y _;rw[natDegree_pow,natDegree_X_sub_C,mul_one]
  omega
theorem sum_excess_multiplicity_le {g:P2}
    (hg_sf:Squarefree g) (hg_gen:D91 g) (hD:1<=g.totalDegree) :
    let D:=g.totalDegree;let G:=D66 g;let R:=resultant G G.derivative D (D-1)
    R≠0/\R.natDegree<=D*(D-1) ∧
    (∀ a:ℝ,∑ y∈(G.map (evR a)).roots.toFinset,((G.map (evR a)).rootMultiplicity y-1)<=R.rootMultiplicity a) ∧
    (∑ a∈R.roots.toFinset,∑ y∈(G.map (evR a)).roots.toFinset,
        ((G.map (evR a)).rootMultiplicity y-1)<=D*(D-1)):=by
  classical
  intro D G R;have a0:G.natDegree=D:=D91.natDegree_eq hg_gen
  have a1:G.derivative.natDegree=D-1:=by
    obtain⟨c,hc,a2⟩:=hg_gen;apply le_antisymm
    . exact (natDegree_derivative_le G).trans (by rw[a0])
    . refine le_natDegree_of_ne_zero ?_
      rw[coeff_derivative,<- Nat.cast_add_one,Nat.sub_add_cancel hD];change G.coeff D*((D:ℕ):Polynomial ℝ)≠0;rw[a2,<- C_eq_natCast,<- map_mul];exact C_ne_zero.mpr (mul_ne_zero hc (Nat.cast_ne_zero.mpr (by omega)))
  have a3:R.natDegree<=D*(D-1):=by
    refine D92 G G.derivative D (D-1) (D77 g) fun k=>?_
    rw[coeff_derivative];have h1:(G.coeff (k+1)).natDegree<=D-(k+1):=D77 g (k+1)
    have a4:(G.coeff (k+1)*((k+1:ℕ):Polynomial ℝ)).natDegree<=(G.coeff (k+1)).natDegree:=by
      refine natDegree_mul_le.trans ?_
      rw[<- C_eq_natCast,natDegree_C,add_zero]
    have a5:D-(k+1)<=(D-1)-k:=by omega
    rw[<- Nat.cast_add_one];exact a4.trans (h1.trans a5)
  have hR_ne:R≠0:=by
    let K:=FractionRing (Polynomial ℝ);let ι:=algebraMap (Polynomial ℝ) K;have hι : Function.Injective ι:=IsFractionRing.injective (Polynomial ℝ) K;intro h0
    have hRK:resultant (G.map ι) (G.derivative.map ι)=0:=by
      have h1:(G.map ι).natDegree=D:=by rw[natDegree_map_eq_of_injective hι,a0]
      have h2:(G.derivative.map ι).natDegree=D-1:=by rw[natDegree_map_eq_of_injective hι,a1]
      change resultant (G.map ι) (G.derivative.map ι)
        (G.map ι).natDegree (G.derivative.map ι).natDegree=0
      rw[h1,h2,Polynomial.resultant_map_map];change ι R=0;rw[h0,map_zero]
    exact (Polynomial.resultant_eq_zero_iff.mp hRK).2 (D96 hg_sf hg_gen)
  have a6:∀ a:ℝ,∑ y∈(G.map (evR a)).roots.toFinset,((G.map (evR a)).rootMultiplicity y-1)<=R.rootMultiplicity a:=by
    intro a;set Ga:=G.map (evR a);have a7:Ga.natDegree=D:=D91.natDegree_map_eval hg_gen a;have a8:Ga≠0:=fun h0=>by rw[h0,Polynomial.natDegree_zero] at a7;omega
    have a9:G.derivative.map (evR a)=Ga.derivative:=(derivative_map G (evR a)).symm;have b0:Ga.derivative.natDegree<=D-1:=(natDegree_derivative_le Ga).trans (by rw[a7])
    set H:=EuclideanDomain.gcd Ga Ga.derivative;have b1:H≠0:=fun h0=>a8 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1;have b2:H.natDegree<=D:=(natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) a8).trans a7.le;let F:=Polynomial.sylvesterMap Ga Ga.derivative a7.le b0;set b3:=D+(D-1)-H.natDegree
    have b4:Module.finrank ℝ (LinearMap.range F)<=b3:=by
      let ψ : Polynomial.degreeLT ℝ b3 →ₗ[ℝ] Polynomial.degreeLT ℝ (D+(D-1)) :=
        { toFun:=fun u=>⟨H*u.1,by
            rw[Polynomial.mem_degreeLT]
            by_cases hu0:u.1=0
            . simp[hu0]
            . have b5:u.1.natDegree < b3:=by
                have:=Polynomial.mem_degreeLT.mp u.2;rw[degree_eq_natDegree hu0] at this;exact WithBot.coe_lt_coe.mp this
              rw[degree_eq_natDegree (mul_ne_zero b1 hu0),natDegree_mul b1 hu0];exact WithBot.coe_lt_coe.mpr (show H.natDegree+u.1.natDegree < D+(D-1) by omega)⟩
          map_add':=fun u v=>Subtype.ext (mul_add H u.1 v.1)
          map_smul':=fun r u=>Subtype.ext (by simp[Algebra.smul_def,mul_left_comm]) }
      have b6:LinearMap.range F<=LinearMap.range ψ:=by
        rintro w ⟨⟨p,q⟩,rfl⟩
        have b7:H ∣ (F (p,q)).1:=by
          simp only[F,Polynomial.sylvesterMap_apply_coe]
          exact dvd_add (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_left _ _) _)
                        (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _)
        rcases b7 with ⟨u,hu⟩
        refine⟨⟨u,?_⟩,Subtype.ext hu.symm⟩
        rw[Polynomial.mem_degreeLT]
        by_cases hu0:u=0
        . simp[hu0]
        . have b8:(F (p,q)).1.degree < ↑(D+(D-1)):=Polynomial.mem_degreeLT.mp (F (p,q)).2;rw[hu,degree_eq_natDegree (mul_ne_zero b1 hu0),natDegree_mul b1 hu0] at b8;have hlt:H.natDegree+u.natDegree < D+(D-1):=WithBot.coe_lt_coe.mp b8;rw[degree_eq_natDegree hu0];exact WithBot.coe_lt_coe.mpr (show u.natDegree < b3 by omega)
      calc Module.finrank ℝ (LinearMap.range F)
          <= Module.finrank ℝ (LinearMap.range ψ):=Submodule.finrank_mono b6
        _<=Module.finrank ℝ (Polynomial.degreeLT ℝ b3):=LinearMap.finrank_range_le ψ
        _=b3:=by rw[Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℝ b3),Fintype.card_fin]
    have b9:H.natDegree<=Module.finrank ℝ (LinearMap.ker F):=by
      have hrn:=LinearMap.finrank_range_add_finrank_ker F
      have c0:Module.finrank ℝ (Polynomial.degreeLT ℝ D×Polynomial.degreeLT ℝ (D-1))=D+(D-1):=by rw[Module.finrank_prod,Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℝ D),Module.finrank_eq_card_basis (Polynomial.degreeLT.basis ℝ (D-1)),Fintype.card_fin,Fintype.card_fin]
      rw[c0] at hrn;omega
    let M:=Polynomial.sylvester G G.derivative D (D-1)
    have c1:M.map (evR a)=Polynomial.sylvester Ga Ga.derivative D (D-1):=by have:=Polynomial.sylvester_map_map G G.derivative D (D-1) (evR a);rw[a9] at this;exact this.symm
    let c2:=((Polynomial.degreeLT.basis ℝ D).prod (Polynomial.degreeLT.basis ℝ (D-1))).reindex finSumFinEquiv;let c3:=Polynomial.degreeLT.basis ℝ (D+(D-1))
    have c4:LinearMap.toMatrix c2 c3 F=M.map (evR a):=by rw[c1];exact Polynomial.toMatrix_sylvesterMap' Ga Ga.derivative a7.le b0
    have c5:Module.finrank ℝ (LinearMap.ker (M.map (evR a)).mulVecLin)=Module.finrank ℝ (LinearMap.ker F):=by
      rw[<- c4]
      have c6:(LinearMap.toMatrix c2 c3 F).mulVecLin=c3.equivFun.toLinearMap.comp (F.comp c2.equivFun.symm.toLinearMap):=by
        apply LinearMap.ext;intro v;have h1:=LinearMap.toMatrix_mulVec_repr c2 c3 F (c2.equivFun.symm v)
        have h2:(c2.repr (c2.equivFun.symm v):Fin (D+(D-1))->ℝ)=v:=by ext i;change c2.equivFun (c2.equivFun.symm v) i=v i;rw[LinearEquiv.apply_symm_apply]
        rw[h2] at h1;exact h1
      rw[c6];have c7:LinearMap.ker (c3.equivFun.toLinearMap.comp (F.comp c2.equivFun.symm.toLinearMap))=LinearMap.ker (F.comp c2.equivFun.symm.toLinearMap):=LinearMap.ker_comp_of_ker_eq_bot _ c3.equivFun.ker;rw[c7]
      exact (LinearEquiv.ofLinearMap (LinearMap.codRestrict _ (c2.equivFun.symm.toLinearMap.comp (Submodule.subtype _)) fun ⟨x,hx⟩=>hx) (LinearMap.codRestrict _ (c2.equivFun.toLinearMap.comp (Submodule.subtype _)) fun ⟨y,hy⟩=>by
          change F (c2.equivFun.symm (c2.equivFun y))=0;rw[LinearEquiv.symm_apply_apply];exact hy)
        (by
          apply LinearMap.ext;intro ⟨y,hy⟩;apply Subtype.ext;change c2.equivFun.symm (c2.equivFun y)=y;exact c2.equivFun.symm_apply_apply y)
        (by
          apply LinearMap.ext;intro ⟨x,hx⟩;apply Subtype.ext;change c2.equivFun (c2.equivFun.symm x)=x;exact c2.equivFun.apply_symm_apply x)).finrank_eq
    have c8:(Polynomial.X-Polynomial.C a)^Module.finrank ℝ (LinearMap.ker (M.map (evR a)).mulVecLin) ∣ R:=D97 M a;have c9:Module.finrank ℝ (LinearMap.ker (M.map (evR a)).mulVecLin)<=R.rootMultiplicity a:=(Polynomial.le_rootMultiplicity_iff hR_ne).mpr c8
    calc ∑ y∈Ga.roots.toFinset,(Ga.rootMultiplicity y-1)
        <= H.natDegree:=D98 a8
      _<=Module.finrank ℝ (LinearMap.ker F):=b9
      _=Module.finrank ℝ (LinearMap.ker (M.map (evR a)).mulVecLin):=c5.symm
      _<=R.rootMultiplicity a:=c9
  have d0 : ∑ a∈R.roots.toFinset,∑ y∈(G.map (evR a)).roots.toFinset,((G.map (evR a)).rootMultiplicity y-1)<=D*(D-1):=by
    calc ∑ a∈R.roots.toFinset,∑ y∈(G.map (evR a)).roots.toFinset,((G.map (evR a)).rootMultiplicity y-1)
        <= ∑ a∈R.roots.toFinset,R.rootMultiplicity a:=sum_le_sum fun a _=>a6 a
      _=∑ a∈R.roots.toFinset,R.roots.count a:=sum_congr rfl fun a _=>(count_roots R).symm
      _=R.roots.card:=Multiset.toFinset_sum_count_eq R.roots
      _<=R.natDegree:=card_roots' R
      _<=D*(D-1):=a3
  exact⟨hR_ne,a3,a6,d0⟩
end M2
section M2b
open Finset Polynomial
open scoped Classical
structure PlaneCurveAlgebra : Prop where
  natDegree_toYPoly_of_generic:∀ {g:P2},D91 g->(D66 g).natDegree=g.totalDegree
  totalDegree_shearHom:∀ (t:ℝ) (f:P2),(D78 t f).totalDegree=f.totalDegree
  squarefree_shearHom:∀ {t:ℝ} {f:P2},Squarefree f->Squarefree (D78 t f)
  exists_squarefree_same_zeros:∀ {f:P2},f≠0 →
    ∃ g:P2,g≠0/\Squarefree g/\g.totalDegree<=f.totalDegree ∧ ∀ x y:ℝ,D62 g x y=0↔D62 f x y=0
  exists_generic_shear:∀ {f:P2},f≠0 →
    ∃ t:ℝ,D91 (D78 t f)
  bezout_2d:∀ {f g:P2},f≠0->g≠0->IsRelPrime f g →
    ∃ S:Finset (R2),S.card<=f.totalDegree*g.totalDegree ∧ ∀ p:R2,D62 f p.1 p.2=0->D62 g p.1 p.2=0->p∈S
  sum_excess_multiplicity_le:∀ {g:P2},Squarefree g->D91 g->1<=g.totalDegree →
    let D:=g.totalDegree;let G:=D66 g;let R:=resultant G G.derivative D (D-1)
    R≠0/\R.natDegree<=D*(D-1) ∧
    (∀ a:ℝ,∑ y∈(G.map (evR a)).roots.toFinset,((G.map (evR a)).rootMultiplicity y-1)<=R.rootMultiplicity a) ∧
    (∑ a∈R.roots.toFinset,∑ y∈(G.map (evR a)).roots.toFinset,((G.map (evR a)).rootMultiplicity y-1)<=D*(D-1))
lemma D99:PlaneCurveAlgebra where
  natDegree_toYPoly_of_generic:=D91.natDegree_eq
  totalDegree_shearHom:=totalDegree_shearHom
  squarefree_shearHom:=fun {t f} hf x hx=>by
    have hx':D78 (-t) x*D78 (-t) x ∣ f:=by
      rcases hx with ⟨q,hq⟩
      refine⟨D78 (-t) q,?_⟩
      have h1:=congrArg (D78 (-t)) hq;rw[D82,neg_add_cancel,D83,map_mul,map_mul] at h1;exact h1
    have hu:=hf (D78 (-t) x) hx'
    have h2:x=D78 t (D78 (-t) x):=by rw[D82,add_neg_cancel,D83]
    rw[h2];exact hu.map (D78 t).toMonoidHom
  exists_squarefree_same_zeros:=exists_squarefree_same_zeros
  exists_generic_shear:=fun {f} hf=>by
    obtain⟨t,ht,_⟩:=exists_generic_shear {f} (by simpa using hf) ∅
    exact⟨t,ht f (by simp)⟩
  bezout_2d:=fun {f g} hf hg hcop=>by
    let Z:Set (R2):={p:R2 | D62 f p.1 p.2=0/\D62 g p.1 p.2=0}
    have a0:Z.Finite:=by by_contra hinf;obtain⟨S,a1,a2⟩:=Set.Infinite.exists_subset_card_eq hinf (f.totalDegree*g.totalDegree+1);have hle:=bezout_2d hf hg hcop S fun p hp=>a1 hp;omega
    exact⟨a0.toFinset,bezout_2d hf hg hcop a0.toFinset (fun p hp=>a0.mem_toFinset.mp hp),fun p h1 h2=>a0.mem_toFinset.mpr ⟨h1,h2⟩⟩
  sum_excess_multiplicity_le:=sum_excess_multiplicity_le
lemma D100 {p q:P2} (hp:p≠0) (hq:q≠0):(p*q).totalDegree=p.totalDegree+q.totalDegree:=D94 hp hq
lemma D101 (G:PP):Continuous (fun p:R2=>(G.map (evR p.1)).eval p.2):=by
  have heq:(fun p:R2=>(G.map (evR p.1)).eval p.2)=fun p=>∑ k∈Finset.range (G.natDegree+1),(G.coeff k).eval p.1*p.2^k:=by ext p;rw[eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _))];apply sum_congr rfl;intro k _;rw[coeff_map,Polynomial.coe_evalRingHom]
  rw[heq];refine continuous_finsetSum _ fun k _=>?_
  exact ((G.coeff k).continuous.comp continuous_fst).mul (continuous_snd.pow k)
lemma D102 {f h:P2} (hf:f≠0) (hh:h≠0):∃ d f' h':P2,f=d*f'/\h=d*h'/\IsRelPrime f' h':=by
  suffices H:∀ n:ℕ,∀ f h:P2,f.totalDegree<=n->f≠0->h≠0 →
      ∃ d f' h',f=d*f'/\h=d*h'/\IsRelPrime f' h' from
    H f.totalDegree f h le_rfl hf hh
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f h a0 hf hh
    by_cases hrp:IsRelPrime f h
    . exact⟨1,f,h,(one_mul f).symm,(one_mul h).symm,hrp⟩
    . simp only[IsRelPrime,not_forall] at hrp;obtain⟨q,hqf,hqh,a1⟩:=hrp
      rcases hqf with ⟨f1,hf1⟩
      rcases hqh with ⟨h1,hh1⟩
      have a2:q≠0:=fun h0=>hf (by rw[hf1,h0,zero_mul])
      have a3:f1≠0:=fun h0=>hf (by rw[hf1,h0,mul_zero])
      have a4:h1≠0:=fun h0=>hh (by rw[hh1,h0,mul_zero])
      have a5:1<=q.totalDegree:=by
        by_contra h0;have a6:q.totalDegree=0:=by omega
        have hqC:q=MvPolynomial.C (MvPolynomial.coeff 0 q):=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp a6;have hc0:MvPolynomial.coeff 0 q≠0:=fun hc=>a2 (by rw[hqC,hc,map_zero])
        exact a1 (hqC ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
      have a7:(q*f1).totalDegree=q.totalDegree+f1.totalDegree:=D100 a2 a3;have hlt:f1.totalDegree < n:=by rw[<- hf1] at a7;omega
      obtain⟨d1,f',h',a8,a9,hrp'⟩:=ih f1.totalDegree hlt f1 h1 le_rfl a3 a4;exact⟨q*d1,f',h',by rw[hf1,a8,mul_assoc],by rw[hh1,a9,mul_assoc],hrp'⟩
lemma D103 (alg:PlaneCurveAlgebra) {g:P2}
    (hg_gen:D91 g) :
    ∃ c:ℝ,c≠0 ∧ (D66 g).natDegree=g.totalDegree ∧ (D66 g).coeff g.totalDegree=Polynomial.C c ∧ ∀ x:ℝ,((D66 g).map (evR x)).natDegree=g.totalDegree ∧ ((D66 g).map (evR x)).coeff g.totalDegree=c ∧
        ((D66 g).map (evR x))≠0:=by
  obtain⟨c,hc,a0⟩:=hg_gen;have a1:(D66 g).natDegree=g.totalDegree:=alg.natDegree_toYPoly_of_generic ⟨c,hc,a0⟩;refine⟨c,hc,a1,a0,fun x=>?_⟩
  have hcx:((D66 g).map (evR x)).coeff g.totalDegree=c:=by rw[coeff_map,a0,Polynomial.coe_evalRingHom,eval_C]
  have hdx:((D66 g).map (evR x)).natDegree=g.totalDegree:=by
    apply le_antisymm
    . exact (natDegree_map_le).trans a1.le
    . exact le_natDegree_of_ne_zero (by rw[hcx];exact hc)
  have hne:(D66 g).map (evR x)≠0:=fun h0=>by rw[h0,coeff_zero] at hcx;exact hc hcx.symm
  exact⟨hdx,hcx,hne⟩
lemma D104 (alg:PlaneCurveAlgebra) {g:P2}
    (hg_gen:D91 g) (hD:1<=g.totalDegree) (a b:ℝ) :
    ∃ M:ℝ,1<=M/\∀ x∈Set.Icc a b,∀ y:ℝ,D62 g x y=0->|y|<=M:=by
  obtain⟨c,hc,_,_,a0⟩:=D103 alg hg_gen;set D:=g.totalDegree;set G:=D66 g;let Bnd:ℝ->ℝ:=fun x=>1+|c|⁻¹*∑ k∈Finset.range D,|(G.coeff k).eval x|
  have a1:Continuous Bnd:=continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun k _=>(G.coeff k).continuous.abs))
  have a2:∀ x y:ℝ,D62 g x y=0->|y|<=Bnd x:=by
    intro x y hy
    by_cases hy1 : |y|<=1
    . have hnn:0<=|c|⁻¹*∑ k∈Finset.range D,|(G.coeff k).eval x|:=by
        refine mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (sum_nonneg fun k _=>abs_nonneg _)
      dsimp only[Bnd];linarith
    . push Not at hy1;have a3:0 < |y|:=by linarith
      have hev:((G.map (evR x)).eval y)=0:=by rw[D72];exact hy
      rw[eval_eq_sum_range' (by rw[(a0 x).1];exact Nat.lt_succ_self D),Finset.sum_range_succ,(a0 x).2.1] at hev
      have hcy:c*y^D=-∑ k∈Finset.range D,((G.map (evR x)).coeff k)*y^k:=by linarith
      have a4 : |c| * |y|^D<=(∑ k∈Finset.range D,|(G.coeff k).eval x|) * |y|^(D-1):=by
        calc |c| * |y|^D=|c*y^D|:=by rw[abs_mul,abs_pow]
          _=|∑ k∈Finset.range D,((G.map (evR x)).coeff k)*y^k|:=by rw[hcy,abs_neg]
          _<=∑ k∈Finset.range D,|((G.map (evR x)).coeff k)*y^k|:=Finset.abs_sum_le_sum_abs _ _
          _<=∑ k∈Finset.range D,|(G.coeff k).eval x| * |y|^(D-1):=by
              refine sum_le_sum fun k hk=>?_
              rw[coeff_map,Polynomial.coe_evalRingHom,abs_mul,abs_pow];refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact pow_le_pow_right₀ hy1.le (by have:=mem_range.mp hk;omega)
          _=(∑ k∈Finset.range D,|(G.coeff k).eval x|) * |y|^(D-1):=(sum_mul _ _ _).symm
      have a5 : |y|^D=|y| * |y|^(D-1):=by conv_lhs=>rw[show D=(D-1)+1 by omega,pow_succ,mul_comm]
      rw[a5,<- mul_assoc] at a4;have a6:0 < |y|^(D-1):=pow_pos a3 _;have a7 : |c| * |y|<=∑ k∈Finset.range D,|(G.coeff k).eval x|:=le_of_mul_le_mul_right a4 a6;have a8:0 < |c|:=abs_pos.mpr hc
      have a9 : |y|<=|c|⁻¹*∑ k∈Finset.range D,|(G.coeff k).eval x|:=by have:=mul_le_mul_of_nonneg_left a7 (inv_nonneg.mpr a8.le);rwa[<- mul_assoc,inv_mul_cancel₀ a8.ne',one_mul] at this
      dsimp only[Bnd];linarith
  by_cases hab:a<=b
  . obtain⟨x_max,_,b0⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) a1.continuousOn;refine⟨max 1 (Bnd x_max),le_max_left _ _,fun x hx y hy=>?_⟩
    exact (a2 x y hy).trans ((b0 hx).trans (le_max_right _ _))
  . exact⟨1,le_rfl,fun x hx=>absurd (hx.1.trans hx.2) hab⟩
lemma D105 (G:PP) (x0 M η : ℝ) (_hM:0<=M) (hη : 0 < η):∃ e > 0,∀ x y:ℝ,|x-x0| < e->|y|<=M →
      |(G.map (evR x)).eval y-(G.map (evR x0)).eval y| < η:=by
  let a0:ℝ->ℝ:=fun x =>
    ∑ k∈Finset.range (G.natDegree+1),|(G.coeff k).eval x-(G.coeff k).eval x0| * M^k
  have a1:Continuous a0:=continuous_finsetSum _ fun k _ =>
      (((G.coeff k).continuous.sub continuous_const).abs).mul continuous_const
  have a2:a0 x0=0:=by simp[a0]
  have a3:∀ᶠ x in nhds x0,a0 x < η:=(a1.continuousAt.tendsto.eventually (gt_mem_nhds (by rw[a2];exact hη)))
  rw[Metric.eventually_nhds_iff] at a3;obtain⟨e,he,a4⟩:=a3;refine⟨e,he,fun x y hx hy=>?_⟩
  have h1:(G.map (evR x)).eval y-(G.map (evR x0)).eval y=∑ k∈Finset.range (G.natDegree+1),((G.coeff k).eval x-(G.coeff k).eval x0)*y^k:=by
    rw[eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _)),eval_eq_sum_range' (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _)),<- sum_sub_distrib];apply sum_congr rfl;intro k _;rw[coeff_map,coeff_map,Polynomial.coe_evalRingHom,Polynomial.coe_evalRingHom];ring
  calc |(G.map (evR x)).eval y-(G.map (evR x0)).eval y|
      <= ∑ k∈Finset.range (G.natDegree+1),|((G.coeff k).eval x-(G.coeff k).eval x0)*y^k|:=by rw[h1];exact Finset.abs_sum_le_sum_abs _ _
    _<=a0 x:=by
        refine sum_le_sum fun k _=>?_
        rw[abs_mul,abs_pow];exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy k) (abs_nonneg _)
    _ < η:=a4 (by rwa[Real.dist_eq])
lemma D106 (G:PP) (x0 y0 d0_:ℝ) (hd0:0 < d0_)
    (hzero:(G.map (evR x0)).eval y0=0)
    (hderiv:(G.map (evR x0)).derivative.eval y0≠0) :
    ∃ (e d:ℝ) (φ : ℝ->ℝ),0 < e/\0 < d/\d<=d0_ ∧ φ x0=y0 ∧ ContinuousOn φ (Set.Ioo (x0-e) (x0+e)) ∧ (∀ x∈Set.Ioo (x0-e) (x0+e),φ x∈Set.Ioo (y0-d) (y0+d) ∧ (G.map (evR x)).eval (φ x)=0 ∧
        ∀ y∈Set.Icc (y0-d) (y0+d),(G.map (evR x)).eval y=0->y=φ x):=by
  suffices H:∀ (G:PP),(G.map (evR x0)).eval y0=0 →
      0 < (G.map (evR x0)).derivative.eval y0 →
      ∃ (e d:ℝ) (φ : ℝ->ℝ),0 < e/\0 < d/\d<=d0_ ∧ φ x0=y0 ∧ ContinuousOn φ (Set.Ioo (x0-e) (x0+e)) ∧ (∀ x∈Set.Ioo (x0-e) (x0+e),φ x∈Set.Ioo (y0-d) (y0+d) ∧ (G.map (evR x)).eval (φ x)=0 ∧
          ∀ y∈Set.Icc (y0-d) (y0+d),(G.map (evR x)).eval y=0->y=φ x) by
    rcases lt_or_gt_of_ne hderiv with hlt | hgt
    . obtain⟨e,d,φ,he,hd,a0,hf0,a1,a2⟩:=H (-G) (by simp[hzero])
        (by rw[Polynomial.map_neg,Polynomial.derivative_neg,eval_neg];linarith)
      refine⟨e,d,φ,he,hd,a0,hf0,a1,fun x hx=>?_⟩
      obtain⟨a3,hz,hu⟩:=a2 x hx;refine⟨a3,by simpa using hz,fun y hy hy0=>hu y hy (by simp[hy0])⟩
    . exact H G hzero hgt
  clear hzero hderiv G;intro G hzero a4;have a5:Continuous (fun p:R2=>(G.derivative.map (evR p.1)).eval p.2):=D101 G.derivative;have a6:IsOpen {p:R2 | 0 < (G.derivative.map (evR p.1)).eval p.2}:=isOpen_lt continuous_const a5
  have a7:(x0,y0)∈{p:R2 | 0 < (G.derivative.map (evR p.1)).eval p.2}:=by change 0 < (G.derivative.map (evR x0)).eval y0;rwa[<- derivative_map]
  obtain⟨U,V,hU,hV,hxU,hyV,hUV⟩:=isOpen_prod_iff.mp a6 x0 y0 a7;obtain⟨e1_,he1,a8⟩:=Metric.isOpen_iff.mp hU x0 hxU;obtain⟨d1_,hd1,a9⟩:=Metric.isOpen_iff.mp hV y0 hyV;set d:=min d0_ (d1_/2);have b0:0 < d:=lt_min hd0 (half_pos hd1);have b1:d<=d0_:=min_le_left _ _
  have b2:∀ x∈Set.Ioo (x0-e1_) (x0+e1_),∀ y∈Set.Icc (y0-d) (y0+d),0 < (G.map (evR x)).derivative.eval y:=by
    intro x hx y hy;rw[derivative_map];have hx':x∈U:=a8 (by rw[Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith [hx.1,hx.2])
    have hy':y∈V:=a9 (by
      rw[Metric.mem_ball,Real.dist_eq,abs_lt];have:d < d1_:=(min_le_right _ _).trans_lt (half_lt_self hd1);constructor <;> linarith [hy.1,hy.2])
    exact hUV (Set.mk_mem_prod hx' hy')
  have b3:∀ x∈Set.Ioo (x0-e1_) (x0+e1_),StrictMonoOn (fun y=>(G.map (evR x)).eval y) (Set.Icc (y0-d) (y0+d)):=by
    intro x hx
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (G.map (evR x)).continuous.continuousOn fun y hy=>?_
    rw[(G.map (evR x)).hasDerivAt y |>.deriv];exact b2 x hx y (interior_subset hy)
  have b4:x0∈Set.Ioo (x0-e1_) (x0+e1_):=⟨by linarith,by linarith⟩
  have b5:(G.map (evR x0)).eval (y0-d) < 0:=by rw[<- hzero];exact b3 x0 b4 ⟨le_rfl,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
  have b6:0 < (G.map (evR x0)).eval (y0+d):=by rw[<- hzero];exact b3 x0 b4 ⟨by linarith,by linarith⟩ ⟨by linarith,le_rfl⟩ (by linarith)
  have b7:Continuous fun x=>(G.map (evR x)).eval (y0-d):=(D101 G).comp (continuous_id.prodMk continuous_const);have b8:Continuous fun x=>(G.map (evR x)).eval (y0+d):=(D101 G).comp (continuous_id.prodMk continuous_const);have b9:∀ᶠ x in nhds x0,(G.map (evR x)).eval (y0-d) < 0:=b7.continuousAt.tendsto.eventually (gt_mem_nhds b5)
  have c0:∀ᶠ x in nhds x0,0 < (G.map (evR x)).eval (y0+d):=b8.continuousAt.tendsto.eventually (lt_mem_nhds b6);obtain⟨e2_,he2,c1⟩:=Metric.eventually_nhds_iff.mp (b9.and c0);set e:=min e1_ e2_;have c2:0 < e:=lt_min he1 he2
  have c3:Set.Ioo (x0-e) (x0+e)⊆Set.Ioo (x0-e1_) (x0+e1_):=fun x hx =>
    ⟨by linarith [hx.1,min_le_left e1_ e2_],by linarith [hx.2,min_le_left e1_ e2_]⟩
  have c4:∀ x∈Set.Ioo (x0-e) (x0+e),(G.map (evR x)).eval (y0-d) < 0 ∧ 0 < (G.map (evR x)).eval (y0+d):=by
    intro x hx
    exact c1 (by
      rw[Real.dist_eq,abs_lt];constructor <;> linarith [hx.1,hx.2,min_le_right e1_ e2_])
  have c5:∀ x∈Set.Ioo (x0-e) (x0+e),∃ y∈Set.Ioo (y0-d) (y0+d),(G.map (evR x)).eval y=0:=by
    intro x hx;have hs:=c4 x hx
    have c6:(0:ℝ)∈Set.Icc ((G.map (evR x)).eval (y0-d))
        ((G.map (evR x)).eval (y0+d)):=⟨hs.1.le,hs.2.le⟩
    obtain⟨y,c7,hy0⟩:=intermediate_value_Icc (by linarith:y0-d<=y0+d)
      (G.map (evR x)).continuous.continuousOn c6
    dsimp only at hy0;refine⟨y,⟨lt_of_le_of_ne c7.1 fun h=>by rw[h,hy0] at hs;linarith,lt_of_le_of_ne c7.2 fun h=>by rw[<- h,hy0] at hs;linarith⟩,hy0⟩
  let φ : ℝ->ℝ:=fun x =>
    if hx:x∈Set.Ioo (x0-e) (x0+e) then (c5 x hx).choose else y0
  have c8:∀ x∈Set.Ioo (x0-e) (x0+e),φ x∈Set.Ioo (y0-d) (y0+d) ∧ (G.map (evR x)).eval (φ x)=0 ∧ ∀ y∈Set.Icc (y0-d) (y0+d),(G.map (evR x)).eval y=0->y=φ x:=by
    intro x hx;have c9:=(c5 x hx).choose_spec;simp only[φ,dif_pos hx];refine⟨c9.1,c9.2,fun y hy hy0=>?_⟩
    exact (b3 x (c3 hx)).injOn hy ⟨c9.1.1.le,c9.1.2.le⟩ (hy0.trans c9.2.symm)
  have hf0 : φ x0=y0:=by
    have hx0:x0∈Set.Ioo (x0-e) (x0+e):=⟨by linarith,by linarith⟩
    exact ((c8 x0 hx0).2.2 y0 ⟨by linarith,by linarith⟩ hzero).symm
  have d0:ContinuousOn φ (Set.Ioo (x0-e) (x0+e)):=by
    rw[Metric.continuousOn_iff];intro x1 hx1 η hη;obtain⟨d1,d2,_⟩:=c8 x1 hx1;set y':=min (η / 2) (min (φ x1-(y0-d)) ((y0+d) - φ x1));have d3:y'<=η / 2:=min_le_left _ _;have d4:y'<=φ x1-(y0-d):=(min_le_right _ _).trans (min_le_left _ _);have d5:y'<=(y0+d) - φ x1:=(min_le_right _ _).trans (min_le_right _ _);have d6:0 < y':=lt_min (half_pos hη) (lt_min (by linarith [d1.1]) (by linarith [d1.2]))
    have d7:(G.map (evR x1)).eval (φ x1-y') < 0:=by
      rw[<- d2]
      exact b3 x1 (c3 hx1) ⟨by linarith,by linarith [d1.2]⟩
        ⟨d1.1.le,d1.2.le⟩ (by linarith)
    have d8:0 < (G.map (evR x1)).eval (φ x1+y'):=by
      rw[<- d2]
      exact b3 x1 (c3 hx1) ⟨d1.1.le,d1.2.le⟩
        ⟨by linarith [d1.1],by linarith⟩ (by linarith)
    have hc1:Continuous fun x=>(G.map (evR x)).eval (φ x1-y'):=(D101 G).comp (continuous_id.prodMk continuous_const);have hc2:Continuous fun x=>(G.map (evR x)).eval (φ x1+y'):=(D101 G).comp (continuous_id.prodMk continuous_const)
    obtain⟨ρ,d9,hr⟩:=Metric.eventually_nhds_iff.mp
      ((hc1.continuousAt.tendsto.eventually (gt_mem_nhds d7)).and (hc2.continuousAt.tendsto.eventually (lt_mem_nhds d8)))
    refine⟨ρ,d9,fun x hx hdist=>?_⟩
    have hs:=hr hdist
    obtain⟨y,c7,hy0⟩:=intermediate_value_Icc (by linarith : φ x1-y'<=φ x1+y')
      (G.map (evR x)).continuous.continuousOn ⟨hs.1.le,hs.2.le⟩
    have e0:y∈Set.Icc (y0-d) (y0+d):=⟨by linarith [c7.1],by linarith [c7.2]⟩
    have e1:y=φ x:=(c8 x hx).2.2 y e0 hy0;rw[<- e1,Real.dist_eq,abs_lt];have e2:y' < η:=d3.trans_lt (half_lt_self hη);constructor <;> linarith [c7.1,c7.2]
  exact⟨e,d,φ,c2,b0,b1,hf0,d0,c8⟩
lemma D107 (alg:PlaneCurveAlgebra)
    {g:P2} (hg_gen:D91 g) (hD:1<=g.totalDegree)
    {I:Set ℝ} (hI_open:IsOpen I) (hI_conn:IsConnected I)
    (hsimple:∀ x∈I,∀ y:ℝ,D62 g x y=0 → ((D66 g).map (evR x)).derivative.eval y≠0) :
    ∃ (k:ℕ) (r:Fin k->ℝ->ℝ),k<=g.totalDegree ∧ (∀ j:Fin k,ContinuousOn (r j) I) ∧ (∀ x∈I,StrictMono fun j:Fin k=>r j x) ∧
      (∀ x∈I,∀ y:ℝ,D62 g x y=0↔∃ j:Fin k,y=r j x):=by
  obtain⟨c,hc,_,_,a0⟩:=D103 alg hg_gen;set G:=D66 g;let S:ℝ->Finset ℝ:=fun x=>(G.map (evR x)).roots.toFinset
  have a1:∀ x y:ℝ,y∈S x↔D62 g x y=0:=fun x y=>by simp only[S,Multiset.mem_toFinset,mem_roots (a0 x).2.2,IsRoot.def,G,D72]
  have a2:∀ x0∈I,∃ ε > 0,Set.Ioo (x0 - ε) (x0+ε)⊆I ∧ ∃ φ : Fin (S x0).card->ℝ->ℝ,(∀ j,ContinuousOn (φ j) (Set.Ioo (x0 - ε) (x0+ε))) ∧ (∀ x∈Set.Ioo (x0 - ε) (x0+ε),StrictMono fun j=>φ j x) ∧ (∀ x∈Set.Ioo (x0 - ε) (x0+ε),∀ y,D62 g x y=0↔∃ j,y=φ j x):=by
    intro x0 hx0;obtain⟨eI,a3,a4⟩:=Metric.isOpen_iff.mp hI_open x0 hx0;obtain⟨M,hM1,a5⟩:=D104 alg hg_gen hD (x0-1) (x0+1);set a6:=(S x0).card;let e:Fin a6 ↪o ℝ:=(S x0).orderEmbOfFin rfl
    have a7:∃ d0_ > 0,∀ i j:Fin a6,i < j->e i+d0_ < e j-d0_:=by
      let a8:=(Finset.univ:Finset (Fin a6×Fin a6)).filter fun ij=>ij.1 < ij.2
      by_cases hp:a8.Nonempty
      . obtain⟨ij0,a9,b0⟩:=exists_min_image a8 (fun ij=>e ij.2-e ij.1) hp;have hlt:ij0.1 < ij0.2:=(mem_filter.mp a9).2;have b1:0 < e ij0.2-e ij0.1:=sub_pos.mpr (e.strictMono hlt);refine⟨(e ij0.2-e ij0.1)/3,by linarith,fun i j hij=>?_⟩
        have hle:=b0 (i,j) (mem_filter.mpr ⟨mem_univ _,hij⟩);linarith
      . refine⟨1,zero_lt_one,fun i j hij=>absurd ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩⟩ hp⟩
    obtain⟨d0_,b2,b3⟩:=a7
    have b4:∀ j:Fin a6,∃ (ej dj:ℝ) (fj:ℝ->ℝ),0 < ej/\0 < dj/\dj<=d0_ ∧ fj x0=e j ∧ ContinuousOn fj (Set.Ioo (x0-ej) (x0+ej)) ∧ (∀ x∈Set.Ioo (x0-ej) (x0+ej),fj x∈Set.Ioo (e j-dj) (e j+dj) ∧ (G.map (evR x)).eval (fj x)=0 ∧ ∀ y∈Set.Icc (e j-dj) (e j+dj),(G.map (evR x)).eval y=0->y=fj x):=by
      intro j;have b5:e j∈S x0:=orderEmbOfFin_mem (S x0) rfl j;have hz:D62 g x0 (e j)=0:=(a1 x0 (e j)).mp b5
      exact D106 G x0 (e j) d0_ b2 (by rw[D72];exact hz)
        (hsimple x0 hx0 (e j) hz)
    choose ej dj fj hεj_pos hδj_pos hδj_le hfj0 hφj_cont hφj_spec using b4
    let b6:Set ℝ:=Set.Icc (-M) M \ ⋃ j:Fin a6,Set.Ioo (e j-dj j) (e j+dj j);have b7:IsCompact b6:=isCompact_Icc.diff (isOpen_iUnion fun j=>isOpen_Ioo)
    have b8:∀ y∈b6,(G.map (evR x0)).eval y≠0:=by
      intro y hy hz;have b9:y∈S x0:=(a1 x0 y).mpr (by rw[<- D72];exact hz)
      have c0:y∈Set.range e:=by rw[range_orderEmbOfFin];exact b9
      obtain⟨j,rfl⟩:=c0;exact hy.2 (Set.mem_iUnion.mpr ⟨j,⟨by linarith [hδj_pos j],by linarith [hδj_pos j]⟩⟩)
    have c1:∃ e_out > 0,∀ x,|x-x0| < e_out->∀ y∈b6,(G.map (evR x)).eval y≠0:=by
      by_cases hKne:b6.Nonempty
      . obtain⟨y_min,c2,c3⟩:=b7.exists_isMinOn hKne (G.map (evR x0)).continuous.abs.continuousOn;set c4:=|(G.map (evR x0)).eval y_min|
        have c5:0 < c4:=abs_pos.mpr (b8 y_min c2);obtain⟨e_out,c6,c7⟩:=D105 G x0 M c4 (by linarith) c5
        refine⟨e_out,c6,fun x hx y hy hz=>?_⟩
        have hyM : |y|<=M:=abs_le.mpr hy.1;have hlt:=c7 x y hx hyM;rw[hz,zero_sub,abs_neg] at hlt;have hge:c4<=|(G.map (evR x0)).eval y|:=c3 hy;linarith
      . exact⟨1,zero_lt_one,fun _ _ y hy=>absurd ⟨y,hy⟩ hKne⟩
    obtain⟨e_out,c8,c6⟩:=c1
    have c9:∃ ε > 0,ε<=1/\ε<=eI/\ε<=e_out/\∀ j:Fin a6,ε<=ej j:=by
      by_cases hk0:(Finset.univ:Finset (Fin a6)).Nonempty
      . obtain⟨j0,_,hj0⟩:=exists_min_image Finset.univ ej hk0;refine⟨min (min 1 (min eI e_out)) (ej j0),lt_min (lt_min zero_lt_one (lt_min a3 c8)) (hεj_pos j0),(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),(min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),fun j=>(min_le_right _ _).trans (hj0 j (mem_univ j))⟩
      . refine⟨min 1 (min eI e_out),lt_min zero_lt_one (lt_min a3 c8),min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),fun j=>absurd ⟨j,mem_univ j⟩ hk0⟩
    obtain⟨ε,d0,he1,heI,heo,hej⟩:=c9
    have d1:∀ j,Set.Ioo (x0 - ε) (x0+ε)⊆Set.Ioo (x0-ej j) (x0+ej j):=fun j x hx =>
      ⟨by linarith [hx.1,hej j],by linarith [hx.2,hej j]⟩
    refine⟨ε,d0,fun x hx=>a4 (by
        rw[Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith [hx.1,hx.2]),
      fj,fun j=>(hφj_cont j).mono (d1 j),?_,?_⟩
    . intro x hx i j hij;have hi:=(hφj_spec i x (d1 i hx)).1;have hj:=(hφj_spec j x (d1 j hx)).1;have d2:=b3 i j hij;linarith [hi.2,hj.1,hδj_le i,hδj_le j]
    . intro x hx y;constructor
      . intro hy;have hx1:x∈Set.Icc (x0-1) (x0+1):=⟨by linarith [hx.1],by linarith [hx.2]⟩
        have hyM:y∈Set.Icc (-M) M:=abs_le.mp (a5 x hx1 y hy)
        have d3:y ∉ b6:=fun hmem =>
          c6 x (by rw[abs_lt];constructor <;> linarith [hx.1,hx.2]) y hmem
            (by rw[D72];exact hy)
        have d4:y∈⋃ j:Fin a6,Set.Ioo (e j-dj j) (e j+dj j):=by by_contra hnu;exact d3 ⟨hyM,hnu⟩
        obtain⟨j,hj⟩:=Set.mem_iUnion.mp d4;exact⟨j,(hφj_spec j x (d1 j hx)).2.2 y ⟨hj.1.le,hj.2.le⟩ (by rw[D72];exact hy)⟩
      . rintro⟨j,rfl⟩;rw[<- D72];exact (hφj_spec j x (d1 j hx)).2.1
  obtain⟨x_base,d5⟩:=hI_conn.1;set k:=(S x_base).card
  have d6:∀ x∈I,(S x).card=k:=by
    have d7:∀ c_val:ℕ,IsOpen {x∈I | (S x).card=c_val}:=by
      intro c_val;rw[Metric.isOpen_iff];intro x0 ⟨d8,d9⟩;obtain⟨ε,he,e0,φ,_,hsm,e3⟩:=a2 x0 d8;refine⟨ε,he,fun x hx=>?_⟩
      have e4:x∈Set.Ioo (x0 - ε) (x0+ε):=by rw[Metric.mem_ball,Real.dist_eq,abs_lt] at hx;constructor <;> linarith
      refine⟨e0 e4,?_⟩
      have e5:S x=Finset.univ.image (fun j:Fin (S x0).card=>φ j x):=by ext y;simp only[mem_image,mem_univ,true_and,a1];exact (e3 x e4 y).trans (by constructor <;> rintro⟨j,h⟩ <;> exact⟨j,h.symm⟩)
      rw[e5,card_image_of_injective _ (hsm x e4).injective,card_univ,Fintype.card_fin,d9]
    have e6:Disjoint {x∈I | (S x).card=k} {x∈I | (S x).card≠k}:=Set.disjoint_left.mpr fun _ h1 h2=>h2.2 h1.2
    have e7:IsOpen {x∈I | (S x).card≠k}:=by
      have heq:{x∈I | (S x).card≠k}=⋃ (c_val:ℕ) (_:c_val≠k),{x∈I | (S x).card=c_val}:=by
        ext x;simp only[Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop];constructor
        . rintro⟨hxI,hne⟩;exact⟨(S x).card,hne,hxI,rfl⟩
        . rintro⟨c_val,hne,hxI,heq⟩;exact⟨hxI,heq ▸ hne⟩
      rw[heq];exact isOpen_biUnion fun c_val _=>d7 c_val
    have e8:I⊆{x∈I | (S x).card=k}∪{x∈I | (S x).card≠k}:=fun x hx =>
      if h:(S x).card=k then Or.inl ⟨hx,h⟩ else Or.inr ⟨hx,h⟩
    have h1:(I∩{x∈I | (S x).card=k}).Nonempty:=⟨x_base,d5,d5,rfl⟩;by_contra hnot;push Not at hnot;obtain⟨x1,e9,f0⟩:=hnot;have h2:(I∩{x∈I | (S x).card≠k}).Nonempty:=⟨x1,e9,e9,f0⟩;obtain⟨z,_,hz1,hz2⟩:=hI_conn.2 _ _ (d7 k) e7 e8 h1 h2;exact hz2.2 hz1.2
  have hk_le:k<=g.totalDegree:=by
    calc k=(S x_base).card:=rfl
      _<=(G.map (evR x_base)).roots.card:=Multiset.toFinset_card_le _
      _<=(G.map (evR x_base)).natDegree:=card_roots' _
      _=g.totalDegree:=(a0 x_base).1
  let r:Fin k->ℝ->ℝ:=fun j x =>
    if hx:x∈I then (S x).orderEmbOfFin (d6 x hx) j else 0
  have hr_sm:∀ x∈I,StrictMono fun j:Fin k=>r j x:=by intro x hx i j hij;simp only[r,dif_pos hx];exact ((S x).orderEmbOfFin (d6 x hx)).strictMono hij
  have hr_all:∀ x∈I,∀ y:ℝ,D62 g x y=0↔∃ j:Fin k,y=r j x:=by
    intro x hx y;rw[<- a1 x y];simp only[r,dif_pos hx];have f1:=range_orderEmbOfFin (S x) (d6 x hx);constructor
    . intro hy;have:y∈Set.range ((S x).orderEmbOfFin (d6 x hx)):=by rw[f1];exact hy
      obtain⟨j,rfl⟩:=this;exact⟨j,rfl⟩
    . rintro⟨j,rfl⟩;exact orderEmbOfFin_mem (S x) (d6 x hx) j
  have hr_cont:∀ j:Fin k,ContinuousOn (r j) I:=by
    intro j x0 hx0;obtain⟨ε,he,e0,φ,f2,f3,f4⟩:=a2 x0 hx0;have hk0:(S x0).card=k:=d6 x0 hx0;let j':Fin (S x0).card:=finCongr hk0.symm j
    have f5:∀ x∈Set.Ioo (x0 - ε) (x0+ε),r j x=φ j' x:=by
      intro x hx;let e1:Fin k ↪o ℝ:=(S x).orderEmbOfFin (d6 x (e0 hx))
      let e2:Fin k ↪o ℝ:=OrderEmbedding.ofStrictMono (fun i=>φ (finCongr hk0.symm i) x)
        (fun a b hab=>f3 x hx hab)
      have hr1:Set.range e1=(S x:Set ℝ):=range_orderEmbOfFin (S x) (d6 x (e0 hx))
      have hr2:Set.range e2=(S x:Set ℝ):=by
        ext y;simp only[Set.mem_range,Finset.mem_coe,a1,e2];rw[f4 x hx y];constructor
        . rintro⟨i,rfl⟩;exact⟨finCongr hk0.symm i,rfl⟩
        . rintro⟨i,rfl⟩;exact⟨finCongr hk0 i,by simp⟩
      have f6:∀ i:Fin k,e1 i=e2 i:=by
        suffices H:∀ m:ℕ,∀ (hm:m < k),e1 ⟨m,hm⟩=e2 ⟨m,hm⟩ from fun i=>H i.val i.isLt
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm
          have h12:e1 ⟨m,hm⟩<=e2 ⟨m,hm⟩:=by
            have hm2:e2 ⟨m,hm⟩∈Set.range e1:=by rw[hr1,<- hr2];exact⟨⟨m,hm⟩,rfl⟩
            obtain⟨i,hi⟩:=hm2;by_contra hlt;push Not at hlt
            have him:i.val < m:=by
              by_contra hge;have hle:(⟨m,hm⟩:Fin k)<=i:=by simp[Fin.le_def];omega
              have:=e1.monotone hle;linarith
            have f7:=ih i.val him i.isLt;have f8:e2 i < e2 ⟨m,hm⟩:=e2.strictMono (by simp[Fin.lt_def];exact him)
            linarith
          have h21:e2 ⟨m,hm⟩<=e1 ⟨m,hm⟩:=by
            have hm1:e1 ⟨m,hm⟩∈Set.range e2:=by rw[hr2,<- hr1];exact⟨⟨m,hm⟩,rfl⟩
            obtain⟨i,hi⟩:=hm1;by_contra hlt;push Not at hlt
            have him:i.val < m:=by
              by_contra hge;have hle:(⟨m,hm⟩:Fin k)<=i:=by simp[Fin.le_def];omega
              have:=e2.monotone hle;linarith
            have f7:=ih i.val him i.isLt;have f9:e1 i < e1 ⟨m,hm⟩:=e1.strictMono (by simp[Fin.lt_def];exact him)
            linarith
          exact le_antisymm h12 h21
      simpa[r,dif_pos (e0 hx),e1,e2,j'] using f6 j
    have hca:ContinuousAt (φ j') x0:=(f2 j').continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
    have g0:ContinuousAt (r j) x0:=hca.congr (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) (by linarith)) fun x hx=>(f5 x hx).symm)
    exact g0.continuousWithinAt
  exact⟨k,r,hk_le,hr_cont,hr_sm,hr_all⟩
lemma D108 (alg:PlaneCurveAlgebra) {g:P2}
    (hg_gen:D91 g) (hD:1<=g.totalDegree)
    {a b:ℝ} (hab:a < b) {r:ℝ->ℝ}
    (hr_cont:ContinuousOn r (Set.Ioo a b))
    (hr_zero:∀ x∈Set.Ioo a b,D62 g x (r x)=0) :
    ∃ y0:ℝ,D62 g a y0=0/\Filter.Tendsto r (nhdsWithin a (Set.Ioi a)) (nhds y0):=by
  obtain⟨_,_,_,_,a0⟩:=D103 alg hg_gen;set G:=D66 g;obtain⟨M,hM1,a1⟩:=D104 alg hg_gen hD a b;set F:=(G.map (evR a)).roots.toFinset
  have a2:∀ y,y∈F↔D62 g a y=0:=fun y=>by simp only[F,Multiset.mem_toFinset,mem_roots (a0 a).2.2,IsRoot.def,G,D72]
  have a3:∀ η > 0,∃ d > 0,d<=b-a/\∀ x∈Set.Ioo a (a+d),∃ y∈F,|r x-y| < η:=by
    intro η hη;let a4:Set ℝ:=Set.Icc (-M) M \ ⋃ y∈(F:Set ℝ),Set.Ioo (y - η) (y+η);have a5:IsCompact a4:=isCompact_Icc.diff (isOpen_biUnion fun _ _=>isOpen_Ioo)
    have a6:∀ y∈a4,(G.map (evR a)).eval y≠0:=by
      intro y hy hz;have hyF:y∈F:=(a2 y).mpr (by rw[<- D72];exact hz)
      exact hy.2 (Set.mem_biUnion hyF ⟨by linarith,by linarith⟩)
    obtain⟨e,hε_pos,he⟩:∃ e > 0,∀ x,|x-a| < e->∀ y∈a4,(G.map (evR a)).eval y≠0 →
        (G.map (evR x)).eval y≠0:=by
      by_cases hKne:a4.Nonempty
      . obtain⟨y_min,a7,a8⟩:=a5.exists_isMinOn hKne (G.map (evR a)).continuous.abs.continuousOn;set a9:=|(G.map (evR a)).eval y_min|
        have b0:0 < a9:=abs_pos.mpr (a6 y_min a7);obtain⟨e,hε_pos,b1⟩:=D105 G a M a9 (by linarith) b0
        refine⟨e,hε_pos,fun x hx y hy _ hz=>?_⟩
        have hlt:=b1 x y hx (abs_le.mpr hy.1);rw[hz,zero_sub,abs_neg] at hlt;have hge:a9<=|(G.map (evR a)).eval y|:=a8 hy;linarith
      . exact⟨1,zero_lt_one,fun _ _ y hy=>absurd ⟨y,hy⟩ hKne⟩
    set d:=min e (b-a);refine⟨d,lt_min hε_pos (sub_pos.mpr hab),min_le_right _ _,fun x hx=>?_⟩
    have b2:x∈Set.Ioo a b:=⟨hx.1,by linarith [hx.2,min_le_right e (b-a)]⟩
    have b3:r x∈Set.Icc (-M) M:=abs_le.mp (a1 x ⟨b2.1.le,b2.2.le⟩ (r x) (hr_zero x b2))
    have b4:r x ∉ a4:=fun hmem =>
      he x (by rw[abs_lt];constructor <;> linarith [hx.1,hx.2,min_le_left e (b-a)])
        (r x) hmem (a6 (r x) hmem) (by rw[D72];exact hr_zero x b2)
    have hin:r x∈⋃ y∈(F:Set ℝ),Set.Ioo (y - η) (y+η):=by by_contra hnu;exact b4 ⟨b3,hnu⟩
    obtain⟨y,hyF,b5⟩:=Set.mem_iUnion₂.mp hin
    exact⟨y,hyF,abs_lt.mpr ⟨by linarith [b5.1],by linarith [b5.2]⟩⟩
  have b6:∃ y0_ > 0,∀ y1∈F,∀ y2∈F,y1≠y2->2*y0_ < |y1-y2|:=by
    let b7:=(F ×ˢ F).filter fun p=>p.1≠p.2
    by_cases hp:b7.Nonempty
    . obtain⟨p0,hp0,b8⟩:=exists_min_image b7 (fun p=>|p.1-p.2|) hp;have b9:0 < |p0.1-p0.2|:=abs_pos.mpr (sub_ne_zero.mpr (mem_filter.mp hp0).2);refine⟨|p0.1-p0.2| / 3,by linarith,fun y1 hy1 y2 hy2 hne=>?_⟩
      have hle:=b8 (y1,y2) (mem_filter.mpr ⟨mem_product.mpr ⟨hy1,hy2⟩,hne⟩);linarith
    . exact⟨1,zero_lt_one,fun y1 hy1 y2 hy2 hne =>
        absurd ⟨(y1,y2),mem_filter.mpr ⟨mem_product.mpr ⟨hy1,hy2⟩,hne⟩⟩ hp⟩
  obtain⟨y0_,c0,c1⟩:=b6;obtain⟨d0_,c2,c3,hd0⟩:=a3 y0_ c0;have c4:a+d0_/2∈Set.Ioo a (a+d0_):=⟨by linarith,by linarith⟩
  obtain⟨y0,c5,c6⟩:=hd0 (a+d0_/2) c4
  have c7:∀ x∈Set.Ioo a (a+d0_),|r x-y0| < y0_:=by
    have c8:IsConnected (r '' Set.Ioo a (a+d0_)):=(isConnected_Ioo (by linarith:a < a+d0_)).image r
        (hr_cont.mono fun x hx=>⟨hx.1,by linarith [hx.2]⟩)
    let c9:Set ℝ:=Set.Ioo (y0-y0_) (y0+y0_);let d0:Set ℝ:=⋃ y∈(F.erase y0:Set ℝ),Set.Ioo (y-y0_) (y+y0_)
    have d1:Disjoint c9 d0:=by
      rw[Set.disjoint_left];intro z hz1 hz2;obtain⟨y,hy,hyz⟩:=Set.mem_iUnion₂.mp hz2;have hy':=mem_erase.mp hy;have d2:=c1 y hy'.2 y0 c5 hy'.1;have h1 : |z-y0| < y0_:=abs_lt.mpr ⟨by linarith [hz1.1],by linarith [hz1.2]⟩
      have h2 : |z-y| < y0_:=abs_lt.mpr ⟨by linarith [hyz.1],by linarith [hyz.2]⟩
      have d3 : |y-y0|<=|y-z|+|z-y0|:=by simpa[sub_add_sub_cancel] using abs_add_le (y-z) (z-y0)
      rw[abs_sub_comm y z] at d3;linarith
    have d4:r '' Set.Ioo a (a+d0_)⊆c9∪d0:=by
      rintro _ ⟨x,hx,rfl⟩;obtain⟨y,hyF,hyx⟩:=hd0 x hx
      by_cases hy:y=y0
      . subst hy;left;exact⟨by linarith [(abs_lt.mp hyx).1],by linarith [(abs_lt.mp hyx).2]⟩
      . right;exact Set.mem_biUnion (mem_erase.mpr ⟨hy,hyF⟩)
          ⟨by linarith [(abs_lt.mp hyx).1],by linarith [(abs_lt.mp hyx).2]⟩
    intro x hx;by_contra hnot;have h1:((r '' Set.Ioo a (a+d0_))∩c9).Nonempty:=⟨r (a+d0_/2),⟨a+d0_/2,c4,rfl⟩,⟨by linarith [(abs_lt.mp c6).1],by linarith [(abs_lt.mp c6).2]⟩⟩
    have d5:r x∈d0:=by
      rcases d4 ⟨x,hx,rfl⟩ with h | h
      . exfalso;exact hnot (abs_lt.mpr ⟨by linarith [h.1],by linarith [h.2]⟩)
      . exact h
    have h2:((r '' Set.Ioo a (a+d0_))∩d0).Nonempty:=⟨r x,⟨x,hx,rfl⟩,d5⟩;obtain⟨z,_,hz1,hz2⟩:=c8.2 c9 d0 isOpen_Ioo (isOpen_biUnion fun _ _=>isOpen_Ioo) d4 h1 h2;exact Set.disjoint_left.mp d1 hz1 hz2
  refine⟨y0,(a2 y0).mp c5,?_⟩
  rw[Metric.tendsto_nhdsWithin_nhds];intro e he;set η:=min (e/2) y0_;have d6:0 < η:=lt_min (half_pos he) c0;obtain⟨dy,d7,_,hdy⟩:=a3 η d6;refine⟨min d0_ dy,lt_min c2 d7,fun x hxIoi hdist=>?_⟩
  have d8:x < a+min d0_ dy:=by rw[Real.dist_eq,abs_lt] at hdist;linarith [hdist.2]
  have hx0:x∈Set.Ioo a (a+d0_):=⟨hxIoi,by linarith [min_le_left d0_ dy]⟩
  have d9:x∈Set.Ioo a (a+dy):=⟨hxIoi,by linarith [min_le_right d0_ dy]⟩
  obtain⟨y,hyF,hyx⟩:=hdy x d9
  have e0:y=y0:=by
    by_contra hne;have d2:=c1 y hyF y0 c5 hne;have h1:=c7 x hx0;have h2 : |r x-y| < y0_:=hyx.trans_le (min_le_right _ _)
    have d3 : |y-y0|<=|y-r x|+|r x-y0|:=by simpa[sub_add_sub_cancel] using abs_add_le (y-r x) (r x-y0)
    rw[abs_sub_comm y (r x)] at d3;linarith
  subst e0;rw[Real.dist_eq];exact lt_trans hyx ((min_le_left (e/2) y0_).trans_lt (half_lt_self he))
lemma D109 (alg:PlaneCurveAlgebra) {g:P2}
    (hg_gen:D91 g) (hD:1<=g.totalDegree)
    {a b:ℝ} (hab:a < b) {r:ℝ->ℝ}
    (hr_cont:ContinuousOn r (Set.Ioo a b))
    (hr_zero:∀ x∈Set.Ioo a b,D62 g x (r x)=0) :
    ∃ y0:ℝ,D62 g b y0=0/\Filter.Tendsto r (nhdsWithin b (Set.Iio b)) (nhds y0):=by
  let a0:P2 →+* P2:=MvPolynomial.eval₂Hom MvPolynomial.C ![-MvPolynomial.X 0,MvPolynomial.X 1]
  have a1:∀ f x y,D62 (a0 f) x y=D62 f (-x) y:=fun f x y=>by
    induction f using MvPolynomial.induction_on with
    | C r=>simp[a0,D62]
    | add p q hp hq=>simp[map_add,D62] at hp hq ⊢;linarith
    | mul_X p i hp =>
      fin_cases i
      . simp only[Fin.zero_eta,map_mul,a0,D62,MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero,map_neg,MvPolynomial.eval_X] at hp ⊢;rw[hp]
      . simp only[Fin.mk_one,map_mul,a0,D62,MvPolynomial.eval₂Hom_X',Matrix.cons_val_one,Matrix.cons_val_fin_one,MvPolynomial.eval_X] at hp ⊢;rw[hp]
  have a2:∀ f,a0 (a0 f)=f:=fun f=>by
    induction f using MvPolynomial.induction_on with
    | C r=>simp[a0]
    | add p q hp hq=>simp[map_add,hp,hq]
    | mul_X p i hp =>
      fin_cases i
      . rw[map_mul,map_mul,hp];simp[a0]
      . rw[map_mul,map_mul,hp];simp[a0]
  have a3:∀ f,(a0 f).totalDegree<=f.totalDegree:=fun f=>by
    conv_lhs=>rw[f.as_sum]
    rw[map_sum];refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm=>?_)
    have hle:m 0+m 1<=f.totalDegree:=by have h2:=MvPolynomial.le_totalDegree hm;rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two] at h2;exact h2
    rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (fun _=>by simp),Fin.prod_univ_two]
    simp only[map_mul,map_pow,a0,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    have hX0:((-MvPolynomial.X (0:Fin 2):P2)^m 0).totalDegree<=m 0:=by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw[MvPolynomial.totalDegree_neg];have:=(MvPolynomial.totalDegree_X (0:Fin 2) (R:=ℝ)).le;have:=Nat.mul_le_mul_left (m 0) this;omega
    have hX1:((MvPolynomial.X (1:Fin 2):P2)^m 1).totalDegree<=m 1:=by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have:=(MvPolynomial.totalDegree_X (1:Fin 2) (R:=ℝ)).le;have:=Nat.mul_le_mul_left (m 1) this;omega
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw[MvPolynomial.totalDegree_C,zero_add];exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add hX0 hX1).trans hle)
  have a4:(a0 g).totalDegree=g.totalDegree:=le_antisymm (a3 g) (by
      have h:=a3 (a0 g);rwa[a2 g] at h)
  have a5:∀ f:P2,D66 (a0 f)=(D66 f).map (Polynomial.aeval (-Polynomial.X)).toRingHom:=fun f=>by
    induction f using MvPolynomial.induction_on with
    | C r=>simp[a0,D66]
    | add p q hp hq=>simp[map_add,hp,hq]
    | mul_X p i hp =>
      fin_cases i
      . rw[map_mul,map_mul,map_mul,Polynomial.map_mul,hp];congr 1;simp[a0,D66]
      . rw[map_mul,map_mul,map_mul,Polynomial.map_mul,hp];congr 1;simp[a0,D66]
  have a6:D91 (a0 g):=by
    obtain⟨c,hc,a7⟩:=hg_gen;refine⟨c,hc,?_⟩
    rw[a4,a5,coeff_map,a7];simp
  have a8:ContinuousOn (fun x=>r (-x)) (Set.Ioo (-b) (-a)):=hr_cont.comp continuous_neg.continuousOn fun x hx=>⟨by linarith [hx.2],by linarith [hx.1]⟩
  have a9:∀ x∈Set.Ioo (-b) (-a),D62 (a0 g) x (r (-x))=0:=fun x hx=>by rw[a1];exact hr_zero (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
  obtain⟨y0,hy0,b0⟩:=D108 alg a6 (by omega) (by linarith : -b < -a) a8 a9
  refine⟨y0,by rwa[a1,neg_neg] at hy0,?_⟩
  have b1:Filter.Tendsto (fun x:ℝ=>-x) (nhdsWithin b (Set.Iio b)) (nhdsWithin (-b) (Set.Ioi (-b))):=by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    exact eventually_nhdsWithin_of_forall fun x (hx:x < b)=>show -b < -x from neg_lt_neg hx
  have b2:=b0.comp b1;simpa[Function.comp_def,neg_neg] using b2
lemma D110:∀ (p:ℕ) (P:Polynomial ℝ) (z:Fin (p+1)->ℝ),StrictMono z->(∀ i,P.eval (z i)=0) →
    ∃ ξ∈Set.Icc (z 0) (z (Fin.last p)),(Polynomial.derivative^[p] P).eval ξ=0:=by
  intro p
  induction p with
  | zero =>
    intro P z _ hz;exact⟨z 0,⟨le_rfl,le_rfl⟩,hz 0⟩
  | succ p ih =>
    intro P z a0 hz
    have a1:∀ j:Fin (p+1),∃ w∈Set.Ioo (z j.castSucc) (z j.succ),P.derivative.eval w=0:=by
      intro j;have hlt:z j.castSucc < z j.succ:=a0 Fin.castSucc_lt_succ
      obtain⟨w,hw,hdw⟩:=exists_deriv_eq_zero hlt P.continuous.continuousOn
        ((hz j.castSucc).trans (hz j.succ).symm)
      rw[P.hasDerivAt w |>.deriv] at hdw;exact⟨w,hw,hdw⟩
    choose w hw_oo hw_zero using a1
    have a2:StrictMono w:=by
      intro i j hij;have h1:w i < z i.succ:=(hw_oo i).2;have h2:z i.succ<=z j.castSucc:=a0.monotone (by simp[Fin.le_def];omega)
      have h3:z j.castSucc < w j:=(hw_oo j).1;linarith
    obtain⟨ξ,a3,a4⟩:=ih P.derivative w a2 hw_zero;refine⟨ξ,?_,?_⟩
    . refine⟨le_trans (le_trans (a0.monotone (Fin.zero_le _)) (hw_oo 0).1.le) a3.1,le_trans a3.2 (le_trans (hw_oo (Fin.last p)).2.le (a0.monotone (Fin.le_last _)))⟩
    . rwa[Function.iterate_succ_apply]
lemma D111 {P:Polynomial ℝ} (hP:P≠0) {y0:ℝ} {m:ℕ}
    (hderiv:∀ p < m,(Polynomial.derivative^[p] P).eval y0=0) :
    m<=P.rootMultiplicity y0:=by
  have a0:∀ (n:ℕ) (Q:Polynomial ℝ),(Polynomial.derivative^[n] ((Polynomial.X-Polynomial.C y0)^n*Q)).eval y0=(n.factorial:ℝ)*Q.eval y0:=by
    intro n
    induction n with
    | zero=>intro Q;simp
    | succ n ih =>
      intro Q;rw[Function.iterate_succ_apply]
      have hd:Polynomial.derivative ((Polynomial.X-Polynomial.C y0)^(n+1)*Q)=(Polynomial.X-Polynomial.C y0)^n*(Polynomial.C ((n+1:ℕ):ℝ)*Q+(Polynomial.X-Polynomial.C y0)*Q.derivative):=by rw[derivative_mul,derivative_pow,derivative_X_sub_C,mul_one];simp only[C_eq_natCast,Nat.add_sub_cancel,pow_succ];ring
      rw[hd,ih];simp only[eval_add,eval_mul,eval_C,eval_sub,eval_X,sub_self,zero_mul,add_zero,Nat.factorial_succ];push_cast;ring
  by_contra hlt;set r:=P.rootMultiplicity y0;have a1:r < m:=by omega
  obtain⟨Q,hQ⟩:=pow_rootMultiplicity_dvd P y0
  have a2:Q.eval y0≠0:=by
    intro hQ0;have a3:(Polynomial.X-Polynomial.C y0) ∣ Q:=dvd_iff_isRoot.mpr hQ0
    rcases a3 with ⟨Q',hQ'⟩
    have a4:(Polynomial.X-Polynomial.C y0)^(r+1) ∣ P:=⟨Q',by rw[hQ,hQ',pow_succ];ring⟩
    have hle:=(Polynomial.le_rootMultiplicity_iff hP).mpr a4;omega
  have a5:=a0 r Q;rw[<- hQ,hderiv r a1] at a5;have a6:(r.factorial:ℝ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r);exact mul_ne_zero a6 a2 a5.symm
lemma D112 (alg:PlaneCurveAlgebra) {g:P2}
    (hg_gen:D91 g) {a b:ℝ} (hab:a < b) {m:ℕ} (r:Fin m->ℝ->ℝ) {y0:ℝ}
    (hr_sm:∀ x∈Set.Ioo a b,StrictMono fun i:Fin m=>r i x)
    (hr_zero:∀ i:Fin m,∀ x∈Set.Ioo a b,D62 g x (r i x)=0)
    (hr_lim:∀ i:Fin m,Filter.Tendsto (r i) (nhdsWithin a (Set.Ioi a)) (nhds y0)) :
    m<=((D66 g).map (evR a)).rootMultiplicity y0:=by
  obtain⟨_,_,_,_,a0⟩:=D103 alg hg_gen;set G:=D66 g;refine D111 (a0 a).2.2 fun p hp=>?_
  have a1:∀ (n:ℕ) (x:ℝ),Polynomial.derivative^[n] (G.map (evR x))=(Polynomial.derivative^[n] G).map (evR x):=fun n x=>by
    induction n with
    | zero=>rfl
    | succ n ih=>rw[Function.iterate_succ_apply',Function.iterate_succ_apply',ih,derivative_map]
  have hxi:∀ x∈Set.Ioo a b,∃ ξ∈Set.Icc (r ⟨0,by omega⟩ x) (r ⟨p,hp⟩ x),((Polynomial.derivative^[p] G).map (evR x)).eval ξ=0:=by
    intro x hx;let z:Fin (p+1)->ℝ:=fun j=>r ⟨j.val,by omega⟩ x
    have a2:StrictMono z:=fun i j hij=>hr_sm x hx hij
    have a3:∀ j,(G.map (evR x)).eval (z j)=0:=fun j=>by rw[D72];exact hr_zero ⟨j.val,by omega⟩ x hx
    obtain⟨ξ,a4,hξ0⟩:=D110 p (G.map (evR x)) z a2 a3;rw[a1 p x] at hξ0;exact⟨ξ,a4,hξ0⟩
  let ξf:ℝ->ℝ:=fun x=>if hx:x∈Set.Ioo a b then (hxi x hx).choose else y0
  have a5:Set.Ioo a b∈nhdsWithin a (Set.Ioi a):=by rw[mem_nhdsWithin];exact⟨Set.Iio b,isOpen_Iio,hab,fun x ⟨h1,h2⟩=>⟨h2,h1⟩⟩
  have a6:Filter.Tendsto ξf (nhdsWithin a (Set.Ioi a)) (nhds y0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hr_lim ⟨0,by omega⟩) (hr_lim ⟨p,hp⟩) ?_ ?_
    . exact Filter.eventually_of_mem a5 fun x hx=>by simp only[ξf,dif_pos hx];exact (hxi x hx).choose_spec.1.1
    . exact Filter.eventually_of_mem a5 fun x hx=>by simp only[ξf,dif_pos hx];exact (hxi x hx).choose_spec.1.2
  have a7:Filter.Tendsto (fun x=>(x,ξf x)) (nhdsWithin a (Set.Ioi a)) (nhds (a,y0)):=by rw[nhds_prod_eq];exact (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk a6
  have a8:Filter.Tendsto
      (fun x=>((Polynomial.derivative^[p] G).map (evR x)).eval (ξf x))
      (nhdsWithin a (Set.Ioi a))
      (nhds (((Polynomial.derivative^[p] G).map (evR a)).eval y0)) :=
    ((D101 (Polynomial.derivative^[p] G)).continuousAt.tendsto).comp a7
  have a9:Filter.Tendsto
      (fun x=>((Polynomial.derivative^[p] G).map (evR x)).eval (ξf x))
      (nhdsWithin a (Set.Ioi a)) (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem a5 fun x hx=>by
      simp only[ξf,dif_pos hx];exact (hxi x hx).choose_spec.2.symm)
  have b0:(nhdsWithin a (Set.Ioi a)).NeBot:=nhdsWithin_Ioi_neBot le_rfl;rw[a1 p a];exact tendsto_nhds_unique a8 a9
lemma D113 (alg:PlaneCurveAlgebra) {g:P2}
    (hg_gen:D91 g) {a b:ℝ} (hab:a < b) {m:ℕ} (r:Fin m->ℝ->ℝ) {y0:ℝ}
    (hr_sm:∀ x∈Set.Ioo a b,StrictMono fun i:Fin m=>r i x)
    (hr_zero:∀ i:Fin m,∀ x∈Set.Ioo a b,D62 g x (r i x)=0)
    (hr_lim:∀ i:Fin m,Filter.Tendsto (r i) (nhdsWithin b (Set.Iio b)) (nhds y0)) :
    m<=((D66 g).map (evR b)).rootMultiplicity y0:=by
  obtain⟨_,_,_,_,a0⟩:=D103 alg hg_gen;set G:=D66 g;refine D111 (a0 b).2.2 fun p hp=>?_
  have a1:∀ (n:ℕ) (x:ℝ),Polynomial.derivative^[n] (G.map (evR x))=(Polynomial.derivative^[n] G).map (evR x):=fun n x=>by
    induction n with
    | zero=>rfl
    | succ n ih=>rw[Function.iterate_succ_apply',Function.iterate_succ_apply',ih,derivative_map]
  have hxi:∀ x∈Set.Ioo a b,∃ ξ∈Set.Icc (r ⟨0,by omega⟩ x) (r ⟨p,hp⟩ x),((Polynomial.derivative^[p] G).map (evR x)).eval ξ=0:=by
    intro x hx;let z:Fin (p+1)->ℝ:=fun j=>r ⟨j.val,by omega⟩ x
    have a2:StrictMono z:=fun i j hij=>hr_sm x hx hij
    have a3:∀ j,(G.map (evR x)).eval (z j)=0:=fun j=>by rw[D72];exact hr_zero ⟨j.val,by omega⟩ x hx
    obtain⟨ξ,a4,hξ0⟩:=D110 p (G.map (evR x)) z a2 a3;rw[a1 p x] at hξ0;exact⟨ξ,a4,hξ0⟩
  let ξf:ℝ->ℝ:=fun x=>if hx:x∈Set.Ioo a b then (hxi x hx).choose else y0
  have a5:Set.Ioo a b∈nhdsWithin b (Set.Iio b):=by rw[mem_nhdsWithin];exact⟨Set.Ioi a,isOpen_Ioi,hab,fun x ⟨h1,h2⟩=>⟨h1,h2⟩⟩
  have a6:Filter.Tendsto ξf (nhdsWithin b (Set.Iio b)) (nhds y0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hr_lim ⟨0,by omega⟩) (hr_lim ⟨p,hp⟩) ?_ ?_
    . exact Filter.eventually_of_mem a5 fun x hx=>by simp only[ξf,dif_pos hx];exact (hxi x hx).choose_spec.1.1
    . exact Filter.eventually_of_mem a5 fun x hx=>by simp only[ξf,dif_pos hx];exact (hxi x hx).choose_spec.1.2
  have a7:Filter.Tendsto (fun x=>(x,ξf x)) (nhdsWithin b (Set.Iio b)) (nhds (b,y0)):=by rw[nhds_prod_eq];exact (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk a6
  have a8:Filter.Tendsto
      (fun x=>((Polynomial.derivative^[p] G).map (evR x)).eval (ξf x))
      (nhdsWithin b (Set.Iio b))
      (nhds (((Polynomial.derivative^[p] G).map (evR b)).eval y0)) :=
    ((D101 (Polynomial.derivative^[p] G)).continuousAt.tendsto).comp a7
  have a9:Filter.Tendsto
      (fun x=>((Polynomial.derivative^[p] G).map (evR x)).eval (ξf x))
      (nhdsWithin b (Set.Iio b)) (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem a5 fun x hx=>by
      simp only[ξf,dif_pos hx];exact (hxi x hx).choose_spec.2.symm)
  have b0:(nhdsWithin b (Set.Iio b)).NeBot:=nhdsWithin_Iio_neBot le_rfl;rw[a1 p b];exact tendsto_nhds_unique a8 a9
structure VerticalDecomp (g : P2) where
  R:Polynomial ℝ
  hR_ne:R≠0
  s:ℕ
  a:Fin s ↪o ℝ
  ha_range:Set.range a=(R.roots.toFinset:Set ℝ)
  hsum_mult : ∑ i:Fin s,∑ y∈((D66 g).map (evR (a i))).roots.toFinset,(((D66 g).map (evR (a i))).rootMultiplicity y-1) ≤
      g.totalDegree*(g.totalDegree-1)
  strip:Fin (s+1)->Set ℝ
  hstrip_open:∀ m,IsOpen (strip m)
  hstrip_conn:∀ m,IsConnected (strip m)
  hstrip_disj:Pairwise fun m₁ m₂=>Disjoint (strip m₁) (strip m₂)
  hstrip_union:(⋃ m,strip m)=(Set.range a)ᶜ
  hstrip_left:∀ (m:Fin (s+1)) (hm:0 < m.val),∃ b > a ⟨m.val-1,by omega⟩,Set.Ioo (a ⟨m.val-1,by omega⟩) b⊆strip m ∧ (∀ x∈strip m,a ⟨m.val-1,by omega⟩ < x)
  hstrip_right:∀ (m:Fin (s+1)) (hm:m.val < s),∃ b < a ⟨m.val,hm⟩,Set.Ioo b (a ⟨m.val,hm⟩)⊆strip m ∧ (∀ x∈strip m,x < a ⟨m.val,hm⟩)
  hstrip_iff:∀ (m:Fin (s+1)) (x:ℝ),x∈strip m↔(∀ h:0 < m.val,a ⟨m.val-1,by omega⟩ < x)/\(∀ h:m.val < s,x < a ⟨m.val,h⟩)
  hsimple_outside:∀ x:ℝ,x ∉ Set.range a->∀ y:ℝ,D62 g x y=0 →
    ((D66 g).map (evR x)).derivative.eval y≠0
  k:Fin (s+1)->ℕ
  hk_le:∀ m,k m<=g.totalDegree
  r:∀ m:Fin (s+1),Fin (k m)->ℝ->ℝ
  hr_cont:∀ m j,ContinuousOn (r m j) (strip m)
  hr_sm:∀ m,∀ x∈strip m,StrictMono fun j:Fin (k m)=>r m j x
  hr_all:∀ m,∀ x∈strip m,∀ y:ℝ,D62 g x y=0↔∃ j:Fin (k m),y=r m j x
  yL:∀ (m:Fin (s+1)),0 < m.val->Fin (k m)->ℝ
  hyL_zero:∀ m hm j,D62 g (a ⟨m.val-1,by omega⟩) (yL m hm j)=0
  hyL_lim:∀ m hm j,Filter.Tendsto (r m j) (nhdsWithin (a ⟨m.val-1,by omega⟩) (Set.Ioi (a ⟨m.val-1,by omega⟩)))
      (nhds (yL m hm j))
  hyL_card:∀ m hm y₀,(Finset.univ.filter fun j:Fin (k m)=>yL m hm j=y₀).card ≤
      ((D66 g).map (evR (a ⟨m.val-1,by omega⟩))).rootMultiplicity y₀
  yR:∀ (m:Fin (s+1)),m.val < s->Fin (k m)->ℝ
  hyR_zero:∀ m hm j,D62 g (a ⟨m.val,hm⟩) (yR m hm j)=0
  hyR_lim:∀ m hm j,Filter.Tendsto (r m j) (nhdsWithin (a ⟨m.val,hm⟩) (Set.Iio (a ⟨m.val,hm⟩)))
      (nhds (yR m hm j))
  hyR_card:∀ m hm y₀,(Finset.univ.filter fun j:Fin (k m)=>yR m hm j=y₀).card ≤
      ((D66 g).map (evR (a ⟨m.val,hm⟩))).rootMultiplicity y₀
lemma D114 (alg:PlaneCurveAlgebra) {g:P2}
    (hg_sf:Squarefree g) (hg_gen:D91 g) (hD:1<=g.totalDegree) :
    Nonempty (VerticalDecomp g):=by
  obtain⟨_,_,_,_,a0⟩:=D103 alg hg_gen;set D:=g.totalDegree;set G:=D66 g;set R:=resultant G G.derivative D (D-1);obtain⟨hR_ne,_,a1,a2⟩:=alg.sum_excess_multiplicity_le hg_sf hg_gen hD;set a3:=R.roots.toFinset;set s:=a3.card;let a:Fin s ↪o ℝ:=a3.orderEmbOfFin rfl;have ha_range:Set.range a=(a3:Set ℝ):=range_orderEmbOfFin a3 rfl
  have hsum_mult : ∑ i:Fin s,∑ y∈(G.map (evR (a i))).roots.toFinset,((G.map (evR (a i))).rootMultiplicity y-1)<=D*(D-1):=by
    have a4 : ∑ i:Fin s,∑ y∈(G.map (evR (a i))).roots.toFinset,((G.map (evR (a i))).rootMultiplicity y-1)=∑ x∈a3,∑ y∈(G.map (evR x)).roots.toFinset,((G.map (evR x)).rootMultiplicity y-1):=by
      refine sum_bij (fun i _=>a i) (fun i _=>orderEmbOfFin_mem a3 rfl i)
        (fun _ _ _ _ h=>a.injective h) (fun x hx=>?_) (fun _ _=>rfl)
      have hx':x∈Set.range a:=by rw[ha_range];exact hx
      obtain⟨i,rfl⟩:=hx';exact⟨i,mem_univ i,rfl⟩
    rw[a4];exact a2
  let strip:Fin (s+1)->Set ℝ:=fun m =>
    {x:ℝ | (∀ h:0 < m.val,a ⟨m.val-1,by omega⟩ < x)/\(∀ h:m.val < s,x < a ⟨m.val,h⟩)}
  have hstrip_iff:∀ m x,x∈strip m↔(∀ h:0 < m.val,a ⟨m.val-1,by omega⟩ < x)/\(∀ h:m.val < s,x < a ⟨m.val,h⟩):=fun _ _=>Iff.rfl
  have hstrip_open:∀ m,IsOpen (strip m):=by
    intro m
    by_cases h1:0 < m.val
    . by_cases h2:m.val < s
      . have a5:strip m=Set.Ioo (a ⟨m.val-1,by omega⟩) (a ⟨m.val,h2⟩):=by
          ext x;rw[hstrip_iff,Set.mem_Ioo];exact⟨fun h=>⟨h.1 h1,h.2 h2⟩,fun h=>⟨fun _=>h.1,fun _=>h.2⟩⟩
        rw[a5];exact isOpen_Ioo
      . have a5:strip m=Set.Ioi (a ⟨m.val-1,by omega⟩):=by
          ext x;rw[hstrip_iff,Set.mem_Ioi];exact⟨fun h=>h.1 h1,fun h=>⟨fun _=>h,fun hc=>absurd hc h2⟩⟩
        rw[a5];exact isOpen_Ioi
    . by_cases h2:m.val < s
      . have a5:strip m=Set.Iio (a ⟨m.val,h2⟩):=by
          ext x;rw[hstrip_iff,Set.mem_Iio];exact⟨fun h=>h.2 h2,fun h=>⟨fun hc=>absurd hc h1,fun _=>h⟩⟩
        rw[a5];exact isOpen_Iio
      . have a5:strip m=Set.univ:=by
          ext x;rw[hstrip_iff];exact⟨fun _=>trivial,fun _=>⟨fun hc=>absurd hc h1,fun hc=>absurd hc h2⟩⟩
        rw[a5];exact isOpen_univ
  have hstrip_conn:∀ m,IsConnected (strip m):=by
    intro m
    by_cases h1:0 < m.val
    . by_cases h2:m.val < s
      . have a5:strip m=Set.Ioo (a ⟨m.val-1,by omega⟩) (a ⟨m.val,h2⟩):=by
          ext x;rw[hstrip_iff,Set.mem_Ioo];exact⟨fun h=>⟨h.1 h1,h.2 h2⟩,fun h=>⟨fun _=>h.1,fun _=>h.2⟩⟩
        rw[a5];exact isConnected_Ioo (a.strictMono (by simp only[Fin.lt_def];omega))
      . have a5:strip m=Set.Ioi (a ⟨m.val-1,by omega⟩):=by
          ext x;rw[hstrip_iff,Set.mem_Ioi];exact⟨fun h=>h.1 h1,fun h=>⟨fun _=>h,fun hc=>absurd hc h2⟩⟩
        rw[a5];exact isConnected_Ioi
    . by_cases h2:m.val < s
      . have a5:strip m=Set.Iio (a ⟨m.val,h2⟩):=by
          ext x;rw[hstrip_iff,Set.mem_Iio];exact⟨fun h=>h.2 h2,fun h=>⟨fun hc=>absurd hc h1,fun _=>h⟩⟩
        rw[a5];exact isConnected_Iio
      . have a5:strip m=Set.univ:=by
          ext x;rw[hstrip_iff];exact⟨fun _=>trivial,fun _=>⟨fun hc=>absurd hc h1,fun hc=>absurd hc h2⟩⟩
        rw[a5];exact isConnected_univ
  have hstrip_disj:Pairwise fun m1 m2=>Disjoint (strip m1) (strip m2):=by
    intro m1 m2 hne;rw[Set.disjoint_left];intro x h1 h2
    rcases lt_or_gt_of_ne (fun h=>hne (Fin.ext h)) with hlt | hgt
    . have hx1:x < a ⟨m1.val,by omega⟩:=h1.2 (by omega)
      have hx2:a ⟨m2.val-1,by omega⟩ < x:=h2.1 (by omega)
      have hle:a ⟨m1.val,by omega⟩<=a ⟨m2.val-1,by omega⟩:=a.monotone (by simp[Fin.le_def];omega)
      linarith
    . have hx2:x < a ⟨m2.val,by omega⟩:=h2.2 (by omega)
      have hx1:a ⟨m1.val-1,by omega⟩ < x:=h1.1 (by omega)
      have hle:a ⟨m2.val,by omega⟩<=a ⟨m1.val-1,by omega⟩:=a.monotone (by simp[Fin.le_def];omega)
      linarith
  have hstrip_union:(⋃ m,strip m)=(Set.range a)ᶜ:=by
    ext x;simp only[Set.mem_iUnion,Set.mem_compl_iff,Set.mem_range,not_exists];constructor
    . rintro⟨m,hm⟩ i rfl
      by_cases hi:i.val < m.val
      . have h1:=hm.1 (by omega)
        have hle:a i<=a ⟨m.val-1,by omega⟩:=a.monotone (by simp[Fin.le_def];omega)
        linarith
      . have h2:=hm.2 (by omega)
        have hle:a ⟨m.val,by omega⟩<=a i:=a.monotone (by simp[Fin.le_def];omega)
        linarith
    . intro a6;let cnt:=(Finset.univ.filter fun i:Fin s=>a i < x).card
      have a7:cnt<=s:=by
        calc cnt<=(Finset.univ:Finset (Fin s)).card:=card_filter_le _ _
          _=s:=Fintype.card_fin s
      refine⟨⟨cnt,Nat.lt_succ_of_le a7⟩,fun h1=>?_,fun h2=>?_⟩
      . dsimp only at h1 ⊢;by_contra hge
        have a8:(Finset.univ.filter fun i:Fin s=>a i < x)⊆(Finset.univ.filter fun i:Fin s=>i.val < cnt-1):=by
          intro i hi;have hlt:=(mem_filter.mp hi).2;refine mem_filter.mpr ⟨mem_univ i,?_⟩
          by_contra hi_ge;have hle:a ⟨cnt-1,by omega⟩<=a i:=a.monotone (by simp only[Fin.le_def];omega)
          linarith
        have a9:cnt<=(Finset.univ.filter fun i:Fin s=>i.val < cnt-1).card:=card_le_card a8
        have b0:(Finset.univ.filter fun i:Fin s=>i.val < cnt-1).card=cnt-1:=by
          have heq:(Finset.univ.filter fun i:Fin s=>i.val < cnt-1)=Finset.univ.image fun j:Fin (cnt-1)=>(⟨j.val,by omega⟩:Fin s):=by
            ext i;simp only[mem_filter,mem_univ,true_and,mem_image];constructor
            . intro hi;exact⟨⟨i.val,hi⟩,Fin.ext rfl⟩
            . rintro⟨j,rfl⟩;exact j.isLt
          rw[heq,card_image_of_injective _ (fun u v h=>Fin.ext (Fin.mk.inj h)),card_univ,Fintype.card_fin]
        omega
      . dsimp only at h2 ⊢;by_contra hge;have b1:a ⟨cnt,h2⟩ < x:=lt_of_le_of_ne (not_lt.mp hge) (a6 ⟨cnt,h2⟩)
        have a8:(Finset.univ.image fun j:Fin (cnt+1)=>(⟨j.val,by omega⟩:Fin s))⊆(Finset.univ.filter fun i:Fin s=>a i < x):=by
          intro i hi
          rcases mem_image.mp hi with ⟨j,_,rfl⟩
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          have hle:a ⟨j.val,by omega⟩<=a ⟨cnt,h2⟩:=a.monotone (by simp only[Fin.le_def];omega)
          linarith
        have b2:=card_le_card a8;rw[card_image_of_injective _ (fun u v h=>Fin.ext (Fin.mk.inj h)),card_univ,Fintype.card_fin] at b2;omega
  have hstrip_left:∀ (m:Fin (s+1)) (hm:0 < m.val),∃ b > a ⟨m.val-1,by omega⟩,Set.Ioo (a ⟨m.val-1,by omega⟩) b⊆strip m ∧ (∀ x∈strip m,a ⟨m.val-1,by omega⟩ < x):=by
    intro m hm
    by_cases h2:m.val < s
    . refine⟨a ⟨m.val,h2⟩,a.strictMono (by simp only[Fin.lt_def];omega),fun x hx=>?_,fun x hx=>hx.1 hm⟩
      exact⟨fun _=>hx.1,fun _=>hx.2⟩
    . refine⟨a ⟨m.val-1,by omega⟩+1,by linarith,fun x hx=>?_,fun x hx=>hx.1 hm⟩
      exact⟨fun _=>hx.1,fun h=>absurd h h2⟩
  have hstrip_right:∀ (m:Fin (s+1)) (hm:m.val < s),∃ b < a ⟨m.val,hm⟩,Set.Ioo b (a ⟨m.val,hm⟩)⊆strip m ∧ (∀ x∈strip m,x < a ⟨m.val,hm⟩):=by
    intro m hm
    by_cases h1:0 < m.val
    . refine⟨a ⟨m.val-1,by omega⟩,a.strictMono (by simp only[Fin.lt_def];omega),fun x hx=>?_,fun x hx=>hx.2 hm⟩
      exact⟨fun _=>hx.1,fun _=>hx.2⟩
    . refine⟨a ⟨m.val,hm⟩-1,by linarith,fun x hx=>?_,fun x hx=>hx.2 hm⟩
      exact⟨fun h=>absurd h h1,fun _=>hx.2⟩
  have hsimple_outside:∀ x:ℝ,x ∉ Set.range a->∀ y:ℝ,D62 g x y=0 →
      (G.map (evR x)).derivative.eval y≠0:=by
    intro x hx y hy hdy;have b3:G.map (evR x)≠0:=(a0 x).2.2
    have b4:2<=(G.map (evR x)).rootMultiplicity y:=by
      refine D111 b3 fun p hp=>?_
      rcases p with _ | _ | p
      . change (G.map (evR x)).eval y=0;rw[show G=D66 g from rfl,D72];exact hy
      . exact hdy
      . omega
    have b5:y∈(G.map (evR x)).roots.toFinset:=by rw[Multiset.mem_toFinset,mem_roots b3,IsRoot.def,show G=D66 g from rfl,D72];exact hy
    have b6:1<=R.rootMultiplicity x:=by
      have b7:(G.map (evR x)).rootMultiplicity y-1 ≤
          ∑ y'∈(G.map (evR x)).roots.toFinset,((G.map (evR x)).rootMultiplicity y'-1) :=
        single_le_sum (f:=fun y'=>(G.map (evR x)).rootMultiplicity y'-1)
          (fun _ _=>Nat.zero_le _) b5
      have hpa : ∑ y'∈(G.map (evR x)).roots.toFinset,((G.map (evR x)).rootMultiplicity y'-1)<=R.rootMultiplicity x:=a1 x;omega
    have b8:R.eval x=0:=by
      have b9:0 < R.rootMultiplicity x:=by omega
      exact (rootMultiplicity_pos hR_ne).mp b9
    have c0:x∈(a3:Set ℝ):=by change x∈a3;rw[Multiset.mem_toFinset,mem_roots hR_ne];exact b8
    rw[<- ha_range] at c0;exact hx c0
  have c1:∀ m:Fin (s+1),∃ (km:ℕ) (rm:Fin km->ℝ->ℝ),km<=D ∧ (∀ j,ContinuousOn (rm j) (strip m)) ∧ (∀ x∈strip m,StrictMono fun j=>rm j x) ∧ (∀ x∈strip m,∀ y,D62 g x y=0↔∃ j,y=rm j x):=by
    intro m;refine D107 alg hg_gen hD (hstrip_open m) (hstrip_conn m) fun x hx y hy=>?_
    have c2:x ∉ Set.range a:=by have c3:x∈⋃ m',strip m':=Set.mem_iUnion.mpr ⟨m,hx⟩;rw[hstrip_union] at c3;exact c3
    exact hsimple_outside x c2 y hy
  choose k r hk_le hr_cont hr_sm hr_all using c1
  have c4:∀ (m:Fin (s+1)) (hm:0 < m.val) (j:Fin (k m)),∃ y0:ℝ,D62 g (a ⟨m.val-1,by omega⟩) y0=0 ∧ Filter.Tendsto (r m j) (nhdsWithin (a ⟨m.val-1,by omega⟩) (Set.Ioi (a ⟨m.val-1,by omega⟩))) (nhds y0):=by
    intro m hm j;obtain⟨b,c5,c6,_⟩:=hstrip_left m hm
    exact D108 alg hg_gen hD c5 ((hr_cont m j).mono c6)
      fun x hx=>(hr_all m x (c6 hx) (r m j x)).mpr ⟨j,rfl⟩
  choose yL hyL_zero hyL_lim using c4
  have c7:∀ (m:Fin (s+1)) (hm:m.val < s) (j:Fin (k m)),∃ y0:ℝ,D62 g (a ⟨m.val,hm⟩) y0=0 ∧ Filter.Tendsto (r m j) (nhdsWithin (a ⟨m.val,hm⟩) (Set.Iio (a ⟨m.val,hm⟩))) (nhds y0):=by
    intro m hm j;obtain⟨b,c8,c6,_⟩:=hstrip_right m hm
    exact D109 alg hg_gen hD c8 ((hr_cont m j).mono c6)
      fun x hx=>(hr_all m x (c6 hx) (r m j x)).mpr ⟨j,rfl⟩
  choose yR hyR_zero hyR_lim using c7
  have hyL_card:∀ m hm y0,(Finset.univ.filter fun j:Fin (k m)=>yL m hm j=y0).card ≤
        (G.map (evR (a ⟨m.val-1,by omega⟩))).rootMultiplicity y0:=by
    intro m hm y0;set S_y:=Finset.univ.filter fun j:Fin (k m)=>yL m hm j=y0;let e:Fin S_y.card ↪o Fin (k m):=S_y.orderEmbOfFin rfl;obtain⟨b,c5,c6,_⟩:=hstrip_left m hm
    exact D112 alg hg_gen c5 (fun i=>r m (e i))
      (fun x hx i1 i2 hlt=>hr_sm m x (c6 hx) (e.strictMono hlt))
      (fun i x hx=>(hr_all m x (c6 hx) _).mpr ⟨e i,rfl⟩)
      (fun i=>by
        have c9:e i∈S_y:=orderEmbOfFin_mem S_y rfl i;have heq:yL m hm (e i)=y0:=(mem_filter.mp c9).2;rw[<- heq];exact hyL_lim m hm (e i))
  have hyR_card:∀ m hm y0,(Finset.univ.filter fun j:Fin (k m)=>yR m hm j=y0).card ≤
        (G.map (evR (a ⟨m.val,hm⟩))).rootMultiplicity y0:=by
    intro m hm y0;set S_y:=Finset.univ.filter fun j:Fin (k m)=>yR m hm j=y0;let e:Fin S_y.card ↪o Fin (k m):=S_y.orderEmbOfFin rfl;obtain⟨b,c8,c6,_⟩:=hstrip_right m hm
    exact D113 alg hg_gen c8 (fun i=>r m (e i))
      (fun x hx i1 i2 hlt=>hr_sm m x (c6 hx) (e.strictMono hlt))
      (fun i x hx=>(hr_all m x (c6 hx) _).mpr ⟨e i,rfl⟩)
      (fun i=>by
        have c9:e i∈S_y:=orderEmbOfFin_mem S_y rfl i;have heq:yR m hm (e i)=y0:=(mem_filter.mp c9).2;rw[<- heq];exact hyR_lim m hm (e i))
  exact⟨{
    R:=R,hR_ne:=hR_ne,s:=s,a:=a,ha_range:=ha_range,hsum_mult:=hsum_mult,
    strip:=strip,hstrip_open:=hstrip_open,hstrip_conn:=hstrip_conn,
    hstrip_disj:=hstrip_disj,hstrip_union:=hstrip_union,
    hstrip_left:=hstrip_left,hstrip_right:=hstrip_right,hstrip_iff:=hstrip_iff,
    hsimple_outside:=hsimple_outside,k:=k,hk_le:=hk_le,r:=r,
    hr_cont:=hr_cont,hr_sm:=hr_sm,hr_all:=hr_all,
    yL:=yL,hyL_zero:=hyL_zero,hyL_lim:=hyL_lim,hyL_card:=hyL_card,
    yR:=yR,hyR_zero:=hyR_zero,hyR_lim:=hyR_lim,hyR_card:=hyR_card }⟩
lemma D115 {Ω : Set (R2)} (hΩ : IsOpen Ω) (p:R2):IsOpen (connectedComponentIn Ω p):=by
  rw[isOpen_iff_forall_mem_open];intro q hq;have a0:q∈Ω:=connectedComponentIn_subset Ω p hq;obtain⟨U,V,hU,hV,hq1,hq2,hUV⟩:=isOpen_prod_iff.mp hΩ q.1 q.2 a0;obtain⟨e1,he1,a1⟩:=Metric.isOpen_iff.mp hU q.1 hq1;obtain⟨e2,he2,a2⟩:=Metric.isOpen_iff.mp hV q.2 hq2;let B:Set (R2):=Set.Ioo (q.1-e1) (q.1+e1) ×ˢ Set.Ioo (q.2-e2) (q.2+e2);have a3:IsOpen B:=isOpen_Ioo.prod isOpen_Ioo
  have a4:IsConnected B:=(isConnected_Ioo (by linarith)).prod (isConnected_Ioo (by linarith))
  have a5:q∈B:=⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have a6:B⊆Ω:=fun r hr=>hUV ⟨ a1 (by rw[Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith [hr.1.1,hr.1.2]),a2 (by rw[Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith [hr.2.1,hr.2.2])⟩
  have a7:B⊆connectedComponentIn Ω p:=by have h1:=a4.isPreconnected.subset_connectedComponentIn a5 a6;rwa[<- connectedComponentIn_eq hq] at h1
  exact⟨B,a7,a3,a5⟩
lemma D116 (alg:PlaneCurveAlgebra)
    {g:P2} (hg_sf:Squarefree g) (hg_gen:D91 g)
    (hD:1<=g.totalDegree) :
    ∃ (K:ℕ) (U:Fin K->Set (R2)),K<=g.totalDegree^2+1 ∧ (∀ k,IsOpen (U k)/\IsConnected (U k)) ∧ (Pairwise fun i j=>Disjoint (U i) (U j)) ∧
      (⋃ k,U k)={p:R2 | D62 g p.1 p.2≠0}:=by
  obtain⟨vd⟩:=D114 alg hg_sf hg_gen hD;obtain⟨_,_,_,_,a0⟩:=D103 alg hg_gen;set Ω : Set (R2):={p:R2 | D62 g p.1 p.2≠0};have a1:IsOpen Ω:=isOpen_ne_fun (D63 g) continuous_const
  let Reg:∀ m:Fin (vd.s+1),Fin (vd.k m+1)->Set (R2):=fun m j =>
    {p:R2 | p.1∈vd.strip m ∧ (∀ h:0 < j.val,vd.r m ⟨j.val-1,by omega⟩ p.1 < p.2) ∧ (∀ h:j.val < vd.k m,p.2 < vd.r m ⟨j.val,h⟩ p.1)}
  have a2:∀ m j,Reg m j⊆Ω:=by
    intro m j p ⟨hx,hlo,hhi⟩ hz;obtain⟨i,hi⟩:=(vd.hr_all m p.1 hx p.2).mp hz
    by_cases hij:i.val < j.val
    . have h1:=hlo (by omega)
      have hle:vd.r m i p.1<=vd.r m ⟨j.val-1,by omega⟩ p.1:=(vd.hr_sm m p.1 hx).monotone (by simp[Fin.le_def];omega)
      linarith
    . have h2:=hhi (by omega)
      have hle:vd.r m ⟨j.val,by omega⟩ p.1<=vd.r m i p.1:=(vd.hr_sm m p.1 hx).monotone (by simp[Fin.le_def];omega)
      linarith
  have a3:∀ m j,IsConnected (Reg m j):=by
    intro m j
    by_cases h1:0 < j.val <;> by_cases h2:j.val < vd.k m
    . let f:R2->R2:=fun xt =>
        (xt.1,(1-xt.2)*vd.r m ⟨j.val-1,by omega⟩ xt.1+xt.2*vd.r m ⟨j.val,h2⟩ xt.1)
      have a4:ContinuousOn f (vd.strip m ×ˢ Set.Ioo 0 1):=by
        refine continuousOn_fst.prodMk ?_
        have hc1:ContinuousOn (fun xt:R2=>vd.r m ⟨j.val-1,by omega⟩ xt.1) (vd.strip m ×ˢ Set.Ioo 0 1):=(vd.hr_cont m ⟨j.val-1,by omega⟩).comp continuousOn_fst (fun _ (h:_∈vd.strip m ×ˢ Set.Ioo 0 1)=>h.1)
        have hc2:ContinuousOn (fun xt:R2=>vd.r m ⟨j.val,h2⟩ xt.1) (vd.strip m ×ˢ Set.Ioo 0 1):=(vd.hr_cont m ⟨j.val,h2⟩).comp continuousOn_fst (fun _ (h:_∈vd.strip m ×ˢ Set.Ioo 0 1)=>h.1);exact ((continuousOn_const.sub continuousOn_snd).mul hc1).add (continuousOn_snd.mul hc2)
      have a5:f '' (vd.strip m ×ˢ Set.Ioo 0 1)=Reg m j:=by
        ext ⟨x,y⟩;constructor
        . rintro⟨⟨x',t⟩,⟨hx',ht0,ht1⟩,heq⟩;dsimp only[f] at heq
          rcases Prod.mk.inj heq with ⟨rfl,rfl⟩
          have hlt:vd.r m ⟨j.val-1,by omega⟩ x' < vd.r m ⟨j.val,h2⟩ x':=vd.hr_sm m x' hx' (by simp only[Fin.lt_def];omega)
          exact⟨hx',fun _=>by dsimp only;nlinarith,fun _=>by dsimp only;nlinarith⟩
        . rintro⟨hx,hlo,hhi⟩;set a6:=vd.r m ⟨j.val-1,by omega⟩ x
          set a7:=vd.r m ⟨j.val,h2⟩ x;have a8:a6 < y:=hlo h1;have a9:y < a7:=hhi h2;set t:=(y-a6)/(a7-a6);have b0:0 < a7-a6:=by linarith
          refine⟨(x,t),⟨hx,div_pos (by linarith) b0,(div_lt_one b0).mpr (by linarith)⟩,?_⟩
          exact Prod.ext rfl (by dsimp only[f,t];field_simp [b0.ne'];ring)
      rw[<- a5];exact ((vd.hstrip_conn m).prod (isConnected_Ioo zero_lt_one)).image f a4
    . let f:R2->R2:=fun xt=>(xt.1,vd.r m ⟨j.val-1,by omega⟩ xt.1+xt.2)
      have a4:ContinuousOn f (vd.strip m ×ˢ Set.Ioi 0):=continuousOn_fst.prodMk (((vd.hr_cont m ⟨j.val-1,by omega⟩).comp continuousOn_fst fun _ (h:_∈vd.strip m ×ˢ Set.Ioi 0)=>h.1).add continuousOn_snd)
      have a5:f '' (vd.strip m ×ˢ Set.Ioi 0)=Reg m j:=by
        ext ⟨x,y⟩;constructor
        . rintro⟨⟨x',t⟩,⟨hx',ht⟩,heq⟩;dsimp only[f] at heq
          rcases Prod.mk.inj heq with ⟨rfl,rfl⟩
          have ht':0 < t:=ht;exact⟨hx',fun _=>by dsimp only;linarith,fun h=>absurd h h2⟩
        . rintro⟨hx,hlo,_⟩;refine⟨(x,y-vd.r m ⟨j.val-1,by omega⟩ x),⟨hx,sub_pos.mpr (hlo h1)⟩,?_⟩
          exact Prod.ext rfl (by dsimp only[f];ring)
      rw[<- a5];exact ((vd.hstrip_conn m).prod isConnected_Ioi).image f a4
    . let f:R2->R2:=fun xt=>(xt.1,vd.r m ⟨j.val,h2⟩ xt.1+xt.2);have a4:ContinuousOn f (vd.strip m ×ˢ Set.Iio 0):=continuousOn_fst.prodMk (((vd.hr_cont m ⟨j.val,h2⟩).comp continuousOn_fst fun _ (h:_∈vd.strip m ×ˢ Set.Iio 0)=>h.1).add continuousOn_snd)
      have a5:f '' (vd.strip m ×ˢ Set.Iio 0)=Reg m j:=by
        ext ⟨x,y⟩;constructor
        . rintro⟨⟨x',t⟩,⟨hx',ht⟩,heq⟩;dsimp only[f] at heq
          rcases Prod.mk.inj heq with ⟨rfl,rfl⟩
          have ht':t < 0:=ht;exact⟨hx',fun h=>absurd h h1,fun _=>by dsimp only;linarith⟩
        . rintro⟨hx,_,hhi⟩;refine⟨(x,y-vd.r m ⟨j.val,h2⟩ x),⟨hx,sub_neg.mpr (hhi h2)⟩,?_⟩
          exact Prod.ext rfl (by dsimp only[f];ring)
      rw[<- a5];exact ((vd.hstrip_conn m).prod isConnected_Iio).image f a4
    . have a5:vd.strip m ×ˢ Set.univ=Reg m j:=by
        ext ⟨x,y⟩;simp only[Reg,Set.mem_prod,Set.mem_univ,and_true,Set.mem_ofPred_eq];exact⟨fun hx=>⟨hx,fun h=>absurd h h1,fun h=>absurd h h2⟩,fun h=>h.1⟩
      rw[<- a5];exact (vd.hstrip_conn m).prod isConnected_univ
  have b1:∀ m,∀ p∈Ω,p.1∈vd.strip m->∃ j:Fin (vd.k m+1),p∈Reg m j:=by
    intro m p hpΩ hx;let cnt:=(Finset.univ.filter fun i:Fin (vd.k m)=>vd.r m i p.1 < p.2).card;have b2:cnt<=vd.k m:=(card_filter_le _ _).trans (by simp)
    refine⟨⟨cnt,Nat.lt_succ_of_le b2⟩,hx,fun h1=>?_,fun h2=>?_⟩
    . dsimp only at h1 ⊢;by_contra hge
      have b3:(Finset.univ.filter fun i:Fin (vd.k m)=>vd.r m i p.1 < p.2)⊆Finset.univ.image fun u:Fin (cnt-1)=>(⟨u.val,by omega⟩:Fin (vd.k m)):=by
        intro i hi;have hlt:=(mem_filter.mp hi).2
        have b4:i.val < cnt-1:=by
          by_contra hige;have hle:=(vd.hr_sm m p.1 hx).monotone (show (⟨cnt-1,by omega⟩:Fin (vd.k m))<=i by simp only[Fin.le_def];omega)
          linarith
        exact mem_image.mpr ⟨⟨i.val,b4⟩,mem_univ _,Fin.ext rfl⟩
      have b5:=card_le_card b3;rw[card_image_of_injective _ (fun u v h=>Fin.ext (Fin.mk.inj h)),card_univ,Fintype.card_fin] at b5;omega
    . dsimp only at h2 ⊢;by_contra hge;have hne:vd.r m ⟨cnt,h2⟩ p.1≠p.2:=fun heq=>hpΩ ((vd.hr_all m p.1 hx p.2).mpr ⟨⟨cnt,h2⟩,heq.symm⟩);have hlt:vd.r m ⟨cnt,h2⟩ p.1 < p.2:=lt_of_le_of_ne (not_lt.mp hge) hne
      have b3:(Finset.univ.image fun u:Fin (cnt+1)=>(⟨u.val,by omega⟩:Fin (vd.k m)))⊆(Finset.univ.filter fun i:Fin (vd.k m)=>vd.r m i p.1 < p.2):=by
        intro i hi
        rcases mem_image.mp hi with ⟨u,_,rfl⟩
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        have hle:=(vd.hr_sm m p.1 hx).monotone (show (⟨u.val,by omega⟩:Fin (vd.k m))<=⟨cnt,h2⟩ by simp only[Fin.le_def];omega)
        linarith
      have b5:=card_le_card b3;rw[card_image_of_injective _ (fun u v h=>Fin.ext (Fin.mk.inj h)),card_univ,Fintype.card_fin] at b5;omega
  let pt:(Σ m:Fin (vd.s+1),Fin (vd.k m+1))->R2:=fun mj=>(a3 mj.1 mj.2).1.some;have b6:∀ mj,pt mj∈Reg mj.1 mj.2:=fun mj=>(a3 mj.1 mj.2).1.some_mem
  have b7:∀ mj,Reg mj.1 mj.2⊆connectedComponentIn Ω (pt mj):=fun mj =>
    (a3 mj.1 mj.2).isPreconnected.subset_connectedComponentIn (b6 mj) (a2 mj.1 mj.2)
  have b8:∀ p∈Ω,∃ mj : Σ m:Fin (vd.s+1),Fin (vd.k m+1),connectedComponentIn Ω p=connectedComponentIn Ω (pt mj):=by
    intro p hpΩ;have b9:IsOpen (connectedComponentIn Ω p):=D115 a1 p;have c0:p∈connectedComponentIn Ω p:=mem_connectedComponentIn hpΩ;obtain⟨U,V,hU,_,hp1,hp2,hUV⟩:=isOpen_prod_iff.mp b9 p.1 p.2 c0;obtain⟨ε,he,c1⟩:=Metric.isOpen_iff.mp hU p.1 hp1;have c2:(Set.Ioo (p.1 - ε) (p.1+ε)).Infinite:=Set.Ioo_infinite (by linarith)
    have c3:(Set.range vd.a).Finite:=Set.finite_range vd.a;obtain⟨x',c4,c5⟩:=(c2.sdiff c3).nonempty;have c6:x'∈U:=c1 (by rw[Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith [c4.1,c4.2])
    have c7:(x',p.2)∈connectedComponentIn Ω p:=hUV ⟨c6,hp2⟩;have c8:(x',p.2)∈Ω:=connectedComponentIn_subset Ω p c7;have c9:x'∈⋃ m,vd.strip m:=by rw[vd.hstrip_union];exact c5
    obtain⟨m,hm⟩:=Set.mem_iUnion.mp c9;obtain⟨j,hj⟩:=b1 m (x',p.2) c8 hm;refine⟨⟨m,j⟩,?_⟩
    have h1:=connectedComponentIn_eq c7;have h2:=connectedComponentIn_eq (b7 ⟨m,j⟩ hj);exact h1.trans h2.symm
  let d0:Finset (Set (R2)):=Finset.univ.image fun mj : Σ m:Fin (vd.s+1),Fin (vd.k m+1)=>connectedComponentIn Ω (pt mj)
  have d1:∀ (m:Fin (vd.s+1)) (hm:0 < m.val) (j:Fin (vd.k m+1)) (y_star:ℝ),D62 g (vd.a ⟨m.val-1,by omega⟩) y_star≠0 →
      (∃ d > 0,∀ x∈Set.Ioo (vd.a ⟨m.val-1,by omega⟩) (vd.a ⟨m.val-1,by omega⟩+d),(x,y_star)∈Reg m j) →
      ∃ j':Fin (vd.k ⟨m.val-1,by omega⟩+1),
        connectedComponentIn Ω (pt ⟨m,j⟩)=connectedComponentIn Ω (pt ⟨⟨m.val-1,by omega⟩,j'⟩):=by
    intro m hm j y_star d2 ⟨d1_,hd1,d3⟩;set aL:=vd.a ⟨m.val-1,by omega⟩
    have d4:(aL,y_star)∈Ω:=d2;obtain⟨U,V,hU,_,haU,hyV,hUV⟩:=isOpen_prod_iff.mp a1 aL y_star d4;obtain⟨ε,he,c1⟩:=Metric.isOpen_iff.mp hU aL haU;have d5:(⟨m.val-1,by omega⟩:Fin (vd.s+1)).val < vd.s:=by dsimp;omega
    obtain⟨bL,d6,d7,_⟩:=vd.hstrip_right ⟨m.val-1,by omega⟩ d5
    have d8:bL < aL:=d6;set d:=min (ε / 2) (min d1_ (aL-bL));have d9:0 < d:=lt_min (half_pos he) (lt_min hd1 (sub_pos.mpr d8));let seg:Set (R2):=Set.Ioo (aL-d) (aL+d) ×ˢ {y_star};have e0:IsConnected seg:=(isConnected_Ioo (by linarith)).prod isConnected_singleton
    have e1:seg⊆Ω:=fun ⟨qx,qy⟩ ⟨hqx,hqy⟩=>by
      dsimp only at hqx hqy;rw[Set.mem_singleton_iff] at hqy;rw[hqy];refine hUV ⟨c1 ?_,hyV⟩
      rw[Metric.mem_ball,Real.dist_eq,abs_lt];have e2:d < ε:=(min_le_left _ _).trans_lt (half_lt_self he);constructor <;> linarith [hqx.1,hqx.2]
    set xR:=aL+d/2;set xL:=aL-d/2;have e3:d<=d1_:=(min_le_right _ _).trans (min_le_left _ _);have e4:d<=aL-bL:=(min_le_right _ _).trans (min_le_right _ _);have e5:(xR,y_star)∈seg:=⟨⟨by dsimp only[xR];linarith,by dsimp only[xR];linarith⟩,rfl⟩
    have e6:(xL,y_star)∈seg:=⟨⟨by dsimp only[xL];linarith,by dsimp only[xL];linarith⟩,rfl⟩
    have e7:(xR,y_star)∈Reg m j:=d3 xR ⟨by dsimp only[xR];linarith,by dsimp only[xR];linarith⟩
    have e8:xL∈vd.strip ⟨m.val-1,by omega⟩:=d7 ⟨by dsimp only[xL];linarith,show xL < aL by dsimp only[xL];linarith⟩
    obtain⟨j',hj'⟩:=b1 ⟨m.val-1,by omega⟩ (xL,y_star) (e1 e6) e8
    refine⟨j',?_⟩
    have h1:connectedComponentIn Ω (pt ⟨m,j⟩)=connectedComponentIn Ω (xR,y_star):=connectedComponentIn_eq (b7 ⟨m,j⟩ e7);have h2:connectedComponentIn Ω (pt ⟨⟨m.val-1,by omega⟩,j'⟩)=connectedComponentIn Ω (xL,y_star):=connectedComponentIn_eq (b7 ⟨⟨m.val-1,by omega⟩,j'⟩ hj')
    have h3:(xL,y_star)∈connectedComponentIn Ω (xR,y_star):=e0.isPreconnected.subset_connectedComponentIn e5 e1 e6;rw[h1,h2];exact connectedComponentIn_eq h3
  let Can:Finset (Σ m:Fin (vd.s+1),Fin (vd.k m+1)):=Finset.univ.filter fun mj =>
      mj.1.val=0 ∨
      ∃ (hm:0 < mj.1.val) (hj1:0 < mj.2.val) (hj2:mj.2.val < vd.k mj.1),vd.yL mj.1 hm ⟨mj.2.val-1,by omega⟩=vd.yL mj.1 hm ⟨mj.2.val,hj2⟩
  have e9:d0⊆Can.image (fun mj=>connectedComponentIn Ω (pt mj)):=by
    intro C hC
    rcases mem_image.mp hC with ⟨mj0,_,rfl⟩
    let S_C:=(Finset.univ:Finset (Σ m:Fin (vd.s+1),Fin (vd.k m+1))).filter
      fun mj=>connectedComponentIn Ω (pt mj)=connectedComponentIn Ω (pt mj0)
    have f0:S_C.Nonempty:=⟨mj0,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩;obtain⟨⟨m,j⟩,hmj_mem,hmj_min⟩:=exists_min_image S_C (fun x=>x.1.val) f0;have f1:connectedComponentIn Ω (pt ⟨m,j⟩)=connectedComponentIn Ω (pt mj0):=(mem_filter.mp hmj_mem).2;refine mem_image.mpr ⟨⟨m,j⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,f1⟩
    by_cases hm0:m.val=0
    . left;exact hm0
    . right;have hm:0 < m.val:=Nat.pos_of_ne_zero hm0;set aL:=vd.a ⟨m.val-1,by omega⟩
      obtain⟨bR,f2,f3,_⟩:=vd.hstrip_left m hm;obtain⟨M,_,f4⟩:=D104 alg hg_gen hD aL bR
      have f5:∀ j':Fin (vd.k ⟨m.val-1,by omega⟩+1),connectedComponentIn Ω (pt ⟨m,j⟩)≠connectedComponentIn Ω (pt ⟨⟨m.val-1,by omega⟩,j'⟩):=by
        intro j' heq;have f6:(⟨⟨m.val-1,by omega⟩,j'⟩ : Σ m':Fin (vd.s+1),Fin (vd.k m'+1))∈S_C:=mem_filter.mpr ⟨mem_univ _,heq.symm.trans f1⟩
        have hle:=hmj_min _ f6;dsimp only at hle;omega
      have hj1:0 < j.val:=by
        by_contra hj0;have hjz:j.val=0:=by omega
        have d2:D62 g aL (-M-1)≠0:=fun h0=>by have:=f4 aL ⟨le_rfl,f2.le⟩ (-M-1) h0;rw[abs_le] at this;linarith
        obtain⟨j',hj'⟩:=d1 m hm j (-M-1) d2 ⟨bR-aL,sub_pos.mpr f2,fun x hx=>by
          have hx':x∈Set.Ioo aL bR:=⟨hx.1,by linarith [hx.2]⟩
          refine⟨f3 hx',fun h=>absurd h (by omega),fun h2=>?_⟩
          have f7:D62 g x (vd.r m ⟨j.val,h2⟩ x)=0:=(vd.hr_all m x (f3 hx') _).mpr ⟨_,rfl⟩;have hbd:=f4 x ⟨hx'.1.le,hx'.2.le⟩ _ f7;rw[abs_le] at hbd;linarith⟩
        exact f5 j' hj'
      have hj2:j.val < vd.k m:=by
        by_contra hjge
        have d2:D62 g aL (M+1)≠0:=fun h0=>by have:=f4 aL ⟨le_rfl,f2.le⟩ (M+1) h0;rw[abs_le] at this;linarith
        obtain⟨j',hj'⟩:=d1 m hm j (M+1) d2 ⟨bR-aL,sub_pos.mpr f2,fun x hx=>by
          have hx':x∈Set.Ioo aL bR:=⟨hx.1,by linarith [hx.2]⟩
          refine⟨f3 hx',fun h1=>?_,fun h2=>absurd h2 hjge⟩
          have f7:D62 g x (vd.r m ⟨j.val-1,by omega⟩ x)=0:=(vd.hr_all m x (f3 hx') _).mpr ⟨_,rfl⟩
          have hbd:=f4 x ⟨hx'.1.le,hx'.2.le⟩ _ f7;rw[abs_le] at hbd;linarith⟩
        exact f5 j' hj'
      refine⟨hm,hj1,hj2,?_⟩
      set L1:=vd.yL m hm ⟨j.val-1,by omega⟩
      set L2:=vd.yL m hm ⟨j.val,hj2⟩
      have f8:L1<=L2:=by
        have f9:Set.Ioo aL bR∈nhdsWithin aL (Set.Ioi aL):=by rw[mem_nhdsWithin];exact⟨Set.Iio bR,isOpen_Iio,f2,fun x ⟨h1,h2⟩=>⟨h2,h1⟩⟩
        have g0:(nhdsWithin aL (Set.Ioi aL)).NeBot:=nhdsWithin_Ioi_neBot le_rfl
        exact le_of_tendsto_of_tendsto (vd.hyL_lim m hm ⟨j.val-1,by omega⟩) (vd.hyL_lim m hm ⟨j.val,hj2⟩)
          (Filter.eventually_of_mem f9 fun x hx =>
            (vd.hr_sm m x (f3 hx) (by simp only[Fin.lt_def];omega)).le)
      by_contra hne_L;have g1:L1 < L2:=lt_of_le_of_ne f8 hne_L;set Fa:=((D66 g).map (evR aL)).roots.toFinset;obtain⟨y_star,g2,g3⟩:=((Set.Ioo_infinite g1).sdiff (Fa:Set ℝ).toFinite).nonempty
      have d2:D62 g aL y_star≠0:=fun h0=>by apply g3;change y_star∈Fa;rw[Multiset.mem_toFinset,mem_roots (a0 aL).2.2,IsRoot.def,D72];exact h0
      have g4:∀ᶠ x in nhdsWithin aL (Set.Ioi aL),vd.r m ⟨j.val-1,by omega⟩ x < y_star:=(vd.hyL_lim m hm ⟨j.val-1,by omega⟩).eventually (gt_mem_nhds g2.1)
      have g5:∀ᶠ x in nhdsWithin aL (Set.Ioi aL),y_star < vd.r m ⟨j.val,hj2⟩ x:=(vd.hyL_lim m hm ⟨j.val,hj2⟩).eventually (lt_mem_nhds g2.2);have g6:=g4.and g5;rw[eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at g6;obtain⟨d1_,g7,hd1⟩:=g6;set d:=min d1_ (bR-aL)
      obtain⟨j',hj'⟩:=d1 m hm j y_star d2 ⟨d,lt_min g7 (sub_pos.mpr f2),fun x hx=>by
        have g8:x∈Set.Ioo aL bR:=⟨hx.1,by linarith [hx.2,min_le_right d1_ (bR-aL)]⟩
        have g9:=hd1 (by rw[Real.dist_eq,abs_lt];constructor <;> linarith [hx.1,hx.2,min_le_left d1_ (bR-aL)]) hx.1
        exact⟨f3 g8,fun _=>g9.1,fun _=>g9.2⟩⟩
      exact f5 j' hj'
  have h4:Can.card<=g.totalDegree^2+1:=by
    let h5:=Can.filter fun mj=>mj.1.val=0;let h6:=Can.filter fun mj=>0 < mj.1.val
    have h7:Can.card<=h5.card+h6.card:=by
      have b3:Can⊆h5∪h6:=fun mj hmj=>by
        rw[mem_union]
        by_cases h0:mj.1.val=0
        . left;exact mem_filter.mpr ⟨hmj,h0⟩
        . right;exact mem_filter.mpr ⟨hmj,Nat.pos_of_ne_zero h0⟩
      exact (card_le_card b3).trans (card_union_le _ _)
    have h8:h5.card<=g.totalDegree+1:=by
      have b3:h5⊆Finset.univ.image fun j:Fin (vd.k 0+1) =>
          (⟨0,j⟩ : Σ m:Fin (vd.s+1),Fin (vd.k m+1)):=by
        intro ⟨m,j⟩ hmj;have hm0:m=0:=Fin.ext (mem_filter.mp hmj).2;subst hm0;exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
      calc h5.card<=(Finset.univ.image fun j:Fin (vd.k 0+1) =>
              (⟨0,j⟩ : Σ m:Fin (vd.s+1),Fin (vd.k m+1))).card:=card_le_card b3
        _<=(Finset.univ:Finset (Fin (vd.k 0+1))).card:=card_image_le
        _=vd.k 0+1:=Fintype.card_fin _
        _<=g.totalDegree+1:=by have:=vd.hk_le 0;omega
    have h9:h6.card<=g.totalDegree*(g.totalDegree-1):=by
      have i0:h6=(Finset.univ:Finset (Fin vd.s)).biUnion fun i =>
          h6.filter fun mj=>mj.1=⟨i.val+1,by omega⟩:=by
        ext ⟨m,j⟩;simp only[mem_biUnion,mem_univ,true_and,mem_filter];constructor
        . intro h;have hm:0 < m.val:=(mem_filter.mp h).2;exact⟨⟨m.val-1,by omega⟩,h,Fin.ext (by dsimp;omega)⟩
        . rintro⟨_,h,_⟩;exact h
      rw[i0];refine (card_biUnion_le).trans ?_
      refine (sum_le_sum fun i _=>?_).trans vd.hsum_mult
      set m:Fin (vd.s+1):=⟨i.val+1,by omega⟩
      have hm:0 < m.val:=Nat.succ_pos i.val
      let J_i:Finset (Fin (vd.k m)):=Finset.univ.filter fun j =>
        ∃ hj1:0 < j.val,vd.yL m hm ⟨j.val-1,by omega⟩=vd.yL m hm j
      have i1:(h6.filter fun mj=>mj.1=m)⊆J_i.image fun j=>(⟨m,⟨j.val,by omega⟩⟩ : Σ m':Fin (vd.s+1),Fin (vd.k m'+1)):=by
        intro ⟨m',j'⟩ hmj;have h1:=mem_filter.mp hmj;have i2:m'=m:=h1.2;subst i2;have i3:=(mem_filter.mp (mem_filter.mp h1.1).1).2
        rcases i3 with hm0 | ⟨_,hj1,hj2,hy_eq⟩
        . exact absurd hm0 (by omega)
        . exact mem_image.mpr ⟨⟨j'.val,hj2⟩,mem_filter.mpr ⟨mem_univ _,hj1,hy_eq⟩,Sigma.ext rfl (heq_of_eq (Fin.ext rfl))⟩
      have i4:J_i.card<=∑ y∈((D66 g).map (evR (vd.a i))).roots.toFinset,(((D66 g).map (evR (vd.a i))).rootMultiplicity y-1):=by
        have i5:J_i⊆(((D66 g).map (evR (vd.a i))).roots.toFinset).biUnion fun y =>
            J_i.filter fun j=>vd.yL m hm j=y:=by
          intro j hj;refine mem_biUnion.mpr ⟨vd.yL m hm j,?_,mem_filter.mpr ⟨hj,rfl⟩⟩
          rw[Multiset.mem_toFinset,mem_roots (a0 (vd.a i)).2.2,IsRoot.def,D72];have i6:vd.a ⟨m.val-1,by omega⟩=vd.a i:=congrArg vd.a (Fin.ext (by dsimp[m]))
          rw[<- i6];exact vd.hyL_zero m hm j
        refine (card_le_card i5).trans ((card_biUnion_le).trans (sum_le_sum fun y _=>?_))
        set S_y:=(Finset.univ:Finset (Fin (vd.k m))).filter fun j=>vd.yL m hm j=y
        have i7:S_y.card<=((D66 g).map (evR (vd.a i))).rootMultiplicity y:=by
          have h1:=vd.hyL_card m hm y;have i6:vd.a ⟨m.val-1,by omega⟩=vd.a i:=congrArg vd.a (Fin.ext (by dsimp[m]))
          rwa[i6] at h1
        by_cases hSy_ne:S_y.Nonempty
        . obtain⟨j_min,i8,i9⟩:=exists_min_image S_y Fin.val hSy_ne
          have j0:(J_i.filter fun j=>vd.yL m hm j=y)⊆S_y.erase j_min:=by
            intro j hj;have hj1:=mem_filter.mp hj;obtain⟨j1,j2⟩:=(mem_filter.mp hj1.1).2;refine mem_erase.mpr ⟨fun heq=>?_,mem_filter.mpr ⟨mem_univ _,hj1.2⟩⟩
            have j3:(⟨j.val-1,by omega⟩:Fin (vd.k m))∈S_y:=mem_filter.mpr ⟨mem_univ _,j2.trans hj1.2⟩
            have hle:=i9 _ j3;have j4:j.val=j_min.val:=congrArg Fin.val heq;dsimp only at hle;omega
          have j5:=card_le_card j0;rw[card_erase_of_mem i8] at j5;omega
        . rw[Finset.not_nonempty_iff_eq_empty] at hSy_ne
          have j6:(J_i.filter fun j=>vd.yL m hm j=y)=∅:=by rw[filter_eq_empty_iff];intro j _ hy;have:j∈S_y:=mem_filter.mpr ⟨mem_univ _,hy⟩;rw[hSy_ne] at this;exact Finset.notMem_empty _ this
          rw[j6,card_empty];exact Nat.zero_le _
      exact (card_le_card i1).trans (card_image_le.trans i4)
    have j7:g.totalDegree+1+g.totalDegree*(g.totalDegree-1)=g.totalDegree^2+1:=by
      have:g.totalDegree*(g.totalDegree-1)+g.totalDegree=g.totalDegree*g.totalDegree:=by rw[<- Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hD]
      rw[sq];omega
    omega
  let e:Fin d0.card ≃ d0:=(Fintype.equivFinOfCardEq (by simp)).symm
  refine⟨d0.card,fun k=>(e k).1,?_,?_,?_,?_⟩
  . calc d0.card<=(Can.image fun mj=>connectedComponentIn Ω (pt mj)).card:=card_le_card e9
      _<=Can.card:=card_image_le
      _<=g.totalDegree^2+1:=h4
  . intro k
    rcases mem_image.mp (e k).2 with ⟨mj,_,heq⟩
    dsimp only;rw[<- heq];exact⟨D115 a1 (pt mj),isConnected_connectedComponentIn_iff.mpr (a2 mj.1 mj.2 (b6 mj))⟩
  . intro k1 k2 hne
    rcases mem_image.mp (e k1).2 with ⟨mj1,_,heq1⟩
    rcases mem_image.mp (e k2).2 with ⟨mj2,_,heq2⟩
    dsimp only;rw[<- heq1,<- heq2,Set.disjoint_left];intro p hp1 hp2;have j8:connectedComponentIn Ω (pt mj1)=connectedComponentIn Ω (pt mj2):=(connectedComponentIn_eq hp1).trans (connectedComponentIn_eq hp2).symm;apply hne;apply e.injective;apply Subtype.ext;rw[<- heq1,<- heq2,j8]
  . ext p;simp only[Set.mem_iUnion];constructor
    . rintro⟨k,hk⟩
      rcases mem_image.mp (e k).2 with ⟨mj,_,heq⟩
      rw[<- heq] at hk;exact connectedComponentIn_subset Ω (pt mj) hk
    . intro hpΩ;obtain⟨mj,hmj⟩:=b8 p hpΩ;have j9:connectedComponentIn Ω (pt mj)∈d0:=mem_image.mpr ⟨mj,mem_univ _,rfl⟩;refine⟨e.symm ⟨connectedComponentIn Ω (pt mj),j9⟩,?_⟩
      simp only[Equiv.apply_symm_apply];rw[<- hmj];exact mem_connectedComponentIn hpΩ
theorem D117 (alg:PlaneCurveAlgebra)
    (f:P2) (hf:f≠0) :
    ∃ (K:ℕ) (U:Fin K->Set (R2)),K<=f.totalDegree^2+1 ∧ (∀ k,IsOpen (U k)/\IsConnected (U k)) ∧ (Pairwise fun i j=>Disjoint (U i) (U j)) ∧
      (⋃ k,U k)={p:R2 | D62 f p.1 p.2≠0}:=by
  obtain⟨g0,a0,a1,a2,a3⟩:=alg.exists_squarefree_same_zeros hf
  by_cases hD0:g0.totalDegree=0
  ·
    have a4:g0=MvPolynomial.C (MvPolynomial.coeff 0 g0):=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD0;have a5:MvPolynomial.coeff 0 g0≠0:=fun hc=>a0 (by rw[a4,hc,map_zero])
    refine⟨1,fun _=>Set.univ,by omega,fun _=>⟨isOpen_univ,isConnected_univ⟩,fun i j hne=>absurd (Subsingleton.elim i j) hne,?_⟩
    ext p;simp only[Set.mem_iUnion,Set.mem_univ,exists_const,Set.mem_ofPred_eq,true_iff];intro h0;have h1:=(a3 p.1 p.2).mpr h0;rw[a4] at h1;simp[D62] at h1;exact a5 h1
  . have hD1:1<=g0.totalDegree:=Nat.pos_of_ne_zero hD0;obtain⟨t,a6⟩:=alg.exists_generic_shear a0;set g:=D78 t g0;have a7:Squarefree g:=alg.squarefree_shearHom a1;have a8:g.totalDegree=g0.totalDegree:=alg.totalDegree_shearHom t g0;obtain⟨K,V,a9,b0,b1,b2⟩:=D116 alg a7 a6 (by omega)
    let T:R2->R2:=fun p=>(p.1+t*p.2,p.2);let b3:R2->R2:=fun p=>(p.1-t*p.2,p.2);have b4:Continuous T:=(continuous_fst.add (continuous_const.mul continuous_snd)).prodMk continuous_snd;have b5:Continuous b3:=(continuous_fst.sub (continuous_const.mul continuous_snd)).prodMk continuous_snd;have b6:∀ p,T (b3 p)=p:=fun p=>Prod.ext (by dsimp[T,b3];ring) rfl
    have b7:∀ p,b3 (T p)=p:=fun p=>Prod.ext (by dsimp[T,b3];ring) rfl
    let b8:Homeomorph (R2) (R2) :=
      { toFun:=T,invFun:=b3,left_inv:=b7,right_inv:=b6,
        continuous_toFun:=b4,continuous_invFun:=b5 }
    refine⟨K,fun k=>b8 '' V k,a9.trans (by nlinarith),?_,?_,?_⟩
    . intro k;exact⟨b8.isOpenMap _ (b0 k).1,(b0 k).2.image b8 b8.continuous.continuousOn⟩
    . intro i j hne;rw[Set.disjoint_left];rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,heq⟩;have hpq:p=q:=b8.injective heq.symm;exact Set.disjoint_left.mp (b1 hne) hp (hpq ▸ hq)
    . ext p;simp only[Set.mem_iUnion,Set.mem_image,Set.mem_ofPred_eq];constructor
      . rintro⟨k,q,hqV,rfl⟩;have b9:q∈⋃ j,V j:=Set.mem_iUnion.mpr ⟨k,hqV⟩;rw[b2] at b9;change D62 g q.1 q.2≠0 at b9;rw[D85] at b9;intro h0;change D62 f (q.1+t*q.2) q.2=0 at h0;exact b9 ((a3 _ _).mpr h0)
      . intro c0
        have c1:D62 g (b3 p).1 (b3 p).2≠0:=by
          rw[D85];have heq:(b3 p).1+t*(b3 p).2=p.1:=by dsimp[b3];ring
          rw[heq];exact fun h0=>c0 ((a3 p.1 p.2).mp h0)
        have b9:b3 p∈⋃ j,V j:=by rw[b2];exact c1
        obtain⟨k,hk⟩:=Set.mem_iUnion.mp b9;exact⟨k,b3 p,hk,show T (b3 p)=p from b6 p⟩
lemma D118 (t:ℝ) (f:P2):D78 (-t) (D78 t f)=f:=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp[D78]
  | add p q hp hq=>simp[map_add,hp,hq]
  | mul_X p i hp =>
    fin_cases i
    . simp only[Fin.zero_eta,map_mul,D78,MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero,map_add,MvPolynomial.eval₂Hom_C,Matrix.cons_val_one,Matrix.cons_val_fin_one] at hp ⊢;rw[hp,map_neg];ring
    . simp only[Fin.mk_one,map_mul,D78,MvPolynomial.eval₂Hom_X',Matrix.cons_val_one,Matrix.cons_val_fin_one] at hp ⊢;rw[hp]
lemma D119 {t:ℝ} {f:P2} (hf:f≠0):D78 t f≠0:=fun h0=>hf (by rw[<- D118 t f,h0,map_zero])
lemma D120 {P:Polynomial ℝ} (hP:P≠0)
    {y:ℝ} (hy:P.eval y=0) (hdy:P.derivative.eval y≠0) :
    P.rootMultiplicity y=1:=by
  have a0:1<=P.rootMultiplicity y:=(rootMultiplicity_pos hP).mpr hy
  have a1:P.rootMultiplicity y<=1:=by
    by_contra hgt;have a2:2<=P.rootMultiplicity y:=by omega
    have a3:(Polynomial.X-Polynomial.C y)^2 ∣ P:=(Polynomial.le_rootMultiplicity_iff hP).mp a2
    rcases a3 with ⟨Q,rfl⟩
    have hd:((Polynomial.X-Polynomial.C y)^2*Q).derivative.eval y=0:=by simp[derivative_mul,derivative_pow]
    exact hdy hd
  omega
lemma D121 {P:Polynomial ℝ} (hP:P≠0)
    {y:ℝ} (hy:P.eval y=0) (hdy:P.derivative.eval y=0) :
    2<=P.rootMultiplicity y:=by
  rcases dvd_iff_isRoot.mpr hy with ⟨Q,hQ⟩
  have hQy:Q.eval y=0:=by have hd:=congrArg (fun p:Polynomial ℝ=>p.derivative.eval y) hQ;simp only[derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at hd;linarith
  rcases dvd_iff_isRoot.mpr hQy with ⟨R,hR⟩
  have a0:(Polynomial.X-Polynomial.C y)^2 ∣ P:=⟨R,by rw[hQ,hR];ring⟩
  exact (Polynomial.le_rootMultiplicity_iff hP).mpr a0
lemma D122
    (J:Set ℝ) (hJ_open:IsOpen J) (hJ_ord:Set.OrdConnected J) (hJ_ne:J.Nonempty)
    (S:Finset ℝ) (hS_sub:∀ x∈S,x∈J) (M:ℕ) (hM:1<=M) :
    ∃ (cuts:Finset ℝ) (I:Fin ((S.card-1)/M+1)->Set ℝ),cuts.card=(S.card-1)/M ∧ (∀ x∈cuts,x∈J) ∧ Disjoint S cuts ∧ (∀ v,IsOpen (I v)/\Set.OrdConnected (I v)/\IsConnected (I v)/\I v⊆J) ∧ (Pairwise fun v1 v2=>Disjoint (I v1) (I v2)) ∧ (⋃ v,I v)=J \ (cuts:Set ℝ) ∧
      (∀ v,(S.filter (·∈I v)).card<=M):=by
  set c:=S.card;set q:=(c-1)/M;let xs:Fin c ↪o ℝ:=S.orderEmbOfFin rfl;have a0:Set.range xs=(S:Set ℝ):=range_orderEmbOfFin S rfl
  have a1:∀ u:Fin q,(u.val+1)*M < c:=by
    intro u;have a2:0 < q:=lt_of_le_of_lt (Nat.zero_le _) u.isLt;have h1:(u.val+1)*M<=q*M:=Nat.mul_le_mul_right M (by omega)
    have h2:q*M<=c-1:=Nat.div_mul_le_self (c-1) M
    have a3:0 < c:=by
      by_contra hc0;have:c=0:=by omega
      have:q=0:=by dsimp only[q];rw[this];simp
      omega
    omega
  let mid:Fin q->ℝ:=fun u =>
    (xs ⟨(u.val+1)*M-1,by have:=a1 u;omega⟩+xs ⟨(u.val+1)*M,a1 u⟩)/2
  have a4:∀ u:Fin q,xs ⟨(u.val+1)*M-1,by have:=a1 u;omega⟩ < mid u ∧ mid u < xs ⟨(u.val+1)*M,a1 u⟩:=by
    intro u;have h1M:1<=(u.val+1)*M:=by nlinarith
    have hlt:xs ⟨(u.val+1)*M-1,by have:=a1 u;omega⟩ < xs ⟨(u.val+1)*M,a1 u⟩:=xs.strictMono (by simp only[Fin.lt_def];omega)
    dsimp only[mid];constructor <;> linarith
  have a5:StrictMono mid:=by
    intro u1 u2 hlt;have h1:=(a4 u1).2;have h2:=(a4 u2).1
    have a6:(u1.val+1)*M<=(u2.val+1)*M-1:=by
      have hu:u1.val+1<=u2.val:=hlt;have a7:(u1.val+1)*M+M<=(u2.val+1)*M:=by nlinarith
      omega
    have hle:xs ⟨(u1.val+1)*M,a1 u1⟩ ≤
        xs ⟨(u2.val+1)*M-1,by have:=a1 u2;omega⟩ :=
      xs.monotone (by simp only[Fin.le_def];exact a6)
    linarith
  let cuts:Finset ℝ:=Finset.univ.image mid
  have a8:cuts.card=q:=by rw[card_image_of_injective _ a5.injective,card_univ,Fintype.card_fin]
  have a9:∀ x∈cuts,x∈J:=by
    intro x hx
    rcases mem_image.mp hx with ⟨u,_,rfl⟩
    have hlo:xs ⟨(u.val+1)*M-1,by have:=a1 u;omega⟩∈J:=hS_sub _ (orderEmbOfFin_mem S rfl _)
    have hhi:xs ⟨(u.val+1)*M,a1 u⟩∈J:=hS_sub _ (orderEmbOfFin_mem S rfl _);exact hJ_ord.out hlo hhi ⟨(a4 u).1.le,(a4 u).2.le⟩
  have b0:Disjoint S cuts:=by
    rw[disjoint_left];intro x hxS hxC
    rcases mem_image.mp hxC with ⟨u,_,rfl⟩
    have b1:mid u∈Set.range xs:=by rw[a0];exact hxS
    obtain⟨i,hi⟩:=b1;have h1:=(a4 u).1;have h2:=(a4 u).2;rw[<- hi] at h1 h2
    have hi1:(u.val+1)*M-1 < i.val:=by have:=xs.lt_iff_lt.mp h1;simpa[Fin.lt_def] using this
    have hi2:i.val < (u.val+1)*M:=by have:=xs.lt_iff_lt.mp h2;simpa[Fin.lt_def] using this
    omega
  let I:Fin (q+1)->Set ℝ:=fun v =>
    J∩{x:ℝ | (∀ h:0 < v.val,mid ⟨v.val-1,by omega⟩ < x) ∧ (∀ h:v.val < q,x < mid ⟨v.val,h⟩)}
  have b2:∀ v x,x∈I v↔x∈J ∧ (∀ h:0 < v.val,mid ⟨v.val-1,by omega⟩ < x) ∧ (∀ h:v.val < q,x < mid ⟨v.val,h⟩):=fun _ _=>Iff.rfl
  have b3:∀ v,IsOpen (I v)/\Set.OrdConnected (I v)/\IsConnected (I v)/\I v⊆J:=by
    intro v
    have b4:∃ T:Set ℝ,IsOpen T/\Set.OrdConnected T/\I v=J∩T:=by
      by_cases h1:0 < v.val
      . by_cases h2:v.val < q
        . refine⟨Set.Ioo (mid ⟨v.val-1,by omega⟩) (mid ⟨v.val,h2⟩),isOpen_Ioo,Set.ordConnected_Ioo,?_⟩
          ext x;rw[b2,Set.mem_inter_iff,Set.mem_Ioo];exact⟨fun ⟨hj,hl,hr⟩=>⟨hj,hl h1,hr h2⟩,fun ⟨hj,hl,hr⟩=>⟨hj,fun _=>hl,fun _=>hr⟩⟩
        . refine⟨Set.Ioi (mid ⟨v.val-1,by omega⟩),isOpen_Ioi,Set.ordConnected_Ioi,?_⟩
          ext x;rw[b2,Set.mem_inter_iff,Set.mem_Ioi];exact⟨fun ⟨hj,hl,_⟩=>⟨hj,hl h1⟩,fun ⟨hj,hl⟩=>⟨hj,fun _=>hl,fun hc=>absurd hc h2⟩⟩
      . by_cases h2:v.val < q
        . refine⟨Set.Iio (mid ⟨v.val,h2⟩),isOpen_Iio,Set.ordConnected_Iio,?_⟩
          ext x;rw[b2,Set.mem_inter_iff,Set.mem_Iio];exact⟨fun ⟨hj,_,hr⟩=>⟨hj,hr h2⟩,fun ⟨hj,hr⟩=>⟨hj,fun hc=>absurd hc h1,fun _=>hr⟩⟩
        . refine⟨Set.univ,isOpen_univ,Set.ordConnected_univ,?_⟩
          ext x;rw[b2,Set.mem_inter_iff];exact⟨fun ⟨hj,_,_⟩=>⟨hj,trivial⟩,fun ⟨hj,_⟩=>⟨hj,fun hc=>absurd hc h1,fun hc=>absurd hc h2⟩⟩
    obtain⟨T,hTo,b5,b6⟩:=b4;have b7:IsOpen (I v):=by rw[b6];exact hJ_open.inter hTo
    have b8:Set.OrdConnected (I v):=by rw[b6];exact hJ_ord.inter b5
    have hne:(I v).Nonempty:=by
      by_cases hq0:q=0
      . obtain⟨x0,hx0⟩:=hJ_ne;exact⟨x0,hx0,fun h=>by omega,fun h=>by omega⟩
      . have b9:v.val*M < c:=by
          have h1:v.val*M<=q*M:=Nat.mul_le_mul_right M (by omega)
          have h2:q*M<=c-1:=Nat.div_mul_le_self (c-1) M
          have c0:0 < c:=by
            by_contra hc0;have:c=0:=by omega
            have:q=0:=by dsimp only[q];rw[this];simp
            exact hq0 this
          omega
        refine⟨xs ⟨v.val*M,b9⟩,hS_sub _ (orderEmbOfFin_mem S rfl _),?_,?_⟩
        . intro h1;have hmb:=(a4 ⟨v.val-1,by omega⟩).2
          have c1:(⟨(v.val-1+1)*M,a1 ⟨v.val-1,by omega⟩⟩:Fin c)=⟨v.val*M,b9⟩:=by apply Fin.ext;dsimp only;rw[Nat.sub_add_cancel h1]
          rwa[c1] at hmb
        . intro h2;have hmb:=(a4 ⟨v.val,h2⟩).1;have c2:(v.val+1)*M < c:=a1 ⟨v.val,h2⟩
          have a6:v.val*M<=(v.val+1)*M-1:=by
            have:v.val*M+M=(v.val+1)*M:=by ring
            omega
          have hle:xs ⟨v.val*M,b9⟩<=xs ⟨(v.val+1)*M-1,by omega⟩:=xs.monotone (by simp only[Fin.le_def];exact a6)
          linarith
    exact⟨b7,b8,⟨hne,b8.isPreconnected⟩,Set.inter_subset_left⟩
  have c3:Pairwise fun v1 v2=>Disjoint (I v1) (I v2):=by
    intro v1 v2 hne;rw[Set.disjoint_left];intro x h1 h2
    rcases lt_or_gt_of_ne (fun h=>hne (Fin.ext h)) with hlt | hgt
    . have hx1:=h1.2.2 (by omega)
      have hx2:=h2.2.1 (by omega)
      have hle:mid ⟨v1.val,by omega⟩<=mid ⟨v2.val-1,by omega⟩:=a5.monotone (by simp only[Fin.le_def];omega)
      linarith
    . have hx2:=h2.2.2 (by omega)
      have hx1:=h1.2.1 (by omega)
      have hle:mid ⟨v2.val,by omega⟩<=mid ⟨v1.val-1,by omega⟩:=a5.monotone (by simp only[Fin.le_def];omega)
      linarith
  have c4:(⋃ v,I v)=J \ (cuts:Set ℝ):=by
    ext x;simp only[Set.mem_iUnion,Set.mem_sdiff,Finset.mem_coe,cuts,mem_image,mem_univ,true_and,not_exists];constructor
    . rintro⟨v,hv⟩;refine⟨hv.1,fun u hu=>?_⟩
      by_cases hlt:u.val < v.val
      . have h1:=hv.2.1 (by omega)
        have hle:mid u<=mid ⟨v.val-1,by omega⟩:=a5.monotone (by simp only[Fin.le_def];omega)
        linarith
      . have h2:=hv.2.2 (by omega)
        have hle:mid ⟨v.val,by omega⟩<=mid u:=a5.monotone (by simp only[Fin.le_def];omega)
        linarith
    . rintro⟨hxJ,c5⟩;let cnt:=(Finset.univ.filter fun u:Fin q=>mid u < x).card;have c6:cnt<=q:=(card_filter_le _ _).trans (by rw[card_univ,Fintype.card_fin])
      refine⟨⟨cnt,Nat.lt_succ_of_le c6⟩,hxJ,fun h1=>?_,fun h2=>?_⟩
      . dsimp only at h1 ⊢;by_contra hge
        have c7:(Finset.univ.filter fun u:Fin q=>mid u < x)⊆(Finset.univ.filter fun u:Fin q=>u.val < cnt-1):=by
          intro u hu;have hlt:=(mem_filter.mp hu).2;refine mem_filter.mpr ⟨mem_univ u,?_⟩
          by_contra hu_ge;have hle:mid ⟨cnt-1,by omega⟩<=mid u:=a5.monotone (by simp only[Fin.le_def];omega)
          linarith
        have c8:=card_le_card c7
        have c9:(Finset.univ.filter fun u:Fin q=>u.val < cnt-1).card=cnt-1:=by
          have heq:(Finset.univ.filter fun u:Fin q=>u.val < cnt-1)=Finset.univ.image fun j:Fin (cnt-1)=>(⟨j.val,by omega⟩:Fin q):=by
            ext u;simp only[mem_filter,mem_univ,true_and,mem_image];constructor
            . intro hu;exact⟨⟨u.val,hu⟩,Fin.ext rfl⟩
            . rintro⟨j,rfl⟩;exact j.isLt
          rw[heq,card_image_of_injective _ (fun a b h=>Fin.ext (Fin.mk.inj h)),card_univ,Fintype.card_fin]
        omega
      . dsimp only at h2 ⊢;by_contra hge;have d0:mid ⟨cnt,h2⟩ < x:=lt_of_le_of_ne (not_lt.mp hge) (c5 ⟨cnt,h2⟩)
        have c7:(Finset.univ.image fun j:Fin (cnt+1)=>(⟨j.val,by omega⟩:Fin q))⊆(Finset.univ.filter fun u:Fin q=>mid u < x):=by
          intro u hu
          rcases mem_image.mp hu with ⟨j,_,rfl⟩
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          have hle:mid ⟨j.val,by omega⟩<=mid ⟨cnt,h2⟩:=a5.monotone (by simp only[Fin.le_def];omega)
          linarith
        have d1:=card_le_card c7;rw[card_image_of_injective _ (fun a b h=>Fin.ext (Fin.mk.inj h)),card_univ,Fintype.card_fin] at d1;omega
  have d2:∀ v,(S.filter (·∈I v)).card<=M:=by
    intro v
    have d3:∀ x∈S.filter (·∈I v),∃ i:Fin c,xs i=x/\i.val∈Finset.Ico (v.val*M) ((v.val+1)*M):=by
      intro x hx;have hxf:=mem_filter.mp hx;have b1:x∈Set.range xs:=by rw[a0];exact hxf.1
      obtain⟨i,hi⟩:=b1;refine⟨i,hi,mem_Ico.mpr ⟨?_,?_⟩⟩
      . by_cases h1:0 < v.val
        . have hlt:=hxf.2.2.1 h1;have hmb:=(a4 ⟨v.val-1,by omega⟩).1
          rw[<- hi] at hlt
          have c1:(v.val-1+1)*M-1 < i.val:=by have:=xs.lt_iff_lt.mp (hmb.trans hlt);simpa[Fin.lt_def] using this
          have heq:(v.val-1+1)*M=v.val*M:=by rw[Nat.sub_add_cancel h1]
          omega
        . have hv0:v.val=0:=by omega
          rw[hv0,zero_mul];exact Nat.zero_le _
      . by_cases h2:v.val < q
        . have hlt:=hxf.2.2.2 h2;have hmb:=(a4 ⟨v.val,h2⟩).2;rw[<- hi] at hlt;have:=xs.lt_iff_lt.mp (hlt.trans hmb);simpa[Fin.lt_def] using this
        . have d4:v.val=q:=by omega
          have d5:c<=(q+1)*M:=by
            have hlt:c-1 < q*M+M:=Nat.lt_div_mul_add (a:=c-1) (b:=M) (by omega:0 < M)
            have a7:(q+1)*M=q*M+M:=by ring
            omega
          have:=i.isLt;rw[d4];omega
    let d6:ℝ->ℕ:=fun x=>if h:x∈S.filter (·∈I v) then (d3 x h).choose.val else 0
    have d7:Set.MapsTo d6 (↑(S.filter (·∈I v))) (↑(Finset.Ico (v.val*M) ((v.val+1)*M))):=by intro x hx;have hx':x∈S.filter (·∈I v):=Finset.mem_coe.mp hx;simp only[d6,dif_pos hx',Finset.mem_coe];exact (d3 x hx').choose_spec.2
    have d8:Set.InjOn d6 (↑(S.filter (·∈I v))):=by intro x1 hx1_ x2 hx2_ heq;have d9:x1∈S.filter (·∈I v):=Finset.mem_coe.mp hx1_;have e0:x2∈S.filter (·∈I v):=Finset.mem_coe.mp hx2_;simp only[d6,dif_pos d9,dif_pos e0] at heq;have hi:(d3 x1 d9).choose=(d3 x2 e0).choose:=Fin.ext heq;rw[<- (d3 x1 d9).choose_spec.1,<- (d3 x2 e0).choose_spec.1,hi]
    calc (S.filter (·∈I v)).card
        <= (Finset.Ico (v.val*M) ((v.val+1)*M)).card:=card_le_card_of_injOn d6 d7 d8
      _=(v.val+1)*M-v.val*M:=Nat.card_Ico _ _
      _=M:=by
          have:(v.val+1)*M=v.val*M+M:=by ring
          omega
  exact⟨cuts,I,a8,a9,b0,b3,c3,c4,fun v=>by convert d2 v⟩
lemma D123 (alg:PlaneCurveAlgebra) {g:P2}
    (hg_gen:D91 g) (_hD:1<=g.totalDegree) (vd:VerticalDecomp g)
    (i:Fin vd.s) (y0:ℝ) (hy0:D62 g (vd.a i) y0=0)
    (hdy0:((D66 g).map (evR (vd.a i))).derivative.eval y0≠0) :
    let mL:Fin (vd.s+1):=⟨i.val,by omega⟩
    let mR:Fin (vd.s+1):=⟨i.val+1,by omega⟩
    ∃ (jL:Fin (vd.k mL)) (jR:Fin (vd.k mR)) (e d:ℝ) (φ : ℝ->ℝ),0 < e/\0 < d ∧ Set.Ioo (vd.a i-e) (vd.a i)⊆vd.strip mL ∧ Set.Ioo (vd.a i) (vd.a i+e)⊆vd.strip mR ∧ ContinuousOn φ (Set.Ioo (vd.a i-e) (vd.a i+e)) ∧ φ (vd.a i)=y0 ∧ (∀ x∈Set.Ioo (vd.a i-e) (vd.a i+e),φ x∈Set.Ioo (y0-d) (y0+d) ∧ ∀ y∈Set.Icc (y0-d) (y0+d),D62 g x y=0↔y=φ x) ∧
      (∀ x∈Set.Ioo (vd.a i-e) (vd.a i),φ x=vd.r mL jL x) ∧
      (∀ x∈Set.Ioo (vd.a i) (vd.a i+e),φ x=vd.r mR jR x) ∧
      vd.yR mL i.isLt jL=y0 ∧
      vd.yL mR (by simp[mR]) jR=y0 ∧
      (∀ j:Fin (vd.k mL),vd.yR mL i.isLt j=y0->j=jL) ∧
      (∀ j:Fin (vd.k mR),vd.yL mR (by simp[mR]) j=y0->j=jR):=by
  intro mL mR;obtain⟨_,_,_,_,a0⟩:=D103 alg hg_gen;have a1:((D66 g).map (evR (vd.a i))).rootMultiplicity y0=1:=D120 (a0 (vd.a i)).2.2 (by rw[D72];exact hy0) hdy0
  obtain⟨e0_,d,φ,a2,a3,_,hf0,a4,a5⟩:=D106 (D66 g) (vd.a i) y0 1 zero_lt_one (by rw[D72];exact hy0) hdy0
  have a6:∀ x∈Set.Ioo (vd.a i-e0_) (vd.a i+e0_),φ x∈Set.Ioo (y0-d) (y0+d) ∧ ∀ y∈Set.Icc (y0-d) (y0+d),D62 g x y=0↔y=φ x:=fun x hx=>by obtain⟨a7,hz,hu⟩:=a5 x hx;refine⟨a7,fun y hy=>⟨fun h0=>hu y hy (by rw[D72];exact h0),fun h=>by rw[h,<- D72];exact hz⟩⟩
  obtain⟨bL,a8,a9,_⟩:=vd.hstrip_right mL i.isLt;obtain⟨bR,b0,b1,_⟩:=vd.hstrip_left mR (by simp[mR])
  have b2:(⟨mL.val,i.isLt⟩:Fin vd.s)=i:=Fin.ext rfl;have b3:(⟨mR.val-1,by simp[mR]⟩:Fin vd.s)=i:=Fin.ext (by simp[mR])
  rw[b2] at a8 a9;rw[b3] at b0 b1;set b4:=min e0_ (min (vd.a i-bL) (bR-vd.a i));have b5:0 < b4:=lt_min a2 (lt_min (by linarith) (by linarith))
  have b6:b4<=vd.a i-bL:=(min_le_right _ _).trans (min_le_left _ _);have b7:b4<=bR-vd.a i:=(min_le_right _ _).trans (min_le_right _ _);have b8:b4<=e0_:=min_le_left _ _
  have b9:Set.Ioo (vd.a i-b4) (vd.a i)⊆vd.strip mL:=fun x hx =>
    a9 ⟨by linarith [hx.1],hx.2⟩
  have c0:Set.Ioo (vd.a i) (vd.a i+b4)⊆vd.strip mR:=fun x hx =>
    b1 ⟨hx.1,by linarith [hx.2]⟩
  have c1:Set.Ioo (vd.a i-b4) (vd.a i+b4)⊆Set.Ioo (vd.a i-e0_) (vd.a i+e0_):=fun x hx =>
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have c2:∃ jR:Fin (vd.k mR),vd.yL mR (by simp[mR]) jR=y0:=by
    let seq:ℕ->ℝ:=fun n=>vd.a i+b4/((n:ℝ)+2)
    have c3:∀ n:ℕ,seq n∈Set.Ioo (vd.a i) (vd.a i+b4):=fun n=>by
      have c4:(0:ℝ) < (n:ℝ)+2:=by positivity
      have h1:0 < b4/((n:ℝ)+2):=div_pos b5 c4;have c5:(0:ℝ)<=n:=Nat.cast_nonneg n
      have h2:b4/((n:ℝ)+2) < b4:=by rw[div_lt_iff₀ c4];nlinarith [c5,b5]
      exact⟨by dsimp only[seq];linarith,by dsimp only[seq];linarith⟩
    have c6:∀ n:ℕ,∃ j:Fin (vd.k mR),φ (seq n)=vd.r mR j (seq n):=fun n=>by
      have a7:=c3 n
      have c7:D62 g (seq n) (φ (seq n))=0:=by
        have hp:=a6 (seq n) (c1 ⟨by linarith [a7.1],a7.2⟩)
        exact (hp.2 (φ (seq n)) ⟨hp.1.1.le,hp.1.2.le⟩).mpr rfl
      exact (vd.hr_all mR (seq n) (c0 a7) (φ (seq n))).mp c7
    let idx:ℕ->Fin (vd.k mR):=fun n=>(c6 n).choose;have c8:∀ n:ℕ,φ (seq n)=vd.r mR (idx n) (seq n):=fun n=>(c6 n).choose_spec
    have c9:∃ jR:Fin (vd.k mR),∀ N:ℕ,∃ n ≥ N,idx n=jR:=by by_contra hnot;push Not at hnot;let d0:Fin (vd.k mR)->ℕ:=fun j=>(hnot j).choose;let N:=Finset.univ.sup d0;have hle:d0 (idx N)<=N:=Finset.le_sup (mem_univ (idx N));exact (hnot (idx N)).choose_spec N hle rfl
    obtain⟨jR,d1⟩:=c9;refine⟨jR,?_⟩
    by_contra hne;set η:=|vd.yL mR (by simp[mR]) jR-y0| / 2
    have d2:0 < η:=div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    have d3:ContinuousAt φ (vd.a i):=a4.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩)
    obtain⟨r1,d4,hr1⟩:=Metric.continuousAt_iff.mp d3 η d2;have d5:=vd.hyL_lim mR (by simp[mR]) jR
    have d6:Filter.Tendsto (vd.r mR jR) (nhdsWithin (vd.a i) (Set.Ioi (vd.a i)))
        (nhds (vd.yL mR (by simp[mR]) jR)):=by
      simpa[b3] using d5
    obtain⟨r2,d7,hr2⟩:=Metric.tendsto_nhdsWithin_nhds.mp d6 η d2;obtain⟨N,hN⟩:=exists_nat_gt (b4/min r1 r2);obtain⟨n,hnN,d8⟩:=d1 N;have d9:(0:ℝ) < (n:ℝ)+2:=by positivity
    have e0:b4/((n:ℝ)+2) < min r1 r2:=by
      have h1:(N:ℝ) < (n:ℝ)+2:=by
        have:(N:ℝ)<=(n:ℝ):=by exact_mod_cast hnN
        linarith
      have h2:b4/min r1 r2 < (n:ℝ)+2:=hN.trans h1;rw[div_lt_iff₀ d9];have:=(div_lt_iff₀ (lt_min d4 d7)).mp h2;linarith
    have e1:dist (seq n) (vd.a i)=b4/((n:ℝ)+2):=by rw[Real.dist_eq,show seq n-vd.a i=b4/((n:ℝ)+2) by dsimp only[seq];ring,abs_of_pos (div_pos b5 d9)]
    have h1 : |φ (seq n)-y0| < η:=by rw[<- hf0,<- Real.dist_eq];exact hr1 (e1.trans_lt (e0.trans_le (min_le_left _ _)))
    have h2 : |vd.r mR jR (seq n)-vd.yL mR (by simp[mR]) jR| < η:=by rw[<- Real.dist_eq];exact hr2 (c3 n).1 (e1.trans_lt (e0.trans_le (min_le_right _ _)))
    have hfn : φ (seq n)=vd.r mR jR (seq n):=by rw[<- d8];exact c8 n
    rw[<- hfn] at h2;have e2:=abs_sub_le (vd.yL mR (by simp[mR]) jR) (φ (seq n)) y0
    rw[abs_sub_comm (vd.yL mR (by simp[mR]) jR) (φ (seq n))] at e2
    dsimp only[η] at h1 h2;linarith
  obtain⟨jR,e3⟩:=c2
  have e4:∃ jL:Fin (vd.k mL),vd.yR mL i.isLt jL=y0:=by
    let seq:ℕ->ℝ:=fun n=>vd.a i-b4/((n:ℝ)+2)
    have c3:∀ n:ℕ,seq n∈Set.Ioo (vd.a i-b4) (vd.a i):=fun n=>by
      have c4:(0:ℝ) < (n:ℝ)+2:=by positivity
      have h1:0 < b4/((n:ℝ)+2):=div_pos b5 c4;have c5:(0:ℝ)<=n:=Nat.cast_nonneg n
      have h2:b4/((n:ℝ)+2) < b4:=by rw[div_lt_iff₀ c4];nlinarith [c5,b5]
      exact⟨by dsimp only[seq];linarith,by dsimp only[seq];linarith⟩
    have c6:∀ n:ℕ,∃ j:Fin (vd.k mL),φ (seq n)=vd.r mL j (seq n):=fun n=>by
      have a7:=c3 n
      have c7:D62 g (seq n) (φ (seq n))=0:=by
        have hp:=a6 (seq n) (c1 ⟨a7.1,by linarith [a7.2]⟩)
        exact (hp.2 (φ (seq n)) ⟨hp.1.1.le,hp.1.2.le⟩).mpr rfl
      exact (vd.hr_all mL (seq n) (b9 a7) (φ (seq n))).mp c7
    let idx:ℕ->Fin (vd.k mL):=fun n=>(c6 n).choose;have c8:∀ n:ℕ,φ (seq n)=vd.r mL (idx n) (seq n):=fun n=>(c6 n).choose_spec
    have c9:∃ jL:Fin (vd.k mL),∀ N:ℕ,∃ n ≥ N,idx n=jL:=by by_contra hnot;push Not at hnot;let d0:Fin (vd.k mL)->ℕ:=fun j=>(hnot j).choose;let N:=Finset.univ.sup d0;have hle:d0 (idx N)<=N:=Finset.le_sup (mem_univ (idx N));exact (hnot (idx N)).choose_spec N hle rfl
    obtain⟨jL,e5⟩:=c9;refine⟨jL,?_⟩
    by_contra hne;set η:=|vd.yR mL i.isLt jL-y0| / 2;have d2:0 < η:=div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    have d3:ContinuousAt φ (vd.a i):=a4.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩)
    obtain⟨r1,d4,hr1⟩:=Metric.continuousAt_iff.mp d3 η d2
    have e6:Filter.Tendsto (vd.r mL jL) (nhdsWithin (vd.a i) (Set.Iio (vd.a i)))
        (nhds (vd.yR mL i.isLt jL)):=vd.hyR_lim mL i.isLt jL
    obtain⟨r2,d7,hr2⟩:=Metric.tendsto_nhdsWithin_nhds.mp e6 η d2;obtain⟨N,hN⟩:=exists_nat_gt (b4/min r1 r2);obtain⟨n,hnN,d8⟩:=e5 N;have d9:(0:ℝ) < (n:ℝ)+2:=by positivity
    have e0:b4/((n:ℝ)+2) < min r1 r2:=by
      have h1:(N:ℝ) < (n:ℝ)+2:=by
        have:(N:ℝ)<=(n:ℝ):=by exact_mod_cast hnN
        linarith
      have h2:b4/min r1 r2 < (n:ℝ)+2:=hN.trans h1;rw[div_lt_iff₀ d9];have:=(div_lt_iff₀ (lt_min d4 d7)).mp h2;linarith
    have e1:dist (seq n) (vd.a i)=b4/((n:ℝ)+2):=by rw[Real.dist_eq,show seq n-vd.a i=-(b4/((n:ℝ)+2)) by dsimp only[seq];ring,abs_neg,abs_of_pos (div_pos b5 d9)]
    have h1 : |φ (seq n)-y0| < η:=by rw[<- hf0,<- Real.dist_eq];exact hr1 (e1.trans_lt (e0.trans_le (min_le_left _ _)))
    have h2 : |vd.r mL jL (seq n)-vd.yR mL i.isLt jL| < η:=by rw[<- Real.dist_eq];exact hr2 (c3 n).2 (e1.trans_lt (e0.trans_le (min_le_right _ _)))
    have hfn : φ (seq n)=vd.r mL jL (seq n):=by rw[<- d8];exact c8 n
    rw[<- hfn] at h2;have e2:=abs_sub_le (vd.yR mL i.isLt jL) (φ (seq n)) y0;rw[abs_sub_comm (vd.yR mL i.isLt jL) (φ (seq n))] at e2;dsimp only[η] at h1 h2;linarith
  obtain⟨jL,e7⟩:=e4
  have e8:∀ j:Fin (vd.k mL),vd.yR mL i.isLt j=y0->j=jL:=by
    intro j hj;have e9:=vd.hyR_card mL i.isLt y0;rw[b2,a1] at e9;by_contra hne
    have f0:({j,jL}:Finset (Fin (vd.k mL)))⊆Finset.univ.filter fun j'=>vd.yR mL i.isLt j'=y0:=by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      . exact mem_filter.mpr ⟨mem_univ _,hj⟩
      . rw[mem_singleton.mp hx'];exact mem_filter.mpr ⟨mem_univ _,e7⟩
    have h2:=card_le_card f0;rw[card_pair hne] at h2;omega
  have f1:∀ j:Fin (vd.k mR),vd.yL mR (by simp[mR]) j=y0->j=jR:=by
    intro j hj;have e9:=vd.hyL_card mR (by simp[mR]) y0
    rw[b3,a1] at e9;by_contra hne
    have f0:({j,jR}:Finset (Fin (vd.k mR)))⊆Finset.univ.filter fun j'=>vd.yL mR (by simp[mR]) j'=y0:=by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      . exact mem_filter.mpr ⟨mem_univ _,hj⟩
      . rw[mem_singleton.mp hx'];exact mem_filter.mpr ⟨mem_univ _,e3⟩
    have h2:=card_le_card f0;rw[card_pair hne] at h2;omega
  have f2:Filter.Tendsto (vd.r mL jL) (nhdsWithin (vd.a i) (Set.Iio (vd.a i))) (nhds y0):=by rw[<- e7];exact vd.hyR_lim mL i.isLt jL
  have d6:Filter.Tendsto (vd.r mR jR) (nhdsWithin (vd.a i) (Set.Ioi (vd.a i))) (nhds y0):=by rw[<- e3];simpa[b3] using vd.hyL_lim mR (by simp[mR]) jR
  obtain⟨rL,f3,hrL⟩:=Metric.tendsto_nhdsWithin_nhds.mp f2 d a3;obtain⟨rR,f4,hrR⟩:=Metric.tendsto_nhdsWithin_nhds.mp d6 d a3;set e:=min b4 (min rL rR);have f5:0 < e:=lt_min b5 (lt_min f3 f4);have f6:e<=b4:=min_le_left _ _
  have f7:Set.Ioo (vd.a i-e) (vd.a i+e)⊆Set.Ioo (vd.a i-b4) (vd.a i+b4):=fun x hx =>
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  refine⟨jL,jR,e,d,φ,f5,a3,(fun x hx=>b9 ⟨by linarith [hx.1],hx.2⟩),(fun x hx=>c0 ⟨hx.1,by linarith [hx.2]⟩),a4.mono (f7.trans c1),hf0,(fun x hx=>a6 x (c1 (f7 hx))),?_,?_,e7,e3,e8,f1⟩
  . intro x hx
    have e1:dist x (vd.a i) < rL:=by rw[Real.dist_eq,abs_lt];have:e<=rL:=(min_le_right _ _).trans (min_le_left _ _);constructor <;> linarith [hx.1,hx.2]
    have f8:vd.r mL jL x∈Set.Icc (y0-d) (y0+d):=by have hlt:=hrL hx.2 e1;rw[Real.dist_eq,abs_lt] at hlt;exact⟨by linarith,by linarith⟩
    have c7:D62 g x (vd.r mL jL x)=0:=(vd.hr_all mL x (b9 ⟨by linarith [hx.1],hx.2⟩) _).mpr ⟨jL,rfl⟩
    exact ((a6 x (c1 (f7 ⟨hx.1,by linarith [hx.2]⟩))).2 _ f8 |>.mp c7).symm
  . intro x hx
    have e1:dist x (vd.a i) < rR:=by rw[Real.dist_eq,abs_lt];have:e<=rR:=(min_le_right _ _).trans (min_le_right _ _);constructor <;> linarith [hx.1,hx.2]
    have f8:vd.r mR jR x∈Set.Icc (y0-d) (y0+d):=by have hlt:=hrR hx.1 e1;rw[Real.dist_eq,abs_lt] at hlt;exact⟨by linarith,by linarith⟩
    have c7:D62 g x (vd.r mR jR x)=0:=(vd.hr_all mR x (c0 ⟨hx.1,by linarith [hx.2]⟩) _).mpr ⟨jR,rfl⟩
    exact ((a6 x (c1 (f7 ⟨by linarith [hx.1],hx.2⟩))).2 _ f8 |>.mp c7).symm
lemma D124 (alg:PlaneCurveAlgebra) {g:P2}
    (hg_gen:D91 g) (hD:1<=g.totalDegree) (vd:VerticalDecomp g)
    (i:Fin vd.s) (y0:ℝ) (hy0:D62 g (vd.a i) y0=0)
    (hdy0:((D66 g).map (evR (vd.a i))).derivative.eval y0≠0) :
    ∃ jR:Fin (vd.k ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩),vd.yL ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ (by simp) jR=y0 ∧
      ∀ j,vd.yL ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ (by simp) j=y0->j=jR:=by
  obtain⟨_,jR,_,_,_,_,_,_,_,_,_,_,_,_,_,hyR,_,hjR⟩:=D123 alg hg_gen hD vd i y0 hy0 hdy0;exact⟨jR,hyR,hjR⟩
lemma D125 (alg:PlaneCurveAlgebra) {g:P2}
    (hg_gen:D91 g) (hD:1<=g.totalDegree) (vd:VerticalDecomp g)
    (i:Fin vd.s) (y0:ℝ) (hy0:D62 g (vd.a i) y0=0)
    (hdy0:((D66 g).map (evR (vd.a i))).derivative.eval y0≠0) :
    ∃ jL:Fin (vd.k ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩),vd.yR ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ i.isLt jL=y0 ∧
      ∀ j,vd.yR ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ i.isLt j=y0->j=jL:=by
  obtain⟨jL,_,_,_,_,_,_,_,_,_,_,_,_,_,hyL,_,hjL,_⟩:=D123 alg hg_gen hD vd i y0 hy0 hdy0;exact⟨jL,hyL,hjL⟩
set_option maxHeartbeats 1200000 in
theorem D126 (alg:PlaneCurveAlgebra)
    {g:P2} (hg_sf:Squarefree g) (hg_gen:D91 g) (hD:1<=g.totalDegree)
    (A:Finset (R2)) (r:ℕ) (hr:1<=r) :
    ∃ (B X:Finset (R2)) (K:ℕ) (γ : Fin K->Set (R2)),B.card<=g.totalDegree^2 ∧ X.card<=r^2 ∧ Disjoint A X ∧ K<=2*g.totalDegree^2+r^2 ∧ (Pairwise fun i j=>Disjoint (γ i) (γ j)) ∧ (⋃ k,γ k)={p:R2 | D62 g p.1 p.2=0} \ ((B:Set (R2))∪(X:Set (R2))) ∧ (∀ k,∃ O:Set (R2),IsOpen O ∧ γ k=O∩({p:R2 | D62 g p.1 p.2=0} \ ((B:Set (R2))∪(X:Set (R2))))) ∧
      (∀ k,∃ (I:Set ℝ) (φ : ℝ->R2),Set.OrdConnected I/\ContinuousOn φ I/\Set.InjOn φ I/\φ '' I=γ k) ∧
      (∀ k,(A.filter (·∈γ k)).card<=A.card/r^2+1) ∧
      (∀ h:P2,h≠0 → ∃ Z:Finset (R2),Z.card<=g.totalDegree*h.totalDegree ∧ ∀ k,(∀ p∈γ k,D62 h p.1 p.2=0) ∨
               (∀ p∈γ k,D62 h p.1 p.2=0->p∈Z)):=by
  classical
  have a0:g≠0:=hg_sf.ne_zero;set D:=g.totalDegree;set G:=D66 g;obtain⟨_,_,_,_,a3⟩:=D103 alg hg_gen;obtain⟨vd⟩:=D114 alg hg_sf hg_gen hD
  let B:Finset (R2):=(Finset.univ:Finset (Fin vd.s)).biUnion fun i =>
      (((G.map (evR (vd.a i))).roots.toFinset).filter fun y =>
        (G.map (evR (vd.a i))).derivative.eval y=0).image fun y=>(vd.a i,y)
  have a4:∀ p:R2,p∈B↔D62 g p.1 p.2=0/\(G.map (evR p.1)).derivative.eval p.2=0:=by
    intro p;simp only[B,mem_biUnion,mem_univ,true_and,mem_image,mem_filter,Multiset.mem_toFinset];constructor
    . rintro⟨i,y,⟨a5,hdy⟩,rfl⟩
      have hy0:D62 g (vd.a i) y=0:=by rw[<- D72];exact (mem_roots (a3 _).2.2).mp a5
      exact⟨hy0,hdy⟩
    . rintro⟨hp0,a6⟩
      have a7:p.1∈Set.range vd.a:=by by_contra hnot;exact vd.hsimple_outside p.1 hnot p.2 hp0 a6
      obtain⟨i,hi⟩:=a7;refine⟨i,p.2,⟨(mem_roots (a3 _).2.2).mpr (IsRoot.def.mpr (by rw[D72,hi];exact hp0)),hi.symm ▸ a6⟩,Prod.ext hi rfl⟩
  have a8:B.card<=D^2:=by
    have h1:B.card<=∑ i:Fin vd.s,∑ y∈(G.map (evR (vd.a i))).roots.toFinset,((G.map (evR (vd.a i))).rootMultiplicity y-1):=by
      calc B.card
          <= ∑ i:Fin vd.s,((((G.map (evR (vd.a i))).roots.toFinset).filter fun y =>
                (G.map (evR (vd.a i))).derivative.eval y=0).image
                fun y=>(vd.a i,y)).card:=card_biUnion_le
        _<=∑ i:Fin vd.s,(((G.map (evR (vd.a i))).roots.toFinset).filter fun y =>
                (G.map (evR (vd.a i))).derivative.eval y=0).card :=
            sum_le_sum fun i _=>card_image_le
        _<=∑ i:Fin vd.s,∑ y∈(G.map (evR (vd.a i))).roots.toFinset,((G.map (evR (vd.a i))).rootMultiplicity y-1):=sum_le_sum fun i _=>by
              rw[Finset.card_eq_sum_ones];refine (sum_le_sum fun y hy=>?_).trans (Finset.sum_le_sum_of_subset (filter_subset _ _))
              have hyf:=mem_filter.mp hy;have hy0:=(mem_roots (a3 (vd.a i)).2.2).mp (Multiset.mem_toFinset.mp hyf.1);have h2:2<=(G.map (evR (vd.a i))).rootMultiplicity y:=D121 (a3 (vd.a i)).2.2 hy0 hyf.2;omega
    have h2:D*(D-1)<=D^2:=by rw[sq];exact Nat.mul_le_mul_left D (Nat.sub_le D 1)
    exact h1.trans (vd.hsum_mult.trans h2)
  let Arc:=Σ m:Fin (vd.s+1),Fin (vd.k m)
  let a9:Arc->Option Arc:=fun e =>
    if hm:e.1.val < vd.s then
      if hdy:(G.map (evR (vd.a ⟨e.1.val,hm⟩))).derivative.eval (vd.yR e.1 hm e.2)≠0 then
        some ⟨⟨e.1.val+1,Nat.succ_lt_succ hm⟩,(D124 alg hg_gen hD vd ⟨e.1.val,hm⟩ (vd.yR e.1 hm e.2) (vd.hyR_zero e.1 hm e.2) hdy).choose⟩
      else none
    else none
  have b0:∀ (e e':Arc),a9 e=some e' →
      ∃ (hm:e.1.val < vd.s) (hpos:0 < e'.1.val),(G.map (evR (vd.a ⟨e.1.val,hm⟩))).derivative.eval (vd.yR e.1 hm e.2)≠0 ∧ e'.1=⟨e.1.val+1,Nat.succ_lt_succ hm⟩ ∧ (vd.a ⟨e.1.val,hm⟩,vd.yR e.1 hm e.2) ∉ B ∧
        vd.yL e'.1 hpos e'.2=vd.yR e.1 hm e.2:=by
    intro e e' he;dsimp only[a9] at he;split_ifs at he with hm hdy
    . injection he with heq
      have hm1:e'.1=⟨e.1.val+1,Nat.succ_lt_succ hm⟩:=by rw[<- heq]
      have hpos:0 < e'.1.val:=by rw[hm1];simp
      refine⟨hm,hpos,hdy,hm1,fun hB=>hdy ((a4 _).mp hB).2,?_⟩
      cases heq
      exact (D124 alg hg_gen hD vd ⟨e.1.val,hm⟩ (vd.yR e.1 hm e.2) (vd.hyR_zero e.1 hm e.2) hdy).choose_spec.1
  have b3:∀ e e':Arc,a9 e=some e'->e'.1.val=e.1.val+1:=fun e e' he=>by obtain⟨_,_,_,hm1,_,_⟩:=b0 e e' he;rw[hm1]
  have b4:∀ e1_ e2_ e':Arc,a9 e1_=some e'->a9 e2_=some e'->e1_=e2_:=by
    intro e1_ e2_ e' h1 h2;obtain⟨hm1,_,b5,he1,_,hy1⟩:=b0 e1_ e' h1;obtain⟨hm2,_,_,he2,_,hy2⟩:=b0 e2_ e' h2;have b6:e1_.1=e2_.1:=Fin.ext (by have:=congrArg Fin.val (he1.symm.trans he2);dsimp at this;omega)
    cases e1_ with | mk m1_ j₁ =>
    cases e2_ with | mk m2_ j₂ =>
    dsimp only at b6;subst b6;have b7:vd.yR m1_ hm1 j₂=vd.yR m1_ hm1 j₁:=hy2.symm.trans hy1;obtain⟨jL,_,b8⟩:=D125 alg hg_gen hD vd ⟨m1_.val,hm1⟩ (vd.yR m1_ hm1 j₁) (vd.hyR_zero m1_ hm1 j₁) b5;have b9:j₁=jL:=b8 j₁ rfl;have c0:j₂=jL:=b8 j₂ b7;rw[b9,c0]
  have c1:∀ (i:Fin vd.s) (y0:ℝ),D62 g (vd.a i) y0=0 →
      (G.map (evR (vd.a i))).derivative.eval y0≠0 →
      ∃ (jL:Fin (vd.k ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩)) (jR:Fin (vd.k ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩)),vd.yR ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ i.isLt jL=y0 ∧ vd.yL ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ (by simp) jR=y0 ∧ a9 ⟨⟨i.val,Nat.lt_succ_of_lt i.isLt⟩,jL⟩=some ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,jR⟩ ∧
        (∀ j:Fin (vd.k ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩),vd.yR ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ i.isLt j=y0->j=jL) ∧
        (∀ j:Fin (vd.k ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩),vd.yL ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ (by simp) j=y0->j=jR):=by
    intro i y0 hy0 c2;obtain⟨jL,c3,c4⟩:=D125 alg hg_gen hD vd i y0 hy0 c2;obtain⟨jR,c5,c6⟩:=D124 alg hg_gen hD vd i y0 hy0 c2;refine⟨jL,jR,c3,c5,?_,c4,c6⟩
    dsimp only[a9];rw[dif_pos i.isLt]
    have c7:(G.map (evR (vd.a ⟨i.val,i.isLt⟩))).derivative.eval
        (vd.yR ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ i.isLt jL)≠0:=by rw[c3];exact c2
    rw[dif_pos c7];refine congrArg some (congrArg (Sigma.mk (⟨i.val+1,Nat.succ_lt_succ i.isLt⟩:Fin (vd.s+1))) ?_)
    have c8:=(D124 alg hg_gen hD vd ⟨i.val,i.isLt⟩ (vd.yR ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ i.isLt jL) (vd.hyR_zero ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ i.isLt jL) c7).choose_spec.1;exact c6 _ (c8.trans c3)
  let c9:Finset Arc:=Finset.univ.filter fun e=>∀ e0_:Arc,a9 e0_≠some e
  have d0:c9.card<=2*D^2:=by
    let S0:=c9.filter fun e=>e.1.val=0;let d1:=c9.filter fun e=>0 < e.1.val
    have d2:c9.card<=S0.card+d1.card:=by
      have d3:c9⊆S0∪d1:=fun e he=>by
        rw[mem_union]
        by_cases h0:e.1.val=0
        . left;exact mem_filter.mpr ⟨he,h0⟩
        . right;exact mem_filter.mpr ⟨he,by omega⟩
      exact (card_le_card d3).trans (card_union_le _ _)
    have d4:S0.card<=D:=by
      have d3:S0⊆(Finset.univ:Finset (Fin (vd.k ⟨0,Nat.zero_lt_succ vd.s⟩))).image fun j =>
          (⟨⟨0,Nat.zero_lt_succ vd.s⟩,j⟩:Arc):=by
        intro ⟨m,j⟩ hm;have h0:m.val=0:=(mem_filter.mp hm).2;have hm0:m=⟨0,Nat.zero_lt_succ vd.s⟩:=Fin.ext h0;subst hm0;exact mem_image.mpr ⟨j,mem_univ j,rfl⟩
      calc S0.card<=((Finset.univ:Finset (Fin (vd.k ⟨0,Nat.zero_lt_succ vd.s⟩))).image _).card:=card_le_card d3
        _<=(Finset.univ:Finset (Fin (vd.k ⟨0,Nat.zero_lt_succ vd.s⟩))).card:=card_image_le
        _=vd.k ⟨0,Nat.zero_lt_succ vd.s⟩:=by rw[card_univ,Fintype.card_fin]
        _<=D:=vd.hk_le _
    have d5:d1.card<=2*D*(D-1):=by
      let d6:=(Finset.univ:Finset (Fin vd.s)).biUnion fun i =>
        (((G.map (evR (vd.a i))).roots.toFinset).filter fun y =>
          (G.map (evR (vd.a i))).derivative.eval y=0).biUnion fun y =>
            ((Finset.univ:Finset (Fin (vd.k ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩))).filter fun j =>
              vd.yL ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ (by simp) j=y).image fun j =>
                (⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,j⟩:Arc)
      have d3:d1⊆d6:=by
        intro ⟨m,j⟩ d7;have hf:=mem_filter.mp d7;have d8:=(mem_filter.mp hf.1).2;have d9:0 < m.val:=hf.2;have e0:m.val-1 < vd.s:=by omega
        obtain⟨i,hi_eq⟩:∃ i:Fin vd.s,i.val=m.val-1:=⟨⟨m.val-1,e0⟩,rfl⟩;have e1:m=⟨i.val+1,Nat.succ_lt_succ i.isLt⟩:=Fin.ext (by dsimp only;omega)
        subst e1;set y0:=vd.yL ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ (by simp) j
        have hy0:D62 g (vd.a i) y0=0:=by
          have:=vd.hyL_zero ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ (by simp) j
          have e2:(⟨(⟨i.val+1,Nat.succ_lt_succ i.isLt⟩:Fin (vd.s+1)).val-1,by simp⟩:Fin vd.s)=i:=Fin.ext (by simp)
          simpa[e2] using this
        have c2:(G.map (evR (vd.a i))).derivative.eval y0=0:=by by_contra hne;obtain⟨jL,jR,_,_,e3,_,c6⟩:=c1 i y0 hy0 hne;have hjj:j=jR:=c6 j rfl;exact d8 ⟨⟨i.val,by omega⟩,jL⟩ (by rw[hjj];exact e3)
        refine mem_biUnion.mpr ⟨i,mem_univ i,mem_biUnion.mpr ⟨y0,?_,?_⟩⟩
        . exact mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots (a3 _).2.2).mpr (IsRoot.def.mpr (by rw[D72];exact hy0))),c2⟩
        . exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ j,rfl⟩,rfl⟩
      have e4:d6.card<=2*∑ i:Fin vd.s,∑ y∈(G.map (evR (vd.a i))).roots.toFinset,((G.map (evR (vd.a i))).rootMultiplicity y-1):=by
        calc d6.card
            <= ∑ i:Fin vd.s,((((G.map (evR (vd.a i))).roots.toFinset).filter fun y =>
                  (G.map (evR (vd.a i))).derivative.eval y=0).biUnion fun y =>
                    ((Finset.univ:Finset (Fin (vd.k ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩))).filter fun j =>
                      vd.yL ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ (by simp) j=y).image fun j =>
                        (⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,j⟩:Arc)).card:=card_biUnion_le
          _<=∑ i:Fin vd.s,∑ y∈((G.map (evR (vd.a i))).roots.toFinset).filter (fun y =>
                  (G.map (evR (vd.a i))).derivative.eval y=0),
                  (((Finset.univ:Finset (Fin (vd.k ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩))).filter fun j =>
                    vd.yL ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ (by simp) j=y).image fun j =>
                      (⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,j⟩:Arc)).card :=
              sum_le_sum fun i _=>card_biUnion_le
          _<=∑ i:Fin vd.s,∑ y∈((G.map (evR (vd.a i))).roots.toFinset).filter (fun y =>
                  (G.map (evR (vd.a i))).derivative.eval y=0),
                  2*((G.map (evR (vd.a i))).rootMultiplicity y-1) :=
              sum_le_sum fun i _=>sum_le_sum fun y hy=>by
                have hyf:=mem_filter.mp hy;have e5:=vd.hyL_card ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ (by simp) y
                have e2:(⟨(⟨i.val+1,Nat.succ_lt_succ i.isLt⟩:Fin (vd.s+1)).val-1,by simp⟩:Fin vd.s)=i:=Fin.ext (by simp)
                rw[e2] at e5;have hy0:=(mem_roots (a3 (vd.a i)).2.2).mp (Multiset.mem_toFinset.mp hyf.1);have e6:2<=(G.map (evR (vd.a i))).rootMultiplicity y:=D121 (a3 (vd.a i)).2.2 hy0 hyf.2
                have e7:(Finset.univ.filter fun j:Fin (vd.k ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩) =>
                    vd.yL ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ (by simp) j=y).card ≤
                    (G.map (evR (vd.a i))).rootMultiplicity y:=e5
                exact card_image_le.trans (e7.trans (by omega))
          _<=∑ i:Fin vd.s,∑ y∈(G.map (evR (vd.a i))).roots.toFinset,2*((G.map (evR (vd.a i))).rootMultiplicity y-1):=sum_le_sum fun i _=>Finset.sum_le_sum_of_subset (filter_subset _ _)
          _=2*∑ i:Fin vd.s,∑ y∈(G.map (evR (vd.a i))).roots.toFinset,((G.map (evR (vd.a i))).rootMultiplicity y-1):=by simp_rw[<- mul_sum]
      calc d1.card<=d6.card:=card_le_card d3
        _<=2*(D*(D-1)):=e4.trans (Nat.mul_le_mul_left 2 vd.hsum_mult)
        _=2*D*(D-1):=by ring
    have e8:D+2*D*(D-1)<=2*D^2:=by
      have:2*D*(D-1)+2*D=2*D^2:=by
        have h1:D-1+1=D:=Nat.sub_add_cancel hD
        calc 2*D*(D-1)+2*D=2*D*(D-1+1):=by ring
          _=2*D*D:=by rw[h1]
          _=2*D^2:=by ring
      omega
    omega
  let e9:Arc->ℕ->Option Arc:=fun e0_ t=>Nat.rec (some e0_) (fun _ acc=>acc.bind a9) t
  have f0:∀ e0_ t e,e9 e0_ t=some e->e.1.val=e0_.1.val+t:=by
    intro e0_ t
    induction t with
    | zero=>intro e h;injection h with he;rw[<- he];simp
    | succ t ih =>
      intro e h;change (e9 e0_ t).bind a9=some e at h
      cases hprev:e9 e0_ t with
      | none=>rw[hprev] at h;simp at h
      | some ep =>
        rw[hprev] at h;simp only[Option.bind_some] at h;have h1:=ih ep hprev;have h2:=b3 ep e h;omega
  have f1:∀ e0_:Arc,∃ t:ℕ,e9 e0_ (t+1)=none:=fun e0_=>by
    refine⟨vd.s+1,?_⟩
    cases h:e9 e0_ (vd.s+2) with
    | none=>rfl
    | some e =>
      have:=f0 e0_ (vd.s+2) e h;have:=e.1.isLt;omega
  let len:Arc->ℕ:=fun e0_=>Nat.find (f1 e0_);have f2:∀ e0_,e9 e0_ (len e0_+1)=none:=fun e0_=>Nat.find_spec (f1 e0_)
  have f3:∀ e0_ t,t<=len e0_->(e9 e0_ t).isSome:=by
    intro e0_ t ht
    cases t with
    | zero=>rfl
    | succ t =>
      have f4:t < len e0_:=by omega
      have hne:e9 e0_ (t+1)≠none:=Nat.find_min (f1 e0_) f4
      cases h:e9 e0_ (t+1) with
      | none=>exact absurd h hne
      | some _=>rfl
  let chainArc (e0_:Arc) (t:ℕ) (ht:t<=len e0_):Arc:=(e9 e0_ t).get (f3 e0_ t ht)
  have f5:∀ e0_ t (ht:t<=len e0_),e9 e0_ t=some (chainArc e0_ t ht):=fun e0_ t ht =>
    (Option.some_get (f3 e0_ t ht)).symm
  have f6:∀ e0_ t (ht:t<=len e0_),(chainArc e0_ t ht).1.val=e0_.1.val+t:=fun e0_ t ht =>
    f0 e0_ t _ (f5 e0_ t ht)
  have f7:∀ e0_,e0_.1.val+len e0_<=vd.s:=fun e0_=>by have h1:=f6 e0_ (len e0_) le_rfl;have h2:=(chainArc e0_ (len e0_) le_rfl).1.isLt;omega
  have f8:∀ e0_ t (ht:t < len e0_),a9 (chainArc e0_ t (le_of_lt ht))=some (chainArc e0_ (t+1) (by omega)):=by
    intro e0_ t ht;have h1:e9 e0_ (t+1)=(e9 e0_ t).bind a9:=rfl;rw[f5 e0_ t (le_of_lt ht),f5 e0_ (t+1) (by omega)] at h1
    simpa using h1.symm
  have f9:∀ e:Arc,∃ e0_∈c9,∃ (t:ℕ) (ht:t<=len e0_),chainArc e0_ t ht=e:=by
    suffices H:∀ m:ℕ,∀ e:Arc,e.1.val=m->∃ e0_∈c9,∃ (t:ℕ) (ht:t<=len e0_),chainArc e0_ t ht=e from
      fun e=>H e.1.val e rfl
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro e hm
      by_cases hS:e∈c9
      . exact⟨e,hS,0,Nat.zero_le _,by simp[chainArc,e9]⟩
      . have g0:∃ ep:Arc,a9 ep=some e:=by
          simp only[c9,mem_filter,mem_univ,true_and,not_forall,not_not] at hS;exact hS
        obtain⟨ep,hep⟩:=g0;have hpm:ep.1.val < m:=by have:=b3 ep e hep;omega
        obtain⟨e0_,g1,t,g2,hce⟩:=ih ep.1.val hpm ep rfl
        have g3:e9 e0_ (t+1)=some e:=by change (e9 e0_ t).bind a9=some e;rw[f5 e0_ t g2,hce];exact hep
        have g4:t+1<=len e0_:=by
          by_contra hgt
          have g5:e9 e0_ (t+1)=none:=by
            have hle:len e0_+1<=t+1:=by omega
            have g6:∀ d:ℕ,e9 e0_ (len e0_+1+d)=none:=fun d=>by
              induction d with
              | zero=>exact f2 e0_
              | succ d ihd=>change (e9 e0_ (len e0_+1+d)).bind a9=none;rw[ihd];rfl
            have heq:t+1=len e0_+1+(t-len e0_):=by omega
            rw[heq];exact g6 _
          rw[g5] at g3;simp at g3
        refine⟨e0_,g1,t+1,g4,?_⟩
        have h2:=f5 e0_ (t+1) g4;rw[g3] at h2;injection h2 with h3;exact h3.symm
  have g7:∀ e1_∈c9,∀ e2_∈c9,∀ t1 t2 (h1:t1<=len e1_) (h2:t2<=len e2_),chainArc e1_ t1 h1=chainArc e2_ t2 h2->e1_=e2_:=by
    intro e1_ he1_ e2_ he2_ t1 t2
    suffices H:∀ k:ℕ,∀ t1 t2 (h1:t1<=len e1_) (h2:t2<=len e2_),t1+t2=k->chainArc e1_ t1 h1=chainArc e2_ t2 h2->e1_=e2_ from
      fun h1 h2 h=>H (t1+t2) t1 t2 h1 h2 rfl h
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t1 t2 h1 h2 hk heq
      cases t1 with
      | zero =>
        cases t2 with
        | zero=>simpa[chainArc,e9] using heq
        | succ t2 =>
          have g8:a9 (chainArc e2_ t2 (by omega))=some e1_:=by
            have:=f8 e2_ t2 (by omega)
            rw[<- heq] at this;simpa[chainArc,e9] using this
          exact absurd g8 ((mem_filter.mp he1_).2 _)
      | succ t1 =>
        cases t2 with
        | zero =>
          have g9:a9 (chainArc e1_ t1 (by omega))=some e2_:=by
            have:=f8 e1_ t1 (by omega)
            rw[heq] at this;simpa[chainArc,e9] using this
          exact absurd g9 ((mem_filter.mp he2_).2 _)
        | succ t2 =>
          have hn1:=f8 e1_ t1 (by omega)
          have hn2:=f8 e2_ t2 (by omega)
          rw[<- heq] at hn2;have hprev:=b4 _ _ _ hn1 hn2;exact ih (t1+t2) (by omega) t1 t2 (by omega) (by omega) rfl hprev
  let J:Arc->Set ℝ:=fun e0_ =>
    {x:ℝ | (∀ h:0 < e0_.1.val,vd.a ⟨e0_.1.val-1,by omega⟩ < x) ∧ (∀ h:e0_.1.val+len e0_ < vd.s,x < vd.a ⟨e0_.1.val+len e0_,h⟩)}
  have h4:∀ e0_:Arc,IsOpen (J e0_)/\Set.OrdConnected (J e0_)/\(J e0_).Nonempty:=by
    intro e0_
    have h5:vd.strip e0_.1⊆J e0_:=fun x hx=>by
      have h6:=(vd.hstrip_iff e0_.1 x).mp hx;refine⟨h6.1,fun h2=>?_⟩
      have h1:x < vd.a ⟨e0_.1.val,by omega⟩:=h6.2 (by omega)
      have hle:vd.a ⟨e0_.1.val,by omega⟩<=vd.a ⟨e0_.1.val+len e0_,h2⟩:=vd.a.monotone (by simp only[Fin.le_def];omega)
      linarith
    have hne:(J e0_).Nonempty:=(vd.hstrip_conn e0_.1).nonempty.mono h5
    by_cases h1:0 < e0_.1.val
    . by_cases h2:e0_.1.val+len e0_ < vd.s
      . have heq:J e0_=Set.Ioo (vd.a ⟨e0_.1.val-1,by omega⟩) (vd.a ⟨e0_.1.val+len e0_,h2⟩):=by
          ext x;exact⟨fun h=>⟨h.1 h1,h.2 h2⟩,fun h=>⟨fun _=>h.1,fun _=>h.2⟩⟩
        rw[heq];exact⟨isOpen_Ioo,Set.ordConnected_Ioo,by rw[<- heq];exact hne⟩
      . have heq:J e0_=Set.Ioi (vd.a ⟨e0_.1.val-1,by omega⟩):=by
          ext x;exact⟨fun h=>h.1 h1,fun h=>⟨fun _=>h,fun hc=>absurd hc h2⟩⟩
        rw[heq];exact⟨isOpen_Ioi,Set.ordConnected_Ioi,by rw[<- heq];exact hne⟩
    . by_cases h2:e0_.1.val+len e0_ < vd.s
      . have heq:J e0_=Set.Iio (vd.a ⟨e0_.1.val+len e0_,h2⟩):=by
          ext x;exact⟨fun h=>h.2 h2,fun h=>⟨fun hc=>absurd hc h1,fun _=>h⟩⟩
        rw[heq];exact⟨isOpen_Iio,Set.ordConnected_Iio,by rw[<- heq];exact hne⟩
      . have heq:J e0_=Set.univ:=by
          ext x;exact⟨fun _=>trivial,fun _=>⟨fun hc=>absurd hc h1,fun hc=>absurd hc h2⟩⟩
        rw[heq];exact⟨isOpen_univ,Set.ordConnected_univ,by rw[<- heq];exact hne⟩
  have h7:∀ e0_ t (ht:t<=len e0_),vd.strip (chainArc e0_ t ht).1⊆J e0_:=by
    intro e0_ t ht x hx;have h6:=(vd.hstrip_iff _ x).mp hx;have b6:=f6 e0_ t ht;refine⟨fun h1=>?_,fun h2=>?_⟩
    . have hgt:=h6.1 (by omega)
      have hle:vd.a ⟨e0_.1.val-1,by omega⟩<=vd.a ⟨(chainArc e0_ t ht).1.val-1,by omega⟩:=vd.a.monotone (by simp only[Fin.le_def];omega)
      linarith
    . have hlt:=h6.2 (by omega)
      have hle:vd.a ⟨(chainArc e0_ t ht).1.val,by omega⟩<=vd.a ⟨e0_.1.val+len e0_,h2⟩:=vd.a.monotone (by simp only[Fin.le_def];omega)
      linarith
  have h8:∀ e0_ t (ht:t < len e0_),vd.a ⟨e0_.1.val+t,by have:=f7 e0_;omega⟩∈J e0_:=by intro e0_ t ht;refine⟨fun h1=>vd.a.strictMono (by simp only[Fin.lt_def];omega),fun h2=>vd.a.strictMono (by simp only[Fin.lt_def];omega)⟩
  have h9:∀ e0_ x,x∈J e0_ →
      (∃ t:ℕ,∃ ht:t<=len e0_,x∈vd.strip (chainArc e0_ t ht).1) ∨
      (∃ t:ℕ,∃ ht:t < len e0_,x=vd.a ⟨e0_.1.val+t,by have:=f7 e0_;omega⟩):=by
    intro e0_ x hx
    by_cases ha:x∈Set.range vd.a
    . obtain⟨i,rfl⟩:=ha
      have hi1:e0_.1.val<=i.val:=by
        by_contra hlt;have h1:=hx.1 (by omega)
        have hle:vd.a i<=vd.a ⟨e0_.1.val-1,by omega⟩:=vd.a.monotone (by simp only[Fin.le_def];omega)
        linarith
      have hi2:i.val < e0_.1.val+len e0_:=by
        by_contra hge
        by_cases hlt:e0_.1.val+len e0_ < vd.s
        . have h2:=hx.2 hlt;have hle:vd.a ⟨e0_.1.val+len e0_,hlt⟩<=vd.a i:=vd.a.monotone (by simp only[Fin.le_def];omega)
          linarith
        . have:=i.isLt;omega
      exact Or.inr ⟨i.val-e0_.1.val,by omega,by congr 1;apply Fin.ext;dsimp only;omega⟩
    . have hu:x∈⋃ m,vd.strip m:=by rw[vd.hstrip_union];exact ha
      obtain⟨m,hm⟩:=Set.mem_iUnion.mp hu;have h6:=(vd.hstrip_iff m x).mp hm
      have hm1:e0_.1.val<=m.val:=by
        by_contra hlt;have h1:=hx.1 (by omega)
        have h2:=h6.2 (by omega)
        have hle:vd.a ⟨m.val,by omega⟩<=vd.a ⟨e0_.1.val-1,by omega⟩:=vd.a.monotone (by simp only[Fin.le_def];omega)
        linarith
      have hm2:m.val<=e0_.1.val+len e0_:=by
        by_contra hgt;have h1:=h6.1 (by omega)
        have h2:=hx.2 (by have:=m.isLt;omega)
        have hle:vd.a ⟨e0_.1.val+len e0_,by have:=m.isLt;omega⟩<=vd.a ⟨m.val-1,by omega⟩:=vd.a.monotone (by simp only[Fin.le_def];omega)
        linarith
      refine Or.inl ⟨m.val-e0_.1.val,by omega,?_⟩
      have e1:(chainArc e0_ (m.val-e0_.1.val) (by omega)).1=m:=by apply Fin.ext;rw[f6 e0_ (m.val-e0_.1.val) (by omega)];omega
      rwa[e1]
  let F:Arc->ℝ->ℝ:=fun e0_ x =>
    if h1:∃ t:ℕ,∃ ht:t<=len e0_,x∈vd.strip (chainArc e0_ t ht).1 then
      let t:=h1.choose;let ht:=h1.choose_spec.choose
      vd.r (chainArc e0_ t ht).1 (chainArc e0_ t ht).2 x
    else if h2:∃ t:ℕ,∃ ht:t < len e0_,x=vd.a ⟨e0_.1.val+t,by have:=f7 e0_;omega⟩ then
      let t:=h2.choose;let ht:=h2.choose_spec.choose
      vd.yR (chainArc e0_ t (le_of_lt ht)).1
        (by rw[f6 e0_ t (le_of_lt ht)];have:=f7 e0_;omega)
        (chainArc e0_ t (le_of_lt ht)).2
    else 0
  have i0:∀ e0_ t (ht:t<=len e0_) x,x∈vd.strip (chainArc e0_ t ht).1 →
      F e0_ x=vd.r (chainArc e0_ t ht).1 (chainArc e0_ t ht).2 x:=by
    intro e0_ t ht x hx;have h1:∃ t':ℕ,∃ ht':t'<=len e0_,x∈vd.strip (chainArc e0_ t' ht').1:=⟨t,ht,hx⟩;dsimp only[F];rw[dif_pos h1]
    have i1:h1.choose=t:=by
      have i2:(chainArc e0_ h1.choose h1.choose_spec.choose).1=(chainArc e0_ t ht).1:=by by_contra hne;exact Set.disjoint_left.mp (vd.hstrip_disj hne) h1.choose_spec.choose_spec hx
      have hf1:=f6 e0_ h1.choose h1.choose_spec.choose;have hf2:=f6 e0_ t ht;have:=congrArg Fin.val i2;omega
    have hfn:∀ (t1 t2:ℕ) (ht1:t1<=len e0_) (ht2:t2<=len e0_),t1=t2 →
        vd.r (chainArc e0_ t1 ht1).1 (chainArc e0_ t1 ht1).2 x =
        vd.r (chainArc e0_ t2 ht2).1 (chainArc e0_ t2 ht2).2 x:=by rintro _ _ _ _ rfl;rfl
    exact hfn h1.choose t h1.choose_spec.choose ht i1
  have i3:∀ e0_ t (ht:t < len e0_),F e0_ (vd.a ⟨e0_.1.val+t,by have:=f7 e0_;omega⟩)=vd.yR (chainArc e0_ t (le_of_lt ht)).1
          (by rw[f6 e0_ t (le_of_lt ht)];have:=f7 e0_;omega)
          (chainArc e0_ t (le_of_lt ht)).2:=by
    intro e0_ t ht
    have i4:¬ ∃ t':ℕ,∃ ht':t'<=len e0_,vd.a ⟨e0_.1.val+t,by have:=f7 e0_;omega⟩∈vd.strip (chainArc e0_ t' ht').1:=by
      rintro⟨t',ht',hx⟩;have hu:vd.a ⟨e0_.1.val+t,by have:=f7 e0_;omega⟩∈⋃ m,vd.strip m:=Set.mem_iUnion.mpr ⟨_,hx⟩
      rw[vd.hstrip_union] at hu;exact hu ⟨_,rfl⟩
    have h2:∃ t':ℕ,∃ ht':t' < len e0_,vd.a ⟨e0_.1.val+t,by have:=f7 e0_;omega⟩=vd.a ⟨e0_.1.val+t',by have:=f7 e0_;omega⟩:=⟨t,ht,rfl⟩
    dsimp only[F];rw[dif_neg i4,dif_pos h2]
    have i1:h2.choose=t:=by have i5:=vd.a.injective h2.choose_spec.choose_spec;have:=congrArg Fin.val i5;dsimp only at this;omega
    have hfn:∀ (t1 t2:ℕ) (ht1:t1 < len e0_) (ht2:t2 < len e0_)
        (h1':(chainArc e0_ t1 (le_of_lt ht1)).1.val < vd.s)
        (h2':(chainArc e0_ t2 (le_of_lt ht2)).1.val < vd.s),t1=t2 →
        vd.yR (chainArc e0_ t1 (le_of_lt ht1)).1 h1' (chainArc e0_ t1 (le_of_lt ht1)).2 =
        vd.yR (chainArc e0_ t2 (le_of_lt ht2)).1 h2' (chainArc e0_ t2 (le_of_lt ht2)).2:=by
      rintro _ _ _ _ _ _ rfl;rfl
    exact hfn h2.choose t h2.choose_spec.choose ht _ _ i1
  have i6:∀ e0_,ContinuousOn (F e0_) (J e0_):=by
    intro e0_ x hx;refine ContinuousAt.continuousWithinAt ?_
    rcases h9 e0_ x hx with ⟨t,ht,hxs⟩ | ⟨t,ht,rfl⟩
    . have hev:F e0_ =ᶠ[nhds x] vd.r (chainArc e0_ t ht).1 (chainArc e0_ t ht).2:=Filter.eventually_of_mem ((vd.hstrip_open _).mem_nhds hxs) fun y hy=>i0 e0_ t ht y hy;exact ((vd.hr_cont _ _).continuousAt ((vd.hstrip_open _).mem_nhds hxs)).congr hev.symm
    . have hns:=b0 _ _ (f8 e0_ t ht);obtain⟨hm,i7,hdy,hm1,_,c3⟩:=hns;set i:Fin vd.s:=⟨e0_.1.val+t,by have:=f7 e0_;omega⟩
      set eL:=chainArc e0_ t (le_of_lt ht);set eR:=chainArc e0_ (t+1) (by omega)
      have i8:eL.1=⟨i.val,by omega⟩:=Fin.ext (f6 e0_ t (le_of_lt ht))
      have i9:eR.1=⟨i.val+1,by omega⟩:=Fin.ext (f6 e0_ (t+1) (by omega))
      have e2:(⟨eL.1.val,hm⟩:Fin vd.s)=i:=Fin.ext (f6 e0_ t (le_of_lt ht));set y0:=vd.yR eL.1 hm eL.2
      have hy0:D62 g (vd.a i) y0=0:=by have:=vd.hyR_zero eL.1 hm eL.2;rwa[e2] at this
      have c2:(G.map (evR (vd.a i))).derivative.eval y0≠0:=by rwa[e2] at hdy
      obtain⟨jL,jR,ε,δ,φ,j0,_,j3,j4,j5,hf0,_,hfL,hfR,_,_,c4,c6⟩:=D123 alg hg_gen hD vd i y0 hy0 c2
      have hev:F e0_ =ᶠ[nhds (vd.a i)] φ:=by
        refine Filter.eventually_of_mem
          ((isOpen_Ioo (a:=vd.a i - ε) (b:=vd.a i+ε)).mem_nhds ⟨by linarith,by linarith⟩) fun z hz=>?_
        rcases lt_trichotomy z (vd.a i) with hlt | rfl | hgt
        . have hzL:z∈vd.strip eL.1:=by rw[i8];exact j3 ⟨hz.1,hlt⟩
          rw[i0 e0_ t (le_of_lt ht) z hzL,hfL z ⟨hz.1,hlt⟩]
          have hfn:∀ (mL':Fin (vd.s+1)) (hm':mL'.val < vd.s) (jL':Fin (vd.k mL')),mL'=⟨i.val,Nat.lt_succ_of_lt i.isLt⟩->vd.yR mL' hm' jL'=y0 →
              vd.r mL' jL' z=vd.r ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ jL z:=by
            rintro _ hm' jL' rfl hy;rw[c4 jL' hy]
          exact hfn eL.1 hm eL.2 i8 rfl
        . rw[i3 e0_ t ht,hf0]
        . have hzR:z∈vd.strip eR.1:=by rw[i9];exact j4 ⟨hgt,hz.2⟩
          rw[i0 e0_ (t+1) (by omega) z hzR,hfR z ⟨hgt,hz.2⟩]
          have hfn:∀ (mR':Fin (vd.s+1)) (hpos':0 < mR'.val) (jR':Fin (vd.k mR')),mR'=⟨i.val+1,Nat.succ_lt_succ i.isLt⟩->vd.yL mR' hpos' jR'=y0 →
              vd.r mR' jR' z=vd.r ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ jR z:=by
            rintro _ hpos' jR' rfl hy;rw[c6 jR' hy]
          exact hfn eR.1 i7 eR.2 i9 c3
      exact (j5.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩)).congr hev.symm
  have j6:∀ e0_,∀ x∈J e0_,D62 g x (F e0_ x)=0/\(x,F e0_ x) ∉ B:=by
    intro e0_ x hx
    rcases h9 e0_ x hx with ⟨t,ht,hxs⟩ | ⟨t,ht,rfl⟩
    . rw[i0 e0_ t ht x hxs];have hz:D62 g x (vd.r (chainArc e0_ t ht).1 (chainArc e0_ t ht).2 x)=0:=(vd.hr_all (chainArc e0_ t ht).1 x hxs _).mpr ⟨(chainArc e0_ t ht).2,rfl⟩
      have hna:x ∉ Set.range vd.a:=by have:x∈⋃ m,vd.strip m:=Set.mem_iUnion.mpr ⟨_,hxs⟩;rwa[vd.hstrip_union] at this
      exact⟨hz,fun hB=>vd.hsimple_outside x hna _ hz ((a4 _).mp hB).2⟩
    . rw[i3 e0_ t ht];obtain⟨hm,_,hdy,_,j7,_⟩:=b0 _ _ (f8 e0_ t ht);have e2:(⟨(chainArc e0_ t (le_of_lt ht)).1.val,hm⟩:Fin vd.s)=⟨e0_.1.val+t,by have:=f7 e0_;omega⟩:=Fin.ext (f6 e0_ t (le_of_lt ht))
      refine⟨?_,?_⟩
      . have:=vd.hyR_zero (chainArc e0_ t (le_of_lt ht)).1 hm (chainArc e0_ t (le_of_lt ht)).2;rwa[e2] at this
      . rwa[e2] at j7
  let Γ : Arc->Set (R2):=fun e0_=>(fun x=>(x,F e0_ x)) '' J e0_
  have j8:∀ e1_∈c9,∀ e2_∈c9,e1_≠e2_->Disjoint (Γ e1_) (Γ e2_):=by
    intro e1_ he1_ e2_ he2_ hne;rw[Set.disjoint_left];rintro _ ⟨x,hx1,rfl⟩ ⟨x',hx2,heq⟩;have hxx:x'=x:=(Prod.mk.inj heq).1;rw[hxx] at hx2 heq;have hyy:F e2_ x=F e1_ x:=(Prod.mk.inj heq).2
    rcases h9 e1_ x hx1 with ⟨t1,ht1,hxs1⟩ | ⟨t1,ht1,rfl⟩
    . rcases h9 e2_ x hx2 with ⟨t2,ht2,hxs2⟩ | ⟨t2,ht2,hxa⟩
      . have e1:(chainArc e1_ t1 ht1).1=(chainArc e2_ t2 ht2).1:=by
          by_contra hne_m;exact Set.disjoint_left.mp (vd.hstrip_disj hne_m) hxs1 hxs2
        rw[i0 e1_ t1 ht1 x hxs1,i0 e2_ t2 ht2 x hxs2] at hyy
        have j9:chainArc e1_ t1 ht1=chainArc e2_ t2 ht2:=by
          generalize hc1:chainArc e1_ t1 ht1=a1 at e1 hyy hxs1;generalize hc2:chainArc e2_ t2 ht2=a2 at e1 hyy hxs2
          cases a1 with | mk m1 j1 =>
          cases a2 with | mk m2 j2 =>
          dsimp only at e1 hyy hxs1 hxs2;subst e1;exact Sigma.ext rfl (heq_of_eq ((vd.hr_sm m1 x hxs1).injective hyy.symm))
        exact hne (g7 e1_ he1_ e2_ he2_ t1 t2 ht1 ht2 j9)
      . have hu:x∈⋃ m,vd.strip m:=Set.mem_iUnion.mpr ⟨_,hxs1⟩;rw[vd.hstrip_union] at hu;exact hu ⟨_,hxa.symm⟩
    . rcases h9 e2_ _ hx2 with ⟨t2,ht2,hxs2⟩ | ⟨t2,ht2,hxa⟩
      . have hu:vd.a ⟨e1_.1.val+t1,by have:=f7 e1_;omega⟩∈⋃ m,vd.strip m:=Set.mem_iUnion.mpr ⟨_,hxs2⟩
        rw[vd.hstrip_union] at hu;exact hu ⟨_,rfl⟩
      . have hi_eq:(⟨e1_.1.val+t1,by have:=f7 e1_;omega⟩:Fin vd.s)=⟨e2_.1.val+t2,by have:=f7 e2_;omega⟩:=vd.a.injective hxa
        have e1:(chainArc e1_ t1 (le_of_lt ht1)).1=(chainArc e2_ t2 (le_of_lt ht2)).1:=Fin.ext (by rw[f6 e1_ t1 (le_of_lt ht1),f6 e2_ t2 (le_of_lt ht2)];exact congrArg Fin.val hi_eq)
        rw[i3 e1_ t1 ht1,hxa,i3 e2_ t2 ht2] at hyy;obtain⟨hm1,_,b5,_,_,_⟩:=b0 _ _ (f8 e1_ t1 ht1)
        have j9:chainArc e1_ t1 (le_of_lt ht1)=chainArc e2_ t2 (le_of_lt ht2):=by
          have hfn:∀ (a1_ a2_:Arc) (h1_:a1_.1.val < vd.s) (h2_:a2_.1.val < vd.s),a1_.1=a2_.1 →
              (G.map (evR (vd.a ⟨a1_.1.val,h1_⟩))).derivative.eval (vd.yR a1_.1 h1_ a1_.2)≠0 →
              vd.yR a2_.1 h2_ a2_.2=vd.yR a1_.1 h1_ a1_.2->a1_=a2_:=by
            rintro⟨m1,j1⟩ ⟨m2,j2⟩ h1 h2 k0 k1 b7;dsimp only at k0 k1 b7;subst k0;obtain⟨jL,_,hu⟩:=D125 alg hg_gen hD vd ⟨m1.val,h1⟩ (vd.yR m1 h1 j1) (vd.hyR_zero m1 h1 j1) k1;exact Sigma.ext rfl (heq_of_eq ((hu j1 rfl).trans (hu j2 b7).symm))
          exact hfn _ _ hm1 _ e1 b5 hyy
        exact hne (g7 e1_ he1_ e2_ he2_ t1 t2 (le_of_lt ht1) (le_of_lt ht2) j9)
  have k2:(⋃ e0_∈c9,Γ e0_)={p:R2 | D62 g p.1 p.2=0} \ (B:Set (R2)):=by
    ext p;simp only[Set.mem_iUnion,Set.mem_sdiff,Set.mem_ofPred_eq,Finset.mem_coe];constructor
    . rintro⟨e0_,_,x,hxJ,rfl⟩;exact j6 e0_ x hxJ
    . rintro⟨hp0,hpB⟩;have a6:(G.map (evR p.1)).derivative.eval p.2≠0:=fun h=>hpB ((a4 p).mpr ⟨hp0,h⟩)
      by_cases ha:p.1∈Set.range vd.a
      . obtain⟨i,hi⟩:=ha;obtain⟨jL,_,hyL,_,e3,_,_⟩:=c1 i p.2 (hi.symm ▸ hp0) (hi.symm ▸ a6);obtain⟨e0_,g1,t,g2,hce⟩:=f9 ⟨⟨i.val,by omega⟩,jL⟩
        have f4:t < len e0_:=by
          by_contra hge;have i1:t=len e0_:=by omega
          subst i1;have g5:=f2 e0_;change (e9 e0_ (len e0_)).bind a9=none at g5;rw[f5 e0_ (len e0_) le_rfl] at g5;change a9 (chainArc e0_ (len e0_) le_rfl)=none at g5;rw[hce,e3] at g5;simp at g5
        have k3:e0_.1.val+t=i.val:=by have:=f6 e0_ t g2;rw[hce] at this;exact this.symm
        have k4:vd.a ⟨e0_.1.val+t,by have:=f7 e0_;omega⟩=p.1:=by rw[<- hi];congr 1;exact Fin.ext k3
        refine⟨e0_,g1,p.1,k4 ▸ h8 e0_ t f4,Prod.ext rfl ?_⟩
        dsimp only;rw[<- k4,i3 e0_ t f4]
        have k5:vd.yR (chainArc e0_ t (le_of_lt f4)).1
            (by rw[f6 e0_ t (le_of_lt f4)];have:=f7 e0_;omega)
            (chainArc e0_ t (le_of_lt f4)).2=vd.yR ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ i.isLt jL:=by
          have hfn:∀ (a:Arc) (h:a.1.val < vd.s),a=⟨⟨i.val,Nat.lt_succ_of_lt i.isLt⟩,jL⟩ →
              vd.yR a.1 h a.2=vd.yR ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩ i.isLt jL:=by
            rintro _ _ rfl;rfl
          exact hfn _ _ hce
        rw[k5,hyL]
      . have hu:p.1∈⋃ m,vd.strip m:=by rw[vd.hstrip_union];exact ha
        obtain⟨m,hm⟩:=Set.mem_iUnion.mp hu;obtain⟨j,hj⟩:=(vd.hr_all m p.1 hm p.2).mp hp0;obtain⟨e0_,g1,t,g2,hce⟩:=f9 ⟨m,j⟩;have hxs:p.1∈vd.strip (chainArc e0_ t g2).1:=by rw[hce];exact hm
        refine⟨e0_,g1,p.1,h7 e0_ t g2 hxs,Prod.ext rfl ?_⟩
        dsimp only;rw[i0 e0_ t g2 p.1 hxs]
        have k6:vd.r (chainArc e0_ t g2).1 (chainArc e0_ t g2).2 p.1=vd.r m j p.1:=by generalize hc:chainArc e0_ t g2=a at hce ⊢;subst hce;rfl
        rw[k6,<- hj]
  have k7:∀ e0_∈c9,∃ O:Set (R2),IsOpen O ∧ Γ e0_=O∩({p:R2 | D62 g p.1 p.2=0} \ (B:Set (R2))):=by
    intro e0_ _
    have k8:∀ x∈J e0_,∃ W:Set (R2),IsOpen W/\(x,F e0_ x)∈W ∧ W∩{p:R2 | D62 g p.1 p.2=0}⊆Γ e0_:=by
      intro x hx;have d7:=j6 e0_ x hx;have hdy:(G.map (evR x)).derivative.eval (F e0_ x)≠0:=fun h=>d7.2 ((a4 _).mpr ⟨d7.1,h⟩);obtain⟨e00,δ,φ,k9,l0,_,_,_,l1⟩:=D106 G x (F e0_ x) 1 zero_lt_one (by rw[D72];exact d7.1) hdy
      obtain⟨e10,l2,l3⟩:=Metric.isOpen_iff.mp (h4 e0_).1 x hx;have l4:ContinuousAt (F e0_) x:=(i6 e0_).continuousAt ((h4 e0_).1.mem_nhds hx);obtain⟨e20,l5,he20⟩:=Metric.continuousAt_iff.mp l4 δ l0;set ε:=min e00 (min e10 e20);have j0:0 < ε:=lt_min k9 (lt_min l2 l5)
      refine⟨Set.Ioo (x - ε) (x+ε) ×ˢ Set.Ioo (F e0_ x - δ) (F e0_ x+δ),isOpen_Ioo.prod isOpen_Ioo,⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,fun p ⟨hpW,hp0⟩=>?_⟩
      have l6:dist p.1 x < ε:=by rw[Real.dist_eq,abs_lt];constructor <;> linarith [hpW.1.1,hpW.1.2]
      have l7:p.1∈J e0_:=l3 (l6.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have l8:F e0_ p.1∈Set.Icc (F e0_ x - δ) (F e0_ x+δ):=by have hlt:=he20 (l6.trans_le ((min_le_right _ _).trans (min_le_right _ _)));rw[Real.dist_eq,abs_lt] at hlt;exact⟨by linarith,by linarith⟩
      have l9:p.1∈Set.Ioo (x-e00) (x+e00):=by have:=min_le_left e00 (min e10 e20);exact⟨by linarith [hpW.1.1],by linarith [hpW.1.2]⟩
      have m0:p.2=φ p.1:=(l1 p.1 l9).2.2 p.2 ⟨hpW.2.1.le,hpW.2.2.le⟩ (by rw[D72];exact hp0)
      have m3:F e0_ p.1=φ p.1:=(l1 p.1 l9).2.2 (F e0_ p.1) l8 (by rw[D72];exact (j6 e0_ p.1 l7).1)
      exact⟨p.1,l7,Prod.ext rfl (m3.trans m0.symm)⟩
    refine⟨⋃ x,⋃ hx:x∈J e0_,(k8 x hx).choose,isOpen_iUnion fun x=>isOpen_iUnion fun hx=>(k8 x hx).choose_spec.1,?_⟩
    ext p;simp only[Set.mem_inter_iff,Set.mem_iUnion,Set.mem_sdiff,Set.mem_ofPred_eq,Finset.mem_coe];constructor
    . rintro⟨x,hxJ,rfl⟩;exact⟨⟨x,hxJ,(k8 x hxJ).choose_spec.2.1⟩,j6 e0_ x hxJ⟩
    . rintro⟨⟨x,hxJ,hpW⟩,hp0,_⟩;exact (k8 x hxJ).choose_spec.2.2 ⟨hpW,hp0⟩
  set M:=A.card/r^2+1;have m4:1<=M:=Nat.le_add_left 1 _;let Ax:Arc->Finset ℝ:=fun e0_=>(A.filter (·∈Γ e0_)).image Prod.fst
  have m5:∀ e0_,∀ x∈Ax e0_,x∈J e0_:=by
    intro e0_ x hx
    rcases mem_image.mp hx with ⟨p,hp,rfl⟩
    rcases (mem_filter.mp hp).2 with ⟨x',hx',hpeq⟩
    rwa[<- (Prod.mk.inj hpeq).1]
  have m6:∀ e0_,(Ax e0_).card=(A.filter (·∈Γ e0_)).card:=fun e0_ =>
    Finset.card_image_of_injOn fun p1_ hp1_ p2_ hp2_ b6=>by
      rcases (mem_filter.mp hp1_).2 with ⟨x1,_,rfl⟩
      rcases (mem_filter.mp hp2_).2 with ⟨x2,_,rfl⟩
      dsimp only at b6;subst b6;rfl
  let q:Arc->ℕ:=fun e0_=>((Ax e0_).card-1)/M
  have m7:∀ e0_:Arc,∃ (cuts:Finset ℝ) (I:Fin (q e0_+1)->Set ℝ),cuts.card=q e0_ ∧ (∀ x∈cuts,x∈J e0_) ∧ Disjoint (Ax e0_) cuts ∧ (∀ v,IsOpen (I v)/\Set.OrdConnected (I v)/\IsConnected (I v)/\I v⊆J e0_) ∧ (Pairwise fun v1 v2=>Disjoint (I v1) (I v2)) ∧ (⋃ v,I v)=J e0_ \ (cuts:Set ℝ) ∧ (∀ v,((Ax e0_).filter (·∈I v)).card<=M):=fun e0_ =>
    D122 (J e0_) (h4 e0_).1 (h4 e0_).2.1 (h4 e0_).2.2
      (Ax e0_) (m5 e0_) M m4
  let cuts:Arc->Finset ℝ:=fun e0_=>(m7 e0_).choose;let m8:∀ e0_:Arc,Fin (q e0_+1)->Set ℝ:=fun e0_=>(m7 e0_).choose_spec.choose;have c8:=fun e0_=>(m7 e0_).choose_spec.choose_spec;let X:Finset (R2):=c9.biUnion fun e0_=>(cuts e0_).image fun x=>(x,F e0_ x)
  have m9 : ∑ e0_∈c9,q e0_<=r^2:=by
    have n0 : ∑ e0_∈c9,(Ax e0_).card<=A.card:=by
      simp_rw[m6];rw[<- Finset.card_biUnion]
      . exact card_le_card fun p hp=>by
          rcases mem_biUnion.mp hp with ⟨e0_,_,hp'⟩;exact (mem_filter.mp hp').1
      . intro e1_ he1_ e2_ he2_ hne;change Disjoint _ _;rw[disjoint_left];intro p hp1 hp2;exact Set.disjoint_left.mp (j8 e1_ he1_ e2_ he2_ hne) (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
    have n1:M*(∑ e0_∈c9,q e0_)<=A.card:=by
      calc M*∑ e0_∈c9,q e0_
          = ∑ e0_∈c9,M*q e0_:=mul_sum _ _ _
        _<=∑ e0_∈c9,(Ax e0_).card:=sum_le_sum fun e0_ _ =>
            (by rw[mul_comm];exact (Nat.div_mul_le_self _ M).trans (Nat.sub_le _ 1))
        _<=A.card:=n0
    have n2:A.card < M*r^2:=by
      have h1:=Nat.lt_div_mul_add (a:=A.card) (b:=r^2) (by positivity:0 < r^2)
      have h2:M*r^2=A.card/r^2*r^2+r^2:=by dsimp only[M];ring
      omega
    have n3:M*(∑ e0_∈c9,q e0_) < M*r^2:=lt_of_le_of_lt n1 n2;have:=lt_of_mul_lt_mul_left n3 (Nat.zero_le M);omega
  have n4:X.card<=r^2:=by
    calc X.card<=∑ e0_∈c9,((cuts e0_).image fun x=>(x,F e0_ x)).card:=card_biUnion_le
      _<=∑ e0_∈c9,(cuts e0_).card:=sum_le_sum fun _ _=>card_image_le
      _=∑ e0_∈c9,q e0_:=sum_congr rfl fun e0_ _=>(c8 e0_).1
      _<=r^2:=m9
  have n5:Disjoint A X:=by
    rw[disjoint_left];intro p hpA hpX
    rcases mem_biUnion.mp hpX with ⟨e0_,_,hp_img⟩
    rcases mem_image.mp hp_img with ⟨x,hx_c,rfl⟩
    have n6:(x,F e0_ x)∈Γ e0_:=⟨x,(c8 e0_).2.1 x hx_c,rfl⟩;have n7:x∈Ax e0_:=mem_image.mpr ⟨(x,F e0_ x),mem_filter.mpr ⟨hpA,n6⟩,rfl⟩;exact disjoint_left.mp (c8 e0_).2.2.1 n7 hx_c
  let Idx:=Σ e0_:c9,Fin (q e0_.1+1);let K:=Fintype.card Idx;let n8:Fin K ≃ Idx:=(Fintype.equivFin Idx).symm
  have n9:K<=2*D^2+r^2:=by
    have o0:K=∑ e0_∈c9,(q e0_+1):=by dsimp only[K,Idx];rw[Fintype.card_sigma];simp only[Fintype.card_fin];exact Finset.sum_attach c9 fun e0_=>q e0_+1
    rw[o0,sum_add_distrib,sum_const,smul_eq_mul,mul_one];omega
  let γ : Fin K->Set (R2):=fun k =>
    let idx:=n8 k
    (fun x=>(x,F idx.1.1 x)) '' m8 idx.1.1 idx.2
  have o1:∀ k,γ k⊆Γ (n8 k).1.1:=fun k p ⟨x,hx,hp⟩ =>
    ⟨x,((c8 _).2.2.2.1 _).2.2.2 hx,hp⟩
  have o2:Pairwise fun i j=>Disjoint (γ i) (γ j):=by
    intro i j hne;have hab:n8 i≠n8 j:=fun h=>hne (n8.injective h);generalize ha:n8 i=a at hab;generalize hb:n8 j=b at hab
    cases a with | mk a1 a2 =>
    cases b with | mk b1 b2 =>
    by_cases h1:a1=b1
    . subst h1;have o3:a2≠b2:=fun hv=>hab (by rw[hv])
      rw[Set.disjoint_left];rintro _ ⟨x1,hx1_,rfl⟩ ⟨x2,hx2_,heq⟩;have hxx:x2=x1:=(Prod.mk.inj heq).1;rw[hxx] at hx2_;rw[ha] at hx1_;rw[hb] at hx2_;exact Set.disjoint_left.mp ((c8 a1.1).2.2.2.2.1 o3) hx1_ hx2_
    . have o4 : γ i⊆Γ a1.1:=by have h:=o1 i;rwa[ha] at h
      have o5 : γ j⊆Γ b1.1:=by have h:=o1 j;rwa[hb] at h
      exact (j8 a1.1 a1.2 b1.1 b1.2 (fun h=>h1 (Subtype.ext h))).mono o4 o5
  have o6:(⋃ k,γ k)={p:R2 | D62 g p.1 p.2=0} \ ((B:Set (R2))∪(X:Set (R2))):=by
    ext p;simp only[Set.mem_iUnion,Set.mem_sdiff,Set.mem_union,Set.mem_ofPred_eq,Finset.mem_coe];constructor
    . rintro⟨k,x,hxI,rfl⟩;have hxJ:x∈J (n8 k).1.1:=((c8 _).2.2.2.1 _).2.2.2 hxI;have d7:=j6 (n8 k).1.1 x hxJ;refine⟨d7.1,?_⟩
      rintro (hpB | hpX)
      . exact d7.2 hpB
      . rcases mem_biUnion.mp hpX with ⟨e1_,he1_,hp_img⟩
        rcases mem_image.mp hp_img with ⟨x1,hx1_,heq⟩
        have o7:(x1,F e1_ x1)∈Γ e1_:=⟨x1,(c8 e1_).2.1 x1 hx1_,rfl⟩;have n6:(x,F (n8 k).1.1 x)∈Γ (n8 k).1.1:=⟨x,hxJ,rfl⟩;have o8:(x1,F e1_ x1)∈Γ (n8 k).1.1:=heq.symm ▸ n6
        have o9:e1_=(n8 k).1.1:=by by_contra hne;exact Set.disjoint_left.mp (j8 e1_ he1_ _ (n8 k).1.2 hne) o7 o8
        have hxx:x=x1:=(Prod.mk.inj heq).1.symm;have hu:x∈⋃ v,m8 (n8 k).1.1 v:=Set.mem_iUnion.mpr ⟨(n8 k).2,hxI⟩;rw[(c8 (n8 k).1.1).2.2.2.2.2.1] at hu;rw[<- o9,hxx] at hu;exact hu.2 hx1_
    . rintro⟨hp0,p0⟩;have hpB:p ∉ B:=fun h=>p0 (Or.inl h);have hpX:p ∉ X:=fun h=>p0 (Or.inr h);have p1:p∈⋃ e0_∈c9,Γ e0_:=by rw[k2];exact⟨hp0,hpB⟩
      rcases Set.mem_iUnion₂.mp p1 with ⟨e0_,he0,x,hxJ,rfl⟩
      have hxc:x ∉ cuts e0_:=fun h=>hpX (mem_biUnion.mpr ⟨e0_,he0,mem_image.mpr ⟨x,h,rfl⟩⟩);have p2:x∈⋃ v,m8 e0_ v:=by rw[(c8 e0_).2.2.2.2.2.1];exact⟨hxJ,hxc⟩
      obtain⟨v,hv⟩:=Set.mem_iUnion.mp p2;refine⟨n8.symm ⟨⟨e0_,he0⟩,v⟩,?_⟩
      change (x,F e0_ x)∈(fun x=>(x,F (n8 (n8.symm ⟨⟨e0_,he0⟩,v⟩)).1.1 x)) ''
        m8 (n8 (n8.symm ⟨⟨e0_,he0⟩,v⟩)).1.1 (n8 (n8.symm ⟨⟨e0_,he0⟩,v⟩)).2
      rw[Equiv.apply_symm_apply];exact⟨x,hv,rfl⟩
  have p3:∀ k,∃ O:Set (R2),IsOpen O ∧ γ k=O∩({p:R2 | D62 g p.1 p.2=0} \ ((B:Set (R2))∪(X:Set (R2)))):=by
    intro k;set idx:=n8 k;obtain⟨O0,p4,p5⟩:=k7 idx.1.1 idx.1.2;refine⟨O0∩(m8 idx.1.1 idx.2 ×ˢ Set.univ),p4.inter (((c8 _).2.2.2.1 _).1.prod isOpen_univ),?_⟩
    ext p;constructor
    . intro hp;have p1:p∈⋃ k',γ k':=Set.mem_iUnion.mpr ⟨k,hp⟩;rw[o6] at p1
      rcases hp with ⟨x,hxI,rfl⟩
      have p6:(x,F idx.1.1 x)∈Γ idx.1.1:=⟨x,((c8 _).2.2.2.1 _).2.2.2 hxI,rfl⟩;rw[p5] at p6;exact⟨⟨p6.1,hxI,trivial⟩,p1⟩
    . rintro⟨⟨p7,hpI,_⟩,hp0,p8⟩;have hpB:p ∉ (B:Set (R2)):=fun h=>p8 (Or.inl h);have p6:p∈Γ idx.1.1:=by rw[p5];exact⟨p7,hp0,hpB⟩
      rcases p6 with ⟨x,_,rfl⟩
      exact⟨x,hpI,rfl⟩
  have p9:∀ k,∃ (I:Set ℝ) (φ : ℝ->R2),Set.OrdConnected I/\ContinuousOn φ I/\Set.InjOn φ I/\φ '' I=γ k:=by intro k;set idx:=n8 k;refine⟨m8 idx.1.1 idx.2,fun x=>(x,F idx.1.1 x),((c8 _).2.2.2.1 _).2.1,continuousOn_id.prodMk ((i6 idx.1.1).mono ((c8 _).2.2.2.1 _).2.2.2),fun _ _ _ _ h=>(Prod.mk.inj h).1,rfl⟩
  have q0:∀ k,(A.filter (·∈γ k)).card<=M:=by
    intro k;set idx:=n8 k
    have q1:(A.filter (·∈γ k)).card<=((Ax idx.1.1).filter (·∈m8 idx.1.1 idx.2)).card:=by
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      . intro p hp;have hpf:=mem_filter.mp hp
        rcases hpf.2 with ⟨x,hxI,rfl⟩
        exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,F idx.1.1 x),mem_filter.mpr ⟨hpf.1,x,((c8 _).2.2.2.1 _).2.2.2 hxI,rfl⟩,rfl⟩,hxI⟩
      . intro p1_ hp1_ p2_ hp2_ b6
        rcases (mem_filter.mp hp1_).2 with ⟨x1,_,rfl⟩
        rcases (mem_filter.mp hp2_).2 with ⟨x2,_,rfl⟩
        dsimp only at b6;subst b6;rfl
    exact q1.trans ((c8 _).2.2.2.2.2.2 idx.2)
  have q2:∀ h:P2,h≠0 →
      ∃ Z:Finset (R2),Z.card<=D*h.totalDegree ∧ ∀ k,(∀ p∈γ k,D62 h p.1 p.2=0) ∨
             (∀ p∈γ k,D62 h p.1 p.2=0->p∈Z):=by
    intro h hh;obtain⟨d,g',h',q3,q4,hrp⟩:=D102 a0 hh;have q5:d≠0:=fun h0=>a0 (by rw[q3,h0,zero_mul])
    have q6:g'≠0:=fun h0=>a0 (by rw[q3,h0,mul_zero])
    have q7:h'≠0:=fun h0=>hh (by rw[q4,h0,mul_zero])
    obtain⟨Z,q8,q9⟩:=alg.bezout_2d q6 q7 hrp
    have r0:g'.totalDegree<=D:=by have:=D100 q5 q6;rw[<- q3] at this;omega
    have r1:h'.totalDegree<=h.totalDegree:=by have:=D100 q5 q7;rw[<- q4] at this;omega
    refine⟨Z,q8.trans (Nat.mul_le_mul r0 r1),fun k=>?_⟩
    set idx:=n8 k
    have r2:IsConnected (γ k):=((c8 _).2.2.2.1 idx.2).2.2.1.image (fun x=>(x,F idx.1.1 x))
        (continuousOn_id.prodMk ((i6 idx.1.1).mono ((c8 _).2.2.2.1 idx.2).2.2.2))
    let r3:Set (R2):={p | D62 d p.1 p.2=0};let r4:Set (R2):={p | D62 g' p.1 p.2=0};have r5:IsClosed r3:=isClosed_eq (D63 d) continuous_const;have r6:IsClosed r4:=isClosed_eq (D63 g') continuous_const
    have r7 : γ k⊆r3∪r4:=fun p hp=>by
      have p1:p∈⋃ k',γ k':=Set.mem_iUnion.mpr ⟨k,hp⟩;rw[o6] at p1
      have h0:D62 d p.1 p.2*D62 g' p.1 p.2=0:=by have:=p1.1;rw[q3] at this;simpa[D62] using this
      exact mul_eq_zero.mp h0
    have r8 : γ k∩(r3∩r4)=∅:=by
      rw[Set.eq_empty_iff_forall_notMem];rintro p ⟨hpg,hpd,hpg'⟩;have p1:p∈⋃ k',γ k':=Set.mem_iUnion.mpr ⟨k,hpg⟩;rw[o6] at p1
      have hpB:p∈B:=(a4 p).mpr ⟨p1.1,by
        have r9:G.map (evR p.1)=((D66 d).map (evR p.1))*((D66 g').map (evR p.1)):=by dsimp only[G];rw[q3,map_mul,Polynomial.map_mul]
        rw[r9,derivative_mul,eval_add,eval_mul,eval_mul,D72,D72,hpd,hpg'];ring⟩
      exact p1.2 (Or.inl hpB)
    by_cases hne1:(γ k∩r3).Nonempty
    . left;intro p hp
      have s0:¬ (γ k∩r4).Nonempty:=fun hne2=>by
        obtain⟨q,hq⟩:=isPreconnected_closed_iff.mp r2.isPreconnected r3 r4 r5 r6
          r7 hne1 hne2
        rw[r8] at hq;exact hq
      have hpd:D62 d p.1 p.2=0:=by
        rcases r7 hp with h1 | h2
        . exact h1
        . exact absurd ⟨p,hp,h2⟩ s0
      rw[q4];simp only[D62,map_mul];rw[show MvPolynomial.eval ![p.1,p.2] d=0 from hpd,zero_mul]
    . right;intro p hp hph;have s1:D62 d p.1 p.2≠0:=fun hpd=>hne1 ⟨p,hp,hpd⟩
      have hpg':D62 g' p.1 p.2=0:=by
        rcases r7 hp with h1 | h2
        . exact absurd h1 s1
        . exact h2
      have s2:D62 h' p.1 p.2=0:=by rw[q4] at hph;simp only[D62,map_mul] at hph;exact (mul_eq_zero.mp hph).resolve_left s1
      exact q9 p hpg' s2
  exact⟨B,X,K,γ,a8,n4,n5,n9,o2,o6,p3,p9,q0,q2⟩
theorem D127 (alg:PlaneCurveAlgebra)
    (f:P2) (hf:f≠0)
    (A:Finset (R2)) (r:ℕ) (hr:1<=r) :
    ∃ (B X:Finset (R2)) (K:ℕ) (γ : Fin K->Set (R2)),B.card<=f.totalDegree^2 ∧ X.card<=r^2 ∧ Disjoint A X ∧ K<=2*f.totalDegree^2+r^2 ∧ (Pairwise fun i j=>Disjoint (γ i) (γ j)) ∧ (⋃ k,γ k)={p:R2 | D62 f p.1 p.2=0} \ ((B:Set (R2))∪(X:Set (R2))) ∧ (∀ k,∃ O:Set (R2),IsOpen O ∧ γ k=O∩({p:R2 | D62 f p.1 p.2=0} \ ((B:Set (R2))∪(X:Set (R2))))) ∧
      (∀ k,∃ (I:Set ℝ) (φ : ℝ->R2),Set.OrdConnected I/\ContinuousOn φ I/\Set.InjOn φ I/\φ '' I=γ k) ∧
      (∀ k,(A.filter (·∈γ k)).card<=A.card/r^2+1) ∧
      (∀ h:P2,h≠0 → ∃ Z:Finset (R2),Z.card<=f.totalDegree*h.totalDegree ∧ ∀ k,(∀ p∈γ k,D62 h p.1 p.2=0) ∨
               (∀ p∈γ k,D62 h p.1 p.2=0->p∈Z)):=by
  classical
  obtain⟨g0,a0,a1,a2,a3⟩:=alg.exists_squarefree_same_zeros hf
  by_cases hD0:g0.totalDegree=0
  . have a4:g0=MvPolynomial.C (MvPolynomial.coeff 0 g0):=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hD0;have a5:MvPolynomial.coeff 0 g0≠0:=fun hc=>a0 (by rw[a4,hc,map_zero])
    have a6:{p:R2 | D62 f p.1 p.2=0}=∅:=by ext p;simp only[Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false];intro h0;have h1:=(a3 p.1 p.2).mpr h0;rw[a4] at h1;simp[D62] at h1;exact a5 h1
    refine⟨∅,∅,0,Fin.elim0,by simp,by simp,Finset.disjoint_empty_right A,by simp,fun i=>Fin.elim0 i,?_,fun k=>Fin.elim0 k,fun k=>Fin.elim0 k,fun k=>Fin.elim0 k,fun h _=>⟨∅,by simp,fun k=>Fin.elim0 k⟩⟩
    rw[a6];simp
  . have hD1:1<=g0.totalDegree:=Nat.pos_of_ne_zero hD0;obtain⟨t,a7⟩:=alg.exists_generic_shear a0;set g:=D78 t g0;have a8:Squarefree g:=alg.squarefree_shearHom a1;have a9:g.totalDegree=g0.totalDegree:=alg.totalDegree_shearHom t g0;let T:R2->R2:=fun p=>(p.1+t*p.2,p.2);let b0:R2->R2:=fun p=>(p.1-t*p.2,p.2)
    have b1:Continuous T:=(continuous_fst.add (continuous_const.mul continuous_snd)).prodMk continuous_snd;have b2:Continuous b0:=(continuous_fst.sub (continuous_const.mul continuous_snd)).prodMk continuous_snd;have b3:∀ p,T (b0 p)=p:=fun p=>Prod.ext (by dsimp[T,b0];ring) rfl
    have b4:∀ p,b0 (T p)=p:=fun p=>Prod.ext (by dsimp[T,b0];ring) rfl
    let hT:Homeomorph (R2) (R2) :=
      { toFun:=T,invFun:=b0,left_inv:=b4,right_inv:=b3,
        continuous_toFun:=b1,continuous_invFun:=b2 }
    let A':Finset (R2):=A.image b0;have b5:A'.card=A.card:=card_image_of_injective A hT.symm.injective;obtain⟨B',X',K,g',b6,b7,hA'X',b8,b9,c0,c1,c2,c3,c4⟩:=D126 alg a8 a7 (by omega) A' r hr
    let B:Finset (R2):=B'.image T;let X:Finset (R2):=X'.image T;let γ : Fin K->Set (R2):=fun k=>hT '' g' k
    have c5:∀ p:R2,D62 f p.1 p.2=0↔D62 g (b0 p).1 (b0 p).2=0:=fun p=>by
      rw[D85,show (b0 p).1+t*(b0 p).2=p.1 by dsimp[b0];ring]
      exact (a3 p.1 p.2).symm
    have c6:∀ p:R2,p∈(B:Set (R2))∪(X:Set (R2))↔b0 p∈(B':Set (R2))∪(X':Set (R2)):=fun p=>by
      simp only[Set.mem_union,Finset.mem_coe,B,X,mem_image];constructor
      . rintro (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩)
        . left;rwa[b4]
        . right;rwa[b4]
      . rintro (h | h)
        . left;exact⟨b0 p,h,b3 p⟩
        . right;exact⟨b0 p,h,b3 p⟩
    have c7:∀ q,b0 (hT q)=q:=b4;have c8:∀ p,hT (b0 p)=p:=b3;refine⟨B,X,K,γ,card_image_le.trans (b6.trans (by nlinarith)),card_image_le.trans b7,?_,b8.trans (by nlinarith),?_,?_,?_,?_,?_,?_⟩
    . rw[disjoint_left];intro p hpA hpX
      rcases mem_image.mp hpX with ⟨q,hqX',rfl⟩
      have c9:q∈A':=mem_image.mpr ⟨T q,hpA,b4 q⟩;exact disjoint_left.mp hA'X' c9 hqX'
    . intro i j hne;rw[Set.disjoint_left];rintro _ ⟨q1,hq1,rfl⟩ ⟨q2,hq2,heq⟩;exact Set.disjoint_left.mp (b9 hne) hq1 (hT.injective heq.symm ▸ hq2)
    . ext p;simp only[Set.mem_iUnion,γ,Set.mem_image,Set.mem_sdiff,Set.mem_ofPred_eq];constructor
      . rintro⟨k,q,hq,rfl⟩;have d0:q∈⋃ j,g' j:=Set.mem_iUnion.mpr ⟨k,hq⟩;rw[c0] at d0;refine⟨(c5 (hT q)).mpr (by rw[c7];exact d0.1),?_⟩
        rw[c6,c7];exact d0.2
      . rintro⟨hp0,d1⟩
        have d0:b0 p∈⋃ j,g' j:=by rw[c0];exact⟨(c5 p).mp hp0,fun h=>d1 ((c6 p).mpr h)⟩
        obtain⟨k,hk⟩:=Set.mem_iUnion.mp d0;exact⟨k,b0 p,hk,c8 p⟩
    . intro k;obtain⟨O',d2,d3⟩:=c1 k;refine⟨hT '' O',hT.isOpenMap _ d2,?_⟩
      ext p;simp only[γ,Set.mem_inter_iff,Set.mem_image,Set.mem_sdiff,Set.mem_ofPred_eq];constructor
      . rintro⟨q,hq,rfl⟩;rw[d3] at hq
        exact⟨⟨q,hq.1,rfl⟩,(c5 (hT q)).mpr (by rw[c7];exact hq.2.1),
          by rw[c6,c7];exact hq.2.2⟩
      . rintro⟨⟨q,hqO,rfl⟩,hp0,d1⟩;refine⟨q,?_,rfl⟩
        rw[d3];exact⟨hqO,by have h:=(c5 (hT q)).mp hp0;rwa[c7] at h,fun h=>d1 ((c6 (hT q)).mpr (by rw[c7];exact h))⟩
    . intro k;obtain⟨I,φ,d4,d5,d6,d7⟩:=c2 k;refine⟨I,hT ∘ φ,d4,hT.continuous.comp_continuousOn d5,fun a ha b hb h=>d6 ha hb (hT.injective h),?_⟩
      rw[Set.image_comp,d7]
    . intro k
      have d8:(A.filter (·∈γ k)).card<=(A'.filter (·∈g' k)).card:=by
        refine card_le_card_of_injOn b0 ?_ (fun a _ b _ h=>hT.symm.injective h)
        intro p hp;have hpf:=mem_filter.mp hp
        rcases hpf.2 with ⟨q,hq,rfl⟩
        exact mem_filter.mpr ⟨mem_image.mpr ⟨hT q,hpf.1,rfl⟩,by rw[c7];exact hq⟩
      have h:=c3 k;rw[b5] at h;exact d8.trans h
    . intro h hh;have d9:D78 t h≠0:=D119 hh;obtain⟨Z',e0,e1⟩:=c4 (D78 t h) d9;refine⟨Z'.image T,card_image_le.trans (e0.trans ?_),fun k=>?_⟩
      . rw[a9,alg.totalDegree_shearHom];exact Nat.mul_le_mul_right _ a2
      . rcases e1 k with hall | hfin
        . left;rintro _ ⟨q,hq,rfl⟩;have h0:=hall q hq;rwa[D85] at h0
        . right;rintro _ ⟨q,hq,rfl⟩ h0;have h0':D62 (D78 t h) q.1 q.2=0:=by rw[D85];exact h0
          exact mem_image.mpr ⟨q,hfin q hq h0',rfl⟩
end M2b
section M3
open Finset
open scoped Classical
lemma D128 (d:ℕ):d<=1+d.choose 2:=by
  rcases d with _ | _ | _ | d
  . simp
  . simp
  . simp
  . rw[Nat.choose_two_right];change d+3<=1+(d+3)*(d+2)/2;have a0:2*(d+3)<=(d+3)*(d+2):=by nlinarith
    omega
theorem D129 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X:Finset α) (Y:Finset β) (I:Finset (α×β)) (hI:I⊆X ×ˢ Y) (M:ℕ)
    (hK2M:∀ x1∈X,∀ x2∈X,x1≠x2 → (Y.filter fun y=>(x1,y)∈I/\(x2,y)∈I).card<=M) :
    I.card<=Y.card+M*X.card^2:=by
  let N : β->Finset α:=fun y=>X.filter fun x=>(x,y)∈I
  have a0:I.card=∑ y∈Y,(N y).card:=by
    have a1:I=Y.biUnion fun y=>(N y).image fun x=>(x,y):=by
      ext ⟨x,y⟩;simp only[mem_biUnion,mem_image,N,mem_filter,Prod.mk.injEq];constructor
      . intro h;have hxy:=mem_product.mp (hI h);exact⟨y,hxy.2,x,⟨hxy.1,h⟩,rfl,rfl⟩
      . rintro⟨y',_,x',⟨_,hx'⟩,rfl,rfl⟩;exact hx'
    rw[a1,Finset.card_biUnion]
    . apply sum_congr rfl;intro y _;exact card_image_of_injective _ fun a b hab=>(Prod.mk.inj hab).1
    . intro y1 _ y2 _ hne;change Disjoint _ _;rw[disjoint_left];intro p hp1 hp2
      rcases mem_image.mp hp1 with ⟨_,_,rfl⟩
      rcases mem_image.mp hp2 with ⟨_,_,h2⟩
      exact hne (Prod.mk.inj h2).2.symm
  have a2:I.card<=Y.card+∑ y∈Y,(N y).card.choose 2:=by
    rw[a0]
    calc ∑ y∈Y,(N y).card
        <= ∑ y∈Y,(1+(N y).card.choose 2):=sum_le_sum fun y _=>D128 _
      _=Y.card+∑ y∈Y,(N y).card.choose 2:=by rw[sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  have a3 : ∑ y∈Y,(N y).card.choose 2=∑ e∈X.powersetCard 2,(Y.filter fun y=>e⊆N y).card:=by
    have hL:∀ y∈Y,(N y).card.choose 2=((X.powersetCard 2).filter fun e=>e⊆N y).card:=by
      intro y _;rw[<- card_powersetCard 2 (N y)];congr 1;ext e;simp only[mem_powersetCard,mem_filter];constructor
      . intro ⟨a4,hc⟩;exact⟨⟨a4.trans (filter_subset _ X),hc⟩,a4⟩
      . intro ⟨⟨_,hc⟩,a4⟩;exact⟨a4,hc⟩
    rw[sum_congr rfl hL];simp only[card_filter];rw[sum_comm]
  have a5:∀ e∈X.powersetCard 2,(Y.filter fun y=>e⊆N y).card<=M:=by
    intro e he;obtain⟨a4,a6⟩:=mem_powersetCard.mp he;obtain⟨x1,x2,hne,rfl⟩:=Finset.card_eq_two.mp a6;have hx1:x1∈X:=a4 (mem_insert_self _ _);have hx2:x2∈X:=a4 (mem_insert_of_mem (Finset.mem_singleton_self _));refine (card_le_card ?_).trans (hK2M x1 hx1 x2 hx2 hne)
    intro y hy;simp only[mem_filter] at hy ⊢;refine⟨hy.1,?_,?_⟩
    . exact (mem_filter.mp (hy.2 (mem_insert_self _ _))).2
    . exact (mem_filter.mp (hy.2 (mem_insert_of_mem (Finset.mem_singleton_self _)))).2
  have a7 : ∑ e∈X.powersetCard 2,(Y.filter fun y=>e⊆N y).card<=M*X.card^2:=by
    calc ∑ e∈X.powersetCard 2,(Y.filter fun y=>e⊆N y).card
        <= ∑ _e∈X.powersetCard 2,M:=sum_le_sum a5
      _=(X.powersetCard 2).card*M:=by rw[sum_const,smul_eq_mul]
      _=M*X.card.choose 2:=by rw[card_powersetCard,mul_comm]
      _<=M*X.card^2:=Nat.mul_le_mul_left M (by
          rw[Nat.choose_two_right,sq];exact Nat.div_le_self _ _ |>.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  omega
theorem D130 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X:Finset α) (Y:Finset β) (I:Finset (α×β)) (hI:I⊆X ×ˢ Y) (M:ℕ)
    (hK2M:∀ y1∈Y,∀ y2∈Y,y1≠y2 → (X.filter fun x=>(x,y1)∈I/\(x,y2)∈I).card<=M) :
    I.card<=X.card+M*Y.card^2:=by
  let I':Finset (β×α):=I.image Prod.swap;have a0:I'.card=I.card:=card_image_of_injective I Prod.swap_injective
  have a1:I'⊆Y ×ˢ X:=by
    intro p hp
    rcases mem_image.mp hp with ⟨⟨x,y⟩,hxy,rfl⟩
    have:=mem_product.mp (hI hxy);exact mem_product.mpr ⟨this.2,this.1⟩
  rw[<- a0];refine D129 Y X I' a1 M fun y1 hy1 y2 hy2 hne=>?_
  refine (card_le_card ?_).trans (hK2M y1 hy1 y2 hy2 hne)
  intro x hx;simp only[mem_filter,I',mem_image,Prod.exists,Prod.swap_prod_mk,Prod.mk.injEq] at hx ⊢;refine⟨hx.1,?_,?_⟩
  . rcases hx.2.1 with ⟨a,b,hab,rfl,rfl⟩;exact hab
  . rcases hx.2.2 with ⟨a,b,hab,rfl,rfl⟩;exact hab
lemma D131 {α : Type*} [TopologicalSpace α]
    {K:ℕ} {S:Set α} {U:Fin K->Set α}
    (hcov:S=⋃ k,U k)
    (hdisj:Pairwise fun i j=>Disjoint (U i) (U j))
    (hopen:∀ k,∃ V:Set α,IsOpen V/\U k=V∩S)
    {W:Set α} (hWconn:IsConnected W) (hWsub:W⊆S) :
    ∃ k:Fin K,W⊆U k:=by
  obtain⟨w0,hw0⟩:=hWconn.1;have a0:w0∈S:=hWsub hw0;rw[hcov,Set.mem_iUnion] at a0;obtain⟨k,hk⟩:=a0;refine⟨k,?_⟩
  obtain⟨Vk,a1,a2⟩:=hopen k
  have a3:∃ Vout:Set α,IsOpen Vout/\(⋃ j∈({k}ᶜ : Set (Fin K)),U j)=Vout∩S:=by
    choose V hV_open hV_eq using hopen
    refine⟨⋃ j∈({k}ᶜ : Set (Fin K)),V j,isOpen_biUnion fun j _=>hV_open j,?_⟩
    ext x;simp only[Set.mem_iUnion,Set.mem_inter_iff];constructor
    . rintro⟨j,hj,hxj⟩;rw[hV_eq j] at hxj;exact⟨⟨j,hj,hxj.1⟩,hxj.2⟩
    . rintro⟨⟨j,hj,hxj⟩,hxS⟩;exact⟨j,hj,by rw[hV_eq j];exact⟨hxj,hxS⟩⟩
  obtain⟨Vout,a4,a5⟩:=a3
  have a6:W⊆Vk∪Vout:=by
    intro w hw;have hwS:w∈S:=hWsub hw;rw[hcov,Set.mem_iUnion] at hwS;obtain⟨j,hj⟩:=hwS
    by_cases hjk:j=k
    . left;subst hjk;rw[a2] at hj;exact hj.1
    . right;have a7:w∈⋃ i∈({k}ᶜ : Set (Fin K)),U i:=Set.mem_biUnion (by simpa using hjk) hj
      rw[a5] at a7;exact a7.1
  have a8:Disjoint (W∩Vk) (W∩Vout):=by
    rw[Set.disjoint_left];intro w ⟨hw,a9⟩ ⟨_,b0⟩;have b1:w∈U k:=by rw[a2];exact⟨a9,hWsub hw⟩
    have b2:w∈⋃ i∈({k}ᶜ : Set (Fin K)),U i:=by rw[a5];exact⟨b0,hWsub hw⟩
    rcases Set.mem_iUnion₂.mp b2 with ⟨j,hj,hwUj⟩
    have hne:j≠k:=by simpa using hj
    exact Set.disjoint_left.mp (hdisj hne) hwUj b1
  have b3:(W∩Vk).Nonempty:=⟨w0,hw0,by rw[a2] at hk;exact hk.1⟩
  have b4:¬ (W∩Vout).Nonempty:=by intro b5;obtain⟨w,hw,a9,b0⟩:=hWconn.2 Vk Vout a1 a4 a6 b3 b5;exact Set.disjoint_left.mp a8 ⟨hw,a9⟩ ⟨hw,b0⟩
  intro w hw;rw[a2];refine⟨?_,hWsub hw⟩
  rcases a6 hw with h | h
  . exact h
  . exact absurd ⟨w,hw,h⟩ b4
lemma D132 (I:Set ℝ) (hI:Set.OrdConnected I) (E:Finset ℝ):∃ (K:ℕ) (J:Fin K->Set ℝ),K<=E.card+1 ∧ (∀ k,IsConnected (J k)) ∧ (Pairwise fun i j=>Disjoint (J i) (J j)) ∧ (⋃ k,J k)=I \ (E:Set ℝ):=by
  classical
  suffices h:∃ (L:List (Set ℝ)),L.length<=E.card+1 ∧ (∀ J∈L,J.Nonempty/\Set.OrdConnected J) ∧ L.Pairwise Disjoint ∧ (⋃ J∈L,J)=I \ (E:Set ℝ) by
    obtain⟨L,a0,a1,hpw,a2⟩:=h;refine⟨L.length,fun k=>L[k],a0,?_,?_,?_⟩
    . intro k;have hk:=a1 L[k] (List.getElem_mem k.isLt);exact⟨hk.1,hk.2.isPreconnected⟩
    . intro i j hij;have hne:i.val≠j.val:=fun h=>hij (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      . exact List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hlt
      . exact (List.pairwise_iff_getElem.mp hpw j.val i.val j.isLt i.isLt hgt).symm
    . rw[<- a2];ext x;simp only[Set.mem_iUnion];constructor
      . rintro⟨k,hk⟩;exact⟨L[k],List.getElem_mem k.isLt,hk⟩
      . rintro⟨J,hJ,hx⟩;obtain⟨k,hk,rfl⟩:=List.getElem_of_mem hJ;exact⟨⟨k,hk⟩,hx⟩
  induction E using Finset.induction_on with
  | empty =>
    by_cases hne:I.Nonempty
    . refine⟨[I],by simp,by simp[hne,hI],by simp,by simp⟩
    . rw[Set.not_nonempty_iff_eq_empty] at hne;refine⟨[],by simp,by simp,by simp,by simp[hne]⟩
  | @insert a E ha ih =>
    obtain⟨L,a0,a1,hpw,a2⟩:=ih
    let a3:Set ℝ->List (Set ℝ):=fun J =>
      if a∈J then
        (if (J∩Set.Iio a).Nonempty then [J∩Set.Iio a] else []) ++
        (if (J∩Set.Ioi a).Nonempty then [J∩Set.Ioi a] else [])
      else [J]
    set L':=L.flatMap a3
    have a4:L'.length<=L.length+1:=by
      have a5:∀ (M:List (Set ℝ)),M.Pairwise Disjoint →
          (M.flatMap a3).length<=M.length+if ∃ J∈M,a∈J then 1 else 0:=by
        intro M hM
        induction M with
        | nil=>simp
        | cons J rest ihM =>
          rw[List.pairwise_cons] at hM;rw[List.flatMap_cons,List.length_append,List.length_cons]
          by_cases haJ:a∈J
          . have a6:¬ ∃ K∈rest,a∈K:=by
              rintro⟨K,hK,haK⟩;exact Set.disjoint_left.mp (hM.1 K hK) haJ haK
            have a7:(rest.flatMap a3).length=rest.length:=by
              have:∀ K∈rest,(a3 K).length=1:=fun K hK=>by have:a ∉ K:=fun haK=>a6 ⟨K,hK,haK⟩;simp[a3,this]
              rw[List.length_flatMap]
              trans (rest.map fun _=>1).sum
              . congr 1;exact List.map_congr_left this
              . simp
            have hsp:(a3 J).length<=2:=by simp only[a3,if_pos haJ,List.length_append];split_ifs <;> simp
            have hex:∃ K∈J :: rest,a∈K:=⟨J,List.mem_cons_self,haJ⟩;simp only[if_pos hex];omega
          . have hsp:(a3 J).length=1:=by simp[a3,haJ]
            have ihR:=ihM hM.2
            have a8:(∃ K∈J :: rest,a∈K)↔(∃ K∈rest,a∈K):=by simp[haJ]
            simp only[a8];omega
      have h1:L'.length<=L.length+if ∃ J∈L,a∈J then 1 else 0:=a5 L hpw;split_ifs at h1 <;> omega
    refine⟨L',by rw[card_insert_of_notMem ha];omega,?_,?_,?_⟩
    . intro K hK;rw[List.mem_flatMap] at hK;obtain⟨J,hJL,hKJ⟩:=hK;have hJp:=a1 J hJL;simp only[a3] at hKJ;split_ifs at hKJ with haJ h1 h2 h2
      . rcases List.mem_append.mp hKJ with h | h
        . rw[List.mem_singleton.mp h];exact⟨h1,hJp.2.inter Set.ordConnected_Iio⟩
        . rw[List.mem_singleton.mp h];exact⟨h2,hJp.2.inter Set.ordConnected_Ioi⟩
      . simp only[List.append_nil,List.mem_singleton] at hKJ;subst hKJ;exact⟨h1,hJp.2.inter Set.ordConnected_Iio⟩
      . simp only[List.nil_append,List.mem_singleton] at hKJ;subst hKJ;exact⟨h2,hJp.2.inter Set.ordConnected_Ioi⟩
      . simp at hKJ
      . rw[List.mem_singleton.mp hKJ];exact hJp
    ·
      have a9:∀ J,(a3 J).Pairwise Disjoint:=by
        intro J;simp only[a3];split_ifs
        . refine List.pairwise_cons.mpr ⟨?_,List.pairwise_singleton _ _⟩
          intro K hK;rw[List.mem_singleton.mp hK];exact Set.disjoint_left.mpr fun x hx1 hx2=>absurd (hx2.2.trans hx1.2) (lt_irrefl a)
        . simp
        . simp
        . simp
        . simp
      have b0:∀ J K,K∈a3 J->K⊆J:=by
        intro J K hK;simp only[a3] at hK;split_ifs at hK
        . rcases List.mem_append.mp hK with h | h <;> rw[List.mem_singleton.mp h] <;> exact Set.inter_subset_left
        . simp only[List.append_nil,List.mem_singleton] at hK;rw[hK];exact Set.inter_subset_left
        . simp only[List.nil_append,List.mem_singleton] at hK;rw[hK];exact Set.inter_subset_left
        . simp at hK
        . rw[List.mem_singleton.mp hK]
      rw[List.pairwise_flatMap]
      refine⟨fun J _=>a9 J,hpw.imp fun {J1 J2} hdisj K1 hK1 K2 hK2 =>
        hdisj.mono (b0 J1 K1 hK1) (b0 J2 K2 hK2)⟩
    ·
      ext x;simp only[Set.mem_iUnion,L',List.mem_flatMap,Finset.coe_insert,Set.mem_sdiff,Set.mem_insert_iff,not_or];constructor
      . rintro⟨K,⟨J,hJL,hKJ⟩,hxK⟩
        have hxJ:x∈J:=by
          simp only[a3] at hKJ;split_ifs at hKJ
          . rcases List.mem_append.mp hKJ with h | h <;> rw[List.mem_singleton.mp h] at hxK <;> exact hxK.1
          . simp only[List.append_nil,List.mem_singleton] at hKJ;rw[hKJ] at hxK;exact hxK.1
          . simp only[List.nil_append,List.mem_singleton] at hKJ;rw[hKJ] at hxK;exact hxK.1
          . simp at hKJ
          . rw[List.mem_singleton.mp hKJ] at hxK;exact hxK
        have b1:x∈I \ (E:Set ℝ):=by rw[<- a2];exact Set.mem_biUnion hJL hxJ
        have hxa:x≠a:=by
          simp only[a3] at hKJ;split_ifs at hKJ with haJ
          . rcases List.mem_append.mp hKJ with h | h
            . rw[List.mem_singleton.mp h] at hxK;exact ne_of_lt hxK.2
            . rw[List.mem_singleton.mp h] at hxK;exact ne_of_gt hxK.2
          . simp only[List.append_nil,List.mem_singleton] at hKJ;rw[hKJ] at hxK;exact ne_of_lt hxK.2
          . simp only[List.nil_append,List.mem_singleton] at hKJ;rw[hKJ] at hxK;exact ne_of_gt hxK.2
          . simp at hKJ
          . intro heq;subst heq;exact haJ hxJ
        exact⟨b1.1,hxa,b1.2⟩
      . rintro⟨hxI,hxa,hxE⟩;have b1:x∈⋃ J∈L,J:=by rw[a2];exact⟨hxI,hxE⟩
        rcases Set.mem_iUnion₂.mp b1 with ⟨J,hJL,hxJ⟩
        by_cases haJ:a∈J
        . rcases lt_or_gt_of_ne hxa with hlt | hgt
          . refine⟨J∩Set.Iio a,⟨J,hJL,?_⟩,⟨hxJ,hlt⟩⟩
            have b2:(J∩Set.Iio a).Nonempty:=⟨x,hxJ,hlt⟩;simp[a3,haJ,b2]
          . refine⟨J∩Set.Ioi a,⟨J,hJL,?_⟩,⟨hxJ,hgt⟩⟩
            have b3:(J∩Set.Ioi a).Nonempty:=⟨x,hxJ,hgt⟩;simp[a3,haJ,b3]
        . exact⟨J,⟨J,hJL,by simp[a3,haJ]⟩,hxJ⟩
def D133 (ℓ : Set (R2)):Prop:=∃ a b c:ℝ,(a≠0\/b≠0)/\ℓ={p:R2 | a*p.1+b*p.2+c=0}
lemma D134 {l1 l2:Set (R2)} (h1_:D133 l1) (h2_:D133 l2)
    (hne:l1≠l2) {p q:R2} (hp1:p∈l1) (hp2:p∈l2) (hq1:q∈l1) (hq2:q∈l2) :
    p=q:=by
  obtain⟨a1_,b1,c1,a0,rfl⟩:=h1_;obtain⟨a2_,b2,c2,a1,rfl⟩:=h2_;simp only[Set.mem_ofPred_eq] at hp1 hp2 hq1 hq2;by_contra hpq
  have a2:a1_*b2-a2_*b1=0:=by
    have h1:a1_*(p.1-q.1)+b1*(p.2-q.2)=0:=by linarith
    have h2:a2_*(p.1-q.1)+b2*(p.2-q.2)=0:=by linarith
    have hx:(a1_*b2-a2_*b1)*(p.1-q.1)=0:=by linear_combination b2*h1-b1*h2
    have hy:(a1_*b2-a2_*b1)*(p.2-q.2)=0:=by linear_combination -a2_*h1+a1_*h2
    by_cases hdx:p.1-q.1=0
    . have hdy:p.2-q.2≠0:=fun h=>hpq (Prod.ext (sub_eq_zero.mp hdx) (sub_eq_zero.mp h));exact (mul_eq_zero.mp hy).resolve_right hdy
    . exact (mul_eq_zero.mp hx).resolve_right hdx
  apply hne;ext r;simp only[Set.mem_ofPred_eq]
  rcases a0 with ha1 | hb1 <;> rcases a1 with ha2 | hb2
  . constructor <;> intro hr
    . have:a1_*(a2_*r.1+b2*r.2+c2)=0:=by
        linear_combination a2_*hr-a2_*hp1+a1_*hp2+a2*(r.2-p.2)
      exact (mul_eq_zero.mp this).resolve_left ha1
    . have:a2_*(a1_*r.1+b1*r.2+c1)=0:=by
        linear_combination a1_*hr-a1_*hp2+a2_*hp1-a2*(r.2-p.2)
      exact (mul_eq_zero.mp this).resolve_left ha2
  . constructor <;> intro hr
    . have:a1_*(a2_*r.1+b2*r.2+c2)=0:=by
        linear_combination a2_*hr-a2_*hp1+a1_*hp2+a2*(r.2-p.2)
      exact (mul_eq_zero.mp this).resolve_left ha1
    . have:b2*(a1_*r.1+b1*r.2+c1)=0:=by
        linear_combination b1*hr-b1*hp2+b2*hp1+a2*(r.1-p.1)
      exact (mul_eq_zero.mp this).resolve_left hb2
  . constructor <;> intro hr
    . have:b1*(a2_*r.1+b2*r.2+c2)=0:=by
        linear_combination b2*hr-b2*hp1+b1*hp2-a2*(r.1-p.1)
      exact (mul_eq_zero.mp this).resolve_left hb1
    . have:a2_*(a1_*r.1+b1*r.2+c1)=0:=by
        linear_combination a1_*hr-a1_*hp2+a2_*hp1-a2*(r.2-p.2)
      exact (mul_eq_zero.mp this).resolve_left ha2
  . constructor <;> intro hr
    . have:b1*(a2_*r.1+b2*r.2+c2)=0:=by
        linear_combination b2*hr-b2*hp1+b1*hp2-a2*(r.1-p.1)
      exact (mul_eq_zero.mp this).resolve_left hb1
    . have:b2*(a1_*r.1+b1*r.2+c1)=0:=by
        linear_combination b1*hr-b1*hp2+b2*hp1+a2*(r.1-p.1)
      exact (mul_eq_zero.mp this).resolve_left hb2
lemma D135 {l:Set (R2)} (hl:D133 l):∃ (x0 y0 dx dy:ℝ),(dx≠0\/dy≠0) ∧ ∀ p:R2,p∈l↔∃ t:ℝ,p=(x0+t*dx,y0+t*dy):=by
  obtain⟨a,b,c,hab,rfl⟩:=hl
  rcases hab with ha | hb
  . refine⟨-c/a,0,-b,a,Or.inr ha,fun p=>?_⟩
    simp only[Set.mem_ofPred_eq,Prod.ext_iff,zero_add];constructor
    . intro h;refine⟨p.2/a,?_,by field_simp [ha]⟩
      have h1:a*p.1=-c-b*p.2:=by linarith
      field_simp [ha];linarith
    . rintro⟨t,hx,hy⟩;have hax:a*p.1=-c-t*a*b:=by rw[hx];field_simp [ha];ring
      linear_combination hax+b*hy
  . refine⟨0,-c/b,b,-a,Or.inl hb,fun p=>?_⟩
    simp only[Set.mem_ofPred_eq,Prod.ext_iff,zero_add];constructor
    . intro h;refine⟨p.1/b,by field_simp [hb],?_⟩
      have h1:b*p.2=-c-a*p.1:=by linarith
      field_simp [hb];linarith
    . rintro⟨t,hx,hy⟩;have hby:b*p.2=-c-t*a*b:=by rw[hy];field_simp [hb];ring
      linear_combination hby+a*hx
noncomputable def D136 (f:P2) (x₀ y₀ dx dy:ℝ):Polynomial ℝ:=MvPolynomial.eval₂Hom Polynomial.C
    ![Polynomial.C x₀+Polynomial.C dx*Polynomial.X,Polynomial.C y₀+Polynomial.C dy*Polynomial.X] f
lemma D137 (f:P2) (x0 y0 dx dy t:ℝ):(D136 f x0 y0 dx dy).eval t=D62 f (x0+t*dx) (y0+t*dy):=by
  induction f using MvPolynomial.induction_on with
  | C r=>simp[D136,D62]
  | add p q hp hq =>
    unfold D136 D62 at hp hq ⊢;rw[map_add,Polynomial.eval_add,map_add,hp,hq]
  | mul_X p i hp =>
    unfold D136 D62 at hp ⊢;rw[map_mul,Polynomial.eval_mul,map_mul,hp];congr 1;fin_cases i
    . simp only[Fin.zero_eta,MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,MvPolynomial.eval_X];ring
    . simp only[Fin.mk_one,MvPolynomial.eval₂Hom_X',Matrix.cons_val_one,Matrix.cons_val_fin_one,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,MvPolynomial.eval_X];ring
lemma D138 (f:P2) (x0 y0 dx dy:ℝ):(D136 f x0 y0 dx dy).natDegree<=f.totalDegree:=by
  classical
  have a0:∀ u v:ℝ,(Polynomial.C u+Polynomial.C v*Polynomial.X).natDegree<=1:=fun u v=>by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  conv_lhs=>unfold D136;rw[f.as_sum]
  rw[map_sum];refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm=>?_
  have hle:m 0+m 1<=f.totalDegree:=by have h2:=MvPolynomial.le_totalDegree hm;rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two] at h2;exact h2
  rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (fun _=>by simp)]
  simp only[Fin.prod_univ_two,map_mul,map_pow,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one];have hp1:((Polynomial.C x0+Polynomial.C dx*Polynomial.X)^m 0).natDegree<=m 0:=(Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m 0) (a0 x0 dx))
  have hp2:((Polynomial.C y0+Polynomial.C dy*Polynomial.X)^m 1).natDegree<=m 1:=(Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m 1) (a0 y0 dy))
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw[Polynomial.natDegree_C,zero_add];exact (Polynomial.natDegree_mul_le).trans ((add_le_add hp1 hp2).trans hle)
lemma D139 (f:P2) {l:Set (R2)}
    (hl:D133 l) (hnot:¬ l⊆{p | D62 f p.1 p.2=0}) :
    (∃ Z:Finset (R2),Z.card<=f.totalDegree/\∀ p∈l,D62 f p.1 p.2=0->p∈Z) ∧
    (∃ (K:ℕ) (C:Fin K->Set (R2)),K<=f.totalDegree+1 ∧ (∀ k,IsConnected (C k)) ∧
      (⋃ k,C k)=l∩{p | D62 f p.1 p.2≠0}):=by
  classical
  obtain⟨x0,y0,dx,dy,a0,a1⟩:=D135 hl;let φ : ℝ->R2:=fun t=>(x0+t*dx,y0+t*dy)
  have a2:Continuous φ:=(continuous_const.add (continuous_id.mul continuous_const)).prodMk
      (continuous_const.add (continuous_id.mul continuous_const))
  set q:=D136 f x0 y0 dx dy
  have a3:q≠0:=by intro h0;apply hnot;intro p hp;obtain⟨t,rfl⟩:=(a1 p).mp hp;change D62 f (x0+t*dx) (y0+t*dy)=0;rw[<- D137];change q.eval t=0;rw[h0,Polynomial.eval_zero]
  let E:Finset ℝ:=q.roots.toFinset;have a4:E.card<=f.totalDegree:=(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans (D138 f x0 y0 dx dy));constructor
  . refine⟨E.image φ,(card_image_le).trans a4,fun p hp hf0=>?_⟩
    obtain⟨t,rfl⟩:=(a1 p).mp hp;refine mem_image.mpr ⟨t,?_,rfl⟩
    rw[Multiset.mem_toFinset,Polynomial.mem_roots a3,Polynomial.IsRoot.def,D137];exact hf0
  . obtain⟨K,J,hK,a5,_,a6⟩:=D132 Set.univ Set.ordConnected_univ E;refine⟨K,fun k=>φ '' (J k),hK.trans (Nat.add_le_add_right a4 1),fun k=>(a5 k).image φ a2.continuousOn,?_⟩
    ext p;simp only[Set.mem_iUnion,Set.mem_image,Set.mem_inter_iff,Set.mem_ofPred_eq];constructor
    . rintro⟨k,t,htJ,rfl⟩;have a7:t∈Set.univ \ (E:Set ℝ):=by rw[<- a6];exact Set.mem_iUnion.mpr ⟨k,htJ⟩
      refine⟨(a1 _).mpr ⟨t,rfl⟩,fun hf0=>a7.2 ?_⟩
      change t∈E;rw[Multiset.mem_toFinset,Polynomial.mem_roots a3,Polynomial.IsRoot.def,D137];exact hf0
    . rintro⟨hpl,a8⟩;obtain⟨t,rfl⟩:=(a1 p).mp hpl
      have a9:t ∉ (E:Set ℝ):=by intro htE;have b0:q.eval t=0:=(Polynomial.mem_roots a3).mp (Multiset.mem_toFinset.mp htE);rw[D137] at b0;exact a8 b0
      have b1:t∈⋃ k,J k:=by rw[a6];exact⟨Set.mem_univ t,a9⟩
      rcases Set.mem_iUnion.mp b1 with ⟨k,htk⟩
      exact⟨k,t,htk,rfl⟩
lemma D140 {f:P2} (hf:f≠0):∃ p:R2,D62 f p.1 p.2≠0:=by
  let toP:P2 →+* PP:=MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.C Polynomial.X,Polynomial.X];let ofP:PP →+* P2:=Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)
  have a0:∀ g:P2,ofP (toP g)=g:=fun g=>by
    induction g using MvPolynomial.induction_on with
    | C r=>simp[toP,ofP]
    | add p q hp hq=>rw[map_add,map_add,hp,hq]
    | mul_X p i hp =>
      rw[map_mul,map_mul,hp];congr 1;fin_cases i <;> simp[toP,ofP]
  have hev:∀ (g:P2) (x y:ℝ),((toP g).map (evR x)).eval y=D62 g x y:=fun g x y=>by
    induction g using MvPolynomial.induction_on with
    | C r=>simp[toP,D62]
    | add p q hp hq =>
      unfold D62 at hp hq ⊢;rw[map_add,Polynomial.map_add,Polynomial.eval_add,map_add,hp,hq]
    | mul_X p i hp =>
      unfold D62 at hp ⊢;rw[map_mul,Polynomial.map_mul,Polynomial.eval_mul,map_mul,hp];congr 1;fin_cases i <;> simp[toP]
  have a1:toP f≠0:=fun h0=>hf (by rw[<- a0 f,h0,map_zero])
  obtain⟨k,hk⟩:∃ k,(toP f).coeff k≠0:=by by_contra hall;push Not at hall;exact a1 (Polynomial.ext fun k=>by rw[hall k,Polynomial.coeff_zero])
  obtain⟨x,hx⟩:∃ x:ℝ,((toP f).coeff k).eval x≠0:=by by_contra hall;push Not at hall;exact hk (Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun r _=>hall r))
  have a2:(toP f).map (evR x)≠0:=fun h0=>by have:=congrArg (fun P=>P.coeff k) h0;rw[Polynomial.coeff_map,Polynomial.coe_evalRingHom,Polynomial.coeff_zero] at this;exact hx this
  obtain⟨y,hy⟩:∃ y:ℝ,((toP f).map (evR x)).eval y≠0:=by by_contra hall;push Not at hall;exact a2 (Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun r _=>hall r))
  exact⟨(x,y),by rw[<- hev f x y];exact hy⟩
lemma D141 {f:P2} (hf:f≠0)
    (L:Finset (Set (R2))) (hL:∀ l∈L,D133 l/\l⊆{p | D62 f p.1 p.2=0}) :
    L.card<=f.totalDegree:=by
  classical
  obtain⟨p0,hp0⟩:=D140 hf
  choose a b c hab heq using fun (l:L)=>(hL l.1 l.2).1
  let a0:Finset ℝ:=L.attach.image fun l=>-a l/b l;have a1:∀ l∈L,p0 ∉ l:=fun l hl hmem=>hp0 ((hL l hl).2 hmem)
  let a2:L×L->ℝ:=fun ⟨l1,l2⟩ =>
    if h:∃ q,q∈l1.1/\q∈l2.1 then (h.choose.2-p0.2)/(h.choose.1-p0.1) else 0
  let a3:Finset ℝ:=(L.attach ×ˢ L.attach).image a2;obtain⟨m,hm⟩:=Infinite.exists_notMem_finset (a0∪a3);obtain⟨q,hq_def⟩:∃ q:Polynomial ℝ,q=D136 f p0.1 p0.2 1 m:=⟨_,rfl⟩
  have a4:q≠0:=by intro h0;have h1:=D137 f p0.1 p0.2 1 m 0;rw[<- hq_def,h0,Polynomial.eval_zero,zero_mul,zero_mul,add_zero,add_zero] at h1;exact hp0 h1.symm
  have a5:∀ l:L,a l+b l*m≠0:=by
    intro l h0
    by_cases hb:b l=0
    . rcases hab l with ha | hb'
      . simp[hb] at h0;exact ha h0
      . exact hb' hb
    . have a6:m=-a l/b l:=by rw[eq_div_iff hb];linarith
      apply hm;exact Finset.mem_union_left _ (mem_image.mpr ⟨l,Finset.mem_attach _ _,a6.symm⟩)
  have a7:∀ l:L,∃ t:ℝ,(p0.1+t*1,p0.2+t*m)∈l.1:=by
    intro l;let A:=a l;let B:=b l;let C:=c l;let T:=-(A*p0.1+B*p0.2+C)/(A+B*m);refine⟨T,?_⟩
    have hd:A+B*m≠0:=a5 l;have a8:(A+B*m)*T=-(A*p0.1+B*p0.2+C):=mul_div_cancel₀ _ hd;have a9:A*(p0.1+T*1)+B*(p0.2+T*m)+C=0:=by linear_combination a8
    rw[heq l];exact a9
  choose tOf hhit using a7
  have b0:∀ l:L,tOf l∈q.roots.toFinset:=by intro l;rw[Multiset.mem_toFinset,Polynomial.mem_roots a4,Polynomial.IsRoot.def,hq_def,D137];have hmem:(p0.1+tOf l*1,p0.2+tOf l*m)∈{p:R2 | D62 f p.1 p.2=0}:=(hL l.1 l.2).2 (hhit l);exact Set.mem_ofPred_eq.mp hmem
  have b1:Function.Injective tOf:=by
    intro l1 l2 b2;by_contra hne;have b3:l1.1≠l2.1:=fun h=>hne (Subtype.ext h);set pt:R2:=(p0.1+tOf l1*1,p0.2+tOf l1*m);have b4:pt∈l1.1:=hhit l1;have b5:pt∈l2.1:=by dsimp only[pt];rw[b2];exact hhit l2
    have hex:∃ r,r∈l1.1/\r∈l2.1:=⟨pt,b4,b5⟩
    have b6:hex.choose=pt:=D134 (hL l1.1 l1.2).1 (hL l2.1 l2.2).1 b3
        hex.choose_spec.1 hex.choose_spec.2 b4 b5
    have b7:tOf l1≠0:=by
      intro ht0;have:pt=p0:=by simp[pt,ht0]
      rw[this] at b4;exact a1 l1.1 l1.2 b4
    have a6:m=a2 (l1,l2):=by simp only[a2,dif_pos hex,b6,pt,mul_one,add_sub_cancel_left];field_simp [b7]
    apply hm;exact Finset.mem_union_right _ (mem_image.mpr ⟨(l1,l2),mem_product.mpr ⟨Finset.mem_attach _ _,Finset.mem_attach _ _⟩,a6.symm⟩)
  calc L.card=L.attach.card:=(Finset.card_attach).symm
    _=(L.attach.image tOf).card:=(card_image_of_injective _ b1).symm
    _<=q.roots.toFinset.card:=card_le_card fun t ht=>by
        rcases mem_image.mp ht with ⟨l,_,rfl⟩;exact b0 l
    _<=q.roots.card:=Multiset.toFinset_card_le _
    _<=q.natDegree:=Polynomial.card_roots' q
    _<=f.totalDegree:=by rw[hq_def];exact D138 f p0.1 p0.2 1 m
def D142:Prop:=∀ (A:Finset (R2)) (r:ℕ),1<=r →
    ∃ f:P2,f≠0/\f.totalDegree<=10*r ∧ ∀ U:Set (R2),IsConnected U->(∀ p∈U,D62 f p.1 p.2≠0) →
        (A.filter (·∈U)).card*r^2<=A.card
def D143:Prop:=∀ f:P2,f≠0 →
    ∃ (K:ℕ) (U:Fin K->Set (R2)),K<=f.totalDegree^2+1 ∧ (∀ k,IsOpen (U k)/\IsConnected (U k)) ∧ (Pairwise fun i j=>Disjoint (U i) (U j)) ∧ (⋃ k,U k)={p:R2 | D62 f p.1 p.2≠0}
set_option maxHeartbeats 400000 in
theorem D144 (hPart:D142) (hComp:D143)
    (P:Finset (R2)) (L:Finset (Set (R2))) (hL:∀ l∈L,D133 l) :
    let I:=(P ×ˢ L).filter fun pl=>pl.1∈pl.2
    (I.card:ℝ)<=500*((P.card:ℝ)^(2/3:ℝ)*(L.card:ℝ)^(2/3:ℝ) +
      (P.card:ℝ)+(L.card:ℝ)):=by
  classical
  intro I;set m:=P.card;set n:=L.card;have a0:I⊆P ×ˢ L:=filter_subset _ _
  have a1:∀ (P':Finset (R2)) (L':Finset (Set (R2))),L'⊆L →
      ((P' ×ˢ L').filter fun pl=>pl.1∈pl.2).card<=L'.card+P'.card^2:=by
    intro P' L' a2
    have h1:=D129 P' L' ((P' ×ˢ L').filter fun pl=>pl.1∈pl.2)
      (filter_subset _ _) 1 fun p1 _ p2 _ hne=>by
        refine card_le_one.mpr fun l1 h1 l2 h2=>?_
        simp only[mem_filter,mem_product] at h1 h2;by_contra hlne;exact hne (D134 (hL l1 (a2 h1.1)) (hL l2 (a2 h2.1)) hlne h1.2.1.2 h2.2.1.2 h1.2.2.2 h2.2.2.2)
    simpa using h1
  have a3:∀ (P':Finset (R2)) (L':Finset (Set (R2))),L'⊆L →
      ((P' ×ˢ L').filter fun pl=>pl.1∈pl.2).card<=P'.card+L'.card^2:=by
    intro P' L' a2
    have h1:=D130 P' L' ((P' ×ˢ L').filter fun pl=>pl.1∈pl.2)
      (filter_subset _ _) 1 fun l1 h1 l2 h2 hne=>by
        refine card_le_one.mpr fun p1 hp1 p2 hp2=>?_
        simp only[mem_filter,mem_product] at hp1 hp2
        exact D134 (hL l1 (a2 h1)) (hL l2 (a2 h2)) hne
          hp1.2.1.2 hp1.2.2.2 hp2.2.1.2 hp2.2.2.2
    simpa using h1
  have a4:(0:ℝ)<=(m:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ):=by positivity
  by_cases hcase1:m^2<=n
  . have a5:I.card<=2*n:=(a1 P L Subset.rfl).trans (by change n+m^2<=2*n;omega)
    have a6:(I.card:ℝ)<=2*(n:ℝ):=by exact_mod_cast a5
    linarith
  by_cases hcase2:n^2<=m
  . have a5:I.card<=2*m:=(a3 P L Subset.rfl).trans (by change m+n^2<=2*m;omega)
    have a6:(I.card:ℝ)<=2*(m:ℝ):=by exact_mod_cast a5
    linarith
  have a7:n < m^2:=not_le.mp hcase1;have a8:m < n^2:=not_le.mp hcase2
  have a9:0 < n:=by
    by_contra h0;have:n=0:=by omega
    rw[this] at a8;simp at a8
  have b0:0 < m:=by
    by_contra h0;have:m=0:=by omega
    rw[this] at a7;simp at a7
  have b1:∃ s:ℕ,m^2 < (s+1)^3*n:=⟨m,by
      have:m^2 < (m+1)^3:=by nlinarith
      nlinarith⟩
  let r:=Nat.find b1;have b2:m^2 < (r+1)^3*n:=Nat.find_spec b1
  have b3:1<=r:=by
    by_contra h0;have hr0:r=0:=by omega
    rw[hr0] at b2;simp at b2;omega
  have b4:r^3*n<=m^2:=by
    by_contra hgt;have:=Nat.find_min b1 (show r-1 < r by omega)
    rw[Nat.sub_add_cancel b3] at this;exact this (not_le.mp hgt)
  have b5:r^2<=m:=by
    by_contra hgt;have b6:m < r^2:=not_le.mp hgt
    have h1:m^3 < (r^3)^2:=by
      have b7:m^3 < (r^2)^3:=Nat.pow_lt_pow_left b6 (by norm_num)
      linarith [show (r^2)^3=(r^3)^2 by ring]
    have h2:(r^3)^2*n^2<=m^4:=by have:=Nat.mul_le_mul b4 b4;linarith [show r^3*n*(r^3*n)=(r^3)^2*n^2 by ring,show m^2*m^2=m^4 by ring]
    have h3:m^4 < m^3*n^2:=by
      rw[show m^4=m^3*m by ring]
      exact Nat.mul_lt_mul_of_pos_left a8 (by positivity)
    have h4:m^3*n^2 < (r^3)^2*n^2:=Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    omega
  obtain⟨f,b8,b9,c0⟩:=hPart P r b3;obtain⟨K,U,c1,c2,c3,c4⟩:=hComp f b8;let Zf:Set (R2):={p | D62 f p.1 p.2=0};let c5:=I.filter fun pl=>pl.1 ∉ Zf;let c6:=I.filter fun pl=>pl.1∈Zf/\¬ pl.2⊆Zf;let c7:=I.filter fun pl=>pl.1∈Zf/\pl.2⊆Zf
  have c8:I.card<=c5.card+c6.card+c7.card:=by
    have c9:I⊆c5∪c6∪c7:=by
      intro pl hpl;simp only[mem_union,c5,c6,c7,mem_filter]
      by_cases h1:pl.1∈Zf
      . by_cases h2:pl.2⊆Zf
        . right;exact⟨hpl,h1,h2⟩
        . left;right;exact⟨hpl,h1,h2⟩
      . left;left;exact⟨hpl,h1⟩
    exact (card_le_card c9).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have d0:c7.card<=101*m:=by
    let d1:=L.filter fun l=>l⊆Zf
    have d2:d1.card<=f.totalDegree:=D141 b8 d1 fun l hl =>
        ⟨hL l (mem_filter.mp hl).1,(mem_filter.mp hl).2⟩
    have d3:c7⊆(P ×ˢ d1).filter fun pl=>pl.1∈pl.2:=by intro ⟨p,l⟩ h;simp only[c7,I,d1,mem_filter,mem_product] at h ⊢;exact⟨⟨h.1.1.1,h.1.1.2,h.2.2⟩,h.1.2⟩
    have h1:=(card_le_card d3).trans (a3 P d1 (filter_subset _ _))
    have h2:d1.card^2<=100*r^2:=by have:d1.card<=10*r:=d2.trans b9;nlinarith
    nlinarith
  have d4:c6.card<=10*r*n:=by
    let d5:=L.filter fun l=>¬ l⊆Zf
    have d6:c6.card<=∑ l∈d5,(P.filter fun p=>p∈l/\p∈Zf).card:=by
      have c9:c6⊆d5.biUnion fun l=>(P.filter fun p=>p∈l/\p∈Zf).image fun p=>(p,l):=by intro ⟨p,l⟩ h;simp only[c6,I,d5,mem_filter,mem_product,mem_biUnion,mem_image,Prod.mk.injEq] at h ⊢;exact⟨l,⟨h.1.1.2,h.2.2⟩,p,⟨h.1.1.1,h.1.2,h.2.1⟩,rfl,rfl⟩
      refine (card_le_card c9).trans (card_biUnion_le.trans ?_)
      exact sum_le_sum fun l _=>card_image_le
    refine d6.trans ?_
    calc ∑ l∈d5,(P.filter fun p=>p∈l/\p∈Zf).card
        <= ∑ _l∈d5,10*r:=by
          refine sum_le_sum fun l hl=>?_
          have d7:=mem_filter.mp hl;obtain⟨⟨Z,hZcard,hZmem⟩,_⟩:=D139 f (hL l d7.1) d7.2;refine (card_le_card fun p hp=>?_).trans (hZcard.trans b9)
          have hp':=mem_filter.mp hp;exact hZmem p hp'.2.1 hp'.2.2
      _=d5.card*(10*r):=by rw[sum_const,smul_eq_mul]
      _<=n*(10*r):=Nat.mul_le_mul_right _ (card_filter_le _ _)
      _=10*r*n:=mul_comm _ _
  have d8:c5.card<=(10*r+1)*n+K*(m/r^2)^2:=by
    let d9:Fin K->Finset (R2):=fun k=>P.filter (·∈U k);let e0:Fin K->Finset (Set (R2)):=fun k=>L.filter fun l=>(l∩U k).Nonempty
    have e1:c5⊆(Finset.univ:Finset (Fin K)).biUnion fun k =>
        (d9 k ×ˢ e0 k).filter fun pl=>pl.1∈pl.2:=by
      intro ⟨p,l⟩ h;simp only[c5,I,mem_filter,mem_product] at h;have e2:p∈⋃ k,U k:=by rw[c4];exact h.2
      rcases Set.mem_iUnion.mp e2 with ⟨k,hpk⟩
      refine mem_biUnion.mpr ⟨k,mem_univ k,?_⟩
      simp only[mem_filter,mem_product,d9,e0];exact⟨⟨⟨h.1.1.1,hpk⟩,⟨h.1.1.2,⟨p,h.1.2,hpk⟩⟩⟩,h.1.2⟩
    have e3:c5.card<=∑ k:Fin K,((d9 k ×ˢ e0 k).filter fun pl=>pl.1∈pl.2).card:=(card_le_card e1).trans card_biUnion_le
    have e4 : ∑ k:Fin K,((d9 k ×ˢ e0 k).filter fun pl=>pl.1∈pl.2).card ≤
        ∑ k:Fin K,(e0 k).card+∑ k:Fin K,(d9 k).card^2:=by
      rw[<- sum_add_distrib];exact sum_le_sum fun k _=>a1 (d9 k) (e0 k) (filter_subset _ _)
    have e5 : ∑ k:Fin K,(d9 k).card^2<=K*(m/r^2)^2:=by
      have e6:∀ k:Fin K,(d9 k).card<=m/r^2:=fun k=>by
        have e7:∀ p∈U k,D62 f p.1 p.2≠0:=fun p hp=>by have:p∈⋃ j,U j:=Set.mem_iUnion.mpr ⟨k,hp⟩;rwa[c4] at this
        have e8:=c0 (U k) (c2 k).2 e7;exact (Nat.le_div_iff_mul_le (by positivity)).mpr e8
      calc ∑ k:Fin K,(d9 k).card^2
          <= ∑ _k:Fin K,(m/r^2)^2:=sum_le_sum fun k _=>Nat.pow_le_pow_left (e6 k) 2
        _=K*(m/r^2)^2:=by simp
    have e9 : ∑ k:Fin K,(e0 k).card<=(10*r+1)*n:=by
      have f0 : ∑ k:Fin K,(e0 k).card=∑ l∈L,(Finset.univ.filter fun k:Fin K=>(l∩U k).Nonempty).card:=by simp only[e0,card_filter];rw[sum_comm]
      rw[f0]
      calc ∑ l∈L,(Finset.univ.filter fun k:Fin K=>(l∩U k).Nonempty).card
          <= ∑ _l∈L,(10*r+1):=by
            refine sum_le_sum fun l hl=>?_
            by_cases hin:l⊆Zf
            . have f1:(Finset.univ.filter fun k:Fin K=>(l∩U k).Nonempty)=∅:=by
                rw[filter_eq_empty_iff];rintro k _ ⟨p,hpl,hpk⟩
                have f2:p∈{q | D62 f q.1 q.2≠0}:=by rw[<- c4];exact Set.mem_iUnion.mpr ⟨k,hpk⟩
                exact f2 (hin hpl)
              rw[f1,card_empty];exact Nat.zero_le _
            . obtain⟨_,⟨Kc,Cc,hKc,hCc_conn,hCc_union⟩⟩:=D139 f (hL l hl) hin
              have f3:∀ j:Fin Kc,∃ k:Fin K,Cc j⊆U k:=fun j =>
                D131 c4.symm c3
                  (fun k=>⟨U k,(c2 k).1,by
                    ext x;simp only[Set.mem_inter_iff,iff_self_and];intro hx;rw[<- c4];exact Set.mem_iUnion.mpr ⟨k,hx⟩⟩)
                  (hCc_conn j) (fun p hp=>by
                    have:p∈l∩{q | D62 f q.1 q.2≠0}:=by rw[<- hCc_union];exact Set.mem_iUnion.mpr ⟨j,hp⟩
                    exact this.2)
              choose idx hidx using f3
              have f4:(Finset.univ.filter fun k:Fin K=>(l∩U k).Nonempty)⊆Finset.univ.image idx:=by
                intro k hk;obtain⟨p,hpl,hpk⟩:=(mem_filter.mp hk).2
                have f2:p∈{q | D62 f q.1 q.2≠0}:=by rw[<- c4];exact Set.mem_iUnion.mpr ⟨k,hpk⟩
                have f5:p∈⋃ j,Cc j:=by rw[hCc_union];exact⟨hpl,f2⟩
                rcases Set.mem_iUnion.mp f5 with ⟨j,hpj⟩
                have f6:p∈U (idx j):=hidx j hpj
                have heq:idx j=k:=by by_contra hne;exact Set.disjoint_left.mp (c3 hne) f6 hpk
                exact mem_image.mpr ⟨j,mem_univ j,heq⟩
              calc (Finset.univ.filter fun k:Fin K=>(l∩U k).Nonempty).card
                  <= (Finset.univ.image idx).card:=card_le_card f4
                _<=(Finset.univ:Finset (Fin Kc)).card:=card_image_le
                _=Kc:=by simp
                _<=f.totalDegree+1:=hKc
                _<=10*r+1:=Nat.add_le_add_right b9 1
        _=n*(10*r+1):=by rw[sum_const,smul_eq_mul]
        _=(10*r+1)*n:=mul_comm _ _
    omega
  have f7:K<=101*r^2:=by
    have:f.totalDegree^2<=100*r^2:=by nlinarith
    have:1<=r^2:=by nlinarith
    omega
  have f8:I.card<=21*r*n+101*r^2*(m/r^2)^2+101*m:=by
    have h1:(10*r+1)*n+10*r*n<=21*r*n:=by nlinarith
    have h2:K*(m/r^2)^2<=101*r^2*(m/r^2)^2:=Nat.mul_le_mul_right _ f7;omega
  have f9:(0:ℝ) < m:=Nat.cast_pos.mpr b0;have g0:(0:ℝ) < n:=Nat.cast_pos.mpr a9;have g1:(0:ℝ) < r:=Nat.cast_pos.mpr (by omega)
  have g2:(r:ℝ)^3*(n:ℝ)<=(m:ℝ)^2:=by exact_mod_cast b4
  have g3:(m:ℝ)^2<=(8:ℝ)*(r:ℝ)^3*(n:ℝ):=by
    have h1:(m:ℝ)^2 < ((r:ℝ)+1)^3*(n:ℝ):=by exact_mod_cast b2
    have h2:((r:ℝ)+1)^3<=8*(r:ℝ)^3:=by
      have hr1:(1:ℝ)<=r:=by exact_mod_cast b3
      have b7:((r:ℝ)+1)^3<=(2*(r:ℝ))^3:=pow_le_pow_left₀ (by positivity) (by linarith) 3
      linarith [show (2*(r:ℝ))^3=8*(r:ℝ)^3 by ring]
    nlinarith
  set T:ℝ:=(m:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ)
  have g4:T^3=(m:ℝ)^2*(n:ℝ)^2:=by simp only[T,mul_pow];rw[<- Real.rpow_natCast ((m:ℝ)^_),<- Real.rpow_mul f9.le,<- Real.rpow_natCast ((n:ℝ)^_),<- Real.rpow_mul g0.le];norm_num
  have g5:(r:ℝ)*(n:ℝ)<=T:=by
    have g6:((r:ℝ)*(n:ℝ))^3<=T^3:=by rw[g4,mul_pow];nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) g6
  have g7:(m:ℝ)^2/(r:ℝ)^2<=4*T:=by
    have g6:((m:ℝ)^2/(r:ℝ)^2)^3<=(4*T)^3:=by
      rw[mul_pow,g4,div_pow,<- pow_mul,<- pow_mul];rw[div_le_iff₀ (by positivity)]
      have hsq:((m:ℝ)^2)^2<=(8*(r:ℝ)^3*(n:ℝ))^2:=pow_le_pow_left₀ (by positivity) g3 2
      have e8:(m:ℝ)^6<=64*(m:ℝ)^2*(n:ℝ)^2*(r:ℝ)^6:=by
        calc (m:ℝ)^6=(m:ℝ)^2*((m:ℝ)^2)^2:=by ring
          _<=(m:ℝ)^2*(8*(r:ℝ)^3*(n:ℝ))^2:=mul_le_mul_of_nonneg_left hsq (by positivity)
          _=64*(m:ℝ)^2*(n:ℝ)^2*(r:ℝ)^6:=by ring
      norm_num;linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) g6
  have g8:(r:ℝ)^2*((m/r^2:ℕ):ℝ)^2<=(m:ℝ)^2/(r:ℝ)^2:=by
    have h1:(m/r^2:ℕ)*r^2<=m:=Nat.div_mul_le_self m (r^2);have h2:((m/r^2:ℕ):ℝ)*(r:ℝ)^2<=(m:ℝ):=by exact_mod_cast h1
    have h3:((m/r^2:ℕ):ℝ)<=(m:ℝ)/(r:ℝ)^2:=(le_div_iff₀ (by positivity)).mpr h2
    have h4:(((m/r^2:ℕ):ℝ))^2<=((m:ℝ)/(r:ℝ)^2)^2:=pow_le_pow_left₀ (by positivity) h3 2
    calc (r:ℝ)^2*((m/r^2:ℕ):ℝ)^2
        <= (r:ℝ)^2*((m:ℝ)/(r:ℝ)^2)^2:=mul_le_mul_of_nonneg_left h4 (by positivity)
      _=(m:ℝ)^2/(r:ℝ)^2:=by field_simp [g1.ne']
  have g9:I.card<=21*(r*n)+101*(r^2*(m/r^2)^2)+101*m:=by simpa[mul_assoc] using f8
  have h5:(I.card:ℝ)<=21*((r:ℝ)*(n:ℝ))+101*((r:ℝ)^2*((m/r^2:ℕ):ℝ)^2)+101*(m:ℝ):=by have h6:(I.card:ℝ)<=((21*(r*n)+101*(r^2*(m/r^2)^2)+101*m:ℕ):ℝ):=Nat.cast_le.mpr g9;push_cast at h6;exact h6
  linarith
theorem D145 (hPart:D142) (hComp:D143)
    (P:Finset (R2)) (L:Finset (Set (R2))) (k:ℕ) (hk:2<=k)
    (hL:∀ l∈L,D133 l/\k<=(P.filter (·∈l)).card) :
    (L.card:ℝ)<=10^10*((P.card:ℝ)^2/(k:ℝ)^3+(P.card:ℝ)/(k:ℝ)):=by
  classical
  set m:=P.card;set n:=L.card;have a0:(0:ℝ) < k:=by positivity
  by_cases hn0:n=0
  . rw[hn0];simp;positivity
  have a1:(0:ℝ) < n:=Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  by_cases hk_small:k < 1000
  ·
    have a2:n<=m^2:=by
      have a3:∀ l∈L,∃ p∈P,∃ q∈P,p≠q/\p∈l/\q∈l:=fun l hl=>by
        have hge:1 < (P.filter (·∈l)).card:=by have:=(hL l hl).2;omega
        obtain⟨p,hp,q,hq,hne⟩:=Finset.one_lt_card.mp hge;exact⟨p,(mem_filter.mp hp).1,q,(mem_filter.mp hq).1,hne,(mem_filter.mp hp).2,(mem_filter.mp hq).2⟩
      choose p hp q hq hne hpl hql using fun l:L=>a3 l.1 l.2
      have a4:Function.Injective fun l:L=>(p l,q l):=by intro l1 l2 heq;have a5:p l1=p l2:=(Prod.mk.inj heq).1;have a6:q l1=q l2:=(Prod.mk.inj heq).2;by_contra hlne;exact hne l1 (D134 (hL l1.1 l1.2).1 (hL l2.1 l2.2).1 (fun h=>hlne (Subtype.ext h)) (hpl l1) (a5 ▸ hpl l2) (hql l1) (a6 ▸ hql l2))
      calc n=L.attach.card:=Finset.card_attach.symm
        _=(L.attach.image fun l=>(p l,q l)).card:=(card_image_of_injective _ a4).symm
        _<=(P ×ˢ P).card:=card_le_card fun x hx=>by
            rcases mem_image.mp hx with ⟨l,_,rfl⟩
            exact mem_product.mpr ⟨hp l,hq l⟩
        _=m^2:=by rw[card_product,sq]
    have h1:(n:ℝ)<=(m:ℝ)^2:=by exact_mod_cast a2
    have hk_le:(k:ℝ)<=1000:=by exact_mod_cast (le_of_lt hk_small)
    have hk3:(k:ℝ)^3<=10^9:=by
      have a7:(k:ℝ)^3<=1000^3:=pow_le_pow_left₀ (by positivity) hk_le 3
      linarith [show (1000:ℝ)^3=10^9 by norm_num]
    have a8:(m:ℝ)^2<=10^9*((m:ℝ)^2/(k:ℝ)^3):=by
      rw[mul_div_assoc',le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (m:ℝ)]
    have a9:(0:ℝ)<=(m:ℝ)/(k:ℝ):=by positivity
    linarith
  ·
    have b0:(1000:ℝ)<=k:=by exact_mod_cast (not_lt.mp hk_small)
    let I:=(P ×ˢ L).filter fun pl=>pl.1∈pl.2
    have b1:k*n<=I.card:=by
      have b2:I.card=∑ l∈L,(P.filter (·∈l)).card:=by
        have b3:I=L.biUnion fun l=>(P.filter (·∈l)).image fun p=>(p,l):=by
          ext ⟨p,l⟩;simp only[I,mem_filter,mem_product,mem_biUnion,mem_image,Prod.mk.injEq];constructor
          . rintro⟨⟨hp,hl⟩,b4⟩;exact⟨l,hl,p,⟨hp,b4⟩,rfl,rfl⟩
          . rintro⟨l',hl',p',⟨hp',b4⟩,rfl,rfl⟩;exact⟨⟨hp',hl'⟩,b4⟩
        rw[b3,Finset.card_biUnion]
        . apply sum_congr rfl;intro l _;exact card_image_of_injective _ fun a b h=>(Prod.mk.inj h).1
        . intro l1 _ l2 _ hne;change Disjoint _ _;rw[disjoint_left];intro x hx1 hx2
          rcases mem_image.mp hx1 with ⟨_,_,rfl⟩
          rcases mem_image.mp hx2 with ⟨_,_,h2⟩
          exact hne (Prod.mk.inj h2).2.symm
      rw[b2]
      calc k*n=∑ _l∈L,k:=by rw[sum_const,smul_eq_mul,mul_comm]
        _<=∑ l∈L,(P.filter (·∈l)).card:=sum_le_sum fun l hl=>(hL l hl).2
    have hST:=D144 hPart hComp P L fun l hl=>(hL l hl).1;have hkn:(k:ℝ)*(n:ℝ)<=500*((m:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ)+m+n):=(by exact_mod_cast b1:(k:ℝ)*n<=I.card).trans hST
    have b5:(k:ℝ)*(n:ℝ)/2<=500*((m:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ))+500*m:=by nlinarith
    by_cases hdom:500*(m:ℝ)<=500*((m:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ))
    . have h1:(k:ℝ)*(n:ℝ)<=2000*((m:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ)):=by linarith
      have b6:(0:ℝ)<=m:=Nat.cast_nonneg m;have b7:((k:ℝ)*(n:ℝ))^3<=(2000*((m:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ)))^3:=pow_le_pow_left₀ (by positivity) h1 3
      have b8:(2000*((m:ℝ)^(2/3:ℝ)*(n:ℝ)^(2/3:ℝ)))^3=8*10^9*(m:ℝ)^2*(n:ℝ)^2:=by rw[mul_pow,mul_pow,<- Real.rpow_natCast ((m:ℝ)^_),<- Real.rpow_mul b6,<- Real.rpow_natCast ((n:ℝ)^_),<- Real.rpow_mul a1.le];norm_num;ring
      rw[b8,mul_pow] at b7
      have b9:(n:ℝ)<=8*10^9*((m:ℝ)^2/(k:ℝ)^3):=by
        rw[mul_div_assoc',le_div_iff₀ (by positivity)]
        have c0:(n:ℝ)^2*((n:ℝ)*(k:ℝ)^3)<=(n:ℝ)^2*(8*10^9*(m:ℝ)^2):=by linarith
        exact le_of_mul_le_mul_left c0 (by positivity)
      have c1:(0:ℝ)<=(m:ℝ)^2/(k:ℝ)^3:=by positivity
      have c2:(0:ℝ)<=(m:ℝ)/(k:ℝ):=by positivity
      linarith
    . have h1:(k:ℝ)*(n:ℝ)<=2000*(m:ℝ):=by linarith
      have b9:(n:ℝ)<=2000*((m:ℝ)/(k:ℝ)):=by rw[mul_div_assoc',le_div_iff₀ a0];linarith
      have c1:(0:ℝ)<=(m:ℝ)^2/(k:ℝ)^3:=by positivity
      have c2:(0:ℝ)<=(m:ℝ)/(k:ℝ):=by positivity
      linarith
def D146:Prop:=∀ (f:P2),f≠0 →
    ∀ (A:Finset (R2)) (r:ℕ),1<=r →
      ∃ (B X:Finset (R2)) (K:ℕ) (γ : Fin K->Set (R2)),B.card<=f.totalDegree^2 ∧ X.card<=r^2 ∧ Disjoint A X ∧ K<=2*f.totalDegree^2+r^2 ∧ (Pairwise fun i j=>Disjoint (γ i) (γ j)) ∧ (⋃ k,γ k)={p:R2 | D62 f p.1 p.2=0} \ ((B:Set (R2))∪(X:Set (R2))) ∧ (∀ k,∃ O:Set (R2),IsOpen O ∧ γ k=O∩({p:R2 | D62 f p.1 p.2=0} \ ((B:Set (R2))∪(X:Set (R2))))) ∧
        (∀ k,∃ (I:Set ℝ) (φ : ℝ->R2),Set.OrdConnected I/\ContinuousOn φ I/\Set.InjOn φ I/\φ '' I=γ k) ∧
        (∀ k,(A.filter (·∈γ k)).card<=A.card/r^2+1) ∧
        (∀ h:P2,h≠0 → ∃ Z:Finset (R2),Z.card<=f.totalDegree*h.totalDegree ∧ ∀ k,(∀ p∈γ k,D62 h p.1 p.2=0) ∨ (∀ p∈γ k,D62 h p.1 p.2=0->p∈Z))
structure D147 where
  L0:P2
  L1:P2
  L2:P2
  M0:P2
  M1:P2
  M2:P2
  hL0_ne:L0≠0
  hM0_ne:M0≠0
  hL0_deg:L0.totalDegree<=1
  hL1_deg:L1.totalDegree<=1
  hL2_deg:L2.totalDegree<=1
  hM0_deg:M0.totalDegree<=1
  hM1_deg:M1.totalDegree<=1
  hM2_deg:M2.totalDegree<=1
  hinv_right:∀ p:R2,D62 L0 p.1 p.2≠0 →
    let q:R2:=(D62 L1 p.1 p.2/D62 L0 p.1 p.2,D62 L2 p.1 p.2/D62 L0 p.1 p.2)
    D62 M0 q.1 q.2≠0 ∧
    D62 M1 q.1 q.2/D62 M0 q.1 q.2=p.1 ∧
    D62 M2 q.1 q.2/D62 M0 q.1 q.2=p.2
  hinv_left:∀ q:R2,D62 M0 q.1 q.2≠0 →
    let p:R2:=(D62 M1 q.1 q.2/D62 M0 q.1 q.2,D62 M2 q.1 q.2/D62 M0 q.1 q.2)
    D62 L0 p.1 p.2≠0 ∧
    D62 L1 p.1 p.2/D62 L0 p.1 p.2=q.1 ∧
    D62 L2 p.1 p.2/D62 L0 p.1 p.2=q.2
noncomputable def D147.apply (T:D147) (p:R2):R2:=(D62 T.L1 p.1 p.2/D62 T.L0 p.1 p.2,D62 T.L2 p.1 p.2/D62 T.L0 p.1 p.2)
noncomputable def D147.symm (T:D147):D147 :=
  { L0:=T.M0,L1:=T.M1,L2:=T.M2,M0:=T.L0,M1:=T.L1,M2:=T.L2,
    hL0_ne:=T.hM0_ne,hM0_ne:=T.hL0_ne,
    hL0_deg:=T.hM0_deg,hL1_deg:=T.hM1_deg,hL2_deg:=T.hM2_deg,
    hM0_deg:=T.hL0_deg,hM1_deg:=T.hL1_deg,hM2_deg:=T.hL2_deg,
    hinv_right:=T.hinv_left,hinv_left:=T.hinv_right }
lemma D147.continuousOn_apply (T:D147):ContinuousOn T.apply {p:R2 | D62 T.L0 p.1 p.2≠0}:=((D63 T.L1).continuousOn.div (D63 T.L0).continuousOn fun _ h=>h).prodMk
    ((D63 T.L2).continuousOn.div (D63 T.L0).continuousOn fun _ h=>h)
lemma D147.apply_symm_apply (T:D147) {p:R2}
    (hp:D62 T.L0 p.1 p.2≠0) :
    D62 T.M0 (T.apply p).1 (T.apply p).2≠0/\T.symm.apply (T.apply p)=p:=by
  have h:=T.hinv_right p hp;exact⟨h.1,Prod.ext h.2.1 h.2.2⟩
lemma D147.symm_apply_apply (T:D147) {q:R2}
    (hq:D62 T.M0 q.1 q.2≠0) :
    D62 T.L0 (T.symm.apply q).1 (T.symm.apply q).2≠0/\T.apply (T.symm.apply q)=q:=by
  have h:=T.hinv_left q hq;exact⟨h.1,Prod.ext h.2.1 h.2.2⟩
noncomputable def D148 (T:D147) (f:P2) :
    P2 :=
  ∑ m∈f.support,MvPolynomial.C (MvPolynomial.coeff m f)*T.L1^m 0*T.L2^m 1*T.L0^(f.totalDegree-(m 0+m 1))
lemma D149 (T:D147) (f:P2):(D148 T f).totalDegree<=f.totalDegree:=by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm=>?_)
  have hle:m 0+m 1<=f.totalDegree:=by have h2:=MvPolynomial.le_totalDegree hm;rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two] at h2;exact h2
  have h1:(T.L1^m 0).totalDegree<=m 0:=(MvPolynomial.totalDegree_pow _ _).trans (by have:=Nat.mul_le_mul_left (m 0) T.hL1_deg;omega)
  have h2:(T.L2^m 1).totalDegree<=m 1:=(MvPolynomial.totalDegree_pow _ _).trans (by have:=Nat.mul_le_mul_left (m 1) T.hL2_deg;omega)
  have h0:(T.L0^(f.totalDegree-(m 0+m 1))).totalDegree<=f.totalDegree-(m 0+m 1):=(MvPolynomial.totalDegree_pow _ _).trans
      (by have:=Nat.mul_le_mul_left (f.totalDegree-(m 0+m 1)) T.hL0_deg;omega)
  have hc1:(MvPolynomial.C (MvPolynomial.coeff m f)*T.L1^m 0).totalDegree<=m 0:=(MvPolynomial.totalDegree_mul _ _).trans (by rw[MvPolynomial.totalDegree_C,zero_add];exact h1)
  have hc2:(MvPolynomial.C (MvPolynomial.coeff m f)*T.L1^m 0*T.L2^m 1).totalDegree<=m 0+m 1:=(MvPolynomial.totalDegree_mul _ _).trans (add_le_add hc1 h2);exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add hc2 h0).trans (by omega))
lemma D150 (T:D147) (f:P2)
    {p:R2} (hp:D62 T.L0 p.1 p.2≠0) :
    D62 (D148 T f) p.1 p.2 =
      D62 T.L0 p.1 p.2^f.totalDegree*D62 f (T.apply p).1 (T.apply p).2:=by
  unfold D148
  have a0:D62 (∑ m∈f.support,MvPolynomial.C (MvPolynomial.coeff m f)*T.L1^m 0*T.L2^m 1*T.L0^(f.totalDegree-(m 0+m 1))) p.1 p.2=∑ m∈f.support,MvPolynomial.coeff m f*D62 T.L1 p.1 p.2^m 0*D62 T.L2 p.1 p.2^m 1*D62 T.L0 p.1 p.2^(f.totalDegree-(m 0+m 1)):=by simp[D62]
  rw[a0]
  have a1:D62 f (T.apply p).1 (T.apply p).2=∑ m∈f.support,MvPolynomial.coeff m f*(D62 T.L1 p.1 p.2/D62 T.L0 p.1 p.2)^m 0*(D62 T.L2 p.1 p.2/D62 T.L0 p.1 p.2)^m 1:=by
    conv_lhs=>unfold D62;rw[f.as_sum]
    rw[map_sum];apply sum_congr rfl;intro m _;rw[MvPolynomial.monomial_eq,map_mul,Finsupp.prod_fintype _ _ (fun _=>by simp),Fin.prod_univ_two]
    simp[D147.apply,mul_assoc]
  rw[a1,mul_sum];apply sum_congr rfl;intro m hm
  have hle:m 0+m 1<=f.totalDegree:=by have h2:=MvPolynomial.le_totalDegree hm;rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two] at h2;exact h2
  have a2:D62 T.L0 p.1 p.2^f.totalDegree=D62 T.L0 p.1 p.2^m 0*D62 T.L0 p.1 p.2^m 1*D62 T.L0 p.1 p.2^(f.totalDegree-(m 0+m 1)):=by rw[<- pow_add,<- pow_add,Nat.add_sub_of_le hle]
  rw[div_pow,div_pow,a2];field_simp [hp]
lemma D151 (T:D147) {f:P2} (hf:f≠0):D148 T f≠0:=by
  have a0:f*T.M0≠0:=mul_ne_zero hf T.hM0_ne;obtain⟨q,hq⟩:=D140 a0
  have hq':D62 f q.1 q.2*D62 T.M0 q.1 q.2≠0:=by simpa[D62] using hq
  have hqf:D62 f q.1 q.2≠0:=left_ne_zero_of_mul hq';have hqM:D62 T.M0 q.1 q.2≠0:=right_ne_zero_of_mul hq';obtain⟨hpL,hTp⟩:=T.symm_apply_apply hqM;intro h0;have hev:=D150 T f hpL;rw[h0,hTp] at hev;have hl0:D62 (0:P2) (T.symm.apply q).1 (T.symm.apply q).2=0:=by simp[D62]
  rw[hl0] at hev;exact mul_ne_zero (pow_ne_zero _ hpL) hqf hev.symm
lemma D152 (T:D147) {f:P2} (hf:f≠0)
    {K_U K_g:ℕ} (U:Fin K_U->Set (R2)) (γ : Fin K_g->Set (R2))
    (hU_open:∀ j,IsOpen (U j))
    (hU_disj:Pairwise fun i j=>Disjoint (U i) (U j))
    (hU_union:(⋃ j,U j)={p:R2 | D62 f p.1 p.2≠0})
    (hγ_disj:Pairwise fun i j=>Disjoint (γ i) (γ j))
    (hγ_param:∀ k,∃ (I:Set ℝ) (φ : ℝ->R2),Set.OrdConnected I/\ContinuousOn φ I/\Set.InjOn φ I/\φ '' I=γ k)
    (hγ_dich:∀ h:P2,h≠0 → ∃ Z:Finset (R2),Z.card<=f.totalDegree*h.totalDegree ∧ ∀ k,(∀ p∈γ k,D62 h p.1 p.2=0) ∨ (∀ p∈γ k,D62 h p.1 p.2=0->p∈Z)) :
    ((Finset.univ:Finset (Fin K_g×Fin K_U)).filter fun kj =>
      ∃ p∈γ kj.1,D62 T.L0 p.1 p.2≠0/\T.apply p∈U kj.2).card ≤
      K_g+f.totalDegree*(f.totalDegree+1):=by
  classical
  set h:=T.L0*D148 T f;have a0:h≠0:=mul_ne_zero T.hL0_ne (D151 T hf)
  have a1:h.totalDegree<=f.totalDegree+1:=by change (T.L0*D148 T f).totalDegree<=f.totalDegree+1;have h1:=MvPolynomial.totalDegree_mul T.L0 (D148 T f);have h2:=T.hL0_deg;have h3:=D149 T f;omega
  obtain⟨Z,a2,a3⟩:=hγ_dich h a0
  have a4:((Finset.univ:Finset (Fin K_g×Fin K_U)).filter fun kj =>
      ∃ p∈γ kj.1,D62 T.L0 p.1 p.2≠0/\T.apply p∈U kj.2) =
      (Finset.univ:Finset (Fin K_g)).biUnion fun k =>
        ((Finset.univ:Finset (Fin K_U)).filter fun j =>
          ∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈U j).image fun j=>(k,j):=by
    ext ⟨k,j⟩;simp[mem_biUnion,mem_image]
  rw[a4];refine (card_biUnion_le).trans ?_
  have a5:∀ k:Fin K_g,(((Finset.univ:Finset (Fin K_U)).filter fun j =>
        ∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈U j).image fun j=>(k,j)).card ≤
      (Z.filter (·∈γ k)).card+1:=by
    intro k;refine card_image_le.trans ?_
    rcases a3 k with hall0 | hfin0
    ·
      have a6:((Finset.univ:Finset (Fin K_U)).filter fun j =>
          ∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈U j)=∅:=by
        rw[filter_eq_empty_iff];rintro j _ ⟨p,hpg,a7,a8⟩
        have a9:D62 f (T.apply p).1 (T.apply p).2≠0:=by have:T.apply p∈⋃ j',U j':=Set.mem_iUnion.mpr ⟨j,a8⟩;rw[hU_union] at this;exact this
        have hh0:D62 h p.1 p.2=0:=hall0 p hpg
        have b0:D62 T.L0 p.1 p.2*D62 (D148 T f) p.1 p.2=0:=by simpa[h,D62] using hh0
        rw[D150 T f a7] at b0;exact mul_ne_zero a7 (mul_ne_zero (pow_ne_zero _ a7) a9) b0
      rw[a6,card_empty];exact Nat.zero_le _
    . obtain⟨I,φ,b1,b2,b3,b4⟩:=hγ_param k;set Z_k:=Z.filter fun p=>p∈γ k/\D62 h p.1 p.2=0
      have b5:∀ p∈Z_k,∃ t∈I,φ t=p:=fun p hp=>by have hpg:p∈γ k:=(mem_filter.mp hp).2.1;rw[<- b4] at hpg;exact hpg
      let E:Finset ℝ:=Z_k.attach.image fun p=>(b5 p.1 p.2).choose
      have b6:E.card<=(Z.filter (·∈γ k)).card:=by
        calc E.card<=Z_k.attach.card:=card_image_le
          _=Z_k.card:=Finset.card_attach
          _<=(Z.filter (·∈γ k)).card:=card_le_card fun p hp =>
              mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
      obtain⟨M,J,b7,b8,_,b9⟩:=D132 I b1 E
      have c0:∀ m:Fin M,∃ j:Fin K_U,(T.apply ∘ φ) '' J m⊆U j:=by
        intro m
        have c1:J m⊆I:=fun t ht=>by have:t∈⋃ m',J m':=Set.mem_iUnion.mpr ⟨m,ht⟩;rw[b9] at this;exact this.1
        have c2:∀ t∈J m,D62 h (φ t).1 (φ t).2≠0:=by
          intro t ht hh0;have htI:t∈I:=c1 ht;have c3 : φ t∈γ k:=by rw[<- b4];exact⟨t,htI,rfl⟩
          have c4 : φ t∈Z:=hfin0 (φ t) c3 hh0;have c5 : φ t∈Z_k:=mem_filter.mpr ⟨c4,c3,hh0⟩;have c6:(b5 (φ t) c5).choose=t:=b3 (b5 (φ t) c5).choose_spec.1 htI (b5 (φ t) c5).choose_spec.2;have c7:t∈E:=mem_image.mpr ⟨⟨φ t,c5⟩,Finset.mem_attach _ _,c6⟩;have c8:t∈I \ (E:Set ℝ):=by rw[<- b9];exact Set.mem_iUnion.mpr ⟨m,ht⟩
          exact c8.2 c7
        have c9:∀ t∈J m,D62 T.L0 (φ t).1 (φ t).2≠0:=fun t ht h0 =>
          c2 t ht (by dsimp only[h];unfold D62 at h0 ⊢;rw[map_mul,h0,zero_mul])
        have d0:∀ t∈J m,D62 f (T.apply (φ t)).1 (T.apply (φ t)).2≠0:=by
          intro t ht hf0;apply c2 t ht
          have:D62 h (φ t).1 (φ t).2=D62 T.L0 (φ t).1 (φ t).2*D62 (D148 T f) (φ t).1 (φ t).2:=by simp[h,D62]
          rw[this,D150 T f (c9 t ht),hf0,mul_zero,mul_zero]
        have d1:ContinuousOn (T.apply ∘ φ) (J m):=T.continuousOn_apply.comp (b2.mono c1) (fun t ht=>c9 t ht)
        exact D131 hU_union.symm hU_disj
          (fun j=>⟨U j,hU_open j,by
            ext q;simp only[Set.mem_inter_iff,Set.mem_ofPred_eq];exact⟨fun hqj=>⟨hqj,by have:q∈⋃ i,U i:=Set.mem_iUnion.mpr ⟨j,hqj⟩;rwa[hU_union] at this⟩,fun h=>h.1⟩⟩)
          ((b8 m).image _ d1)
          (by rintro _ ⟨t,ht,rfl⟩;exact d0 t ht)
      choose jOf hjOf using c0
      have d2:((Finset.univ:Finset (Fin K_U)).filter fun j =>
          ∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈U j)⊆Finset.univ.image jOf:=by
        intro j hj;obtain⟨p,hpg,a7,a8⟩:=(mem_filter.mp hj).2;rw[<- b4] at hpg;obtain⟨t,htI,rfl⟩:=hpg
        have a9:D62 f (T.apply (φ t)).1 (T.apply (φ t)).2≠0:=by have:T.apply (φ t)∈⋃ j',U j':=Set.mem_iUnion.mpr ⟨j,a8⟩;rw[hU_union] at this;exact this
        have d3:t ∉ E:=by
          intro htE
          rcases mem_image.mp htE with ⟨⟨q,hq⟩,_,hqt⟩
          have d4 : φ t=q:=by rw[<- hqt];exact (b5 q hq).choose_spec.2
          have hh0:D62 h (φ t).1 (φ t).2=0:=d4 ▸ (mem_filter.mp hq).2.2
          have b0:D62 T.L0 (φ t).1 (φ t).2*D62 (D148 T f) (φ t).1 (φ t).2=0:=by simpa[h,D62] using hh0
          rw[D150 T f a7] at b0;exact mul_ne_zero a7 (mul_ne_zero (pow_ne_zero _ a7) a9) b0
        have d5:t∈⋃ m,J m:=by rw[b9];exact⟨htI,d3⟩
        obtain⟨m,hm⟩:=Set.mem_iUnion.mp d5;have d6:T.apply (φ t)∈U (jOf m):=hjOf m ⟨t,hm,rfl⟩
        have d7:jOf m=j:=by by_contra hne;exact Set.disjoint_left.mp (hU_disj hne) d6 a8
        exact mem_image.mpr ⟨m,mem_univ m,d7⟩
      calc _<=(Finset.univ.image jOf).card:=card_le_card d2
        _<=M:=card_image_le.trans (by simp)
        _<=E.card+1:=b7
        _<=(Z.filter (·∈γ k)).card+1:=by omega
  calc ∑ k:Fin K_g,(((Finset.univ:Finset (Fin K_U)).filter fun j =>
          ∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈U j).image fun j=>(k,j)).card
      <= ∑ k:Fin K_g,((Z.filter (·∈γ k)).card+1):=sum_le_sum fun k _=>a5 k
    _=(∑ k:Fin K_g,(Z.filter (·∈γ k)).card)+K_g:=by rw[sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    _<=Z.card+K_g:=by
        have d8 : ∑ k:Fin K_g,(Z.filter (·∈γ k)).card<=Z.card:=by
          rw[<- Finset.card_biUnion]
          . exact card_le_card fun p hp=>by
              rcases mem_biUnion.mp hp with ⟨k,_,hk⟩;exact (mem_filter.mp hk).1
          . intro k1 _ k2 _ hne;change Disjoint _ _;rw[disjoint_left];intro p hp1 hp2;exact Set.disjoint_left.mp (hγ_disj hne) (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
        omega
    _<=K_g+f.totalDegree*(f.totalDegree+1):=by have h1:f.totalDegree*h.totalDegree<=f.totalDegree*(f.totalDegree+1):=Nat.mul_le_mul_left _ a1;omega
lemma D153 (hComp:D143)
    (T:D147) {f:P2} (hf:f≠0)
    {K_U:ℕ} (U:Fin K_U->Set (R2))
    (hU_open:∀ j,IsOpen (U j))
    (hU_disj:Pairwise fun i j=>Disjoint (U i) (U j))
    (hU_union:(⋃ j,U j)={p:R2 | D62 f p.1 p.2≠0}) :
    ((Finset.univ:Finset (Fin K_U×Fin K_U)).filter fun ij =>
      ∃ p∈U ij.1,D62 T.L0 p.1 p.2≠0/\T.apply p∈U ij.2).card ≤
      (2*f.totalDegree+1)^2+1:=by
  classical
  set F:=f*T.L0*D148 T f;have a0:F≠0:=mul_ne_zero (mul_ne_zero hf T.hL0_ne) (D151 T hf)
  have a1:F.totalDegree<=2*f.totalDegree+1:=by change (f*T.L0*D148 T f).totalDegree<=2*f.totalDegree+1;have h1:=MvPolynomial.totalDegree_mul (f*T.L0) (D148 T f);have h2:=MvPolynomial.totalDegree_mul f T.L0;have h3:=T.hL0_deg;have h4:=D149 T f;omega
  obtain⟨M,W,a2,a3,_,a4⟩:=hComp F a0
  have a5:∀ m:Fin M,∃ ij:Fin K_U×Fin K_U,W m⊆U ij.1/\T.apply '' W m⊆U ij.2:=by
    intro m
    have a6:∀ p∈W m,D62 F p.1 p.2≠0:=fun p hp=>by have:p∈⋃ m',W m':=Set.mem_iUnion.mpr ⟨m,hp⟩;rw[a4] at this;exact this
    have a7:∀ p∈W m,D62 f p.1 p.2≠0:=fun p hp h0 =>
      a6 p hp (by dsimp only[F];unfold D62 at h0 ⊢;rw[map_mul,map_mul,h0,zero_mul,zero_mul])
    have a8:∀ p∈W m,D62 T.L0 p.1 p.2≠0:=fun p hp h0 =>
      a6 p hp (by dsimp only[F];unfold D62 at h0 ⊢;rw[map_mul,map_mul,h0,mul_zero,zero_mul])
    have a9:∀ p∈W m,D62 f (T.apply p).1 (T.apply p).2≠0:=fun p hp h0=>by
      apply a6 p hp
      have:D62 F p.1 p.2=D62 f p.1 p.2*D62 T.L0 p.1 p.2*D62 (D148 T f) p.1 p.2:=by simp[F,D62]
      rw[this,D150 T f (a8 p hp),h0,mul_zero,mul_zero]
    have b0:∀ j,∃ V,IsOpen V/\U j=V∩{p | D62 f p.1 p.2≠0}:=fun j =>
      ⟨U j,hU_open j,by
        ext q;simp only[Set.mem_inter_iff,Set.mem_ofPred_eq];exact⟨fun hqj=>⟨hqj,by have:q∈⋃ i,U i:=Set.mem_iUnion.mpr ⟨j,hqj⟩;rwa[hU_union] at this⟩,fun h=>h.1⟩⟩
    obtain⟨i,hi⟩:=D131 hU_union.symm hU_disj b0 (a3 m).2 a7;have b1:IsConnected (T.apply '' W m):=(a3 m).2.image T.apply (T.continuousOn_apply.mono a8)
    obtain⟨j,hj⟩:=D131 hU_union.symm hU_disj b0 b1
      (by rintro _ ⟨p,hp,rfl⟩;exact a9 p hp)
    exact⟨(i,j),hi,hj⟩
  choose ijOf hijOf using a5
  have b2:((Finset.univ:Finset (Fin K_U×Fin K_U)).filter fun ij =>
      ∃ p∈U ij.1,D62 T.L0 p.1 p.2≠0/\T.apply p∈U ij.2)⊆Finset.univ.image ijOf:=by
    intro ⟨i,j⟩ hij;obtain⟨p,b3,b4,b5⟩:=(mem_filter.mp hij).2
    have hpf:D62 f p.1 p.2≠0:=by have:p∈⋃ i',U i':=Set.mem_iUnion.mpr ⟨i,b3⟩;rwa[hU_union] at this
    have b6:D62 f (T.apply p).1 (T.apply p).2≠0:=by have:T.apply p∈⋃ j',U j':=Set.mem_iUnion.mpr ⟨j,b5⟩;rwa[hU_union] at this
    have hpF:D62 F p.1 p.2≠0:=by
      have:D62 F p.1 p.2=D62 f p.1 p.2*D62 T.L0 p.1 p.2*D62 (D148 T f) p.1 p.2:=by simp[F,D62]
      rw[this,D150 T f b4];exact mul_ne_zero (mul_ne_zero hpf b4) (mul_ne_zero (pow_ne_zero _ b4) b6)
    have hpW:p∈⋃ m,W m:=by rw[a4];exact hpF
    obtain⟨m,hm⟩:=Set.mem_iUnion.mp hpW
    have b7:(ijOf m).1=i:=by by_contra hne;exact Set.disjoint_left.mp (hU_disj hne) ((hijOf m).1 hm) b3
    have b8:(ijOf m).2=j:=by by_contra hne;exact Set.disjoint_left.mp (hU_disj hne) ((hijOf m).2 ⟨p,hm,rfl⟩) b5
    exact mem_image.mpr ⟨m,mem_univ m,Prod.ext b7 b8⟩
  calc _<=(Finset.univ.image ijOf).card:=card_le_card b2
    _<=M:=card_image_le.trans (by simp)
    _<=F.totalDegree^2+1:=a2
    _<=(2*f.totalDegree+1)^2+1:=by nlinarith
lemma D154 (T:D147) {f:P2} (hf:f≠0)
    {B X:Finset (R2)} {K_g:ℕ} (γ : Fin K_g->Set (R2))
    (hγ_disj:Pairwise fun i j=>Disjoint (γ i) (γ j))
    (hγ_union:(⋃ k,γ k)={p:R2 | D62 f p.1 p.2=0} \ ((B:Set (R2))∪(X:Set (R2))))
    (hγ_open:∀ k,∃ O:Set (R2),IsOpen O ∧ γ k=O∩({p:R2 | D62 f p.1 p.2=0} \ ((B:Set (R2))∪(X:Set (R2)))))
    (hγ_param:∀ k,∃ (I:Set ℝ) (φ : ℝ->R2),Set.OrdConnected I/\ContinuousOn φ I/\Set.InjOn φ I/\φ '' I=γ k)
    (hγ_dich:∀ h:P2,h≠0 → ∃ Z:Finset (R2),Z.card<=f.totalDegree*h.totalDegree ∧ ∀ k,(∀ p∈γ k,D62 h p.1 p.2=0) ∨ (∀ p∈γ k,D62 h p.1 p.2=0->p∈Z)) :
    ((Finset.univ:Finset (Fin K_g×Fin K_g)).filter fun kl =>
      ∃ p∈γ kl.1,D62 T.L0 p.1 p.2≠0/\T.apply p∈γ kl.2).card ≤
      K_g+f.totalDegree^2+f.totalDegree+B.card+X.card:=by
  classical
  obtain⟨Z1,a0,a1⟩:=hγ_dich T.L0 T.hL0_ne;obtain⟨Z2,a2,a3⟩:=hγ_dich (D148 T f) (D151 T hf);let a4:Finset (R2):=((B∪X).filter fun q=>D62 T.M0 q.1 q.2≠0).image T.symm.apply
  have a5:a4.card<=B.card+X.card:=by
    calc a4.card<=((B∪X).filter fun q=>D62 T.M0 q.1 q.2≠0).card:=card_image_le
      _<=(B∪X).card:=card_filter_le _ _
      _<=B.card+X.card:=card_union_le B X
  have a6:((Finset.univ:Finset (Fin K_g×Fin K_g)).filter fun kl =>
      ∃ p∈γ kl.1,D62 T.L0 p.1 p.2≠0/\T.apply p∈γ kl.2) =
      (Finset.univ:Finset (Fin K_g)).biUnion fun k =>
        ((Finset.univ:Finset (Fin K_g)).filter fun l =>
          ∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈γ l).image fun l=>(k,l):=by
    ext ⟨k,l⟩;simp[mem_biUnion,mem_image]
  rw[a6];refine (card_biUnion_le).trans ?_
  have a7:∀ k:Fin K_g,(((Finset.univ:Finset (Fin K_g)).filter fun l =>
        ∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈γ l).image fun l=>(k,l)).card ≤
      (Z2.filter (·∈γ k)).card+((Z1∪a4).filter (·∈γ k)).card+1:=by
    intro k;refine card_image_le.trans ?_
    rcases a1 k with hL0_zero | hL0_fin
    ·
      have a8:((Finset.univ:Finset (Fin K_g)).filter fun l =>
          ∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈γ l)=∅:=by
        rw[filter_eq_empty_iff];rintro l _ ⟨p,hpg,a9,_⟩;exact a9 (hL0_zero p hpg)
      rw[a8,card_empty];exact Nat.zero_le _
    . rcases a3 k with hpb_zero | hpb_fin
      ·
        obtain⟨I,φ,b0,b1,b2,b3⟩:=hγ_param k;set b4:=(Z1∪a4).filter fun p=>p∈γ k ∧ (D62 T.L0 p.1 p.2=0\/T.apply p∈(B:Set (R2))∪(X:Set (R2)))
        have b5:∀ p∈b4,∃ t∈I,φ t=p:=fun p hp=>by have hpg:p∈γ k:=(mem_filter.mp hp).2.1;rw[<- b3] at hpg;exact hpg
        let E:Finset ℝ:=b4.attach.image fun p=>(b5 p.1 p.2).choose
        have b6:E.card<=((Z1∪a4).filter (·∈γ k)).card:=by
          calc E.card<=b4.attach.card:=card_image_le
            _=b4.card:=Finset.card_attach
            _<=((Z1∪a4).filter (·∈γ k)).card:=card_le_card fun p hp =>
                mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩
        obtain⟨M,J,b7,b8,_,b9⟩:=D132 I b0 E
        have c0:∀ m:Fin M,∃ l:Fin K_g,(T.apply ∘ φ) '' J m⊆γ l:=by
          intro m
          have c1:J m⊆I:=fun t ht=>by have:t∈⋃ m',J m':=Set.mem_iUnion.mpr ⟨m,ht⟩;rw[b9] at this;exact this.1
          have c2:∀ t∈J m,D62 T.L0 (φ t).1 (φ t).2≠0:=by
            intro t ht h0;have htI:t∈I:=c1 ht;have c3 : φ t∈γ k:=by rw[<- b3];exact⟨t,htI,rfl⟩
            have c4 : φ t∈Z1:=hL0_fin (φ t) c3 h0;have c5 : φ t∈b4:=mem_filter.mpr ⟨Finset.mem_union_left _ c4,c3,Or.inl h0⟩;have c6:(b5 (φ t) c5).choose=t:=b2 (b5 (φ t) c5).choose_spec.1 htI (b5 (φ t) c5).choose_spec.2;have c7:t∈E:=mem_image.mpr ⟨⟨φ t,c5⟩,Finset.mem_attach _ _,c6⟩;have c8:t∈I \ (E:Set ℝ):=by rw[<- b9];exact Set.mem_iUnion.mpr ⟨m,ht⟩
            exact c8.2 c7
          have c9:∀ t∈J m,T.apply (φ t) ∉ (B:Set (R2))∪(X:Set (R2)):=by
            intro t ht hBX;have htI:t∈I:=c1 ht;have c3 : φ t∈γ k:=by rw[<- b3];exact⟨t,htI,rfl⟩
            have hL0:=c2 t ht;obtain⟨hM0,d0⟩:=T.apply_symm_apply hL0
            have d1:T.apply (φ t)∈B∪X:=by
              rcases hBX with hB | hX
              . exact Finset.mem_union_left _ hB
              . exact Finset.mem_union_right _ hX
            have d2 : φ t∈a4:=mem_image.mpr
              ⟨T.apply (φ t),mem_filter.mpr ⟨d1,hM0⟩,d0⟩
            have c5 : φ t∈b4:=mem_filter.mpr ⟨Finset.mem_union_right _ d2,c3,Or.inr hBX⟩;have c6:(b5 (φ t) c5).choose=t:=b2 (b5 (φ t) c5).choose_spec.1 htI (b5 (φ t) c5).choose_spec.2;have c7:t∈E:=mem_image.mpr ⟨⟨φ t,c5⟩,Finset.mem_attach _ _,c6⟩;have c8:t∈I \ (E:Set ℝ):=by rw[<- b9];exact Set.mem_iUnion.mpr ⟨m,ht⟩
            exact c8.2 c7
          have d3:∀ t∈J m,D62 f (T.apply (φ t)).1 (T.apply (φ t)).2=0:=by
            intro t ht;have htI:t∈I:=c1 ht;have c3 : φ t∈γ k:=by rw[<- b3];exact⟨t,htI,rfl⟩
            have hL0:=c2 t ht;have h0:=hpb_zero (φ t) c3;rw[D150 T f hL0] at h0;exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hL0)
          have d4:ContinuousOn (T.apply ∘ φ) (J m):=T.continuousOn_apply.comp (b1.mono c1) (fun t ht=>c2 t ht)
          exact D131 hγ_union.symm hγ_disj hγ_open
            ((b8 m).image _ d4)
            (by rintro _ ⟨t,ht,rfl⟩;exact⟨d3 t ht,c9 t ht⟩)
        choose lOf hlOf using c0
        have d5:((Finset.univ:Finset (Fin K_g)).filter fun l =>
            ∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈γ l)⊆Finset.univ.image lOf:=by
          intro l hl;obtain⟨p,hpg,a9,d6⟩:=(mem_filter.mp hl).2;rw[<- b3] at hpg;obtain⟨t,htI,rfl⟩:=hpg
          have d7:T.apply (φ t) ∉ (B:Set (R2))∪(X:Set (R2)):=by have:T.apply (φ t)∈⋃ l',γ l':=Set.mem_iUnion.mpr ⟨l,d6⟩;rw[hγ_union] at this;exact this.2
          have d8:t ∉ E:=by
            intro htE
            rcases mem_image.mp htE with ⟨⟨q,hq⟩,_,hqt⟩
            have d9 : φ t=q:=by rw[<- hqt];exact (b5 q hq).choose_spec.2
            rcases (mem_filter.mp hq).2.2 with h0 | hBX
            . exact a9 (d9 ▸ h0)
            . exact d7 (d9 ▸ hBX)
          have e0:t∈⋃ m,J m:=by rw[b9];exact⟨htI,d8⟩
          obtain⟨m,hm⟩:=Set.mem_iUnion.mp e0;have e1:T.apply (φ t)∈γ (lOf m):=hlOf m ⟨t,hm,rfl⟩
          have e2:lOf m=l:=by by_contra hne;exact Set.disjoint_left.mp (hγ_disj hne) e1 d6
          exact mem_image.mpr ⟨m,mem_univ m,e2⟩
        calc _<=(Finset.univ.image lOf).card:=card_le_card d5
          _<=M:=card_image_le.trans (by simp)
          _<=E.card+1:=b7
          _<=(Z2.filter (·∈γ k)).card+((Z1∪a4).filter (·∈γ k)).card+1:=by omega
      ·
        let e3:Fin K_g->R2:=fun l =>
          if h:∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈γ l then h.choose else (0,0)
        have e4:Set.MapsTo e3
            ((Finset.univ:Finset (Fin K_g)).filter fun l =>
              ∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈γ l)
            (Z2.filter (·∈γ k)):=by
          intro l hl;have hex:∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈γ l:=(mem_filter.mp hl).2;simp only[Finset.mem_coe,e3,dif_pos hex,mem_filter];have e5:=hex.choose_spec
          have e6:D62 f (T.apply hex.choose).1 (T.apply hex.choose).2=0:=by have:T.apply hex.choose∈⋃ l',γ l':=Set.mem_iUnion.mpr ⟨l,e5.2.2⟩;rw[hγ_union] at this;exact this.1
          have e7:D62 (D148 T f) hex.choose.1 hex.choose.2=0:=by rw[D150 T f e5.2.1,e6,mul_zero]
          exact⟨hpb_fin hex.choose e5.1 e7,e5.1⟩
        have e8:Set.InjOn e3
            ((Finset.univ:Finset (Fin K_g)).filter fun l =>
              ∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈γ l):=by
          intro l1 hl1 l2 hl2 heq;have e9:=(mem_filter.mp hl1).2;have f0:=(mem_filter.mp hl2).2;simp only[e3,dif_pos e9,dif_pos f0] at heq;have h1:=e9.choose_spec.2.2;have h2:=f0.choose_spec.2.2;rw[heq] at h1;by_contra hne;exact Set.disjoint_left.mp (hγ_disj hne) h1 h2
        have hle:=card_le_card_of_injOn e3 e4 e8;omega
  have f1:∀ S:Finset (R2),∑ k:Fin K_g,(S.filter (·∈γ k)).card<=S.card:=by
    intro S;rw[<- Finset.card_biUnion]
    . exact card_le_card fun p hp=>by
        rcases mem_biUnion.mp hp with ⟨k,_,hk⟩;exact (mem_filter.mp hk).1
    . intro k1 _ k2 _ hne;change Disjoint _ _;rw[disjoint_left];intro p hp1 hp2;exact Set.disjoint_left.mp (hγ_disj hne) (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
  calc ∑ k:Fin K_g,(((Finset.univ:Finset (Fin K_g)).filter fun l =>
          ∃ p∈γ k,D62 T.L0 p.1 p.2≠0/\T.apply p∈γ l).image fun l=>(k,l)).card
      <= ∑ k:Fin K_g,((Z2.filter (·∈γ k)).card+((Z1∪a4).filter (·∈γ k)).card+1):=sum_le_sum fun k _=>a7 k
    _=(∑ k:Fin K_g,(Z2.filter (·∈γ k)).card)+(∑ k:Fin K_g,((Z1∪a4).filter (·∈γ k)).card)+K_g:=by simp only[sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    _<=Z2.card+(Z1∪a4).card+K_g:=by have h1:=f1 Z2;have h2:=f1 (Z1∪a4);omega
    _<=K_g+f.totalDegree^2+f.totalDegree+B.card+X.card:=by
        have hu:=card_union_le Z1 a4
        have h1:f.totalDegree*T.L0.totalDegree<=f.totalDegree:=by have:=Nat.mul_le_mul_left f.totalDegree T.hL0_deg;omega
        have h2:f.totalDegree*(D148 T f).totalDegree<=f.totalDegree^2:=by rw[sq];exact Nat.mul_le_mul_left f.totalDegree (D149 T f)
        omega
set_option maxHeartbeats 800000 in
theorem D155 {ι : Type*} [DecidableEq ι]
    (hPart:D142) (hComp:D143) (hArc:D146)
    (A:Finset (R2)) (S_surf:Finset ι) (T : ι->D147)
    (I:Finset (((R2)×(R2))×ι))
    (hI_sub:I⊆(A ×ˢ A) ×ˢ S_surf)
    (hI_graph:∀ x∈I,D62 (T x.2).L0 x.1.1.1 x.1.1.2≠0/\(T x.2).apply x.1.1=x.1.2)
    (M:ℕ) (hM:1<=M)
    (hK2M:∀ x1∈A ×ˢ A,∀ x2∈A ×ˢ A,x1≠x2 → (S_surf.filter fun s=>(x1,s)∈I/\(x2,s)∈I).card<=M) :
    (I.card:ℝ)<=10^12*((M:ℝ)^(1/3:ℝ)*(A.card:ℝ)^(4/3:ℝ)*(S_surf.card:ℝ)^(2/3:ℝ) +
      (M:ℝ)*(A.card:ℝ)^2+(S_surf.card:ℝ)):=by
  classical
  set n:=A.card;set m:=S_surf.card;have a0:(0:ℝ)<=(M:ℝ)^(1/3:ℝ)*(n:ℝ)^(4/3:ℝ)*(m:ℝ)^(2/3:ℝ):=by positivity
  by_cases hcase1:M*n^4<=m
  . have a1:=D129 (A ×ˢ A) S_surf I hI_sub M hK2M;have a2:(A ×ˢ A).card^2=n^4:=by rw[card_product];ring
    rw[a2] at a1;have a3:I.card<=2*m:=by omega
    have a4:(I.card:ℝ)<=2*(m:ℝ):=by exact_mod_cast a3
    have a5:(0:ℝ)<=(M:ℝ)*(n:ℝ)^2:=by positivity
    linarith
  by_cases hcase2:m<=M*n
  . have a6:I.card<=n*m:=by
      have a7:I⊆(A ×ˢ S_surf).image fun ps=>((ps.1,(T ps.2).apply ps.1),ps.2):=by intro ⟨⟨p,q⟩,s⟩ a8;have a9:=mem_product.mp (hI_sub a8);have hpA:=(mem_product.mp a9.1).1;have b0:=(hI_graph _ a8).2;exact mem_image.mpr ⟨(p,s),mem_product.mpr ⟨hpA,a9.2⟩,Prod.ext (Prod.ext rfl b0) rfl⟩
      calc I.card<=((A ×ˢ S_surf).image fun ps=>((ps.1,(T ps.2).apply ps.1),ps.2)).card:=card_le_card a7
        _<=(A ×ˢ S_surf).card:=card_image_le
        _=n*m:=card_product A S_surf
    have a3:I.card<=M*n^2:=by
      calc I.card<=n*m:=a6
        _<=n*(M*n):=Nat.mul_le_mul_left n hcase2
        _=M*n^2:=by ring
    have a4:(I.card:ℝ)<=(M:ℝ)*(n:ℝ)^2:=by exact_mod_cast a3
    have b1:(0:ℝ)<=m:=Nat.cast_nonneg m;linarith
  have b2:M*n < m:=not_le.mp hcase2;have b3:m < M*n^4:=not_le.mp hcase1;have b4:0 < m:=by omega
  have b5:2<=n:=by
    by_contra hlt;have hn1:n<=1:=by omega
    have:n^4<=n:=by
      rcases n with _ | _ | n
      . simp
      . simp
      . omega
    have:M*n^4<=M*n:=Nat.mul_le_mul_left M this;omega
  have b6:∃ r:ℕ,1<=r/\r^6*m<=M*n^4/\M*n^4 < (r+1)^6*m:=by
    have b7:∃ R:ℕ,M*n^4 < R^6*m:=⟨M*n^4+1,by
      have h1:M*n^4+1<=(M*n^4+1)^6:=Nat.le_self_pow (by norm_num) _
      have h2:(M*n^4+1)^6<=(M*n^4+1)^6*m:=Nat.le_mul_of_pos_right _ b4;omega⟩
    let R:=Nat.find b7;have b8:M*n^4 < R^6*m:=Nat.find_spec b7
    have b9:2<=R:=by
      by_contra hlt;have hR1:R<=1:=by omega
      have:R^6*m<=m:=by
        rcases R with _ | _ | R
        . simp
        . simp
        . omega
      omega
    have c0:(R-1)^6*m<=M*n^4:=not_lt.mp (Nat.find_min b7 (by omega))
    refine⟨R-1,by omega,c0,?_⟩
    rwa[Nat.sub_add_cancel (by omega:1<=R)]
  obtain⟨r,hr1,c1,c2⟩:=b6
  have c3:r^2<=n:=by
    have hlt:r^6*(M*n) < M*n^4:=lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left b2 (by positivity)) c1
    have c4:M*n*r^6 < M*n*n^3:=by
      have h1:M*n*r^6=r^6*(M*n):=by ring
      have h2:M*n*n^3=M*n^4:=by ring
      omega
    have c5:r^6 < n^3:=lt_of_mul_lt_mul_left c4 (Nat.zero_le _);have c6:(r^2)^3 < n^3:=by rwa[<- pow_mul]
    by_contra hgt;have:n^3<=(r^2)^3:=Nat.pow_le_pow_left (le_of_not_ge hgt) 3;omega
  have c7:1<=n/r^2:=Nat.div_pos c3 (by positivity)
  obtain⟨f,c8,c9,d0⟩:=hPart A r hr1;obtain⟨K_U,U,d1,d2,d3,d4⟩:=hComp f c8;obtain⟨B,X,K_g,γ,d5,d6,d7,d8,d9,e0,e1,e2,e3,e4⟩:=hArc f c8 A r hr1;let e5:Fin K_U ⊕ Fin K_g->Set (R2):=Sum.elim U γ
  have e6:Pairwise fun c1_ c2_=>Disjoint (e5 c1_) (e5 c2_):=by
    rintro (i1_ | k1_) (i2_ | k2_) hne
    . exact d3 fun h=>hne (congrArg Sum.inl h)
    . rw[Set.disjoint_left];intro p hpU hpg
      have h1:D62 f p.1 p.2≠0:=by have:p∈⋃ i,U i:=Set.mem_iUnion.mpr ⟨i1_,hpU⟩;rwa[d4] at this
      have h2:D62 f p.1 p.2=0:=by have:p∈⋃ k,γ k:=Set.mem_iUnion.mpr ⟨k2_,hpg⟩;rw[e0] at this;exact this.1
      exact h1 h2
    . rw[Set.disjoint_left];intro p hpg hpU
      have h1:D62 f p.1 p.2≠0:=by have:p∈⋃ i,U i:=Set.mem_iUnion.mpr ⟨i2_,hpU⟩;rwa[d4] at this
      have h2:D62 f p.1 p.2=0:=by have:p∈⋃ k,γ k:=Set.mem_iUnion.mpr ⟨k1_,hpg⟩;rw[e0] at this;exact this.1
      exact h1 h2
    . exact d9 fun h=>hne (congrArg Sum.inr h)
  have e7:∀ p∈A,p ∉ B->∃ c:Fin K_U ⊕ Fin K_g,p∈e5 c:=by
    intro p hpA hpB
    by_cases hf0:D62 f p.1 p.2=0
    . have hpX:p ∉ X:=disjoint_left.mp d7 hpA
      have e8:p∈⋃ k,γ k:=by
        rw[e0];refine⟨hf0,?_⟩;rintro (h | h)
        . exact hpB h
        . exact hpX h
      obtain⟨k,hk⟩:=Set.mem_iUnion.mp e8;exact⟨Sum.inr k,hk⟩
    . have e8:p∈⋃ i,U i:=by rw[d4];exact hf0
      obtain⟨i,hi⟩:=Set.mem_iUnion.mp e8;exact⟨Sum.inl i,hi⟩
  have e9:∀ c:Fin K_U ⊕ Fin K_g,(A.filter (·∈e5 c)).card<=2*(n/r^2):=by
    rintro (i | k)
    . have h1:=d0 (U i) (d2 i).2 fun p hp=>by
        have:p∈⋃ i',U i':=Set.mem_iUnion.mpr ⟨i,hp⟩;rwa[d4] at this
      have h2:(A.filter (·∈U i)).card<=n/r^2:=(Nat.le_div_iff_mul_le (by positivity)).mpr h1
      change (A.filter (·∈U i)).card<=2*(n/r^2);omega
    . have h1:(A.filter (·∈γ k)).card<=n/r^2+1:=e3 k;change (A.filter (·∈γ k)).card<=2*(n/r^2);omega
  let f0:=I.filter fun x=>x.1.1∈B\/x.1.2∈B;let f1:=I.filter fun x=>x.1.1 ∉ B/\x.1.2 ∉ B
  have f2:I.card<=f0.card+f1.card:=by
    have f3:I⊆f0∪f1:=fun x hx=>by
      rw[mem_union]
      by_cases h:x.1.1∈B\/x.1.2∈B
      . left;exact mem_filter.mpr ⟨hx,h⟩
      . right;push Not at h;exact mem_filter.mpr ⟨hx,h⟩
    exact (card_le_card f3).trans (card_union_le _ _)
  have f4:f0.card<=200*r^2*m:=by
    let f5:=I.filter fun x=>x.1.1∈B;let f6:=I.filter fun x=>x.1.2∈B
    have h1:f0.card<=f5.card+f6.card:=by
      have f3:f0⊆f5∪f6:=fun x hx=>by
        have hx':=mem_filter.mp hx;rw[mem_union]
        rcases hx'.2 with h | h
        . left;exact mem_filter.mpr ⟨hx'.1,h⟩
        . right;exact mem_filter.mpr ⟨hx'.1,h⟩
      exact (card_le_card f3).trans (card_union_le _ _)
    have f7:f5.card<=B.card*m:=by
      have f3:f5⊆(B ×ˢ S_surf).image fun ps=>((ps.1,(T ps.2).apply ps.1),ps.2):=by intro ⟨⟨p,q⟩,s⟩ a8;have hm':=mem_filter.mp a8;have hs:=(mem_product.mp (hI_sub hm'.1)).2;have hq:=(hI_graph _ hm'.1).2;exact mem_image.mpr ⟨(p,s),mem_product.mpr ⟨hm'.2,hs⟩,Prod.ext (Prod.ext rfl hq) rfl⟩
      exact (card_le_card f3).trans (card_image_le.trans (by rw[card_product]))
    have f8:f6.card<=B.card*m:=by
      have f3:f6⊆(B ×ˢ S_surf).image fun qs=>(((T qs.2).symm.apply qs.1,qs.1),qs.2):=by
        intro ⟨⟨p,q⟩,s⟩ a8;have hm':=mem_filter.mp a8;have hs:=(mem_product.mp (hI_sub hm'.1)).2;have hg:=hI_graph _ hm'.1;have hL0:D62 (T s).L0 p.1 p.2≠0:=hg.1;have hTq:(T s).apply p=q:=hg.2;have f9:(T s).symm.apply q=p:=by rw[<- hTq];exact ((T s).apply_symm_apply hL0).2
        exact mem_image.mpr ⟨(q,s),mem_product.mpr ⟨hm'.2,hs⟩,Prod.ext (Prod.ext f9 rfl) rfl⟩
      exact (card_le_card f3).trans (card_image_le.trans (by rw[card_product]))
    have g0:B.card<=100*r^2:=by nlinarith
    nlinarith
  let g1:(Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g)->Finset ((R2)×(R2)):=fun cc=>(A.filter (·∈e5 cc.1)) ×ˢ (A.filter (·∈e5 cc.2));let g2:(Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g)->Finset ι:=fun cc=>S_surf.filter fun s=>∃ p∈e5 cc.1,D62 (T s).L0 p.1 p.2≠0/\(T s).apply p∈e5 cc.2
  have g3:f1⊆(Finset.univ:Finset ((Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g))).biUnion
      fun cc=>I.filter fun x=>x.1∈g1 cc/\x.2∈g2 cc:=by
    intro ⟨⟨p,q⟩,s⟩ a8;have hm':=mem_filter.mp a8;have a9:=mem_product.mp (hI_sub hm'.1);have hAA:=mem_product.mp a9.1;obtain⟨c1_,hc1⟩:=e7 p hAA.1 hm'.2.1;obtain⟨c2_,hc2⟩:=e7 q hAA.2 hm'.2.2;have hg:=hI_graph _ hm'.1;refine mem_biUnion.mpr ⟨(c1_,c2_),mem_univ _,mem_filter.mpr ⟨hm'.1,?_,?_⟩⟩
    . exact mem_product.mpr ⟨mem_filter.mpr ⟨hAA.1,hc1⟩,mem_filter.mpr ⟨hAA.2,hc2⟩⟩
    . exact mem_filter.mpr ⟨a9.2,p,hc1,hg.1,hg.2.symm ▸ hc2⟩
  have g4:∀ cc:(Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g),(I.filter fun x=>x.1∈g1 cc/\x.2∈g2 cc).card ≤
      (g2 cc).card+16*M*(n/r^2)^4:=by
    intro cc
    have a1:=D129 (g1 cc) (g2 cc)
      (I.filter fun x=>x.1∈g1 cc/\x.2∈g2 cc)
      (fun x hx=>mem_product.mpr (mem_filter.mp hx).2)
      M (fun x1 hx1 x2 hx2 hne=>by
        have g5:x1∈A ×ˢ A:=mem_product.mpr
          ⟨(mem_filter.mp (mem_product.mp hx1).1).1,(mem_filter.mp (mem_product.mp hx1).2).1⟩
        have g6:x2∈A ×ˢ A:=mem_product.mpr
          ⟨(mem_filter.mp (mem_product.mp hx2).1).1,(mem_filter.mp (mem_product.mp hx2).2).1⟩
        refine (card_le_card ?_).trans (hK2M x1 g5 x2 g6 hne)
        intro s hs;have hs':=mem_filter.mp hs;exact mem_filter.mpr ⟨(mem_filter.mp hs'.1).1,(mem_filter.mp hs'.2.1).1,(mem_filter.mp hs'.2.2).1⟩)
    have g7:(g1 cc).card<=4*(n/r^2)^2:=by rw[card_product];have h1:=e9 cc.1;have h2:=e9 cc.2;nlinarith
    have g8:(g1 cc).card^2<=16*(n/r^2)^4:=by
      calc (g1 cc).card^2<=(4*(n/r^2)^2)^2:=Nat.pow_le_pow_left g7 2
        _=16*(n/r^2)^4:=by ring
    have g9:M*(g1 cc).card^2<=16*M*(n/r^2)^4:=by
      calc M*(g1 cc).card^2<=M*(16*(n/r^2)^4):=Nat.mul_le_mul_left M g8
        _=16*M*(n/r^2)^4:=by ring
    omega
  have h0:∀ s∈S_surf,((Finset.univ:Finset ((Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g))).filter fun cc =>
        ∃ p∈e5 cc.1,D62 (T s).L0 p.1 p.2≠0/\(T s).apply p∈e5 cc.2).card ≤
      1476*r^2:=by
    intro s _
    let Q4:=(Finset.univ:Finset (Fin K_U×Fin K_U)).filter fun ij =>
      ∃ p∈U ij.1,D62 (T s).L0 p.1 p.2≠0/\(T s).apply p∈U ij.2
    let Q3a:=(Finset.univ:Finset (Fin K_g×Fin K_U)).filter fun kj =>
      ∃ p∈γ kj.1,D62 (T s).L0 p.1 p.2≠0/\(T s).apply p∈U kj.2
    let Q3b:=(Finset.univ:Finset (Fin K_g×Fin K_U)).filter fun li =>
      ∃ q∈γ li.1,D62 (T s).symm.L0 q.1 q.2≠0/\(T s).symm.apply q∈U li.2
    let Q2:=(Finset.univ:Finset (Fin K_g×Fin K_g)).filter fun kl =>
      ∃ p∈γ kl.1,D62 (T s).L0 p.1 p.2≠0/\(T s).apply p∈γ kl.2
    have f3:((Finset.univ:Finset ((Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g))).filter fun cc =>
        ∃ p∈e5 cc.1,D62 (T s).L0 p.1 p.2≠0/\(T s).apply p∈e5 cc.2) ⊆
        (Q4.image fun ij=>(Sum.inl ij.1,Sum.inl ij.2)) ∪
        (Q3a.image fun kj=>(Sum.inr kj.1,Sum.inl kj.2)) ∪
        (Q3b.image fun li=>(Sum.inl li.2,Sum.inr li.1)) ∪
        (Q2.image fun kl=>(Sum.inr kl.1,Sum.inr kl.2)):=by
      rintro⟨c1_ | c1_,c2_ | c2_⟩ a8
      . have h:=(mem_filter.mp a8).2;exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_image.mpr ⟨(c1_,c2_),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)))
      . obtain⟨p,hpU,h5,h6⟩:=(mem_filter.mp a8).2;obtain⟨hM0,h7⟩:=(T s).apply_symm_apply h5;exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_image.mpr ⟨(c2_,c1_),mem_filter.mpr ⟨mem_univ _,(T s).apply p,h6,hM0,h7.symm ▸ hpU⟩,rfl⟩))
      . have h:=(mem_filter.mp a8).2;exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_image.mpr ⟨(c1_,c2_),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)))
      . have h:=(mem_filter.mp a8).2
        exact Finset.mem_union_right _
          (mem_image.mpr ⟨(c1_,c2_),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
    have h4:Q4.card<=442*r^2:=by have:=D153 hComp (T s) c8 U (fun j=>(d2 j).1) d3 d4;nlinarith
    have h3a:Q3a.card<=311*r^2:=by have:=D152 (T s) c8 U γ (fun j=>(d2 j).1) d3 d4 d9 e2 e4;nlinarith
    have h3b:Q3b.card<=311*r^2:=by have:=D152 (T s).symm c8 U γ (fun j=>(d2 j).1) d3 d4 d9 e2 e4;nlinarith
    have h2:Q2.card<=412*r^2:=by have:=D154 (T s) c8 γ d9 e0 e1 e2 e4;nlinarith
    have h8:=(card_le_card f3).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    have hi4:(Q4.image fun ij:Fin K_U×Fin K_U =>
        ((Sum.inl ij.1:Fin K_U ⊕ Fin K_g),(Sum.inl ij.2:Fin K_U ⊕ Fin K_g))).card<=Q4.card :=
      card_image_le
    have h9:(Q3a.image fun kj:Fin K_g×Fin K_U =>
        ((Sum.inr kj.1:Fin K_U ⊕ Fin K_g),(Sum.inl kj.2:Fin K_U ⊕ Fin K_g))).card<=Q3a.card :=
      card_image_le
    have i0:(Q3b.image fun li:Fin K_g×Fin K_U =>
        ((Sum.inl li.2:Fin K_U ⊕ Fin K_g),(Sum.inr li.1:Fin K_U ⊕ Fin K_g))).card<=Q3b.card :=
      card_image_le
    have hi2:(Q2.image fun kl:Fin K_g×Fin K_g =>
        ((Sum.inr kl.1:Fin K_U ⊕ Fin K_g),(Sum.inr kl.2:Fin K_U ⊕ Fin K_g))).card<=Q2.card :=
      card_image_le
    omega
  have i1 : ∑ cc:(Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g),(g2 cc).card<=1476*r^2*m:=by
    have i2 : ∑ cc:(Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g),(g2 cc).card=∑ s∈S_surf,((Finset.univ:Finset ((Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g))).filter fun cc =>
          ∃ p∈e5 cc.1,D62 (T s).L0 p.1 p.2≠0/\(T s).apply p∈e5 cc.2).card:=by
      dsimp only[g2];simp_rw[card_filter];rw[sum_comm]
    rw[i2]
    calc _<=∑ _s∈S_surf,1476*r^2:=sum_le_sum h0
      _=m*(1476*r^2):=by rw[sum_const,smul_eq_mul]
      _=1476*r^2*m:=by ring
  have i3:(Finset.univ:Finset ((Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g))).card<=91204*r^4:=by
    rw[card_univ,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin];have i4:K_U+K_g<=302*r^2:=by nlinarith
    have hsq:(K_U+K_g)*(K_U+K_g)<=(302*r^2)*(302*r^2):=Nat.mul_le_mul i4 i4;linarith
  have i5:f1.card<=1476*r^2*m+1459264*M*r^4*(n/r^2)^4:=by
    calc f1.card
        <= ∑ cc:(Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g),(I.filter fun x=>x.1∈g1 cc/\x.2∈g2 cc).card:=(card_le_card g3).trans card_biUnion_le
      _<=∑ cc:(Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g),((g2 cc).card+16*M*(n/r^2)^4):=sum_le_sum fun cc _=>g4 cc
      _=(∑ cc,(g2 cc).card)+(Finset.univ:Finset ((Fin K_U ⊕ Fin K_g)×(Fin K_U ⊕ Fin K_g))).card*(16*M*(n/r^2)^4):=by rw[sum_add_distrib,sum_const,smul_eq_mul]
      _<=1476*r^2*m+(91204*r^4)*(16*M*(n/r^2)^4):=Nat.add_le_add i1 (Nat.mul_le_mul_right _ i3)
      _=1476*r^2*m+1459264*M*r^4*(n/r^2)^4:=by ring
  have i6:I.card<=1676*(r^2*m)+1459264*(M*(r^4*(n/r^2)^4)):=by
    have:1676*(r^2*m)+1459264*(M*(r^4*(n/r^2)^4))=200*r^2*m+(1476*r^2*m+1459264*M*r^4*(n/r^2)^4):=by ring
    omega
  have i7:(0:ℝ) < r:=Nat.cast_pos.mpr (by omega)
  have i8:(0:ℝ) < M:=Nat.cast_pos.mpr (by omega)
  have i9:(0:ℝ) < n:=Nat.cast_pos.mpr (by omega)
  have j0:(0:ℝ) < m:=Nat.cast_pos.mpr b4;set j1:ℝ:=(M:ℝ)^(1/3:ℝ)*(n:ℝ)^(4/3:ℝ)*(m:ℝ)^(2/3:ℝ)
  have j2:j1^3=(M:ℝ)*(n:ℝ)^4*(m:ℝ)^2:=by dsimp only[j1];rw[mul_pow,mul_pow,<- Real.rpow_natCast ((M:ℝ)^_),<- Real.rpow_mul i8.le,<- Real.rpow_natCast ((n:ℝ)^_),<- Real.rpow_mul i9.le,<- Real.rpow_natCast ((m:ℝ)^_),<- Real.rpow_mul j0.le];norm_num
  have j3:(r:ℝ)^2*(m:ℝ)<=j1:=by
    have j4:(r:ℝ)^6*(m:ℝ)<=(M:ℝ)*(n:ℝ)^4:=by exact_mod_cast c1
    have j5:((r:ℝ)^2*(m:ℝ))^3<=j1^3:=by
      rw[j2]
      calc ((r:ℝ)^2*(m:ℝ))^3=((r:ℝ)^6*(m:ℝ))*(m:ℝ)^2:=by ring
        _<=((M:ℝ)*(n:ℝ)^4)*(m:ℝ)^2:=mul_le_mul_of_nonneg_right j4 (by positivity)
        _=(M:ℝ)*(n:ℝ)^4*(m:ℝ)^2:=by ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) j5
  have j6:(r:ℝ)^4*((n/r^2:ℕ):ℝ)^4<=(n:ℝ)^4/(r:ℝ)^4:=by
    have h1:(n/r^2:ℕ)*r^2<=n:=Nat.div_mul_le_self n (r^2);have h2:((n/r^2:ℕ):ℝ)*(r:ℝ)^2<=(n:ℝ):=by exact_mod_cast h1
    have h3:((n/r^2:ℕ):ℝ)<=(n:ℝ)/(r:ℝ)^2:=(le_div_iff₀ (by positivity)).mpr h2
    have h4:((n/r^2:ℕ):ℝ)^4<=((n:ℝ)/(r:ℝ)^2)^4:=pow_le_pow_left₀ (by positivity) h3 4
    calc (r:ℝ)^4*((n/r^2:ℕ):ℝ)^4
        <= (r:ℝ)^4*((n:ℝ)/(r:ℝ)^2)^4:=mul_le_mul_of_nonneg_left h4 (by positivity)
      _=(n:ℝ)^4/(r:ℝ)^4:=by field_simp [i7.ne']
  have j7:(M:ℝ)*((n:ℝ)^4/(r:ℝ)^4)<=16*j1:=by
    have j8:(M:ℝ)*(n:ℝ)^4 < ((r+1:ℕ):ℝ)^6*(m:ℝ):=by exact_mod_cast c2
    have h2r:((r+1:ℕ):ℝ)<=2*(r:ℝ):=by
      have:(r+1:ℕ)<=2*r:=by omega
      exact_mod_cast this
    have h64:(M:ℝ)*(n:ℝ)^4<=64*(r:ℝ)^6*(m:ℝ):=by
      have c6:((r+1:ℕ):ℝ)^6<=(2*(r:ℝ))^6:=pow_le_pow_left₀ (by positivity) h2r 6
      have j9:((r+1:ℕ):ℝ)^6*(m:ℝ)<=(2*(r:ℝ))^6*(m:ℝ):=mul_le_mul_of_nonneg_right c6 (by positivity)
      linarith [show (2*(r:ℝ))^6*(m:ℝ)=64*(r:ℝ)^6*(m:ℝ) by ring]
    have j5:((M:ℝ)*((n:ℝ)^4/(r:ℝ)^4))^3<=(16*j1)^3:=by
      rw[mul_pow (16:ℝ) j1,j2];have hsq:((M:ℝ)*(n:ℝ)^4)^2<=(64*(r:ℝ)^6*(m:ℝ))^2:=pow_le_pow_left₀ (by positivity) h64 2
      have k0:(M:ℝ)^3*(n:ℝ)^12<=4096*(M:ℝ)*(n:ℝ)^4*(m:ℝ)^2*(r:ℝ)^12:=by
        calc (M:ℝ)^3*(n:ℝ)^12=(M:ℝ)*(n:ℝ)^4*((M:ℝ)*(n:ℝ)^4)^2:=by ring
          _<=(M:ℝ)*(n:ℝ)^4*(64*(r:ℝ)^6*(m:ℝ))^2:=mul_le_mul_of_nonneg_left hsq (by positivity)
          _=4096*(M:ℝ)*(n:ℝ)^4*(m:ℝ)^2*(r:ℝ)^12:=by ring
      have k1:(M:ℝ)^3*(n:ℝ)^12/(r:ℝ)^12<=4096*(M:ℝ)*(n:ℝ)^4*(m:ℝ)^2:=by rw[div_le_iff₀ (by positivity)];exact k0
      have k2:((M:ℝ)*((n:ℝ)^4/(r:ℝ)^4))^3=(M:ℝ)^3*(n:ℝ)^12/(r:ℝ)^12:=by field_simp [i7.ne']
      rw[k2];norm_num;linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) j5
  have k3:(I.card:ℝ)<=1676*((r:ℝ)^2*(m:ℝ))+1459264*((M:ℝ)*((r:ℝ)^4*((n/r^2:ℕ):ℝ)^4)):=by
    have k4:(I.card:ℝ) ≤
        ((1676*(r^2*m)+1459264*(M*(r^4*(n/r^2)^4)):ℕ):ℝ) :=
      Nat.cast_le.mpr i6
    push_cast at k4;exact k4
  have k5:(M:ℝ)*((r:ℝ)^4*((n/r^2:ℕ):ℝ)^4)<=16*j1:=(mul_le_mul_of_nonneg_left j6 i8.le).trans j7;have k6:(0:ℝ)<=(M:ℝ)*(n:ℝ)^2:=by positivity
  have a5:(0:ℝ)<=m:=Nat.cast_nonneg m;linarith
end M3
section M4
open Finset
open scoped Classical Matrix
structure IncidenceBounds where
  rich_lines:∀ (P:Finset (R2)) (L:Finset (Set (R2))) (k:ℕ),2<=k →
      (∀ ℓ∈L,D133 ℓ/\k<=(P.filter (·∈ℓ)).card) →
      (L.card:ℝ)<=10^10*((P.card:ℝ)^2/(k:ℝ)^3+(P.card:ℝ)/(k:ℝ))
  sdz_proj:∀ {ι : Type} [DecidableEq ι]
      (A:Finset (R2)) (S_surf:Finset ι) (T : ι->D147)
      (I:Finset (((R2)×(R2))×ι)),
      I⊆(A ×ˢ A) ×ˢ S_surf →
      (∀ x∈I,D62 (T x.2).L0 x.1.1.1 x.1.1.2≠0/\(T x.2).apply x.1.1=x.1.2) →
      ∀ (M:ℕ),1<=M →
      (∀ x₁∈A ×ˢ A,∀ x₂∈A ×ˢ A,x₁≠x₂ → (S_surf.filter fun s=>(x₁,s)∈I/\(x₂,s)∈I).card<=M) →
      (I.card:ℝ)<=10^12*((M:ℝ)^(1/3:ℝ)*(A.card:ℝ)^(4/3:ℝ)*(S_surf.card:ℝ)^(2/3:ℝ)+(M:ℝ)*(A.card:ℝ)^2+(S_surf.card:ℝ))
lemma D156:IncidenceBounds where
  rich_lines:=D145 (D65 D47) (D117 D99)
  sdz_proj:=fun {_} _=>D155
    (D65 D47)
    (D117 D99)
    (D127 D99)
def det2 (p q r:R2):ℝ:=(q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
lemma D157 (p q r:R2):det2 p q r=det2 q r p:=by unfold det2;ring
lemma D158 (p q r:R2):det2 p r q=-det2 p q r:=by unfold det2;ring
lemma D159 (p r:R2):det2 p p r=0:=by unfold det2;ring
lemma D160 (p q:R2):det2 p q p=0:=by unfold det2;ring
lemma D161 (p q:R2):det2 p q q=0:=by unfold det2;ring
def D162 (p q:R2):Set (R2):={r:R2 | det2 p q r=0}
lemma D163 {p q:R2} (hpq:p≠q):D133 (D162 p q):=by
  refine⟨p.2-q.2,q.1-p.1,p.1*q.2-q.1*p.2,?_,?_⟩
  . by_contra h;push Not at h;exact hpq (Prod.ext (by linarith) (by linarith))
  . ext r;simp only[D162,Set.mem_ofPred_eq,det2];constructor <;> intro h <;> linarith
lemma D164 (p q:R2):p∈D162 p q:=D160 p q
lemma D165 (p q:R2):q∈D162 p q:=D161 p q
def D166 (p q:R2):Set (R2):={r:R2 | det2 p q r=2}
lemma D167 {p q:R2} (hpq:p≠q):D133 (D166 p q):=by
  refine⟨p.2-q.2,q.1-p.1,p.1*q.2-q.1*p.2-2,?_,?_⟩
  . by_contra h;push Not at h;exact hpq (Prod.ext (by linarith) (by linarith))
  . ext r;simp only[D166,Set.mem_ofPred_eq,det2];constructor <;> intro h <;> linarith
def D_pq (p q u:R2):ℝ:=2+det2 p q u
lemma D168 {p q1 q2:R2} (h1:p≠q1) (h2:p≠q2)
    (heq:D166 p q1=D166 p q2):q1=q2:=by
  have hex:∃ v:R2,(q1.1-p.1)*v.2-(q1.2-p.2)*v.1=2:=by
    by_cases hx:q1.1-p.1≠0
    . exact⟨(0,2/(q1.1-p.1)),by field_simp [hx];ring⟩
    . have hx0:q1.1-p.1=0:=not_not.mp hx;have hy:q1.2-p.2≠0:=fun hy=>h1 (Prod.ext (by linarith) (by linarith))
      exact⟨(-2/(q1.2-p.2),0),by field_simp [hy];ring⟩
  obtain⟨v,hv⟩:=hex
  have a0:∀ t:ℝ,(p.1+v.1+t*(q1.1-p.1),p.2+v.2+t*(q1.2-p.2))∈D166 p q2:=by intro t;rw[<- heq];change det2 p q1 _=2;unfold det2;linear_combination hv
  have h0:(q2.1-p.1)*v.2-(q2.2-p.2)*v.1=2:=by have:=a0 0;change det2 p q2 _=2 at this;unfold det2 at this;linarith
  have h1':(q2.1-p.1)*(v.2+(q1.2-p.2))-(q2.2-p.2)*(v.1+(q1.1-p.1))=2:=by have:=a0 1;change det2 p q2 _=2 at this;unfold det2 at this;linarith
  have a1:(q2.1-p.1)*(q1.2-p.2)-(q2.2-p.2)*(q1.1-p.1)=0:=by linarith
  have a2:2*(q2.1-q1.1)=0:=by linear_combination -(q2.1-p.1)*hv+(q1.1-p.1)*h0-v.1*a1
  have a3:2*(q2.2-q1.2)=0:=by linear_combination -(q2.2-p.2)*hv+(q1.2-p.2)*h0-v.2*a1
  have _:=h2;exact Prod.ext (by linarith) (by linarith)
lemma D169 {p u q v:R2} (hpu:p≠u) (hqv:q≠v):D166 p u=D166 q v↔D_pq p q u≠0 ∧ v.1=q.1+2/D_pq p q u*(u.1-p.1) ∧ v.2=q.2+2/D_pq p q u*(u.2-p.2):=by
  constructor
  . intro heq
    have hex:∃ w:R2,(u.1-p.1)*w.2-(u.2-p.2)*w.1=2:=by
      by_cases hx:u.1-p.1≠0
      . exact⟨(0,2/(u.1-p.1)),by field_simp [hx];ring⟩
      . have hx0:u.1-p.1=0:=not_not.mp hx;have hy:u.2-p.2≠0:=fun hy=>hpu (Prod.ext (by linarith) (by linarith))
        exact⟨(-2/(u.2-p.2),0),by field_simp [hy];ring⟩
    obtain⟨w,hw⟩:=hex
    have a0:∀ t:ℝ,(p.1+w.1+t*(u.1-p.1),p.2+w.2+t*(u.2-p.2))∈D166 q v:=by intro t;rw[<- heq];change det2 p u _=2;unfold det2;linear_combination hw
    have h0:det2 q v (p.1+w.1,p.2+w.2)=2:=by have:=a0 0;change det2 q v _=2 at this;simpa using this
    have h1:det2 q v (p.1+w.1+(u.1-p.1),p.2+w.2+(u.2-p.2))=2:=by have:=a0 1;change det2 q v _=2 at this;simpa using this
    have a1:(v.1-q.1)*(u.2-p.2)-(v.2-q.2)*(u.1-p.1)=0:=by unfold det2 at h0 h1;linarith
    have a2:∃ lam:ℝ,v.1-q.1=lam*(u.1-p.1)/\v.2-q.2=lam*(u.2-p.2):=by
      by_cases hx:u.1-p.1≠0
      . refine⟨(v.1-q.1)/(u.1-p.1),by field_simp [hx],?_⟩
        field_simp [hx];linarith
      . have hx0:u.1-p.1=0:=not_not.mp hx;have hy:u.2-p.2≠0:=fun hy=>hpu (Prod.ext (by linarith) (by linarith))
        refine⟨(v.2-q.2)/(u.2-p.2),?_,by field_simp [hy]⟩
        field_simp [hy];linarith
    obtain⟨lam,hlx,hly⟩:=a2
    have a3:lam*D_pq p q u=2:=by unfold det2 at h0;dsimp only at h0;rw[hlx,hly] at h0;unfold D_pq det2;linear_combination h0-lam*hw
    have a4:D_pq p q u≠0:=fun hD=>by rw[hD,mul_zero] at a3;norm_num at a3
    have a5:lam=2/D_pq p q u:=by field_simp [a4];linarith
    refine⟨a4,?_,?_⟩
    . rw[<- a5];linarith
    . rw[<- a5];linarith
  . rintro⟨hD,hvx,hvy⟩;have _:=hqv;ext r;simp only[D166,Set.mem_ofPred_eq]
    have a6:det2 q v r=(2/D_pq p q u)*(det2 p u r+det2 p q u):=by unfold det2;rw[hvx,hvy];ring
    rw[a6];unfold D_pq at hD ⊢;constructor <;> intro hr
    . rw[hr];field_simp [hD]
    . have a7:2*(det2 p u r+det2 p q u)=2*(2+det2 p q u):=by
        have:=congrArg (·*(2+det2 p q u)) hr;field_simp [hD] at this;linarith
      linarith
def D170 (p:R2):R2:=(p.1,-p.2)
lemma D171 (p:R2):D170 (D170 p)=p:=Prod.ext rfl (neg_neg p.2)
lemma D172:Function.Injective D170:=fun _ _ h=>by have:=congrArg D170 h;rwa[D171,D171] at this
lemma D173 (p q r:R2):det2 (D170 p) (D170 q) (D170 r)=-det2 p q r:=by unfold det2 D170;ring
lemma D174 (p u r:R2):det2 (D170 u) (D170 p) (D170 r)=det2 p u r:=by unfold det2 D170;ring
lemma D175 (p u q v:R2):D166 p u=D166 q v↔D166 (D170 u) (D170 p)=D166 (D170 v) (D170 q):=by
  constructor
  . intro heq;ext r;have h1:D170 r∈D166 p u↔D170 r∈D166 q v:=by rw[heq]
    simp only[D166,Set.mem_ofPred_eq] at h1 ⊢
    have hL:det2 (D170 u) (D170 p) r=det2 p u (D170 r):=by have:=D174 p u (D170 r);rwa[D171] at this
    have hR:det2 (D170 v) (D170 q) r=det2 q v (D170 r):=by have:=D174 q v (D170 r);rwa[D171] at this
    rw[hL,hR];exact h1
  . intro heq;ext r;have h1:D170 r∈D166 (D170 u) (D170 p)↔D170 r∈D166 (D170 v) (D170 q):=by rw[heq]
    simp only[D166,Set.mem_ofPred_eq] at h1 ⊢;rwa[D174,D174] at h1
lemma D176 {p u q v:R2} (hpu:p≠u) (hqv:q≠v)
    (heq:D166 p u=D166 q v) :
    det2 (D170 u) (D170 v) (D170 p)=det2 p q u:=by
  obtain⟨_,hvx,hvy⟩:=(D169 hpu hqv).mp heq;unfold det2 D170;rw[hvx,hvy];ring
noncomputable def D177 (c a b:ℝ):P2:=MvPolynomial.C c+MvPolynomial.C a*MvPolynomial.X 0+MvPolynomial.C b*MvPolynomial.X 1
lemma D178 (c a b x y:ℝ):D62 (D177 c a b) x y=c+a*x+b*y:=by simp[D177,D62]
lemma D179 (c a b:ℝ):(D177 c a b).totalDegree<=1:=by
  unfold D177
  have h0:(MvPolynomial.C c:P2).totalDegree<=1:=by rw[MvPolynomial.totalDegree_C];omega
  have h1:(MvPolynomial.C a*MvPolynomial.X (0:Fin 2):P2).totalDegree<=1:=(MvPolynomial.totalDegree_mul _ _).trans (by rw[MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X])
  have h2:(MvPolynomial.C b*MvPolynomial.X (1:Fin 2):P2).totalDegree<=1:=(MvPolynomial.totalDegree_mul _ _).trans (by rw[MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X])
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le h0 h1)) h2)
noncomputable def D180 (p q:R2):D147 where
  L0:=D177 (2+p.1*q.2-q.1*p.2) (p.2-q.2) (q.1-p.1)
  L1:=D177 (q.1*(2+p.1*q.2-q.1*p.2)-2*p.1) (q.1*(p.2-q.2)+2) (q.1*(q.1-p.1))
  L2:=D177 (q.2*(2+p.1*q.2-q.1*p.2)-2*p.2) (q.2*(p.2-q.2)) (q.2*(q.1-p.1)+2)
  M0:=D177 (2+q.1*p.2-p.1*q.2) (q.2-p.2) (p.1-q.1)
  M1:=D177 (p.1*(2+q.1*p.2-p.1*q.2)-2*q.1) (p.1*(q.2-p.2)+2) (p.1*(p.1-q.1))
  M2:=D177 (p.2*(2+q.1*p.2-p.1*q.2)-2*q.2) (p.2*(q.2-p.2)) (p.2*(p.1-q.1)+2)
  hL0_ne:=fun h=>by have:=congrArg (fun f=>D62 f p.1 p.2) h;rw[D178] at this;simp only[D62,map_zero] at this;linarith
  hM0_ne:=fun h=>by have:=congrArg (fun f=>D62 f q.1 q.2) h;rw[D178] at this;simp only[D62,map_zero] at this;linarith
  hL0_deg:=D179 _ _ _
  hL1_deg:=D179 _ _ _
  hL2_deg:=D179 _ _ _
  hM0_deg:=D179 _ _ _
  hM1_deg:=D179 _ _ _
  hM2_deg:=D179 _ _ _
  hinv_right:=fun u hu=>by
    simp only[D178] at hu ⊢;set D:=2+p.1*q.2-q.1*p.2+(p.2-q.2)*u.1+(q.1-p.1)*u.2
    have hM0:2+q.1*p.2-p.1*q.2+(q.2-p.2)*((q.1*(2+p.1*q.2-q.1*p.2)-2*p.1+(q.1*(p.2-q.2)+2)*u.1+q.1*(q.1-p.1)*u.2)/D)+(p.1-q.1)*((q.2*(2+p.1*q.2-q.1*p.2)-2*p.2+q.2*(p.2-q.2)*u.1+(q.2*(q.1-p.1)+2)*u.2)/D)=4/D:=by field_simp [hu];dsimp only[D];ring
    have hM0_ne:4/D≠0:=div_ne_zero (by norm_num) hu
    refine⟨by rw[hM0];exact hM0_ne,?_,?_⟩
    . rw[hM0];field_simp [hu];dsimp only[D];ring
    . rw[hM0];field_simp [hu];dsimp only[D];ring
  hinv_left:=fun v hv=>by
    simp only[D178] at hv ⊢;set D:=2+q.1*p.2-p.1*q.2+(q.2-p.2)*v.1+(p.1-q.1)*v.2
    have hL0:2+p.1*q.2-q.1*p.2+(p.2-q.2)*((p.1*(2+q.1*p.2-p.1*q.2)-2*q.1+(p.1*(q.2-p.2)+2)*v.1+p.1*(p.1-q.1)*v.2)/D)+(q.1-p.1)*((p.2*(2+q.1*p.2-p.1*q.2)-2*q.2+p.2*(q.2-p.2)*v.1+(p.2*(p.1-q.1)+2)*v.2)/D)=4/D:=by field_simp [hv];dsimp only[D];ring
    have hL0_ne:4/D≠0:=div_ne_zero (by norm_num) hv
    refine⟨by rw[hL0];exact hL0_ne,?_,?_⟩
    . rw[hL0];field_simp [hv];dsimp only[D];ring
    . rw[hL0];field_simp [hv];dsimp only[D];ring
lemma D181 (p q u:R2):D62 (D180 p q).L0 u.1 u.2=D_pq p q u:=by simp only[D180,D178,D_pq,det2];ring
lemma D182 (p q u:R2) (hD:D_pq p q u≠0):(D180 p q).apply u=(q.1+2/D_pq p q u*(u.1-p.1),q.2+2/D_pq p q u*(u.2-p.2)):=by
  unfold D147.apply;rw[D181];simp only[D180,D178,Prod.mk.injEq];constructor
  . field_simp [hD];unfold D_pq det2;ring
  . field_simp [hD];unfold D_pq det2;ring
lemma D183 {p u q v:R2} (hpu:p≠u) (hqv:q≠v):D166 p u=D166 q v↔D62 (D180 p q).L0 u.1 u.2≠0/\(D180 p q).apply u=v:=by
  rw[D169 hpu hqv,D181];constructor
  . rintro⟨hD,hvx,hvy⟩;refine⟨hD,?_⟩
    rw[D182 p q u hD];exact Prod.ext hvx.symm hvy.symm
  . rintro⟨hD,a0⟩;rw[D182 p q u hD] at a0;exact⟨hD,(Prod.mk.inj a0).1.symm,(Prod.mk.inj a0).2.symm⟩
def D184 (p q:R2):Matrix (Fin 3) (Fin 3) ℝ:=!![2+p.1*q.2-q.1*p.2,p.2-q.2,q.1-p.1;q.1*(2+p.1*q.2-q.1*p.2)-2*p.1,q.1*(p.2-q.2)+2,q.1*(q.1-p.1);q.2*(2+p.1*q.2-q.1*p.2)-2*p.2,q.2*(p.2-q.2),q.2*(q.1-p.1)+2]
lemma D185 (p q:R2):(D184 p q).det=8:=by simp[D184,Matrix.det_fin_three];ring
lemma D186 (p q:R2):D184 q p*D184 p q=(4:ℝ) • (1:Matrix (Fin 3) (Fin 3) ℝ):=by ext i j;fin_cases i <;> fin_cases j <;> simp[D184,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
lemma D187 (p q:R2) (w:Fin 3->ℝ):D184 p q *ᵥ w=0↔w=0:=by
  constructor
  . intro h
    have h4:(4:ℝ) • w=0:=by
      calc (4:ℝ) • w=((4:ℝ) • (1:Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w:=by
            rw[Matrix.smul_mulVec,Matrix.one_mulVec]
        _=(D184 q p*D184 p q) *ᵥ w:=by rw[D186]
        _=D184 q p *ᵥ (D184 p q *ᵥ w):=(Matrix.mulVec_mulVec w (D184 q p) (D184 p q)).symm
        _=0:=by rw[h,Matrix.mulVec_zero]
    ext i;have hi:=congrFun h4 i;simp only[Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi ⊢;linarith
  . intro h;rw[h,Matrix.mulVec_zero]
lemma D188 (p q u:R2):D184 p q *ᵥ ![1,u.1,u.2]=![D_pq p q u,q.1*D_pq p q u+2*(u.1-p.1),q.2*D_pq p q u+2*(u.2-p.2)]:=by ext i;fin_cases i <;> simp[D184,Matrix.mulVec,dotProduct,Fin.sum_univ_three,D_pq,det2] <;> ring
lemma D189 (p q w:R2):let k:=(q.1-p.1)*w.2-(q.2-p.2)*w.1
    D184 p q *ᵥ ![0,w.1,w.2]=![k,q.1*k+2*w.1,q.2*k+2*w.2]:=by
  ext i;fin_cases i <;> simp[D184,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
lemma D190 {p1 q1 p2 q2:R2} {c:ℝ}
    (hpq1:p1≠q1) (heq:D184 p1 q1=c • D184 p2 q2) :
    c=1/\p1=p2/\q1=q2:=by
  have a0:(D184 p1 q1).det=c^3*(D184 p2 q2).det:=by rw[heq,Matrix.det_smul,Fintype.card_fin]
  rw[D185,D185] at a0;have hc3:c^3=1:=by linarith
  have hc1:c=1:=by
    have a1:(c-1)*((c+1/2)^2+3/4)=0:=by linear_combination hc3
    have a2:(0:ℝ) < (c+1/2)^2+3/4:=by positivity
    have:=(mul_eq_zero.mp a1).resolve_right (ne_of_gt a2);linarith
  rw[hc1,one_smul] at heq
  have h01:p1.2-q1.2=p2.2-q2.2:=by have:=congrFun (congrFun heq 0) 1;simpa[D184] using this
  have h02:q1.1-p1.1=q2.1-p2.1:=by have:=congrFun (congrFun heq 0) 2;simpa[D184] using this
  have h11:q1.1*(p1.2-q1.2)+2=q2.1*(p2.2-q2.2)+2:=by have:=congrFun (congrFun heq 1) 1;simpa[D184] using this
  have h12:q1.1*(q1.1-p1.1)=q2.1*(q2.1-p2.1):=by have:=congrFun (congrFun heq 1) 2;simpa[D184] using this
  have h21:q1.2*(p1.2-q1.2)=q2.2*(p2.2-q2.2):=by have:=congrFun (congrFun heq 2) 1;simpa[D184] using this
  have h22:q1.2*(q1.1-p1.1)+2=q2.2*(q2.1-p2.1)+2:=by have:=congrFun (congrFun heq 2) 2;simpa[D184] using this
  have hq:q1=q2:=by
    by_cases hx:q1.1-p1.1≠0
    . rw[<- h02] at h12 h22;have hqx:(q1.1-q2.1)*(q1.1-p1.1)=0:=by linarith
      have hqy:(q1.2-q2.2)*(q1.1-p1.1)=0:=by linarith
      exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hqx).resolve_right hx))
        (sub_eq_zero.mp ((mul_eq_zero.mp hqy).resolve_right hx))
    . have hx0:q1.1-p1.1=0:=not_not.mp hx;have hy:p1.2-q1.2≠0:=fun hy=>hpq1 (Prod.ext (by linarith) (by linarith))
      rw[<- h01] at h11 h21;have hqx:(q1.1-q2.1)*(p1.2-q1.2)=0:=by linarith
      have hqy:(q1.2-q2.2)*(p1.2-q1.2)=0:=by linarith
      exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hqx).resolve_right hy))
        (sub_eq_zero.mp ((mul_eq_zero.mp hqy).resolve_right hy))
  have hp:p1=p2:=Prod.ext (by rw[hq] at h02;linarith) (by rw[hq] at h01;linarith)
  exact⟨hc1,hp,hq⟩
lemma D191 {p1 q1 p2 q2 z:R2}
    (hD1:D_pq p1 q1 z≠0) (hD2:D_pq p2 q2 z≠0)
    (happ:(D180 p1 q1).apply z=(D180 p2 q2).apply z) :
    D184 p1 q1 *ᵥ ![1,z.1,z.2]=(D_pq p1 q1 z/D_pq p2 q2 z) • (D184 p2 q2 *ᵥ ![1,z.1,z.2]):=by
  rw[D182 p1 q1 z hD1,D182 p2 q2 z hD2] at happ;have hx:=(Prod.mk.inj happ).1;have hy:=(Prod.mk.inj happ).2;rw[D188,D188];ext i;fin_cases i
  . simp;field_simp [hD2]
  . simp;have:=congrArg (·*D_pq p1 q1 z) hx;field_simp [hD1,hD2] at this ⊢;linarith
  . simp;have:=congrArg (·*D_pq p1 q1 z) hy;field_simp [hD1,hD2] at this ⊢;linarith
lemma D192
    {p1 q1 p2 q2 z0 z1 z2:R2}
    (_hpq1:p1≠q1) (_hpq2:p2≠q2) (hne:(p1,q1)≠(p2,q2))
    (h01:z0≠z1) (h02:z0≠z2) (h12:z1≠z2)
    (hcol:det2 z0 z1 z2=0)
    (hz0:det2 p1 q1 z0≠0/\D_pq p1 q1 z0≠0/\det2 p2 q2 z0≠0/\D_pq p2 q2 z0≠0 ∧ (D180 p1 q1).apply z0=(D180 p2 q2).apply z0)
    (hz1:D_pq p1 q1 z1≠0/\D_pq p2 q2 z1≠0/\(D180 p1 q1).apply z1=(D180 p2 q2).apply z1)
    (hz2:D_pq p1 q1 z2≠0/\D_pq p2 q2 z2≠0/\(D180 p1 q1).apply z2=(D180 p2 q2).apply z2) :
    False:=by
  set w:R2:=(z1.1-z0.1,z1.2-z0.2);have a0:w≠(0,0):=fun h=>h01 (Prod.ext (by linarith [(Prod.mk.inj h).1]) (by linarith [(Prod.mk.inj h).2]))
  have a1:∃ t:ℝ,z2.1=z0.1+t*w.1/\z2.2=z0.2+t*w.2:=by
    by_cases hwx:w.1≠0
    . refine⟨(z2.1-z0.1)/w.1,by field_simp [hwx];ring,?_⟩
      field_simp [hwx];unfold det2 at hcol;dsimp only[w] at *;linarith
    . have hwy:w.2≠0:=fun hwy=>a0 (Prod.ext (not_not.mp hwx) hwy);refine⟨(z2.2-z0.2)/w.2,?_,by field_simp [hwy];ring⟩
      field_simp [hwy];unfold det2 at hcol;dsimp only[w] at *;linarith
  obtain⟨t,ht1,ht2⟩:=a1;have a2:t≠0:=fun h0=>h02 (Prod.ext (by rw[h0] at ht1;linarith) (by rw[h0] at ht2;linarith))
  have a3:t≠1:=fun h1=>h12 (Prod.ext (by rw[h1] at ht1;dsimp only[w] at ht1;linarith) (by rw[h1] at ht2;dsimp only[w] at ht2;linarith))
  let v0:Fin 3->ℝ:=![1,z0.1,z0.2];let v1:Fin 3->ℝ:=![1,z1.1,z1.2];let v2:Fin 3->ℝ:=![1,z2.1,z2.2];let b:Fin 3->ℝ:=![0,w.1,w.2];have hv1:v1=v0+b:=by ext i;fin_cases i <;> simp[v0,v1,b,w]
  have hv2:v2=v0+t • b:=by ext i;fin_cases i <;> simp[v0,v2,b,ht1,ht2]
  let c0:=D_pq p1 q1 z0/D_pq p2 q2 z0;let c1:=D_pq p1 q1 z1/D_pq p2 q2 z1;let c2:=D_pq p1 q1 z2/D_pq p2 q2 z2;have a4:c0≠0:=div_ne_zero hz0.2.1 hz0.2.2.2.1;have a5:D184 p1 q1 *ᵥ v0=c0 • (D184 p2 q2 *ᵥ v0):=D191 hz0.2.1 hz0.2.2.2.1 hz0.2.2.2.2;have a6:D184 p1 q1 *ᵥ v1=c1 • (D184 p2 q2 *ᵥ v1):=D191 hz1.1 hz1.2.1 hz1.2.2;have a7:D184 p1 q1 *ᵥ v2=c2 • (D184 p2 q2 *ᵥ v2):=D191 hz2.1 hz2.2.1 hz2.2.2
  have a8:(1-t) • v0+t • v1-v2=0:=by rw[hv1,hv2];ext i;fin_cases i <;> simp[v0,b] <;> ring
  have a9:D184 p2 q2 *ᵥ (((1-t)*(c0-c2)) • v0+(t*(c1-c2)) • v1)=0:=by
    have hA:D184 p1 q1 *ᵥ ((1-t) • v0+t • v1-v2)=0:=by rw[a8,Matrix.mulVec_zero]
    have hB:(1-t) • (D184 p1 q1 *ᵥ v0)+t • (D184 p1 q1 *ᵥ v1)-(D184 p1 q1 *ᵥ v2)=0:=by simpa[Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul] using hA
    rw[a5,a6,a7] at hB
    have hC:D184 p2 q2 *ᵥ ((1-t) • (c0 • v0)+t • (c1 • v1)-c2 • v2)=0:=by simpa[Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul] using hB
    have hD:D184 p2 q2 *ᵥ (c2 • ((1-t) • v0+t • v1-v2))=0:=by rw[a8,smul_zero,Matrix.mulVec_zero]
    have b0:((1-t)*(c0-c2)) • v0+(t*(c1-c2)) • v1=((1-t) • (c0 • v0)+t • (c1 • v1)-c2 • v2)-c2 • ((1-t) • v0+t • v1-v2):=by ext i;simp only[Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
    rw[b0,Matrix.mulVec_sub,hC,hD,sub_zero]
  have b1:((1-t)*(c0-c2)) • v0+(t*(c1-c2)) • v1=0:=(D187 p2 q2 _).mp a9
  have b2:(1-t)*(c0-c2)+t*(c1-c2)=0:=by have:=congrFun b1 0;simpa[v0,v1] using this
  have b3:(t*(c1-c2))*w.1=0:=by
    have h:(1-t)*(c0-c2)*z0.1+t*(c1-c2)*z1.1=0:=by have:=congrFun b1 1;simpa[v0,v1] using this
    dsimp only[w];linear_combination h-z0.1*b2
  have b4:(t*(c1-c2))*w.2=0:=by
    have h:(1-t)*(c0-c2)*z0.2+t*(c1-c2)*z1.2=0:=by have:=congrFun b1 2;simpa[v0,v1] using this
    dsimp only[w];linear_combination h-z0.2*b2
  have b5:c1=c2:=by
    have htc:t*(c1-c2)=0:=by
      by_cases hwx:w.1≠0
      . exact (mul_eq_zero.mp b3).resolve_right hwx
      . have hwy:w.2≠0:=fun hwy=>a0 (Prod.ext (not_not.mp hwx) hwy);exact (mul_eq_zero.mp b4).resolve_right hwy
    exact sub_eq_zero.mp ((mul_eq_zero.mp htc).resolve_left a2)
  have b6:c0=c2:=by rw[b5,sub_self,mul_zero,add_zero] at b2;exact sub_eq_zero.mp ((mul_eq_zero.mp b2).resolve_left (sub_ne_zero.mpr (Ne.symm a3)))
  set c:=c0;have b7:c≠0:=a4
  have b8:D184 p1 q1 *ᵥ b=c • (D184 p2 q2 *ᵥ b):=by
    have b9:b=v1-v0:=by rw[hv1];ext i;simp
    rw[b9,Matrix.mulVec_sub,Matrix.mulVec_sub,a6,a5,b5,<- b6,smul_sub]
  set k1:=(q1.1-p1.1)*w.2-(q1.2-p1.2)*w.1;set k2:=(q2.1-p2.1)*w.2-(q2.2-p2.2)*w.1;set d1:=D_pq p1 q1 z0;set d2:=D_pq p2 q2 z0;have c3:d1≠2:=fun h=>hz0.1 (by dsimp only[d1,D_pq] at h;linarith)
  have c4:d2≠2:=fun h=>hz0.2.2.1 (by dsimp only[d2,D_pq] at h;linarith)
  have c5:d2≠0:=hz0.2.2.2.1;rw[D189,D189] at b8;rw[D188,D188] at a5;have hB0:k1=c*k2:=by have:=congrFun b8 0;simpa using this
  have hB1:q1.1*k1+2*w.1=c*(q2.1*k2+2*w.1):=by have:=congrFun b8 1;simpa using this
  have hB2:q1.2*k1+2*w.2=c*(q2.2*k2+2*w.2):=by have:=congrFun b8 2;simpa using this
  have hA0:d1=c*d2:=by have:=congrFun a5 0;simpa using this
  have hA1:q1.1*d1+2*(z0.1-p1.1)=c*(q2.1*d2+2*(z0.1-p2.1)):=by have:=congrFun a5 1;simpa using this
  have hA2:q1.2*d1+2*(z0.2-p1.2)=c*(q2.2*d2+2*(z0.2-p2.2)):=by have:=congrFun a5 2;simpa using this
  by_cases hc1_case:c=1
  ·
    rw[hc1_case,one_mul] at hB0 hB1 hB2 hA0 hA1 hA2
    have c6:q1≠q2:=fun hq=>by
      have hp1:p1.1=p2.1:=by rw[hq,hA0] at hA1;linarith
      have hp2:p1.2=p2.2:=by rw[hq,hA0] at hA2;linarith
      exact hne (Prod.ext (Prod.ext hp1 hp2) hq)
    have c7:d2*(q1.1-q2.1)=2*(p1.1-p2.1):=by rw[hA0] at hA1;linarith
    have c8:d2*(q1.2-q2.2)=2*(p1.2-p2.2):=by rw[hA0] at hA2;linarith
    have c9:k2=0:=by
      have h1:k2*(q1.1-q2.1)=0:=by rw[hB0] at hB1;linarith
      have h2:k2*(q1.2-q2.2)=0:=by rw[hB0] at hB2;linarith
      by_cases hx:q1.1-q2.1≠0
      . exact (mul_eq_zero.mp h1).resolve_right hx
      . have hx0:q1.1-q2.1=0:=not_not.mp hx;have hy:q1.2-q2.2≠0:=fun hy=>c6 (Prod.ext (by linarith) (by linarith))
        exact (mul_eq_zero.mp h2).resolve_right hy
    have d0:k1=0:=by rw[hB0,c9]
    have d3:(2-d2)*(q1.1-q2.1)=2*((q1.1-p1.1)-(q2.1-p2.1)):=by linarith
    have d4:(2-d2)*(q1.2-q2.2)=2*((q1.2-p1.2)-(q2.2-p2.2)):=by linarith
    have d5:(q1.1-q2.1)*w.2-(q1.2-q2.2)*w.1=0:=by
      have d6:(2-d2)*((q1.1-q2.1)*w.2-(q1.2-q2.2)*w.1)=0:=by linear_combination w.2*d3-w.1*d4+2*(d0-c9)
      exact (mul_eq_zero.mp d6).resolve_left (sub_ne_zero.mpr (Ne.symm c4))
    have d7:(p1.1-p2.1)*w.2-(p1.2-p2.2)*w.1=0:=by
      have d6:2*((p1.1-p2.1)*w.2-(p1.2-p2.2)*w.1)=0:=by linear_combination -w.2*c7+w.1*c8+d2*d5
      linarith
    have d8:(q2.1-p2.1)*(p1.2-p2.2)-(q2.2-p2.2)*(p1.1-p2.1)=0:=by
      by_cases hwx:w.1≠0
      . have:w.1*((q2.1-p2.1)*(p1.2-p2.2)-(q2.2-p2.2)*(p1.1-p2.1))=0:=by
          linear_combination (q2.1-p2.1)*(-d7)+(p1.1-p2.1)*c9
        exact (mul_eq_zero.mp this).resolve_left hwx
      . have hwy:w.2≠0:=fun hwy=>a0 (Prod.ext (not_not.mp hwx) hwy)
        have:w.2*((q2.1-p2.1)*(p1.2-p2.2)-(q2.2-p2.2)*(p1.1-p2.1))=0:=by linear_combination (q2.2-p2.2)*(-d7)+(p1.2-p2.2)*c9
        exact (mul_eq_zero.mp this).resolve_left hwy
    have d9:(q1.1-p1.1)*(q2.2-p2.2)-(q1.2-p1.2)*(q2.1-p2.1)=0:=by
      by_cases hwx:w.1≠0
      . have:w.1*((q1.1-p1.1)*(q2.2-p2.2)-(q1.2-p1.2)*(q2.1-p2.1))=0:=by
          linear_combination (q1.1-p1.1)*(-c9)+(q2.1-p2.1)*d0
        exact (mul_eq_zero.mp this).resolve_left hwx
      . have hwy:w.2≠0:=fun hwy=>a0 (Prod.ext (not_not.mp hwx) hwy)
        have:w.2*((q1.1-p1.1)*(q2.2-p2.2)-(q1.2-p1.2)*(q2.1-p2.1))=0:=by linear_combination (q1.2-p1.2)*(-c9)+(q2.2-p2.2)*d0
        exact (mul_eq_zero.mp this).resolve_left hwy
    have e0:((q1.1-p1.1)-(q2.1-p2.1))*(z0.2-p1.2)-((q1.2-p1.2)-(q2.2-p2.2))*(z0.1-p1.1)=0:=by dsimp only[d1,d2,D_pq,det2] at hA0;linear_combination hA0+d8
    have e1:(d1-2)*((q1.1-p1.1)-(q2.1-p2.1))=0:=by dsimp only[d1,D_pq,det2];linear_combination (q1.1-p1.1)*e0-(z0.1-p1.1)*d9
    have e2:(d1-2)*((q1.2-p1.2)-(q2.2-p2.2))=0:=by dsimp only[d1,D_pq,det2];linear_combination (q1.2-p1.2)*e0-(z0.2-p1.2)*d9
    have hvx:(q1.1-p1.1)-(q2.1-p2.1)=0:=(mul_eq_zero.mp e1).resolve_left (sub_ne_zero.mpr c3);have hvy:(q1.2-p1.2)-(q2.2-p2.2)=0:=(mul_eq_zero.mp e2).resolve_left (sub_ne_zero.mpr c3);rw[hvx,mul_zero] at d3;rw[hvy,mul_zero] at d4;have hqx:=(mul_eq_zero.mp d3).resolve_left (sub_ne_zero.mpr (Ne.symm c4));have hqy:=(mul_eq_zero.mp d4).resolve_left (sub_ne_zero.mpr (Ne.symm c4))
    exact c6 (Prod.ext (sub_eq_zero.mp hqx) (sub_eq_zero.mp hqy))
  ·
    have e3:c-1≠0:=sub_ne_zero.mpr hc1_case;have e4:c*k2*(q1.1-q2.1)=2*(c-1)*w.1:=by rw[hB0] at hB1;linarith
    have e5:c*k2*(q1.2-q2.2)=2*(c-1)*w.2:=by rw[hB0] at hB2;linarith
    have e6:c*k2≠0:=fun h0=>by
      rw[h0,zero_mul] at e4 e5;have hx:w.1=0:=(mul_eq_zero.mp e4.symm).resolve_left (mul_ne_zero (by norm_num) e3)
      have hy:w.2=0:=(mul_eq_zero.mp e5.symm).resolve_left (mul_ne_zero (by norm_num) e3)
      exact a0 (Prod.ext hx hy)
    have e7:k2≠0:=fun h0=>e6 (by rw[h0,mul_zero])
    have e8:(q1.1-p1.1)*(q1.2-q2.2)-(q1.2-p1.2)*(q1.1-q2.1)=2*(c-1):=by
      have d6:c*k2*((q1.1-p1.1)*(q1.2-q2.2)-(q1.2-p1.2)*(q1.1-q2.1)-2*(c-1))=0:=by dsimp only[k1] at hB0;linear_combination (q1.1-p1.1)*e5-(q1.2-p1.2)*e4+2*(c-1)*hB0
      exact sub_eq_zero.mp ((mul_eq_zero.mp d6).resolve_left e6)
    have e9:c*((q2.1-p2.1)*(q1.2-q2.2)-(q2.2-p2.2)*(q1.1-q2.1))=2*(c-1):=by
      have d6:k2*(c*((q2.1-p2.1)*(q1.2-q2.2)-(q2.2-p2.2)*(q1.1-q2.1))-2*(c-1))=0:=by linear_combination (q2.1-p2.1)*e5-(q2.2-p2.2)*e4
      exact sub_eq_zero.mp ((mul_eq_zero.mp d6).resolve_left e7)
    have f0:2*(c-1)*(z0.1-p1.1)=c*d2*(q1.1-q2.1)+2*c*(p2.1-p1.1):=by rw[hA0] at hA1;linarith
    have f1:2*(c-1)*(z0.2-p1.2)=c*d2*(q1.2-q2.2)+2*c*(p2.2-p1.2):=by rw[hA0] at hA2;linarith
    have f2:c*((q1.1-p1.1)*(p1.2-p2.2)-(q1.2-p1.2)*(p1.1-p2.1))=2*(c-1):=by
      have h1:2*(c-1)*(d1-2)=c*d2*(2*(c-1))-2*c*((q1.1-p1.1)*(p1.2-p2.2)-(q1.2-p1.2)*(p1.1-p2.1)):=by dsimp only[d1,D_pq,det2];linear_combination (q1.1-p1.1)*f1-(q1.2-p1.2)*f0+c*d2*e8
      rw[hA0] at h1;linarith
    have f3:2*(c-1)*(z0.1-p2.1)=c*d2*(q1.1-q2.1)+2*(p2.1-p1.1):=by rw[hA0] at hA1;linarith
    have f4:2*(c-1)*(z0.2-p2.2)=c*d2*(q1.2-q2.2)+2*(p2.2-p1.2):=by rw[hA0] at hA2;linarith
    have f5:(q2.1-p2.1)*(p1.2-p2.2)-(q2.2-p2.2)*(p1.1-p2.1)=2*(c-1):=by
      have f6:d2-2=(q2.1-p2.1)*(z0.2-p2.2)-(q2.2-p2.2)*(z0.1-p2.1):=by dsimp only[d2,D_pq,det2];ring
      have h2:2*(c-1)*(d2-2)=d2*(2*(c-1))-2*((q2.1-p2.1)*(p1.2-p2.2)-(q2.2-p2.2)*(p1.1-p2.1)):=by linear_combination 2*(c-1)*f6+(q2.1-p2.1)*f4-(q2.2-p2.2)*f3+d2*e9
      linarith
    have f7:c*((q1.1-q2.1)*(p1.2-p2.2)-(q1.2-q2.2)*(p1.1-p2.1))=-2*(c-1)^2:=by linear_combination f2-c*f5
    have f8:c*((q1.1-q2.1)*(p1.2-p2.2)-(q1.2-q2.2)*(p1.1-p2.1))=2*(c-1)^2:=by linear_combination c*e8-e9
    have hsq:(c-1)^2=0:=by linarith
    exact e3 (sq_eq_zero_iff.mp hsq)
theorem D193
    {p1 q1 p2 q2:R2} (hpq1:p1≠q1) (hpq2:p2≠q2)
    (hne:(p1,q1)≠(p2,q2))
    (Z:Finset (R2))
    (hZ:∀ z∈Z,det2 p1 q1 z≠0/\D_pq p1 q1 z≠0 ∧ det2 p2 q2 z≠0/\D_pq p2 q2 z≠0 ∧ (D180 p1 q1).apply z=(D180 p2 q2).apply z) :
    Z.card<=3:=by
  by_contra hgt;have a4:4<=Z.card:=by omega
  obtain⟨z0,hz0_mem,hZ1⟩:∃ z0∈Z,3<=(Z.erase z0).card:=by
    obtain⟨z0,hz0⟩:=card_pos.mp (by omega:0 < Z.card)
    exact⟨z0,hz0,by rw[card_erase_of_mem hz0];omega⟩
  obtain⟨z1,hz1_e,hZ2⟩:∃ z1∈Z.erase z0,2<=((Z.erase z0).erase z1).card:=by
    obtain⟨z1,hz1⟩:=card_pos.mp (by omega:0 < (Z.erase z0).card)
    exact⟨z1,hz1,by rw[card_erase_of_mem hz1];omega⟩
  obtain⟨z2,hz2_e,hZ3⟩:∃ z2∈(Z.erase z0).erase z1,1<=(((Z.erase z0).erase z1).erase z2).card:=by
    obtain⟨z2,hz2⟩:=card_pos.mp (by omega:0 < ((Z.erase z0).erase z1).card)
    exact⟨z2,hz2,by rw[card_erase_of_mem hz2];omega⟩
  obtain⟨z3,a5⟩:=card_pos.mp (by omega:0 < (((Z.erase z0).erase z1).erase z2).card)
  have h10:z1≠z0:=(mem_erase.mp hz1_e).1;have a6:z1∈Z:=(mem_erase.mp hz1_e).2;have h21:z2≠z1:=(mem_erase.mp hz2_e).1;have h20:z2≠z0:=(mem_erase.mp (mem_erase.mp hz2_e).2).1;have a7:z2∈Z:=(mem_erase.mp (mem_erase.mp hz2_e).2).2;have h32:z3≠z2:=(mem_erase.mp a5).1;have h31:z3≠z1:=(mem_erase.mp (mem_erase.mp a5).2).1;have h30:z3≠z0:=(mem_erase.mp (mem_erase.mp (mem_erase.mp a5).2).2).1
  have a8:z3∈Z:=(mem_erase.mp (mem_erase.mp (mem_erase.mp a5).2).2).2;have hP0:=hZ z0 hz0_mem;have hP1:=hZ z1 a6;have hP2:=hZ z2 a7;have hP3:=hZ z3 a8
  have a9:det2 z0 z1 z2≠0:=fun hc =>
    D192 hpq1 hpq2 hne h10.symm h20.symm h21.symm hc hP0
      ⟨hP1.2.1,hP1.2.2.2.1,hP1.2.2.2.2⟩ ⟨hP2.2.1,hP2.2.2.2.1,hP2.2.2.2.2⟩
  have b0:det2 z0 z1 z3≠0:=fun hc =>
    D192 hpq1 hpq2 hne h10.symm h30.symm h31.symm hc hP0
      ⟨hP1.2.1,hP1.2.2.2.1,hP1.2.2.2.2⟩ ⟨hP3.2.1,hP3.2.2.2.1,hP3.2.2.2.2⟩
  have b1:det2 z0 z2 z3≠0:=fun hc =>
    D192 hpq1 hpq2 hne h20.symm h30.symm h32.symm hc hP0
      ⟨hP2.2.1,hP2.2.2.2.1,hP2.2.2.2.2⟩ ⟨hP3.2.1,hP3.2.2.2.1,hP3.2.2.2.2⟩
  have b2:det2 z1 z2 z3≠0:=fun hc =>
    D192 hpq1 hpq2 hne h21.symm h31.symm h32.symm hc hP1
      ⟨hP2.2.1,hP2.2.2.2.1,hP2.2.2.2.2⟩ ⟨hP3.2.1,hP3.2.2.2.1,hP3.2.2.2.2⟩
  let v0:Fin 3->ℝ:=![1,z0.1,z0.2];let v1:Fin 3->ℝ:=![1,z1.1,z1.2];let v2:Fin 3->ℝ:=![1,z2.1,z2.2];let v3:Fin 3->ℝ:=![1,z3.1,z3.2];let a0:=det2 z1 z2 z3;let a1:=-det2 z0 z2 z3;let a2:=det2 z0 z1 z3;let a3:=-det2 z0 z1 z2
  have b3:a0 • v0+a1 • v1+a2 • v2+a3 • v3=0:=by ext i;fin_cases i <;> simp[v0,v1,v2,v3,a0,a1,a2,a3,det2] <;> ring
  let c0:=D_pq p1 q1 z0/D_pq p2 q2 z0;let c1:=D_pq p1 q1 z1/D_pq p2 q2 z1;let c2:=D_pq p1 q1 z2/D_pq p2 q2 z2;let c3:=D_pq p1 q1 z3/D_pq p2 q2 z3;have b4:D184 p1 q1 *ᵥ v0=c0 • (D184 p2 q2 *ᵥ v0):=D191 hP0.2.1 hP0.2.2.2.1 hP0.2.2.2.2;have b5:D184 p1 q1 *ᵥ v1=c1 • (D184 p2 q2 *ᵥ v1):=D191 hP1.2.1 hP1.2.2.2.1 hP1.2.2.2.2;have b6:D184 p1 q1 *ᵥ v2=c2 • (D184 p2 q2 *ᵥ v2):=D191 hP2.2.1 hP2.2.2.2.1 hP2.2.2.2.2
  have b7:D184 p1 q1 *ᵥ v3=c3 • (D184 p2 q2 *ᵥ v3):=D191 hP3.2.1 hP3.2.2.2.1 hP3.2.2.2.2
  have b8:D184 p2 q2 *ᵥ ((a0*(c0-c3)) • v0+(a1*(c1-c3)) • v1+(a2*(c2-c3)) • v2)=0:=by
    have hA:D184 p1 q1 *ᵥ (a0 • v0+a1 • v1+a2 • v2+a3 • v3)=0:=by rw[b3,Matrix.mulVec_zero]
    have hB:a0 • (D184 p1 q1 *ᵥ v0)+a1 • (D184 p1 q1 *ᵥ v1)+a2 • (D184 p1 q1 *ᵥ v2)+a3 • (D184 p1 q1 *ᵥ v3)=0:=by simpa[Matrix.mulVec_add,Matrix.mulVec_smul] using hA
    rw[b4,b5,b6,b7] at hB
    have hC:D184 p2 q2 *ᵥ (a0 • (c0 • v0)+a1 • (c1 • v1)+a2 • (c2 • v2)+a3 • (c3 • v3))=0:=by simpa[Matrix.mulVec_add,Matrix.mulVec_smul] using hB
    have hD:D184 p2 q2 *ᵥ (c3 • (a0 • v0+a1 • v1+a2 • v2+a3 • v3))=0:=by rw[b3,smul_zero,Matrix.mulVec_zero]
    have b9:(a0*(c0-c3)) • v0+(a1*(c1-c3)) • v1+(a2*(c2-c3)) • v2=(a0 • (c0 • v0)+a1 • (c1 • v1)+a2 • (c2 • v2)+a3 • (c3 • v3))-c3 • (a0 • v0+a1 • v1+a2 • v2+a3 • v3):=by ext i;simp only[Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
    rw[b9,Matrix.mulVec_sub,hC,hD,sub_zero]
  have c4:=(D187 p2 q2 _).mp b8
  have hl0:a0*(c0-c3)+a1*(c1-c3)+a2*(c2-c3)=0:=by have:=congrFun c4 0;simpa[v0,v1,v2] using this
  have hl1:a0*(c0-c3)*z0.1+a1*(c1-c3)*z1.1+a2*(c2-c3)*z2.1=0:=by have:=congrFun c4 1;simpa[v0,v1,v2] using this
  have hl2:a0*(c0-c3)*z0.2+a1*(c1-c3)*z1.2+a2*(c2-c3)*z2.2=0:=by have:=congrFun c4 2;simpa[v0,v1,v2] using this
  have hb0:det2 z0 z1 z2*(a0*(c0-c3))=0:=by unfold det2;linear_combination (z1.1*z2.2-z1.2*z2.1)*hl0+(z1.2-z2.2)*hl1+(z2.1-z1.1)*hl2
  have hb1:det2 z0 z1 z2*(a1*(c1-c3))=0:=by unfold det2;linear_combination (z2.1*z0.2-z2.2*z0.1)*hl0+(z2.2-z0.2)*hl1+(z0.1-z2.1)*hl2
  have hb2:det2 z0 z1 z2*(a2*(c2-c3))=0:=by unfold det2;linear_combination (z0.1*z1.2-z0.2*z1.1)*hl0+(z0.2-z1.2)*hl1+(z1.1-z0.1)*hl2
  have hc0:c0=c3:=sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_left a9)).resolve_left b2);have hc1:c1=c3:=sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hb1).resolve_left a9)).resolve_left (neg_ne_zero.mpr b1));have hc2:c2=c3:=sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hb2).resolve_left a9)).resolve_left b0);let N:=D184 p1 q1-c3 • D184 p2 q2
  have hN0:N *ᵥ v0=0:=by change (D184 p1 q1-c3 • D184 p2 q2) *ᵥ v0=0;rw[Matrix.sub_mulVec,Matrix.smul_mulVec,b4,hc0,sub_self]
  have hN1:N *ᵥ v1=0:=by change (D184 p1 q1-c3 • D184 p2 q2) *ᵥ v1=0;rw[Matrix.sub_mulVec,Matrix.smul_mulVec,b5,hc1,sub_self]
  have hN2:N *ᵥ v2=0:=by change (D184 p1 q1-c3 • D184 p2 q2) *ᵥ v2=0;rw[Matrix.sub_mulVec,Matrix.smul_mulVec,b6,hc2,sub_self]
  have c5:N=0:=by
    ext i j
    have hr0:N i 0+N i 1*z0.1+N i 2*z0.2=0:=by have:=congrFun hN0 i;simpa[Matrix.mulVec,dotProduct,Fin.sum_univ_three,v0] using this
    have hr1:N i 0+N i 1*z1.1+N i 2*z1.2=0:=by have:=congrFun hN1 i;simpa[Matrix.mulVec,dotProduct,Fin.sum_univ_three,v1] using this
    have hr2:N i 0+N i 1*z2.1+N i 2*z2.2=0:=by have:=congrFun hN2 i;simpa[Matrix.mulVec,dotProduct,Fin.sum_univ_three,v2] using this
    fin_cases j
    . have:det2 z0 z1 z2*N i 0=0:=by
        unfold det2;linear_combination (z1.1*z2.2-z1.2*z2.1)*hr0+(z2.1*z0.2-z2.2*z0.1)*hr1+(z0.1*z1.2-z0.2*z1.1)*hr2
      exact (mul_eq_zero.mp this).resolve_left a9
    . have:det2 z0 z1 z2*N i 1=0:=by
        unfold det2;linear_combination (z1.2-z2.2)*hr0+(z2.2-z0.2)*hr1+(z0.2-z1.2)*hr2
      exact (mul_eq_zero.mp this).resolve_left a9
    . have:det2 z0 z1 z2*N i 2=0:=by
        unfold det2;linear_combination (z2.1-z1.1)*hr0+(z0.1-z2.1)*hr1+(z1.1-z0.1)*hr2
      exact (mul_eq_zero.mp this).resolve_left a9
  have c6:D184 p1 q1=c3 • D184 p2 q2:=sub_eq_zero.mp c5;obtain⟨_,hp,hq⟩:=D190 hpq1 c6;exact hne (Prod.ext hp hq)
lemma D194 (N:ℕ) : ∑ j∈Finset.range N,((1/2:ℝ)^j)<=2:=by
  induction N with
  | zero=>simp
  | succ N ih =>
    have a0 : ∑ j∈Finset.range (N+1),((1/2:ℝ)^j)=2-(1/2:ℝ)^N:=by
      clear ih
      induction N with
      | zero=>norm_num
      | succ k ihk =>
        rw[Finset.sum_range_succ,ihk];ring
    rw[a0];have hnn:(0:ℝ)<=(1/2:ℝ)^N:=by positivity
    linarith
lemma D195 (N:ℕ) : ∑ j∈Finset.range (N+1),(2^j:ℕ)<=2*2^N:=by
  induction N with
  | zero=>simp
  | succ N ih =>
    rw[Finset.sum_range_succ,pow_succ];omega
lemma D196 (N:ℕ) : ∑ j∈Finset.range (N+1),(4^j:ℕ)<=2*4^N:=by
  induction N with
  | zero=>simp
  | succ N ih =>
    rw[Finset.sum_range_succ,pow_succ];omega
lemma D197 {α β : Type*} [DecidableEq β] (s:Finset α)
    (t : α->Finset β) (f : β->ℝ) (hf:∀ b,0<=f b) :
    ∑ b∈s.biUnion t,f b<=∑ a∈s,∑ b∈t a,f b:=by
  induction s using Finset.induction_on with
  | empty=>simp
  | insert a s ha ih =>
    rw[biUnion_insert,sum_insert ha]
    have hle : ∑ b∈t a∪s.biUnion t,f b<=(∑ b∈t a,f b)+∑ b∈s.biUnion t,f b:=by have a0:=sum_union_inter (s₁:=t a) (s₂:=s.biUnion t) (f:=f);have hnn:0<=∑ b∈t a∩s.biUnion t,f b:=sum_nonneg fun b _=>hf b;linarith
    linarith
noncomputable def D198 (S:Finset (R2)):Finset (((R2)×(R2))×(R2)):=((S ×ˢ S) ×ˢ S).filter fun t=>det2 t.1.1 t.1.2 t.2=2
set_option maxHeartbeats 1200000 in
theorem D199 (inc:IncidenceBounds) (S:Finset (R2)):((D198 S).card:ℝ)<=10^32*(S.card:ℝ)^(20/9:ℝ):=by
  classical
  set n:=S.card;set U:=D198 S
  by_cases hn_small:n < 512
  . by_cases hn0:n=0
    . have hS0:S=∅:=card_eq_zero.mp hn0;have hU0:U=∅:=by simp[U,D198,hS0]
      rw[hU0,card_empty,Nat.cast_zero];positivity
    have a0:U.card<=n^3:=by
      calc U.card<=((S ×ˢ S) ×ˢ S).card:=card_filter_le _ _
        _=n^3:=by rw[card_product,card_product];ring
    have a1:(1:ℝ)<=n:=by exact_mod_cast (Nat.pos_of_ne_zero hn0)
    have a2:(n:ℝ)^(2:ℝ)<=(n:ℝ)^(20/9:ℝ):=Real.rpow_le_rpow_of_exponent_le a1 (by norm_num)
    have a3:(U.card:ℝ)<=(n:ℝ)^3:=by exact_mod_cast a0
    have a4:(n:ℝ)<=512:=by exact_mod_cast (le_of_lt hn_small)
    have hsq:(n:ℝ)^2=(n:ℝ)^(2:ℝ):=by rw[Real.rpow_two]
    rw[<- hsq] at a2;have h1:(n:ℝ)^3<=512*(n:ℝ)^2:=by nlinarith [sq_nonneg (n:ℝ)]
    have h2:(0:ℝ)<=(n:ℝ)^(20/9:ℝ):=by positivity
    linarith
  have a5:512<=n:=not_lt.mp hn_small;have a6:(0:ℝ) < n:=by exact_mod_cast (by omega:0 < n)
  have a1:(1:ℝ)<=n:=by exact_mod_cast (by omega:1<=n)
  set a7:=Nat.sqrt n
  have a8:2<=a7:=by
    have:2^2<=n:=by omega
    exact (Nat.le_sqrt.mpr (by simpa[sq] using this))
  have a9:a7^2<=n:=by simpa[sq] using Nat.sqrt_le n
  have b0:n < (a7+1)^2:=by simpa[sq] using Nat.lt_succ_sqrt n
  let b1:=(((S ×ˢ S).filter fun pq=>pq.1≠pq.2).image fun pq=>D162 pq.1 pq.2).filter
    fun l=>a7+1<=(S.filter (·∈l)).card
  have b2:(b1.card:ℝ)<=2*10^10*(n:ℝ)^(1/2:ℝ):=by
    have b3:=inc.rich_lines S b1 (a7+1) (by omega) fun l hl=>by
      have hf:=mem_filter.mp hl
      rcases mem_image.mp hf.1 with ⟨pq,hpq,rfl⟩
      exact⟨D163 (mem_filter.mp hpq).2,hf.2⟩
    have b4:(0:ℝ) < (a7+1:ℕ):=by positivity
    have b5:(n:ℝ)<=((a7+1:ℕ):ℝ)^2:=by exact_mod_cast (le_of_lt b0)
    have b6:(n:ℝ)^(1/2:ℝ)<=((a7+1:ℕ):ℝ):=by
      have hsq:((n:ℝ)^(1/2:ℝ))^2=(n:ℝ):=by rw[<- Real.rpow_natCast,<- Real.rpow_mul a6.le];norm_num
      nlinarith [sq_nonneg (((a7+1:ℕ):ℝ)-(n:ℝ)^(1/2:ℝ)),Real.rpow_nonneg a6.le (1/2:ℝ)]
    have b7:(n:ℝ)^2/((a7+1:ℕ):ℝ)^3<=(n:ℝ)^(1/2:ℝ):=by
      rw[div_le_iff₀ (by positivity)]
      have h1:(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ)=n:=by rw[<- Real.rpow_add a6];norm_num
      have h2:(n:ℝ)*((a7+1:ℕ):ℝ)^2<=((a7+1:ℕ):ℝ)^2*((a7+1:ℕ):ℝ)^2:=by nlinarith
      have h3:(n:ℝ)^2=(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ)*(n:ℝ):=by rw[h1,sq]
      have h4:(n:ℝ)^(1/2:ℝ)*(n:ℝ)<=((a7+1:ℕ):ℝ)*((a7+1:ℕ):ℝ)^2:=mul_le_mul b6 b5 a6.le b4.le
      have h5:(n:ℝ)^(1/2:ℝ)*((n:ℝ)^(1/2:ℝ)*(n:ℝ)) ≤
          (n:ℝ)^(1/2:ℝ)*(((a7+1:ℕ):ℝ)*((a7+1:ℕ):ℝ)^2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith
    have b8:(n:ℝ)/((a7+1:ℕ):ℝ)<=(n:ℝ)^(1/2:ℝ):=by
      rw[div_le_iff₀ b4]
      have h1:(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ)=n:=by rw[<- Real.rpow_add a6];norm_num
      nlinarith [Real.rpow_nonneg a6.le (1/2:ℝ)]
    linarith
  let b9:=U.filter fun t =>
    D162 t.1.1 t.1.2∈b1 ∧
    D162 t.1.2 t.2∈b1 ∧
    D162 t.2 t.1.1∈b1
  have c0:(b9.card:ℝ)<=8*10^30*(n:ℝ)^(20/9:ℝ):=by
    have c4:b9.card<=b1.card^3:=by
      let f:(((R2)×(R2))×(R2))->(Set (R2)×Set (R2))×Set (R2):=fun t=>((D162 t.1.1 t.1.2,D162 t.1.2 t.2),D162 t.2 t.1.1)
      have c5:Set.MapsTo f (↑b9) (↑((b1 ×ˢ b1) ×ˢ b1)):=by intro t ht;have hf':=(mem_filter.mp ht).2;exact mem_product.mpr ⟨mem_product.mpr ⟨hf'.1,hf'.2.1⟩,hf'.2.2⟩
      have c6:Set.InjOn f (↑b9):=by
        intro t1_ ht1_ t2_ ht2_ heq;have hd1:det2 t1_.1.1 t1_.1.2 t1_.2=2:=(mem_filter.mp (mem_filter.mp ht1_).1).2;have c7:t1_.1.1≠t1_.1.2:=fun h=>by rw[h,D159] at hd1;norm_num at hd1
        have c8:t1_.1.2≠t1_.2:=fun h=>by rw[h,D161] at hd1;norm_num at hd1
        have c9:t1_.2≠t1_.1.1:=fun h=>by rw[h,D160] at hd1;norm_num at hd1
        have hL1:D162 t1_.1.1 t1_.1.2=D162 t2_.1.1 t2_.1.2:=(Prod.mk.inj (Prod.mk.inj heq).1).1;have hL2:D162 t1_.1.2 t1_.2=D162 t2_.1.2 t2_.2:=(Prod.mk.inj (Prod.mk.inj heq).1).2;have hL3:D162 t1_.2 t1_.1.1=D162 t2_.2 t2_.1.1:=(Prod.mk.inj heq).2
        have d0:D162 t1_.1.1 t1_.1.2≠D162 t1_.2 t1_.1.1:=fun h=>by have hq:t1_.1.2∈D162 t1_.2 t1_.1.1:=h ▸ D165 _ _;change det2 t1_.2 t1_.1.1 t1_.1.2=0 at hq;rw[D157] at hq;linarith
        have d1:D162 t1_.1.1 t1_.1.2≠D162 t1_.1.2 t1_.2:=fun h=>by have hr:t1_.2∈D162 t1_.1.1 t1_.1.2:=h ▸ D165 _ _;change det2 t1_.1.1 t1_.1.2 t1_.2=0 at hr;linarith
        have d2:D162 t1_.1.2 t1_.2≠D162 t1_.2 t1_.1.1:=fun h=>by have hp:t1_.1.1∈D162 t1_.1.2 t1_.2:=h ▸ D165 _ _;change det2 t1_.1.2 t1_.2 t1_.1.1=0 at hp;rw[<- D157] at hp;linarith
        have d3:t1_.1.1=t2_.1.1:=D134 (D163 c7) (D163 c9) d0
            (D164 _ _) (D165 _ _)
            (hL1 ▸ D164 _ _) (hL3 ▸ D165 _ _)
        have d4:t1_.1.2=t2_.1.2:=D134 (D163 c7) (D163 c8) d1
            (D165 _ _) (D164 _ _)
            (hL1 ▸ D165 _ _) (hL2 ▸ D164 _ _)
        have d5:t1_.2=t2_.2:=D134 (D163 c8) (D163 c9) d2
            (D165 _ _) (D164 _ _)
            (hL2 ▸ D165 _ _) (hL3 ▸ D164 _ _)
        exact Prod.ext (Prod.ext d3 d4) d5
      calc b9.card<=((b1 ×ˢ b1) ×ˢ b1).card:=card_le_card_of_injOn f c5 c6
        _=b1.card^3:=by rw[card_product,card_product];ring
    have a3:(b9.card:ℝ)<=(b1.card:ℝ)^3:=by exact_mod_cast c4
    have d6:(b1.card:ℝ)^3<=(2*10^10*(n:ℝ)^(1/2:ℝ))^3:=pow_le_pow_left₀ (Nat.cast_nonneg _) b2 3
    have d7:(2*10^10*(n:ℝ)^(1/2:ℝ))^3=8*10^30*(n:ℝ)^(3/2:ℝ):=by rw[mul_pow,<- Real.rpow_natCast ((n:ℝ)^_),<- Real.rpow_mul a6.le];norm_num
    have d8:(n:ℝ)^(3/2:ℝ)<=(n:ℝ)^(20/9:ℝ):=Real.rpow_le_rpow_of_exponent_le a1 (by norm_num)
    linarith
  let d9:=(S ×ˢ S).filter fun pq=>pq.1≠pq.2/\(S.filter (·∈D162 pq.1 pq.2)).card<=a7;let U_1:=U.filter fun t=>(t.1.1,t.1.2)∈d9
  have e0:U.card<=b9.card+3*U_1.card:=by
    let U_2:=U.filter fun t=>(t.1.2,t.2)∈d9;let U_3:=U.filter fun t=>(t.2,t.1.1)∈d9
    have e1:U⊆b9∪(U_1∪(U_2∪U_3)):=by
      intro t ht
      by_cases hH:t∈b9
      . exact Finset.mem_union_left _ hH
      . refine Finset.mem_union_right _ ?_
        have e2:=mem_product.mp (mem_filter.mp ht).1;have e3:=mem_product.mp e2.1;have hd:det2 t.1.1 t.1.2 t.2=2:=(mem_filter.mp ht).2;have h12:t.1.1≠t.1.2:=fun h=>by rw[h,D159] at hd;norm_num at hd
        have h23:t.1.2≠t.2:=fun h=>by rw[h,D161] at hd;norm_num at hd
        have h31:t.2≠t.1.1:=fun h=>by rw[h,D160] at hd;norm_num at hd
        have e4:¬ (D162 t.1.1 t.1.2∈b1 ∧ D162 t.1.2 t.2∈b1/\D162 t.2 t.1.1∈b1):=fun h=>hH (mem_filter.mpr ⟨ht,h⟩)
        have e5:∀ a∈S,∀ b∈S,a≠b →
            (S.filter (·∈D162 a b)).card<=a7\/D162 a b∈b1:=by
          intro a ha b hb hab
          by_cases hc:(S.filter (·∈D162 a b)).card<=a7
          . exact Or.inl hc
          . refine Or.inr (mem_filter.mpr ⟨mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab⟩,rfl⟩,by omega⟩)
        rcases e5 t.1.1 e3.1 t.1.2 e3.2 h12 with c1 | m1
        . exact Finset.mem_union_left _ (mem_filter.mpr ⟨ht,mem_filter.mpr ⟨mem_product.mpr ⟨e3.1,e3.2⟩,h12,c1⟩⟩)
        rcases e5 t.1.2 e3.2 t.2 e2.2 h23 with c2 | m2
        . exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_filter.mpr ⟨ht,mem_filter.mpr ⟨mem_product.mpr ⟨e3.2,e2.2⟩,h23,c2⟩⟩))
        rcases e5 t.2 e2.2 t.1.1 e3.1 h31 with c3 | m3
        . exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_filter.mpr ⟨ht,mem_filter.mpr ⟨mem_product.mpr ⟨e2.2,e3.1⟩,h31,c3⟩⟩))
        exact absurd ⟨m1,m2,m3⟩ e4
    have e6:U_2.card=U_1.card:=by
      refine Finset.card_bij (fun t _=>((t.1.2,t.2),t.1.1)) ?_ ?_ ?_
      . intro t ht;have hf:=mem_filter.mp ht;have hu:=mem_filter.mp hf.1;have hp:=mem_product.mp hu.1;have hp1:=mem_product.mp hp.1;refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hp1.2,hp.2⟩,hp1.1⟩,?_⟩,hf.2⟩
        rw[<- D157];exact hu.2
      . intro a _ b _ h
        exact Prod.ext (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj (Prod.mk.inj h).1).1)
          (Prod.mk.inj (Prod.mk.inj h).1).2
      . intro t ht;have hf:=mem_filter.mp ht;have hu:=mem_filter.mp hf.1;have hp:=mem_product.mp hu.1;have hp1:=mem_product.mp hp.1;refine⟨((t.2,t.1.1),t.1.2),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hp.2,hp1.1⟩,hp1.2⟩,?_⟩,hf.2⟩,rfl⟩
        rw[D157];exact hu.2
    have e7:U_3.card=U_1.card:=by
      refine Finset.card_bij (fun t _=>((t.2,t.1.1),t.1.2)) ?_ ?_ ?_
      . intro t ht;have hf:=mem_filter.mp ht;have hu:=mem_filter.mp hf.1;have hp:=mem_product.mp hu.1;have hp1:=mem_product.mp hp.1;refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hp.2,hp1.1⟩,hp1.2⟩,?_⟩,hf.2⟩
        rw[D157];exact hu.2
      . intro a _ b _ h
        exact Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2)
          (Prod.mk.inj (Prod.mk.inj h).1).1
      . intro t ht;have hf:=mem_filter.mp ht;have hu:=mem_filter.mp hf.1;have hp:=mem_product.mp hu.1;have hp1:=mem_product.mp hp.1;refine⟨((t.1.2,t.2),t.1.1),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hp1.2,hp.2⟩,hp1.1⟩,?_⟩,hf.2⟩,rfl⟩
        rw[<- D157];exact hu.2
    have h1:=card_le_card e1;have h2:=card_union_le b9 (U_1∪(U_2∪U_3));have h3:=card_union_le U_1 (U_2∪U_3);have h4:=card_union_le U_2 U_3;omega
  let L:=d9.image fun pq=>D166 pq.1 pq.2;let m:Set (R2)->ℕ:=fun l=>(S.filter (·∈l)).card;let w:Set (R2)->ℕ:=fun l=>(d9.filter fun pq=>D166 pq.1 pq.2=l).card
  have e8:U_1.card=∑ l∈L,m l*w l:=by
    have e9:U_1.card=∑ pq∈d9,m (D166 pq.1 pq.2):=by
      have f0:U_1=d9.biUnion fun pq=>(S.filter (·∈D166 pq.1 pq.2)).image fun r=>(pq,r):=by
        ext ⟨⟨p,q⟩,r⟩;simp only[U_1,U,D198,mem_filter,mem_product,mem_biUnion,mem_image,Prod.mk.injEq];simp only[D166,Set.mem_ofPred_eq];constructor
        . rintro⟨⟨⟨⟨_,_⟩,hr⟩,hd⟩,hpq⟩;exact⟨(p,q),hpq,r,⟨hr,hd⟩,rfl,rfl⟩
        . rintro⟨⟨p',q'⟩,hpq,r',⟨hr',hd⟩,⟨rfl,rfl⟩,rfl⟩;have f1:=mem_product.mp (mem_filter.mp hpq).1;exact⟨⟨⟨⟨f1.1,f1.2⟩,hr'⟩,hd⟩,hpq⟩
      rw[f0,Finset.card_biUnion]
      . apply sum_congr rfl;intro pq _;exact card_image_of_injective _ fun _ _ h=>(Prod.mk.inj h).2
      . intro a _ b _ hne;change Disjoint _ _;rw[disjoint_left];intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨_,_,rfl⟩
        rcases mem_image.mp hx2 with ⟨_,_,h2⟩
        exact hne (Prod.mk.inj h2).1.symm
    rw[e9];rw[<- Finset.sum_fiberwise_of_maps_to (g:=fun pq=>D166 pq.1 pq.2) (t:=L) (fun pq hpq=>mem_image.mpr ⟨pq,hpq,rfl⟩)];apply sum_congr rfl;intro l _;have f2 : ∑ pq∈d9.filter (fun pq=>D166 pq.1 pq.2=l),m (D166 pq.1 pq.2)=∑ _pq∈d9.filter (fun pq=>D166 pq.1 pq.2=l),m l:=sum_congr rfl fun pq hpq=>by rw[(mem_filter.mp hpq).2]
    rw[f2,sum_const,smul_eq_mul,mul_comm]
  have f3 : ∑ l∈L,w l<=n^2:=by
    have heq : ∑ l∈L,w l=d9.card:=by
      have:=Finset.sum_fiberwise_of_maps_to (g:=fun pq=>D166 pq.1 pq.2) (t:=L)
        (f:=fun _=>(1:ℕ)) (fun pq hpq=>mem_image.mpr ⟨pq,hpq,rfl⟩)
      simpa[w] using this
    rw[heq]
    calc d9.card<=(S ×ˢ S).card:=card_filter_le _ _
      _=n^2:=by rw[card_product,sq]
  have f4:∀ l∈L,w l<=n:=by
    intro l _
    refine card_le_card_of_injOn Prod.fst
      (fun pq hpq=>(mem_product.mp (mem_filter.mp (mem_filter.mp hpq).1).1).1) ?_
    intro a ha b hb f5;have ha':=mem_filter.mp ha;have hb':=mem_filter.mp hb;have f6:=(mem_filter.mp ha'.1).2.1;have f7:=(mem_filter.mp hb'.1).2.1;have f8:D166 a.1 a.2=D166 a.1 b.2:=by rw[ha'.2,<- hb'.2,f5]
    exact Prod.ext f5 (D168 f6 (f5 ▸ f7) f8)
  have f9:∀ l,m l<=n:=fun l=>card_filter_le _ _
  have g0:∀ l∈L,D133 l:=by
    intro l hl
    rcases mem_image.mp hl with ⟨pq,hpq,rfl⟩
    exact D167 (mem_filter.mp hpq).2.1
  set k:=Nat.floor ((n:ℝ)^(2/9:ℝ))
  have g1:4<=k:=by
    refine Nat.le_floor ?_
    have g2:(512:ℝ)<=n:=by exact_mod_cast a5
    have a2:(512:ℝ)^(2/9:ℝ)<=(n:ℝ)^(2/9:ℝ):=Real.rpow_le_rpow (by norm_num) g2 (by norm_num)
    have heq:(512:ℝ)^(2/9:ℝ)=4:=by
      have:(512:ℝ)=(2:ℝ)^(9:ℝ):=by norm_num
      rw[this,<- Real.rpow_mul (by norm_num)];norm_num
    linarith
  have g3:(k:ℝ)<=(n:ℝ)^(2/9:ℝ):=Nat.floor_le (by positivity)
  have g4:(n:ℝ)^(2/9:ℝ) < (k:ℝ)+1:=Nat.lt_floor_add_one _;have g5:(0:ℝ) < k:=by exact_mod_cast (by omega:0 < k)
  have g6:(n:ℝ)^(2/9:ℝ)<=2*(k:ℝ):=by
    have:(1:ℝ)<=k:=by exact_mod_cast (by omega:1<=k)
    linarith
  have g7:k^2<=n:=by
    have a3:((k^2:ℕ):ℝ)<=(n:ℝ):=by
      push_cast;have h1:(k:ℝ)^2<=((n:ℝ)^(2/9:ℝ))^2:=pow_le_pow_left₀ g5.le g3 2
      have h2:((n:ℝ)^(2/9:ℝ))^2=(n:ℝ)^(4/9:ℝ):=by rw[<- Real.rpow_natCast,<- Real.rpow_mul a6.le];norm_num
      have h3:(n:ℝ)^(4/9:ℝ)<=(n:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le a1 (by norm_num)
      rw[Real.rpow_one] at h3;linarith
    exact_mod_cast a3
  set g8:=n/k;have g9:k<=g8:=(Nat.le_div_iff_mul_le (by omega)).mpr (by simpa[sq] using g7)
  let h6:=L.filter fun l=>m l < k;let h7:=L.filter fun l=>k<=m l/\m l<=g8;let h8:=L.filter fun l=>g8 < m l
  have h9 : ∑ l∈L,m l*w l=(∑ l∈h6,m l*w l)+(∑ l∈h7,m l*w l)+(∑ l∈h8,m l*w l):=by
    have h1:L=h6∪(h7∪h8):=by
      ext l;simp only[h6,h7,h8,mem_union,mem_filter];constructor
      . intro hl
        by_cases hlt:m l < k
        . exact Or.inl ⟨hl,hlt⟩
        . by_cases hle:m l<=g8
          . exact Or.inr (Or.inl ⟨hl,not_lt.mp hlt,hle⟩)
          . exact Or.inr (Or.inr ⟨hl,not_le.mp hle⟩)
      . rintro (⟨hl,_⟩ | ⟨hl,_⟩ | ⟨hl,_⟩) <;> exact hl
    have hd1:Disjoint h6 (h7∪h8):=by rw[disjoint_left];intro l h1 h2;simp only[h6,h7,h8,mem_union,mem_filter] at h1 h2;omega
    have hd2:Disjoint h7 h8:=by rw[disjoint_left];intro l h1 h2;simp only[h7,h8,mem_filter] at h1 h2;omega
    conv_lhs=>rw[h1]
    rw[sum_union hd1,sum_union hd2,add_assoc]
  have i0:((∑ l∈h6,m l*w l:ℕ):ℝ)<=(n:ℝ)^(20/9:ℝ):=by
    have i1 : ∑ l∈h6,m l*w l<=k*n^2:=by
      calc ∑ l∈h6,m l*w l
          <= ∑ l∈h6,k*w l:=sum_le_sum fun l hl =>
            Nat.mul_le_mul_right _ (le_of_lt (mem_filter.mp hl).2)
        _=k*∑ l∈h6,w l:=(mul_sum _ _ _).symm
        _<=k*∑ l∈L,w l:=Nat.mul_le_mul_left k (Finset.sum_le_sum_of_subset (filter_subset _ _))
        _<=k*n^2:=Nat.mul_le_mul_left k f3
    have a3:((∑ l∈h6,m l*w l:ℕ):ℝ)<=(k:ℝ)*(n:ℝ)^2:=by exact_mod_cast i1
    have heq:(n:ℝ)^(2/9:ℝ)*(n:ℝ)^2=(n:ℝ)^(20/9:ℝ):=by rw[<- Real.rpow_natCast (n:ℝ) 2,<- Real.rpow_add a6];norm_num
    nlinarith [sq_nonneg (n:ℝ)]
  have i2:((∑ l∈h8,m l*w l:ℕ):ℝ)<=2*10^10*(n:ℝ)^(20/9:ℝ):=by
    have b3:=inc.rich_lines S h8 (g8+1) (by omega) fun l hl=>by
      have hf:=mem_filter.mp hl;refine⟨g0 l hf.1,?_⟩
      change g8+1<=m l;omega
    have i3:n < (g8+1)*k:=by
      have:=Nat.lt_div_mul_add (a:=n) (b:=k) (by omega:0 < k)
      have i4:(g8+1)*k=n/k*k+k:=by dsimp only[g8];ring
      omega
    have i5:(n:ℝ)<=((g8+1:ℕ):ℝ)*(k:ℝ):=by exact_mod_cast (le_of_lt i3)
    have i6:(0:ℝ) < ((g8+1:ℕ):ℝ):=by positivity
    have i7:(n:ℝ)/((g8+1:ℕ):ℝ)<=(k:ℝ):=(div_le_iff₀ i6).mpr (by linarith)
    have b7:(n:ℝ)^2/((g8+1:ℕ):ℝ)^3<=(k:ℝ):=by
      have h1:(n:ℝ)^2/((g8+1:ℕ):ℝ)^3=((n:ℝ)/((g8+1:ℕ):ℝ))^3/(n:ℝ):=by field_simp [a6.ne',i6.ne']
      rw[h1,div_le_iff₀ a6];have h2:((n:ℝ)/((g8+1:ℕ):ℝ))^3<=(k:ℝ)^3:=pow_le_pow_left₀ (by positivity) i7 3
      have h3:(k:ℝ)^2<=(n:ℝ):=by exact_mod_cast g7
      have h4:(k:ℝ)^3<=(k:ℝ)*(n:ℝ):=by nlinarith
      linarith
    have i8:(h8.card:ℝ)<=2*10^10*(k:ℝ):=by linarith
    have i1 : ∑ l∈h8,m l*w l<=h8.card*n^2:=by
      calc ∑ l∈h8,m l*w l
          <= ∑ _l∈h8,n^2:=sum_le_sum fun l hl=>by rw[sq];exact Nat.mul_le_mul (f9 l) (f4 l (mem_filter.mp hl).1)
        _=h8.card*n^2:=by rw[sum_const,smul_eq_mul]
    have a3:((∑ l∈h8,m l*w l:ℕ):ℝ)<=(h8.card:ℝ)*(n:ℝ)^2:=by exact_mod_cast i1
    have heq:(n:ℝ)^(2/9:ℝ)*(n:ℝ)^2=(n:ℝ)^(20/9:ℝ):=by rw[<- Real.rpow_natCast (n:ℝ) 2,<- Real.rpow_add a6];norm_num
    have h1:(h8.card:ℝ)*(n:ℝ)^2<=2*10^10*(k:ℝ)*(n:ℝ)^2:=by nlinarith [sq_nonneg (n:ℝ)]
    have h2:2*10^10*(k:ℝ)*(n:ℝ)^2<=2*10^10*(n:ℝ)^(2/9:ℝ)*(n:ℝ)^2:=by nlinarith [sq_nonneg (n:ℝ)]
    linarith
  have i9 : ∑ l∈h7,((m l:ℝ)^2)<=32*10^10*(n:ℝ)^(16/9:ℝ):=by
    set j0:=Nat.log 2 (g8/k)
    let j1:ℕ->Finset (Set (R2)):=fun j =>
      h7.filter fun l=>2^j*k<=m l/\m l < 2^(j+1)*k
    have j2:h7⊆(Finset.range (j0+1)).biUnion j1:=by
      intro l hl;have j3:=(mem_filter.mp hl).2;set q:=m l/k;have hq1:1<=q:=Nat.div_pos j3.1 (by omega)
      have j4:q<=g8/k:=Nat.div_le_div_right j3.2;set j:=Nat.log 2 q;have j5:j<=j0:=Nat.log_mono_right j4;refine mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨hl,?_,?_⟩⟩
      . have h1:2^j<=q:=Nat.pow_log_le_self 2 (by omega)
        calc 2^j*k<=q*k:=Nat.mul_le_mul_right k h1
          _<=m l:=Nat.div_mul_le_self (m l) k
      . have h2:q < 2^(j+1):=Nat.lt_pow_succ_log_self (by norm_num) q
        have h3:m l < (q+1)*k:=by
          have:=Nat.lt_div_mul_add (a:=m l) (b:=k) (by omega:0 < k)
          have:(q+1)*k=m l/k*k+k:=by dsimp only[q];ring
          omega
        have h4:(q+1)*k<=2^(j+1)*k:=Nat.mul_le_mul_right k (by omega)
        omega
    have j6 : ∑ l∈h7,((m l:ℝ)^2) ≤
        ∑ j∈Finset.range (j0+1),∑ l∈j1 j,((m l:ℝ)^2):=by
      calc ∑ l∈h7,((m l:ℝ)^2)
          <= ∑ l∈(Finset.range (j0+1)).biUnion j1,((m l:ℝ)^2):=Finset.sum_le_sum_of_subset_of_nonneg j2 (fun _ _ _=>sq_nonneg _)
        _<=∑ j∈Finset.range (j0+1),∑ l∈j1 j,((m l:ℝ)^2):=D197 _ _ _ (fun _=>sq_nonneg _)
    have j7:∀ j∈Finset.range (j0+1),∑ l∈j1 j,((m l:ℝ)^2) ≤
          4*10^10*((n:ℝ)^2/(k:ℝ)*(1/2:ℝ)^j+(n:ℝ)*(k:ℝ)*(2:ℝ)^j):=by
      intro j _;set t:=2^j*k
      have j8:2<=t:=by
        have:1<=2^j:=Nat.one_le_pow j 2 (by norm_num)
        dsimp only[t];nlinarith
      have j9:(0:ℝ) < t:=by exact_mod_cast (by omega:0 < t)
      have b3:=inc.rich_lines S (j1 j) t j8 fun l hl=>by have hf:=mem_filter.mp hl;exact⟨g0 l (mem_filter.mp hf.1).1,hf.2.1⟩
      have k0 : ∑ l∈j1 j,((m l:ℝ)^2)<=((j1 j).card:ℝ)*(4*(t:ℝ)^2):=by
        calc ∑ l∈j1 j,((m l:ℝ)^2)
            <= ∑ _l∈j1 j,(4*(t:ℝ)^2):=sum_le_sum fun l hl=>by
              have hlt:m l<=2*t:=by
                have:=(mem_filter.mp hl).2.2;have h2t:2^(j+1)*k=2*t:=by dsimp only[t];rw[pow_succ];ring
                omega
              have k1:(m l:ℝ)<=2*(t:ℝ):=by exact_mod_cast hlt
              have hsq:=pow_le_pow_left₀ (Nat.cast_nonneg _) k1 2;linarith [show (2*(t:ℝ))^2=4*(t:ℝ)^2 by ring]
          _=((j1 j).card:ℝ)*(4*(t:ℝ)^2):=by rw[sum_const,nsmul_eq_mul]
      have k2:10^10*((n:ℝ)^2/(t:ℝ)^3+(n:ℝ)/(t:ℝ))*(4*(t:ℝ)^2)=4*10^10*((n:ℝ)^2/(t:ℝ)+(n:ℝ)*(t:ℝ)):=by field_simp [j9.ne']
      have k3:(t:ℝ)=(2:ℝ)^j*(k:ℝ):=by push_cast [t];rfl
      have k4:(n:ℝ)^2/(t:ℝ)=(n:ℝ)^2/(k:ℝ)*(1/2:ℝ)^j:=by rw[k3,one_div,inv_pow];field_simp [g5.ne']
      have k5:(n:ℝ)*(t:ℝ)=(n:ℝ)*(k:ℝ)*(2:ℝ)^j:=by rw[k3];ring
      have h1:((j1 j).card:ℝ)*(4*(t:ℝ)^2) ≤
          10^10*((n:ℝ)^2/(t:ℝ)^3+(n:ℝ)/(t:ℝ))*(4*(t:ℝ)^2) :=
        mul_le_mul_of_nonneg_right b3 (by positivity)
      linarith
    have k6 : ∑ j∈Finset.range (j0+1),((n:ℝ)^2/(k:ℝ)*(1/2:ℝ)^j) ≤
        2*((n:ℝ)^2/(k:ℝ)):=by
      rw[<- mul_sum]
      have h:=mul_le_mul_of_nonneg_left (D194 (j0+1))
        (show (0:ℝ)<=(n:ℝ)^2/(k:ℝ) by positivity)
      linarith
    have k7 : ∑ j∈Finset.range (j0+1),((n:ℝ)*(k:ℝ)*(2:ℝ)^j) ≤
        2*((n:ℝ)^2/(k:ℝ)):=by
      rw[<- mul_sum]
      have k8 : ∑ j∈Finset.range (j0+1),((2:ℝ)^j)<=2*(2:ℝ)^j0:=by exact_mod_cast D195 j0
      have k9:2^j0<=g8/k:=Nat.pow_log_le_self 2 (by
        have:1<=g8/k:=Nat.div_pos g9 (by omega)
        omega)
      have l0:(2:ℝ)^j0*(k:ℝ)<=(g8:ℝ):=by have i1:2^j0*k<=g8:=(Nat.mul_le_mul_right k k9).trans (Nat.div_mul_le_self g8 k);exact_mod_cast i1
      have l1:(g8:ℝ)*(k:ℝ)<=(n:ℝ):=by exact_mod_cast (Nat.div_mul_le_self n k)
      have l2:(g8:ℝ)<=(n:ℝ)/(k:ℝ):=(le_div_iff₀ g5).mpr l1
      have l3:(n:ℝ)*(k:ℝ)*(2*(2:ℝ)^j0)<=2*((n:ℝ)^2/(k:ℝ)):=by
        have h1:(k:ℝ)*(2:ℝ)^j0<=(n:ℝ)/(k:ℝ):=by linarith
        have h2:(n:ℝ)*((k:ℝ)*(2:ℝ)^j0)<=(n:ℝ)*((n:ℝ)/(k:ℝ)):=mul_le_mul_of_nonneg_left h1 a6.le;have h3:(n:ℝ)*((n:ℝ)/(k:ℝ))=(n:ℝ)^2/(k:ℝ):=by ring
        linarith
      calc (n:ℝ)*(k:ℝ)*∑ j∈Finset.range (j0+1),(2:ℝ)^j
          <= (n:ℝ)*(k:ℝ)*(2*(2:ℝ)^j0):=mul_le_mul_of_nonneg_left k8 (by positivity)
        _<=2*((n:ℝ)^2/(k:ℝ)):=l3
    have l4 : ∑ l∈h7,((m l:ℝ)^2)<=16*10^10*((n:ℝ)^2/(k:ℝ)):=by have l5:=j6.trans (sum_le_sum j7);rw[<- mul_sum,sum_add_distrib] at l5;linarith
    have l6:(n:ℝ)^2/(k:ℝ)<=2*(n:ℝ)^(16/9:ℝ):=by
      rw[div_le_iff₀ g5]
      have heq:(n:ℝ)^(16/9:ℝ)*(n:ℝ)^(2/9:ℝ)=(n:ℝ)^2:=by rw[<- Real.rpow_add a6];norm_num
      have h1:(n:ℝ)^(16/9:ℝ)*(n:ℝ)^(2/9:ℝ)<=(n:ℝ)^(16/9:ℝ)*(2*(k:ℝ)):=mul_le_mul_of_nonneg_left g6 (by positivity)
      linarith
    linarith
  let Q:=(d9 ×ˢ d9).filter fun x=>D166 x.1.1 x.1.2=D166 x.2.1 x.2.2
  have l7 : ∑ l∈h7,w l^2<=Q.card:=by
    have l8:Q.card=∑ l∈L,w l^2:=by
      have f0:Q=L.biUnion fun l =>
          (d9.filter fun pq=>D166 pq.1 pq.2=l) ×ˢ
          (d9.filter fun pq=>D166 pq.1 pq.2=l):=by
        ext ⟨a,b⟩;simp only[Q,mem_filter,mem_product,mem_biUnion,L,mem_image];constructor
        . rintro⟨⟨ha,hb⟩,heq⟩;exact⟨D166 a.1 a.2,⟨a,ha,rfl⟩,⟨ha,rfl⟩,⟨hb,heq.symm⟩⟩
        . rintro⟨l,_,⟨ha,hla⟩,⟨hb,hlb⟩⟩;exact⟨⟨ha,hb⟩,hla.trans hlb.symm⟩
      rw[f0,Finset.card_biUnion]
      . apply sum_congr rfl;intro l _;rw[card_product,sq]
      . intro l1_ _ l2_ _ hne;change Disjoint _ _;rw[disjoint_left];intro x hx1 hx2;have h1:=(mem_filter.mp (mem_product.mp hx1).1).2;have h2:=(mem_filter.mp (mem_product.mp hx2).1).2;exact hne (h1.symm.trans h2)
    rw[l8];exact Finset.sum_le_sum_of_subset (filter_subset _ _)
  let l9:=Q.filter fun x=>x.1.1=x.2.1;let m0:=Q.filter fun x=>x.1.1≠x.2.1/\det2 x.1.1 x.2.1 x.1.2=0;let m4:=Q.filter fun x=>x.1.1≠x.2.1/\det2 x.1.1 x.2.1 x.1.2≠0
  have m5:Q.card<=l9.card+m0.card+m4.card:=by
    have e1:Q⊆l9∪(m0∪m4):=by
      intro x hx
      by_cases h1:x.1.1=x.2.1
      . exact Finset.mem_union_left _ (mem_filter.mpr ⟨hx,h1⟩)
      . by_cases h2:det2 x.1.1 x.2.1 x.1.2=0
        . exact Finset.mem_union_right _ (Finset.mem_union_left _ (mem_filter.mpr ⟨hx,h1,h2⟩))
        . exact Finset.mem_union_right _ (Finset.mem_union_right _ (mem_filter.mpr ⟨hx,h1,h2⟩))
    have h1:=card_le_card e1;have h2:=card_union_le l9 (m0∪m4);have h3:=card_union_le m0 m4;omega
  have m6:l9.card<=n^2:=by
    calc l9.card<=(S ×ˢ S).card:=by
          refine card_le_card_of_injOn Prod.fst
            (fun x hx=>(mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1) ?_
          intro a ha b hb f5;have m7:=mem_filter.mp ha;have m8:=mem_filter.mp hb;have m9:=(mem_filter.mp m7.1).2;have n0:=(mem_filter.mp m8.1).2;have n1:=(mem_product.mp (mem_filter.mp m7.1).1).1;have n2:=(mem_product.mp (mem_filter.mp m7.1).1).2;have n3:=(mem_product.mp (mem_filter.mp m8.1).1).2
          have ha2:a.2=a.1:=Prod.ext m7.2.symm
            (D168 (m7.2 ▸ (mem_filter.mp n2).2.1) (mem_filter.mp n1).2.1 (m7.2 ▸ m9.symm))
          have hb2:b.2=b.1:=Prod.ext m8.2.symm
            (D168 (m8.2 ▸ (mem_filter.mp n3).2.1) (f5 ▸ (mem_filter.mp n1).2.1) (m8.2 ▸ n0.symm))
          exact Prod.ext f5 (by rw[ha2,hb2,f5])
      _=n^2:=by rw[card_product,sq]
  have n4:(m0.card:ℝ)<=40*10^10*(n:ℝ)^(5/2:ℝ):=by
    let n5:=d9.image fun pq=>D162 pq.1 pq.2
    have n6:m0.card<=∑ l∈n5,(S.filter (·∈l)).card^3:=by
      let n7:((R2)×(R2))×((R2)×(R2)) →
          Set (R2)×((R2)×(R2)×(R2)) :=
        fun x=>(D162 x.1.1 x.1.2,(x.1.1,x.1.2,x.2.1))
      let n8:=n5.biUnion fun l =>
        ((S.filter (·∈l)) ×ˢ ((S.filter (·∈l)) ×ˢ (S.filter (·∈l)))).image fun t=>(l,t)
      have c5:Set.MapsTo n7 (m0:Set _) (n8:Set _):=by
        intro x hx;have hxf:=mem_filter.mp hx;have hxq:=mem_filter.mp hxf.1;have hxp:=mem_product.mp hxq.1;have hp1:=mem_filter.mp hxp.1;have hp2:=mem_filter.mp hxp.2;have n9:=mem_product.mp hp1.1;have o0:=mem_product.mp hp2.1
        have o1:x.2.1∈D162 x.1.1 x.1.2:=by change det2 x.1.1 x.1.2 x.2.1=0;rw[D158];linarith [hxf.2.2]
        refine mem_biUnion.mpr ⟨D162 x.1.1 x.1.2,mem_image.mpr ⟨x.1,hxp.1,rfl⟩,mem_image.mpr ⟨(x.1.1,x.1.2,x.2.1),mem_product.mpr ⟨mem_filter.mpr ⟨n9.1,D164 _ _⟩,mem_product.mpr ⟨mem_filter.mpr ⟨n9.2,D165 _ _⟩,mem_filter.mpr ⟨o0.1,o1⟩⟩⟩,rfl⟩⟩
      have c6:Set.InjOn n7 (m0:Set _):=by
        intro a ha b hb heq;have ht:=(Prod.mk.inj heq).2;have h11:a.1.1=b.1.1:=(Prod.mk.inj ht).1;have h12:a.1.2=b.1.2:=(Prod.mk.inj (Prod.mk.inj ht).2).1;have h21:a.2.1=b.2.1:=(Prod.mk.inj (Prod.mk.inj ht).2).2
        have o2:∀ x∈m0,x.2.2=(x.2.1.1+(x.1.2.1-x.1.1.1),x.2.1.2+(x.1.2.2-x.1.1.2)):=by
          intro x hx;have hxf:=mem_filter.mp hx;have hxq:=mem_filter.mp hxf.1;have hxp:=mem_product.mp hxq.1;have o3:=(mem_filter.mp hxp.1).2.1;have o4:=(mem_filter.mp hxp.2).2.1;obtain⟨_,hvx,hvy⟩:=(D169 o3 o4).mp hxq.2;have hD2:D_pq x.1.1 x.2.1 x.1.2=2:=by unfold D_pq;linarith [hxf.2.2]
          rw[hD2] at hvx hvy;exact Prod.ext (by linarith) (by linarith)
        have h22:a.2.2=b.2.2:=by rw[o2 a ha,o2 b hb,h11,h12,h21]
        exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
      calc m0.card<=n8.card:=card_le_card_of_injOn n7 c5 c6
        _<=∑ l∈n5,(((S.filter (·∈l)) ×ˢ ((S.filter (·∈l)) ×ˢ (S.filter (·∈l)))).image fun t=>(l,t)).card:=card_biUnion_le
        _<=∑ l∈n5,(S.filter (·∈l)).card^3:=sum_le_sum fun l _=>by
            refine card_image_le.trans ?_
            rw[card_product,card_product];ring_nf;exact le_rfl
    set o5:=Nat.log 2 a7
    let o6:ℕ->Finset (Set (R2)):=fun j =>
      n5.filter fun l=>2^j<=(S.filter (·∈l)).card/\(S.filter (·∈l)).card < 2^(j+1)
    have o7:n5⊆(Finset.range (o5+1)).biUnion o6:=by
      intro l hl
      rcases mem_image.mp hl with ⟨pq,hpq,rfl⟩
      have o8:=mem_filter.mp hpq;have o9:=mem_product.mp o8.1
      have p0:2<=(S.filter (·∈D162 pq.1 pq.2)).card:=by
        have p1:({pq.1,pq.2}:Finset (R2))⊆S.filter (·∈D162 pq.1 pq.2):=by
          intro r hr
          rcases mem_insert.mp hr with rfl | hr'
          . exact mem_filter.mpr ⟨o9.1,D164 _ _⟩
          . rw[mem_singleton.mp hr'];exact mem_filter.mpr ⟨o9.2,D165 _ _⟩
        have p2:({pq.1,pq.2}:Finset (R2)).card=2:=card_pair o8.2.1
        calc 2=({pq.1,pq.2}:Finset (R2)).card:=p2.symm
          _<=(S.filter (·∈D162 pq.1 pq.2)).card:=card_le_card p1
      set c:=(S.filter (·∈D162 pq.1 pq.2)).card;set j:=Nat.log 2 c;have j5:j<=o5:=Nat.log_mono_right o8.2.2;exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨hl,Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by norm_num) c⟩⟩
    have p3:∀ l∈n5,D133 l:=by
      intro l hl
      rcases mem_image.mp hl with ⟨pq,hpq,rfl⟩
      exact D163 (mem_filter.mp hpq).2.1
    have p4:∀ j∈Finset.range (o5+1),∑ l∈o6 j,((S.filter (·∈l)).card:ℝ)^3 ≤
          8*10^10*((n:ℝ)^2+(n:ℝ)*(4:ℝ)^j):=by
      intro j _
      by_cases hj0:j=0
      ·
        have p5:o6 0=∅:=by
          rw[eq_empty_iff_forall_notMem];intro l hl;have hf:=mem_filter.mp hl
          rcases mem_image.mp hf.1 with ⟨pq,hpq,rfl⟩
          have o8:=mem_filter.mp hpq;have o9:=mem_product.mp o8.1
          have p1:({pq.1,pq.2}:Finset (R2))⊆S.filter (·∈D162 pq.1 pq.2):=by
            intro r hr
            rcases mem_insert.mp hr with rfl | hr'
            . exact mem_filter.mpr ⟨o9.1,D164 _ _⟩
            . rw[mem_singleton.mp hr'];exact mem_filter.mpr ⟨o9.2,D165 _ _⟩
          have p0:2<=(S.filter (·∈D162 pq.1 pq.2)).card:=by have:=card_pair o8.2.1;exact this ▸ card_le_card p1
          have p6:=hf.2.2;norm_num at p6;omega
        rw[hj0,p5,sum_empty];positivity
      have j8:2<=2^j:=by
        have h1:1<=j:=by omega
        calc 2=2^1:=by norm_num
          _<=2^j:=Nat.pow_le_pow_right (by norm_num) h1
      have b3:=inc.rich_lines S (o6 j) (2^j) j8 fun l hl =>
        ⟨p3 l (mem_filter.mp hl).1,(mem_filter.mp hl).2.1⟩
      have p7:(0:ℝ) < (2:ℝ)^j:=by positivity
      have p8 : ∑ l∈o6 j,((S.filter (·∈l)).card:ℝ)^3 ≤
          ((o6 j).card:ℝ)*(8*((2:ℝ)^j)^3):=by
        calc ∑ l∈o6 j,((S.filter (·∈l)).card:ℝ)^3
            <= ∑ _l∈o6 j,(8*((2:ℝ)^j)^3):=sum_le_sum fun l hl=>by
              have hlt:(S.filter (·∈l)).card<=2*2^j:=by have:=(mem_filter.mp hl).2.2;rw[pow_succ'] at this;omega
              have k1:((S.filter (·∈l)).card:ℝ)<=2*(2:ℝ)^j:=by exact_mod_cast hlt
              have h3:=pow_le_pow_left₀ (Nat.cast_nonneg _) k1 3;linarith [show (2*(2:ℝ)^j)^3=8*((2:ℝ)^j)^3 by ring]
          _=((o6 j).card:ℝ)*(8*((2:ℝ)^j)^3):=by rw[sum_const,nsmul_eq_mul]
      have p9:((o6 j).card:ℝ) ≤
          10^10*((n:ℝ)^2/((2:ℝ)^j)^3+(n:ℝ)/(2:ℝ)^j):=by
        simpa using b3
      have i4:=mul_le_mul_of_nonneg_right p9 (show (0:ℝ)<=8*((2:ℝ)^j)^3 by positivity)
      have k2:10^10*((n:ℝ)^2/((2:ℝ)^j)^3+(n:ℝ)/(2:ℝ)^j)*(8*((2:ℝ)^j)^3)=8*10^10*((n:ℝ)^2+(n:ℝ)*(4:ℝ)^j):=by
        have h4:((2:ℝ)^j)^2=(4:ℝ)^j:=by rw[<- pow_mul,mul_comm,pow_mul];norm_num
        field_simp [p7.ne'];nlinarith [h4]
      linarith
    have q0:o5+1<=a7:=by
      have a2:2^o5<=a7:=Nat.pow_log_le_self 2 (by omega)
      have q1:∀ m:ℕ,m+1<=2^m:=fun m=>by
        induction m with
        | zero=>norm_num
        | succ m ih=>rw[pow_succ];omega
      exact (q1 o5).trans a2
    have q2:(a7:ℝ)<=(n:ℝ)^(1/2:ℝ):=by
      have hsq:(a7:ℝ)^2<=(n:ℝ):=by exact_mod_cast a9
      have hr:((n:ℝ)^(1/2:ℝ))^2=(n:ℝ):=by rw[<- Real.rpow_natCast,<- Real.rpow_mul a6.le];norm_num
      have q3:(0:ℝ)<=a7:=Nat.cast_nonneg a7;nlinarith [sq_nonneg ((a7:ℝ)-(n:ℝ)^(1/2:ℝ)),q3,Real.rpow_nonneg a6.le (1/2:ℝ)]
    have q4:(m0.card:ℝ)<=∑ l∈n5,((S.filter (·∈l)).card:ℝ)^3:=by exact_mod_cast n6
    have q5 : ∑ l∈n5,((S.filter (·∈l)).card:ℝ)^3 ≤
        8*10^10*((((o5+1:ℕ):ℝ)*(n:ℝ)^2) +
          (n:ℝ)*∑ j∈Finset.range (o5+1),(4:ℝ)^j):=by
      have h1 : ∑ l∈n5,((S.filter (·∈l)).card:ℝ)^3 ≤
          ∑ j∈Finset.range (o5+1),∑ l∈o6 j,((S.filter (·∈l)).card:ℝ)^3 :=
        (Finset.sum_le_sum_of_subset_of_nonneg o7 fun _ _ _=>by positivity).trans
          (D197 (Finset.range (o5+1)) o6 (fun l=>((S.filter (·∈l)).card:ℝ)^3) fun _=>by positivity)
      have h2:=h1.trans (sum_le_sum p4);rw[<- mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,<- mul_sum] at h2;exact h2
    have q6 : ∑ j∈Finset.range (o5+1),(4:ℝ)^j<=2*(n:ℝ):=by
      have i1 : ∑ j∈Finset.range (o5+1),(4^j:ℕ)<=2*4^o5:=D196 o5
      have q7:4^o5<=n:=by
        have q8:2^o5<=a7:=Nat.pow_log_le_self 2 (by omega)
        have hsq:(2^o5)^2<=a7^2:=Nat.pow_le_pow_left q8 2;have q9:4^o5=(2^o5)^2:=by rw[<- pow_mul,mul_comm,pow_mul];norm_num
        omega
      have l5 : ∑ j∈Finset.range (o5+1),(4^j:ℕ)<=2*n:=i1.trans (Nat.mul_le_mul_left 2 q7);exact_mod_cast l5
    have r0:(n:ℝ)^(1/2:ℝ)*(n:ℝ)^2=(n:ℝ)^(5/2:ℝ):=by rw[<- Real.rpow_natCast (n:ℝ) 2,<- Real.rpow_add a6];norm_num
    have r1:(n:ℝ)^2<=(n:ℝ)^(5/2:ℝ):=by rw[<- Real.rpow_natCast (n:ℝ) 2];exact Real.rpow_le_rpow_of_exponent_le a1 (by norm_num)
    have r2:((o5+1:ℕ):ℝ)<=(n:ℝ)^(1/2:ℝ):=by
      have:((o5+1:ℕ):ℝ)<=(a7:ℝ):=by exact_mod_cast q0
      linarith
    have ht1:((o5+1:ℕ):ℝ)*(n:ℝ)^2<=(n:ℝ)^(5/2:ℝ):=by nlinarith [sq_nonneg (n:ℝ)]
    have ht2:(n:ℝ)*∑ j∈Finset.range (o5+1),(4:ℝ)^j<=2*(n:ℝ)^(5/2:ℝ):=by have:(n:ℝ)*∑ j∈Finset.range (o5+1),(4:ℝ)^j<=(n:ℝ)*(2*(n:ℝ)):=mul_le_mul_of_nonneg_left q6 a6.le;nlinarith
    linarith
  have r3:(m4.card:ℝ)<=6*10^12*(n:ℝ)^(8/3:ℝ):=by
    let r4:=(S ×ˢ S).filter fun pq=>pq.1≠pq.2;let r5:=m4.image fun x=>((x.1.2,x.2.2),(x.1.1,x.2.1))
    have r6:r5.card=m4.card:=card_image_of_injective m4 fun a b h=>by
      have h1:=(Prod.mk.inj h).1;have h2:=(Prod.mk.inj h).2
      exact Prod.ext (Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h1).1)
        (Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h1).2)
    have r7:r5⊆(S ×ˢ S) ×ˢ r4:=by
      intro y hy
      rcases mem_image.mp hy with ⟨x,hx,rfl⟩
      have hxf:=mem_filter.mp hx;have hxq:=mem_filter.mp hxf.1;have hxp:=mem_product.mp hxq.1;have hp1:=mem_product.mp (mem_filter.mp hxp.1).1;have hp2:=mem_product.mp (mem_filter.mp hxp.2).1;exact mem_product.mpr ⟨mem_product.mpr ⟨hp1.2,hp2.2⟩,mem_filter.mpr ⟨mem_product.mpr ⟨hp1.1,hp2.1⟩,hxf.2.1⟩⟩
    have r8:∀ y∈r5,D62 (D180 y.2.1 y.2.2).L0 y.1.1.1 y.1.1.2≠0/\(D180 y.2.1 y.2.2).apply y.1.1=y.1.2:=by
      intro y hy
      rcases mem_image.mp hy with ⟨x,hx,rfl⟩
      have hxf:=mem_filter.mp hx;have hxq:=mem_filter.mp hxf.1;have hxp:=mem_product.mp hxq.1;have o3:=(mem_filter.mp hxp.1).2.1;have o4:=(mem_filter.mp hxp.2).2.1;exact (D183 o3 o4).mp hxq.2
    have r9:∀ x1∈S ×ˢ S,∀ x2∈S ×ˢ S,x1≠x2 →
        (r4.filter fun pq=>(x1,pq)∈r5/\(x2,pq)∈r5).card<=3:=by
      intro x1 _ x2 _ s0;set F:=r4.filter fun pq=>(x1,pq)∈r5/\(x2,pq)∈r5
      by_cases hF0:F.card=0
      . omega
      have s1:∀ pq∈F,det2 (D170 x1.1) (D170 x1.2) (D170 pq.1)≠0 ∧ D_pq (D170 x1.1) (D170 x1.2) (D170 pq.1)≠0 ∧ (D180 (D170 x1.1) (D170 x1.2)).apply (D170 pq.1)=D170 pq.2 ∧ det2 (D170 x2.1) (D170 x2.2) (D170 pq.1)≠0 ∧ D_pq (D170 x2.1) (D170 x2.2) (D170 pq.1)≠0 ∧ (D180 (D170 x2.1) (D170 x2.2)).apply (D170 pq.1)=D170 pq.2:=by
        intro pq hpq;have hf:=(mem_filter.mp hpq).2
        have s2:∀ u v:R2,((u,v),pq)∈r5 →
            det2 (D170 u) (D170 v) (D170 pq.1)≠0 ∧
            D_pq (D170 u) (D170 v) (D170 pq.1)≠0 ∧
            (D180 (D170 u) (D170 v)).apply (D170 pq.1)=D170 pq.2:=by
          intro u v s3
          rcases mem_image.mp s3 with ⟨x,hx,heq⟩
          have hu:x.1.2=u:=(Prod.mk.inj (Prod.mk.inj heq).1).1;have hv:x.2.2=v:=(Prod.mk.inj (Prod.mk.inj heq).1).2;have hp:x.1.1=pq.1:=(Prod.mk.inj (Prod.mk.inj heq).2).1;have hq:x.2.1=pq.2:=(Prod.mk.inj (Prod.mk.inj heq).2).2;have hxf:=mem_filter.mp hx;have hxq:=mem_filter.mp hxf.1;have hxp:=mem_product.mp hxq.1;have hpu:pq.1≠u:=hp ▸ hu ▸ (mem_filter.mp hxp.1).2.1
          have hqv:pq.2≠v:=hq ▸ hv ▸ (mem_filter.mp hxp.2).2.1;have hul:D166 pq.1 u=D166 pq.2 v:=hp ▸ hu ▸ hq ▸ hv ▸ hxq.2;have hnc:det2 pq.1 pq.2 u≠0:=hp ▸ hq ▸ hu ▸ hxf.2.2
          have s4:det2 (D170 u) (D170 v) (D170 pq.1)≠0:=by rw[D176 hpu hqv hul];exact hnc
          have s5:D166 (D170 u) (D170 pq.1)=D166 (D170 v) (D170 pq.2):=(D175 pq.1 u pq.2 v).mp hul;have s6:D170 u≠D170 pq.1:=fun h=>hpu (D172 h).symm;have s7:D170 v≠D170 pq.2:=fun h=>hqv (D172 h).symm;have s8:=(D183 s6 s7).mp s5;rw[D181] at s8;exact⟨s4,s8.1,s8.2⟩
        have h1:=s2 x1.1 x1.2 hf.1;have h2:=s2 x2.1 x2.2 hf.2;exact⟨h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2⟩
      obtain⟨pq0,s9⟩:=card_pos.mp (Nat.pos_of_ne_zero hF0);have h0:=s1 pq0 s9;have o3:D170 x1.1≠D170 x1.2:=fun h=>by rw[h,D159] at h0;exact h0.1 rfl
      have o4:D170 x2.1≠D170 x2.2:=fun h=>by rw[h,D159] at h0;exact h0.2.2.2.1 rfl
      have t0:(D170 x1.1,D170 x1.2)≠(D170 x2.1,D170 x2.2):=fun h =>
        s0 (Prod.ext (D172 (Prod.mk.inj h).1) (D172 (Prod.mk.inj h).2))
      let Z:=F.image fun pq=>D170 pq.1
      have t1:Z.card=F.card:=Finset.card_image_of_injOn fun a ha b hb f5=>by
        have d3:a.1=b.1:=D172 f5;have ha':=s1 a ha;have hb':=s1 b hb;have d4:a.2=b.2:=D172 (by rw[<- ha'.2.2.1,<- hb'.2.2.1,d3])
        exact Prod.ext d3 d4
      rw[<- t1];refine D193 o3 o4 t0 Z fun z hz=>?_
      rcases mem_image.mp hz with ⟨pq,hpq,rfl⟩
      have h:=s1 pq hpq;exact⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.1.trans h.2.2.2.2.2.symm⟩
    have t2:=inc.sdz_proj S r4 (fun pq:(R2)×(R2)=>D180 pq.1 pq.2) r5 r7 r8 3 (by norm_num) r9
    have t3:r4.card<=n^2:=(card_filter_le _ _).trans (by rw[card_product,sq])
    have t4:(r4.card:ℝ)<=(n:ℝ)^2:=by exact_mod_cast t3
    have t5:(3:ℝ)^(1/3:ℝ)<=2:=by
      have t6:(3:ℝ)<=(2:ℝ)^(3:ℝ):=by norm_num
      calc (3:ℝ)^(1/3:ℝ)<=((2:ℝ)^(3:ℝ))^(1/3:ℝ):=Real.rpow_le_rpow (by norm_num) t6 (by norm_num)
        _=2:=by rw[<- Real.rpow_mul (by norm_num)];norm_num
    have t7:(r4.card:ℝ)^(2/3:ℝ)<=(n:ℝ)^(4/3:ℝ):=by
      calc (r4.card:ℝ)^(2/3:ℝ)<=((n:ℝ)^2)^(2/3:ℝ):=Real.rpow_le_rpow (Nat.cast_nonneg _) t4 (by norm_num)
        _=(n:ℝ)^(4/3:ℝ):=by rw[<- Real.rpow_natCast (n:ℝ) 2,<- Real.rpow_mul a6.le];norm_num
    have t8:(n:ℝ)^(4/3:ℝ)*(n:ℝ)^(4/3:ℝ)=(n:ℝ)^(8/3:ℝ):=by rw[<- Real.rpow_add a6];norm_num
    have t9:(n:ℝ)^2<=(n:ℝ)^(8/3:ℝ):=by rw[<- Real.rpow_natCast (n:ℝ) 2];exact Real.rpow_le_rpow_of_exponent_le a1 (by norm_num)
    have u0:(3:ℝ)^(1/3:ℝ)*(n:ℝ)^(4/3:ℝ)*(r4.card:ℝ)^(2/3:ℝ) ≤
        2*(n:ℝ)^(8/3:ℝ):=by
      have h1:(n:ℝ)^(4/3:ℝ)*(r4.card:ℝ)^(2/3:ℝ)<=(n:ℝ)^(8/3:ℝ):=by rw[<- t8];exact mul_le_mul_of_nonneg_left t7 (by positivity)
      have h2:(3:ℝ)^(1/3:ℝ)*((n:ℝ)^(4/3:ℝ)*(r4.card:ℝ)^(2/3:ℝ)) ≤
          2*(n:ℝ)^(8/3:ℝ) :=
        mul_le_mul t5 h1 (by positivity) (by norm_num)
      linarith
    rw[<- r6];have u1:((3:ℕ):ℝ)*(n:ℝ)^2=3*(n:ℝ)^2:=by norm_num
    linarith
  have u2 : ∑ l∈h7,((w l:ℝ)^2)<=10^13*(n:ℝ)^(8/3:ℝ):=by
    have u3 : ∑ l∈h7,((w l:ℝ)^2)<=(Q.card:ℝ):=by exact_mod_cast l7
    have hQR:(Q.card:ℝ)<=(l9.card:ℝ)+(m0.card:ℝ)+(m4.card:ℝ):=by exact_mod_cast m5
    have u4:(l9.card:ℝ)<=(n:ℝ)^2:=by exact_mod_cast m6
    have u5:(n:ℝ)^2<=(n:ℝ)^(8/3:ℝ):=by rw[<- Real.rpow_natCast (n:ℝ) 2];exact Real.rpow_le_rpow_of_exponent_le a1 (by norm_num)
    have u6:(n:ℝ)^(5/2:ℝ)<=(n:ℝ)^(8/3:ℝ):=Real.rpow_le_rpow_of_exponent_le a1 (by norm_num)
    linarith
  have u7:((∑ l∈h7,m l*w l:ℕ):ℝ)<=10^13*(n:ℝ)^(20/9:ℝ):=by
    have u8:((∑ l∈h7,m l*w l:ℕ):ℝ)=∑ l∈h7,(m l:ℝ)*(w l:ℝ):=by push_cast;rfl
    rw[u8];have hCS:=sum_mul_sq_le_sq_mul_sq h7 (fun l=>(m l:ℝ)) (fun l=>(w l:ℝ))
    have u9:(∑ l∈h7,(m l:ℝ)^2)*(∑ l∈h7,(w l:ℝ)^2) ≤
        (32*10^10*(n:ℝ)^(16/9:ℝ))*(10^13*(n:ℝ)^(8/3:ℝ)) :=
      mul_le_mul i9 u2 (sum_nonneg fun _ _=>sq_nonneg _) (by positivity)
    have v0:(n:ℝ)^(16/9:ℝ)*(n:ℝ)^(8/3:ℝ)=((n:ℝ)^(20/9:ℝ))^2:=by rw[<- Real.rpow_add a6,<- Real.rpow_natCast ((n:ℝ)^_),<- Real.rpow_mul a6.le];norm_num
    have k0:(∑ l∈h7,(m l:ℝ)*(w l:ℝ))^2<=(10^13*(n:ℝ)^(20/9:ℝ))^2:=by
      have h1:(32*10^10*(n:ℝ)^(16/9:ℝ))*(10^13*(n:ℝ)^(8/3:ℝ))=32*10^23*((n:ℝ)^(20/9:ℝ))^2:=by rw[<- v0];ring
      have h2:(10^13*(n:ℝ)^(20/9:ℝ))^2=10^26*((n:ℝ)^(20/9:ℝ))^2:=by ring
      have hnn:(0:ℝ)<=((n:ℝ)^(20/9:ℝ))^2:=sq_nonneg _;linarith
    nlinarith [sq_nonneg ((∑ l∈h7,(m l:ℝ)*(w l:ℝ))-10^13*(n:ℝ)^(20/9:ℝ)),show (0:ℝ)<=10^13*(n:ℝ)^(20/9:ℝ) by positivity]
  have hUR:(U.card:ℝ)<=(b9.card:ℝ)+3*(U_1.card:ℝ):=by exact_mod_cast e0
  have v1:(U_1.card:ℝ)=((∑ l∈h6,m l*w l:ℕ):ℝ)+((∑ l∈h7,m l*w l:ℕ):ℝ)+((∑ l∈h8,m l*w l:ℕ):ℝ):=by rw[e8,h9];push_cast;rfl
  have v2:(0:ℝ)<=(n:ℝ)^(20/9:ℝ):=by positivity
  linarith
end M4
section Bridge
open Finset
open scoped Classical EuclideanGeometry Matrix Filter Asymptotics
noncomputable def D200 (a:ℝ) (p:ℝ²):R2:=(p 0/Real.sqrt a,p 1/Real.sqrt a)
lemma D201 {a:ℝ} (ha:0 < a):Function.Injective (D200 a):=by
  intro p q hpq;have hs:Real.sqrt a≠0:=Real.sqrt_ne_zero'.mpr ha
  have h0:p 0=q 0:=by have:=congrArg Prod.fst hpq;dsimp[D200] at this;exact (div_left_inj' hs).mp this
  have h1:p 1=q 1:=by have:=congrArg Prod.snd hpq;dsimp[D200] at this;exact (div_left_inj' hs).mp this
  ext i;fin_cases i
  . exact h0
  . exact h1
lemma D202 {a:ℝ} (ha:0 < a) (p q r:ℝ²):det2 (D200 a p) (D200 a q) (D200 a r)=det2 (p 0,p 1) (q 0,q 1) (r 0,r 1)/a:=by have hs:Real.sqrt a≠0:=Real.sqrt_ne_zero'.mpr ha;have hsq:Real.sqrt a^2=a:=Real.sq_sqrt ha.le;unfold det2 D200;field_simp [hs];rw[hsq];ring
lemma D203 (P:Finset ℝ²) {a:ℝ} (ha:0 < a):(Erdos1086.triangleAreaCount P a:ℝ)<=10^32*(P.card:ℝ)^(20/9:ℝ):=by
  let S:Finset (R2):=P.image (D200 a);have a0:S.card=P.card:=card_image_of_injective P (D201 ha)
  let F:=(P.powersetCard 3).filter fun T =>
    ∃ p q r:ℝ²,T={p,q,r}/\|EuclideanGeometry.triangle_area p q r|=a
  have hex:∀ T∈F,∃ u∈D198 S,({u.1.1,u.1.2,u.2}:Finset (R2))=T.image (D200 a):=by
    intro T hT;obtain⟨a1,p,q,r,rfl,a2⟩:=mem_filter.mp hT;have a3:({p,q,r}:Finset ℝ²)⊆P:=(mem_powersetCard.mp a1).1;have hpS:D200 a p∈S:=mem_image_of_mem _ (a3 (by simp))
    have hqS:D200 a q∈S:=mem_image_of_mem _ (a3 (by simp))
    have hrS:D200 a r∈S:=mem_image_of_mem _ (a3 (by simp))
    have a4:Matrix.det !![p 0,q 0,r 0;p 1,q 1,r 1;1,1,1]=det2 (p 0,p 1) (q 0,q 1) (r 0,r 1):=by simp[det2,Matrix.det_fin_three];ring
    rw[EuclideanGeometry.triangle_area_eq_det,a4,abs_div,abs_two] at a2
    have a5 : |det2 (D200 a p) (D200 a q) (D200 a r)|=2:=by
      rw[D202 ha,abs_div,abs_of_pos ha];have a6:a≠0:=ha.ne';have h2a : |det2 (p 0,p 1) (q 0,q 1) (r 0,r 1)|=2*a:=by linarith
      rw[h2a];field_simp [a6]
    rcases abs_eq (by norm_num:(0:ℝ)<=2) |>.mp a5 with hd | hd
    . refine⟨((D200 a p,D200 a q),D200 a r),?_,?_⟩
      . simp only[D198,mem_filter,mem_product];exact⟨⟨⟨hpS,hqS⟩,hrS⟩,hd⟩
      . simp[image_insert]
    . refine⟨((D200 a p,D200 a r),D200 a q),?_,?_⟩
      . simp only[D198,mem_filter,mem_product];refine⟨⟨⟨hpS,hrS⟩,hqS⟩,?_⟩
        rw[D158,hd];ring
      . ext x;simp only[mem_insert,mem_singleton,mem_image];constructor
        . rintro (rfl | rfl | rfl)
          . exact⟨p,Or.inl rfl,rfl⟩
          . exact⟨r,Or.inr (Or.inr rfl),rfl⟩
          . exact⟨q,Or.inr (Or.inl rfl),rfl⟩
        . rintro⟨w,(rfl | rfl | rfl),rfl⟩ <;> tauto
  let a7:Finset ℝ²->((R2)×(R2))×(R2):=fun T=>if h:T∈F then (hex T h).choose else (((0,0),(0,0)),(0,0))
  have a8:F.card<=(D198 S).card:=by
    refine card_le_card_of_injOn a7 (fun T hT=>?_) (fun T1 hT1 T2 hT2 heq=>?_)
    . have hT':T∈F:=hT;simp only[a7,dif_pos hT'];exact (hex T hT').choose_spec.1
    . have a9:T1∈F:=hT1;have b0:T2∈F:=hT2;simp only[a7,dif_pos a9,dif_pos b0] at heq;have h1:=(hex T1 a9).choose_spec.2;have h2:=(hex T2 b0).choose_spec.2;rw[heq] at h1;exact image_injective (D201 ha) (h1.symm.trans h2)
  have b1:=D199 D156 S;rw[a0] at b1;have b2:Erdos1086.triangleAreaCount P a=F.card:=rfl;rw[b2];exact le_trans (by exact_mod_cast a8) b1
theorem erdos_1086_raz_sharir_proof:(fun n:ℕ ↦ (Erdos1086.g n:ℝ)) =O[Filter.atTop] fun n:ℕ ↦ (n:ℝ)^(20/9:ℝ):=by
  refine Asymptotics.IsBigO.of_bound (10^32:ℝ) (Filter.Eventually.of_forall fun n=>?_)
  rw[Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (by positivity)]
  let S:Set ℕ:={m:ℕ | ∃ (P:Finset ℝ²) (a:ℝ),P.card=n/\0 < a/\Erdos1086.triangleAreaCount P a=m}
  have a0:Erdos1086.g n<=Nat.floor (10^32*(n:ℝ)^(20/9:ℝ)):=by
    change sSup S<=_
    by_cases hne:S.Nonempty
    . refine csSup_le hne fun m hm=>?_
      obtain⟨P,a,hP,ha,rfl⟩:=hm;have h:=D203 P ha;rw[hP] at h;exact Nat.le_floor h
    . rw[Set.not_nonempty_iff_eq_empty.mp hne,csSup_empty];exact Nat.zero_le _
  exact le_trans (by exact_mod_cast a0) (Nat.floor_le (by positivity))
end Bridge
end Erdos1086Proof
theorem OMA.solution : type_of% @Erdos1086.erdos_1086.variants.raz_sharir :=
  Erdos1086Proof.erdos_1086_raz_sharir_proof
