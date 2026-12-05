import OMAStatements.S_mo_294229
open OMA.S_mo_294229
namespace MO294229
section Wielandt
open scoped Pointwise commutatorElement
def aa {G H : Type} [Group G] [Group H] (e : G ≃* H) :
  ∀ k : ℕ,@MulEquiv (tower G k).1 (tower H k).1 (tower G k).2.toMul (tower H k).2.toMul
 | 0 => e
 | k + 1 =>
  letI := (tower G k).2
  letI := (tower H k).2
  MulAut.congr (aa e k)
def ab (G : Type) [Group G] (a : ℕ) :
  letI := (tower G a).2
  ∀ b : ℕ,@MulEquiv (tower (tower G a).1 b).1 (tower G (a + b)).1
   (tower (tower G a).1 b).2.toMul (tower G (a + b)).2.toMul := by
 letI := (tower G a).2
 intro b
 induction b with
 | zero => exact @MulEquiv.refl (tower G a).1 (tower G a).2.toMul
 | succ b ih =>
  letI := (tower (tower G a).1 b).2
  letI := (tower G (a + b)).2
  exact MulAut.congr ih
lemma ac {G : Type} [Group G] [Finite G] : ∀ k : ℕ,Finite (tower G k).1
 | 0 => ‹Finite G›
 | k + 1 => by
  let : Group (tower G k).1 := (tower G k).2
  have : Finite (tower G k).1 := ac k
  show Finite (MulAut (tower G k).1)
  exact Finite.of_injective (fun φ : MulAut (tower G k).1 => (φ : (tower G k).1 → (tower G k).1))
   DFunLike.coe_injective
lemma ad {G : Type} [Group G] (g : G) :
  MulAut.conj g = 1 ↔ g ∈ Subgroup.center G := by
 rw [Subgroup.mem_center_iff]
 constructor
 ·
  intro h a
  have ha := DFunLike.congr_fun h a
  simp only [MulAut.conj_apply,MulAut.one_apply] at ha
  exact mul_inv_eq_iff_eq_mul.mp ha |>.symm
 ·
  intro h
  ext a
  simp [MulAut.conj_apply,(h a).symm]
lemma ae {G : Type} [Group G] (φ : MulAut G) (g : G) :
  φ * MulAut.conj g * φ⁻¹ = MulAut.conj (φ g) := by
 ext x
 simp [MulAut.conj_apply]
lemma af {G : Type} [Group G] (hZ : Subgroup.center G = ⊥) :
  Function.Injective (MulAut.conj : G →* MulAut G) := by
 rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
 intro g hg
 rw [MonoidHom.mem_ker,ad,hZ] at hg
 exact hg
lemma ag {G : Type} [Group G] :
  (MulAut.conj : G →* MulAut G).range.Normal := by
 constructor
 intro n hn φ
 rcases hn with ⟨g,rfl⟩
 refine ⟨φ g,?_⟩
 ext x
 simp [MulAut.conj_apply]
lemma ah {G : Type} [Group G] (hZ : Subgroup.center G = ⊥) :
  Subgroup.centralizer ((MulAut.conj : G →* MulAut G).range : Set (MulAut G)) = ⊥ := by
 rw [Subgroup.eq_bot_iff_forall]
 intro φ hφ
 rw [Subgroup.mem_centralizer_iff] at hφ
 ext x
 have h1 : MulAut.conj x * φ = φ * MulAut.conj x := hφ _ ⟨x,rfl⟩
 have h2 : φ * MulAut.conj x * φ⁻¹ = MulAut.conj x := by
  rw [← h1,mul_assoc,mul_inv_cancel,mul_one]
 rw [ae] at h2
 exact af hZ h2
lemma ai {G : Type} [Group G] (hZ : Subgroup.center G = ⊥) :
  Subgroup.center (MulAut G) = ⊥ := by
 rw [Subgroup.eq_bot_iff_forall]
 intro φ hφ
 have hc : φ ∈ Subgroup.centralizer ((MulAut.conj : G →* MulAut G).range : Set (MulAut G)) := by
  rw [Subgroup.mem_centralizer_iff]
  intro ψ _
  exact Subgroup.mem_center_iff.mp hφ ψ
 rwa [ah hZ] at hc
lemma aj {H : Type*} [Group H] {K : Subgroup H}
    (hsn : K.IsSubnormal) (hcent : Subgroup.centralizer (K : Set H) = ⊥)
    (φ : MulAut H) (q7 : ∀ k ∈ K,φ k = k) : φ = 1 := by
  rcases Subgroup.IsSubnormal.isSubnormal_iff.mp hsn with ⟨n,f,hf_mono,hf_norm,hf0,hfn⟩
  have pr : ∀ i : ℕ,∀ x ∈ f i,φ x = x := by
    intro i
    induction i with
    | zero =>
      rw [hf0]
      exact q7
    | succ i ih =>
      intro x hx
      have hcomm : x⁻¹ * φ x ∈ Subgroup.centralizer (K : Set H) := by
        rw [Subgroup.mem_centralizer_iff]
        intro k hk
        have pu : k ∈ f i := hf_mono (Nat.zero_le i) (by rwa [hf0])
        have pv : x * k * x⁻¹ ∈ f i := by
          have hn := hf_norm i
          have h1 := hn.conj_mem ⟨k,hf_mono (Nat.le_succ i) pu⟩
            (by simpa [Subgroup.mem_subgroupOf] using pu) ⟨x,hx⟩
          simpa [Subgroup.mem_subgroupOf] using h1
        have pw : φ (x * k * x⁻¹) = x * k * x⁻¹ := ih _ pv
        have px : φ k = k := ih k pu
        rw [map_mul,map_mul,map_inv,px] at pw
        calc k * (x⁻¹ * φ x)
            = x⁻¹ * (x * k * x⁻¹) * φ x := by group
          _ = x⁻¹ * (φ x * k * (φ x)⁻¹) * φ x := by rw [pw]
          _ = (x⁻¹ * φ x) * k := by group
      rw [hcent,Subgroup.mem_bot] at hcomm
      exact (inv_mul_eq_one.mp hcomm).symm
  ext x
  apply pr n
  rw [hfn]
  exact Subgroup.mem_top x
def ak (G : Type) [Group G] : ∀ n : ℕ,@MonoidHom G (tower G n).1 _ (tower G n).2.toMulOne
 | 0 => MonoidHom.id G
 | n + 1 =>
  letI := (tower G n).2
  (MulAut.conj : (tower G n).1 →* MulAut (tower G n).1).comp (ak G n)
lemma am (G : Type) [Group G] (hZ : Subgroup.center G = ⊥) :
  ∀ n : ℕ,
   letI := (tower G n).2
   Function.Injective (ak G n) ∧
   (ak G n).range.IsSubnormal ∧
   Subgroup.centralizer (((ak G n).range : Subgroup (tower G n).1) : Set (tower G n).1) = ⊥ ∧
   Subgroup.center (tower G n).1 = ⊥ := by
 intro n
 induction n with
 | zero =>
  change Function.Injective (MonoidHom.id G) ∧
   (MonoidHom.id G).range.IsSubnormal ∧
   Subgroup.centralizer ((MonoidHom.id G).range : Set G) = ⊥ ∧
   Subgroup.center G = ⊥
  have py : (MonoidHom.id G).range = ⊤ := by ext x;simp
  refine ⟨Function.injective_id,?_,?_,hZ⟩
  ·
   rw [py];exact Subgroup.IsSubnormal.top
  ·
   rw [py,Subgroup.coe_top,Subgroup.centralizer_univ];exact hZ
 | succ n ih =>
  let := (tower G n).2
  obtain ⟨hinj,hsn,hcent,hZn⟩ := ih
  change Function.Injective ((MulAut.conj : (tower G n).1 →* MulAut (tower G n).1).comp (ak G n)) ∧
   ((MulAut.conj : (tower G n).1 →* MulAut (tower G n).1).comp (ak G n)).range.IsSubnormal ∧
   Subgroup.centralizer (((MulAut.conj : (tower G n).1 →* MulAut (tower G n).1).comp (ak G n)).range :
    Set (MulAut (tower G n).1)) = ⊥ ∧
   Subgroup.center (MulAut (tower G n).1) = ⊥
  refine ⟨(af hZn).comp hinj,?_,?_,ai hZn⟩
  ·
   rw [MonoidHom.range_comp]
   have hN : (MulAut.conj : (tower G n).1 →* MulAut (tower G n).1).range.Normal :=
    ag
   let φ : (tower G n).1 →* (MulAut.conj : (tower G n).1 →* MulAut (tower G n).1).range :=
    MonoidHom.rangeRestrict _
   have hsub : ((ak G n).range.map φ).IsSubnormal :=
    hsn.map (MonoidHom.rangeRestrict_surjective _)
   have h1 : (((ak G n).range.map (MulAut.conj : (tower G n).1 →* MulAut (tower G n).1)).subgroupOf
     (MulAut.conj : (tower G n).1 →* MulAut (tower G n).1).range).IsSubnormal := by
    convert hsub using 1
    ext ⟨y,hy⟩
    simp [Subgroup.mem_subgroupOf,Subgroup.mem_map,φ,Subtype.ext_iff]
   exact h1.trans (Subgroup.map_le_range _ _) hN.isSubnormal
  ·
   rw [Subgroup.eq_bot_iff_forall]
   intro φ hφ
   apply aj hsn hcent φ
   intro k hk
   rw [Subgroup.mem_centralizer_iff] at hφ
   have hcomm : MulAut.conj k * φ = φ * MulAut.conj k := by
    apply hφ
    rw [MonoidHom.range_comp]
    exact Subgroup.mem_map_of_mem _ hk
   have hconj : φ * MulAut.conj k * φ⁻¹ = MulAut.conj k := by
    rw [← hcomm,mul_assoc,mul_inv_cancel,mul_one]
   rw [ae] at hconj
   exact af hZn hconj
lemma an {H : Type*} [Group H] {K M : Subgroup H}
    (hsn : K.IsSubnormal) (hcent : Subgroup.centralizer (K : Set H) = ⊥)
    (hnorm : K ≤ Subgroup.normalizer M) (q8 : M ⊓ K = ⊥) : M = ⊥ := by
  by_contra hM
  rcases Subgroup.IsSubnormal.isSubnormal_iff.mp hsn with ⟨n,f,hf_mono,hf_norm,hf0,hfn⟩
  have hex : ∃ i,M ⊓ f i ≠ ⊥ := ⟨n,by simpa [hfn] using hM⟩
  classical
  let i := Nat.find hex
  have pz : M ⊓ f i ≠ ⊥ := Nat.find_spec hex
  have p3 : 0 < i := by
    by_contra hi0
    have hi0' : i = 0 := Nat.eq_zero_of_not_pos hi0
    rw [hi0',hf0] at pz
    exact pz q8
  obtain ⟨j,hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p3)
  have p4 : M ⊓ f j = ⊥ := by
    have p5 : j < i := hj_eq ▸ Nat.lt_succ_self j
    exact not_not.mp (Nat.find_min hex p5)
  have hle : M ⊓ f (j + 1) ≤ Subgroup.centralizer (K : Set H) := by
    intro m hm
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    have p6 : k ∈ f j := hf_mono (Nat.zero_le j) (by rwa [hf0])
    have p7 : m * k * m⁻¹ * k⁻¹ ∈ M ⊓ f j := by
      refine ⟨?_,?_⟩
      · have p8 : k * m⁻¹ * k⁻¹ ∈ M := by
          have := (Subgroup.mem_normalizer_iff.mp (hnorm hk) m⁻¹).mp (M.inv_mem hm.1)
          exact this
        have heq : m * (k * m⁻¹ * k⁻¹) = m * k * m⁻¹ * k⁻¹ := by group
        rw [← heq]
        exact M.mul_mem hm.1 p8
      · have hconj : m * k * m⁻¹ ∈ f j := by
          have hn := hf_norm j
          have h1 := hn.conj_mem ⟨k,hf_mono (Nat.le_succ j) p6⟩
            (by simpa [Subgroup.mem_subgroupOf] using p6) ⟨m,hm.2⟩
          simpa [Subgroup.mem_subgroupOf] using h1
        exact (f j).mul_mem hconj ((f j).inv_mem p6)
    rw [p4,Subgroup.mem_bot] at p7
    calc k * m = (m * k * m⁻¹ * k⁻¹)⁻¹ * m * k := by group
      _ = 1⁻¹ * m * k := by rw [p7]
      _ = m * k := by group
  rw [hcent,le_bot_iff] at hle
  rw [hj_eq] at pz
  exact pz hle
lemma ao {G : Type*} [Group G] (g x : G) :
  orderOf (g * x * g⁻¹) = orderOf x :=
 orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x
def ap {H : Type*} [Group H] (K : Subgroup H) (p : ℕ) : Subgroup H :=
 Subgroup.closure {x : H | x ∈ K ∧ ¬ p ∣ orderOf x}
lemma aq {H : Type*} [Group H] (K : Subgroup H) (p : ℕ) :
  ap K p ≤ K := by
 rw [ap,Subgroup.closure_le]
 exact fun _ hx => hx.1
lemma au {H : Type*} [Group H] [Finite H] (K : Subgroup H) (p : ℕ)
  [hp : Fact p.Prime] (g : H) (hg : g ∈ K) :
  ∃ k : ℕ,g ^ p ^ k ∈ ap K p := by
 have p9 : orderOf g ≠ 0 := (orderOf_pos g).ne'
 refine ⟨(orderOf g).factorization p,Subgroup.subset_closure ⟨K.pow_mem hg _,?_⟩⟩
 rw [orderOf_pow' g (pow_ne_zero _ hp.out.ne_zero)]
 have qa : p ^ (orderOf g).factorization p ∣ orderOf g := Nat.ordProj_dvd _ _
 rw [Nat.gcd_eq_right qa]
 exact Nat.not_dvd_ordCompl hp.out p9
lemma av {H : Type*} [Group H] [Finite H] {K P : Subgroup H}
  (hsn : K.IsSubnormal) (p : ℕ) [hp : Fact p.Prime] (hPN : P.Normal) (hPp : IsPGroup p P) :
  P ⊔ K ≤ Subgroup.normalizer (ap K p) := by
 rcases Subgroup.IsSubnormal.isSubnormal_iff.mp hsn with ⟨n,f,hf_mono,hf_norm,hf0,hfn⟩
 let L := ap K p
 have qb : L ≤ K := aq K p
 let J : ℕ → Subgroup H := fun i => f i ⊓ (P ⊔ K)
 have qc : ∀ i,K ≤ J i := fun i =>
  le_inf (hf_mono (Nat.zero_le i) |>.trans' (by rw [hf0])) le_sup_right
 have qd : Monotone J := fun i j hij => inf_le_inf_right _ (hf_mono hij)
 have qe : ∀ i,((J i).subgroupOf (J (i + 1))).Normal := by
  intro i
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer (qd (Nat.le_succ i))]
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have hf_norm_i := hf_norm i
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer (hf_mono (Nat.le_succ i))] at hf_norm_i
  have hx_f := hf_norm_i hx.1
  rw [Subgroup.mem_normalizer_iff] at hx_f
  constructor
  ·
   intro hy
   exact ⟨(hx_f y).mp hy.1,(P ⊔ K).mul_mem ((P ⊔ K).mul_mem hx.2 hy.2) ((P ⊔ K).inv_mem hx.2)⟩
  ·
   intro hy
   refine ⟨(hx_f y).mpr hy.1,?_⟩
   have hy' : y = x⁻¹ * (x * y * x⁻¹) * x := by group
   rw [hy']
   exact (P ⊔ K).mul_mem ((P ⊔ K).mul_mem ((P ⊔ K).inv_mem hx.2) hy.2) hx.2
 have qf : ∀ i : ℕ,L ≤ J i ∧ (L.subgroupOf (J i)).Normal ∧
   ∀ g ∈ J i,∃ k : ℕ,g ^ p ^ k ∈ L := by
  intro i
  induction i with
  | zero =>
   have hJ0 : J 0 = K := by
    rw [show J 0 = f 0 ⊓ (P ⊔ K) from rfl,hf0]
    exact inf_of_le_left le_sup_right
   have qg : L ≤ J 0 := hJ0 ▸ qb
   have qh : ∀ x ∈ K,∀ z ∈ L,x * z * x⁻¹ ∈ L := by
    intro x hx z hz
    induction hz using Subgroup.closure_induction with
    | mem u hu =>
     apply Subgroup.subset_closure
     exact ⟨K.mul_mem (K.mul_mem hx hu.1) (K.inv_mem hx),by rw [ao];exact hu.2⟩
    | one => simp
    | mul a b _ _ ha hb =>
     have : x * (a * b) * x⁻¹ = (x * a * x⁻¹) * (x * b * x⁻¹) := by group
     rw [this];exact L.mul_mem ha hb
    | inv a _ ha =>
     have : x * a⁻¹ * x⁻¹ = (x * a * x⁻¹)⁻¹ := by group
     rw [this];exact L.inv_mem ha
   have qi : (L.subgroupOf (J 0)).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer qg]
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have hxK : x ∈ K := hJ0 ▸ hx
    constructor
    ·
     intro hy;exact qh x hxK y hy
    ·
     intro hy
     have hy' : y = x⁻¹ * (x * y * x⁻¹) * (x⁻¹)⁻¹ := by group
     rw [hy']
     exact qh x⁻¹ (K.inv_mem hxK) _ hy
   refine ⟨qg,qi,?_⟩
   intro g hg
   exact au K p g (hJ0 ▸ hg)
  | succ i ih =>
   obtain ⟨hle_i,hnorm_i,hpg_i⟩ := ih
   have qj : L ≤ J (i + 1) := hle_i.trans (qd (Nat.le_succ i))
   have hp'_mem : ∀ x : H,x ∈ J i → ¬ p ∣ orderOf x → x ∈ L := by
    intro x hx hndvd
    have := hnorm_i
    let q : J i ⧸ L.subgroupOf (J i) := QuotientGroup.mk' _ ⟨x,hx⟩
    obtain ⟨k,hk⟩ := hpg_i x hx
    have qk : q ^ p ^ k = 1 := by
     rw [← map_pow,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff,Subgroup.mem_subgroupOf]
     simpa using hk
    have ql : orderOf q ∣ p ^ k := orderOf_dvd_iff_pow_eq_one.mpr qk
    have qm : q ^ orderOf x = 1 := by
     rw [← map_pow]
     have hxp : (⟨x,hx⟩ : J i) ^ orderOf x = 1 := by ext;simp [pow_orderOf_eq_one]
     rw [hxp,map_one]
    have ql' : orderOf q ∣ orderOf x := orderOf_dvd_iff_pow_eq_one.mpr qm
    have qn : Nat.Coprime (orderOf x) (p ^ k) :=
     (hp.out.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
    have qo : q = 1 := orderOf_eq_one_iff.mp
     (Nat.eq_one_of_dvd_coprimes (Nat.Coprime.symm qn) ql ql')
    dsimp only [q] at qo
    rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff] at qo
    simpa [Subgroup.mem_subgroupOf] using qo
   have qp : ∀ g ∈ J (i + 1),∀ z ∈ L,g * z * g⁻¹ ∈ L := by
    intro g hg z hz
    induction hz using Subgroup.closure_induction with
    | mem u hu =>
     have qq : u ∈ J i := qc i hu.1
     have qr : g * u * g⁻¹ ∈ J i := by
      have := (qe i).conj_mem ⟨u,qd (Nat.le_succ i) qq⟩
       (by simpa [Subgroup.mem_subgroupOf] using qq) ⟨g,hg⟩
      simpa [Subgroup.mem_subgroupOf] using this
     exact hp'_mem _ qr (by rw [ao];exact hu.2)
    | one => simp
    | mul a b _ _ ha hb =>
     have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
     rw [this];exact L.mul_mem ha hb
    | inv a _ ha =>
     have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
     rw [this];exact L.inv_mem ha
   have qs : (L.subgroupOf (J (i + 1))).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer qj]
    intro g hg
    rw [Subgroup.mem_normalizer_iff]
    intro y
    constructor
    ·
     intro hy;exact qp g hg y hy
    ·
     intro hy
     have hy' : y = g⁻¹ * (g * y * g⁻¹) * (g⁻¹)⁻¹ := by group
     rw [hy']
     exact qp g⁻¹ ((J (i + 1)).inv_mem hg) _ hy
   refine ⟨qj,qs,?_⟩
   intro g hg
   have qt : g ∈ P ⊔ K := hg.2
   have qu : (↑(P ⊔ K) : Set H) = (P : Set H) * (K : Set H) :=
    Subgroup.normal_mul P K
   rw [← SetLike.mem_coe,qu] at qt
   rcases qt with ⟨u,hu,k,hk,huk⟩
   obtain ⟨a,ha⟩ := hPp ⟨u,hu⟩
   have hau : u ^ p ^ a = 1 := by simpa using congrArg Subtype.val ha
   have := qe i
   let q' : J (i + 1) ⧸ (J i).subgroupOf (J (i + 1)) := QuotientGroup.mk' _ ⟨g,hg⟩
   have qv : u ∈ J (i + 1) := by
    have : u = g * k⁻¹ := by rw [← huk];group
    rw [this]
    exact (J (i + 1)).mul_mem hg ((J (i + 1)).inv_mem (qc (i + 1) hk))
   have hq'_eq : q' = QuotientGroup.mk' _ ⟨u,qv⟩ := by
    dsimp only [q']
    rw [eq_comm,QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq]
    change (⟨u,qv⟩ : J (i + 1))⁻¹ * ⟨g,hg⟩ ∈ (J i).subgroupOf (J (i + 1))
    rw [Subgroup.mem_subgroupOf]
    have : u⁻¹ * g = k := by rw [← huk];group
    simpa [this] using qc i hk
   have qw : g ^ p ^ a ∈ J i := by
    have h1 : q' ^ p ^ a = 1 := by
     rw [hq'_eq,← map_pow]
     have : (⟨u,qv⟩ : J (i + 1)) ^ p ^ a = 1 := by ext;simp [hau]
     rw [this,map_one]
    rw [← map_pow,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff] at h1
    simpa [Subgroup.mem_subgroupOf] using h1
   obtain ⟨b,hb⟩ := hpg_i (g ^ p ^ a) qw
   refine ⟨a + b,?_⟩
   rw [pow_add,pow_mul]
   exact hb
 obtain ⟨hle_n,hnorm_n,_⟩ := qf n
 have qx : J n = P ⊔ K := by
  change f n ⊓ (P ⊔ K) = P ⊔ K
  rw [hfn,top_inf_eq]
 rw [qx] at hle_n hnorm_n
 rwa [← Subgroup.normal_subgroupOf_iff_le_normalizer hle_n]
lemma aw {H : Type*} [Group H] [Finite H] {K P : Subgroup H}
    (hcent : Subgroup.centralizer (K : Set H) = ⊥) (p : ℕ) [hp : Fact p.Prime]
    (hPN : P.Normal) (hPp : IsPGroup p P)
    (hnorm : P ⊔ K ≤ Subgroup.normalizer (ap K p)) :
    P ⊓ Subgroup.centralizer (ap K p : Set H) = ⊥ := by
  let L := ap K p
  let A : Subgroup H := P ⊓ Subgroup.centralizer (L : Set H)
  have hA_p : IsPGroup p A := fun ⟨a,ha⟩ => by
    obtain ⟨k,hk⟩ := hPp ⟨a,ha.1⟩
    refine ⟨k,?_⟩
    ext
    simpa using congrArg Subtype.val hk
  have qy : K ≤ Subgroup.normalizer A := by
    intro k hk
    rw [Subgroup.mem_normalizer_iff]
    intro a
    have qz : k ∈ Subgroup.normalizer L := hnorm ((le_sup_right : K ≤ P ⊔ K) hk)
    constructor
    · intro ha
      refine ⟨hPN.conj_mem a ha.1 k,?_⟩
      change k * a * k⁻¹ ∈ Subgroup.centralizer (L : Set H)
      rw [Subgroup.mem_centralizer_iff]
      intro l hl
      have hl' : k⁻¹ * l * k ∈ L := by
        simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ qz) l).mp hl
      have hcomm := Subgroup.mem_centralizer_iff.mp ha.2 (k⁻¹ * l * k) hl'
      calc l * (k * a * k⁻¹) = k * ((k⁻¹ * l * k) * a) * k⁻¹ := by group
        _ = k * (a * (k⁻¹ * l * k)) * k⁻¹ := by rw [hcomm]
        _ = (k * a * k⁻¹) * l := by group
    · intro ha
      refine ⟨?_,?_⟩
      · have : a = k⁻¹ * (k * a * k⁻¹) * (k⁻¹)⁻¹ := by group
        rw [this];exact hPN.conj_mem _ ha.1 k⁻¹
      · change a ∈ Subgroup.centralizer (L : Set H)
        rw [Subgroup.mem_centralizer_iff]
        intro l hl
        have hl' : k * l * k⁻¹ ∈ L := (Subgroup.mem_normalizer_iff.mp qz l).mp hl
        have hcomm := Subgroup.mem_centralizer_iff.mp ha.2 (k * l * k⁻¹) hl'
        calc l * a = k⁻¹ * ((k * l * k⁻¹) * (k * a * k⁻¹)) * k := by group
          _ = k⁻¹ * ((k * a * k⁻¹) * (k * l * k⁻¹)) * k := by rw [hcomm]
          _ = a * l := by group
  by_contra hAne
  have q3 : Nontrivial A := by
    rw [Subgroup.eq_bot_iff_forall] at hAne
    push Not at hAne
    rcases hAne with ⟨x,hx,hx1⟩
    exact ⟨⟨1,⟨x,hx⟩,fun h => hx1 (congrArg Subtype.val h).symm⟩⟩
  obtain ⟨r,hr0,hr⟩ := hA_p.nontrivial_iff_card.mp q3
  have q4 : p ∣ Nat.card A := hr.symm ▸ dvd_pow_self _ hr0.ne'
  let LK : Subgroup K := L.subgroupOf K
  have hLK_norm : LK.Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (aq K p)).mpr
      (le_trans le_sup_right hnorm)
  let φK : K →* MulAut A :=
    { toFun := fun k =>
        { toFun := fun a => ⟨(k : H) * a * (k : H)⁻¹,
            (Subgroup.mem_normalizer_iff.mp (qy k.2) a.1).mp a.2⟩
          invFun := fun a => ⟨(k : H)⁻¹ * a * (k : H),
            (Subgroup.mem_normalizer_iff.mp (qy k.2) _).mpr (by simp [mul_assoc])⟩
          left_inv := fun a => by ext;simp [mul_assoc]
          right_inv := fun a => by ext;simp [mul_assoc]
          map_mul' := fun a b => by ext;simp [mul_assoc] }
      map_one' := by ext a;simp
      map_mul' := fun k₁ k₂ => by ext a;simp [mul_assoc] }
  have q5 : LK ≤ φK.ker := by
    intro l hl
    rw [MonoidHom.mem_ker]
    ext a
    have hlL : (l : H) ∈ L := by simp only [LK,Subgroup.mem_subgroupOf] at hl;exact hl
    have hcomm := Subgroup.mem_centralizer_iff.mp a.2.2 (l : H) hlL
    change (l : H) * (a : H) * (l : H)⁻¹ = (a : H)
    calc (l : H) * (a : H) * (l : H)⁻¹ = ((a : H) * (l : H)) * (l : H)⁻¹ := by rw [hcomm]
      _ = (a : H) := by group
  let φQ : K ⧸ LK →* MulAut A := QuotientGroup.lift LK φK q5
  let instAct : MulAction (K ⧸ LK) A := MulAction.compHom A ((MulAut.toPerm A).comp φQ)
  have hKL_pg : IsPGroup p (K ⧸ LK) := fun q => by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective LK q
    obtain ⟨k,hk⟩ := au K p g.1 g.2
    refine ⟨k,?_⟩
    rw [← map_pow,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    simpa [LK,Subgroup.mem_subgroupOf] using hk
  have q6 : (1 : A) ∈ @MulAction.fixedPoints (K ⧸ LK) A _ instAct := fun q => by
    obtain ⟨k,hk_eq⟩ := QuotientGroup.mk'_surjective LK q
    rw [← hk_eq]
    ext
    change (k : H) * 1 * (k : H)⁻¹ = 1
    simp
  obtain ⟨b,hb_fix,hb_ne⟩ := by
    letI := instAct
    exact hKL_pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point (α := A) q4 q6
  have hb_cent : (b : H) ∈ Subgroup.centralizer (K : Set H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    have q7' : k * (b : H) * k⁻¹ = (b : H) := congrArg Subtype.val (hb_fix (QuotientGroup.mk' LK ⟨k,hk⟩))
    calc k * (b : H) = (k * (b : H) * k⁻¹) * k := by group
      _ = (b : H) * k := by rw [q7']
  rw [hcent,Subgroup.mem_bot] at hb_cent
  exact hb_ne (Subtype.ext hb_cent.symm)
lemma ax {H : Type*} [Group H] [Finite H] {K P : Subgroup H}
    (hsn : K.IsSubnormal) (hcent : Subgroup.centralizer (K : Set H) = ⊥)
    (p : ℕ) [hp : Fact p.Prime] (hPN : P.Normal) (hPp : IsPGroup p P) :
    Nat.card P ≤ (Nat.card K).factorial := by
  by_cases qbc : p ∣ Nat.card K
  · let L := ap K p
    have hnorm := av hsn p hPN hPp
    have hA_bot := aw hcent p hPN hPp hnorm
    let ψ : P →* MulAut L :=
      { toFun := fun u =>
          { toFun := fun l => ⟨(u : H) * l * (u : H)⁻¹,
              (Subgroup.mem_normalizer_iff.mp (hnorm ((le_sup_left : P ≤ P ⊔ K) u.2)) l.1).mp l.2⟩
            invFun := fun l => ⟨(u : H)⁻¹ * l * (u : H),by
              simpa using (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _
                (hnorm ((le_sup_left : P ≤ P ⊔ K) u.2))) l.1).mp l.2⟩
            left_inv := fun l => by ext;simp [mul_assoc]
            right_inv := fun l => by ext;simp [mul_assoc]
            map_mul' := fun l₁ l₂ => by ext;simp [mul_assoc] }
        map_one' := by ext l;simp
        map_mul' := fun u₁ u₂ => by ext l;simp [mul_assoc] }
    have hψ_inj : Function.Injective ψ := by
      rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
      intro u hu
      rw [MonoidHom.mem_ker] at hu
      have huA : (u : H) ∈ P ⊓ Subgroup.centralizer (L : Set H) := by
        refine ⟨u.2,?_⟩
        change (u : H) ∈ Subgroup.centralizer (L : Set H)
        rw [Subgroup.mem_centralizer_iff]
        intro l hl
        have h1 : (u : H) * l * (u : H)⁻¹ = l :=
          congrArg Subtype.val (DFunLike.congr_fun hu ⟨l,hl⟩)
        calc l * (u : H) = ((u : H) * l * (u : H)⁻¹) * (u : H) := by rw [h1]
          _ = (u : H) * l := by group
      rw [hA_bot,Subgroup.mem_bot] at huA
      exact Subtype.ext huA
    calc Nat.card P ≤ Nat.card (MulAut L) := Nat.card_le_card_of_injective ψ hψ_inj
      _ ≤ Nat.card (Equiv.Perm L) :=
        Nat.card_le_card_of_injective (fun φ : MulAut L => (φ : Equiv.Perm L))
          (fun _ _ h => MulEquiv.toEquiv_injective h)
      _ = (Nat.card L).factorial := Nat.card_perm
      _ ≤ (Nat.card K).factorial := Nat.factorial_le (Nat.card_le_card_of_injective
          (Subgroup.inclusion (aq K p)) (Subgroup.inclusion_injective _))
  · have q8 : P ⊓ K = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro x hx
      have h1 : orderOf x ∣ Nat.card P := by
        simpa [Subgroup.orderOf_coe] using orderOf_dvd_natCard (⟨x,hx.1⟩ : P)
      have h2 : orderOf x ∣ Nat.card K := by
        simpa [Subgroup.orderOf_coe] using orderOf_dvd_natCard (⟨x,hx.2⟩ : K)
      obtain ⟨k,hk⟩ := hPp.exists_orderOf_eq_pow ⟨x,hx.1⟩
      have h1' : orderOf x = p ^ k := by simpa [Subgroup.orderOf_coe] using hk
      have hk0 : k = 0 := by
        by_contra zy
        exact qbc (dvd_trans (dvd_pow_self p zy) (h1' ▸ h2))
      rw [hk0,pow_zero] at h1'
      exact orderOf_eq_one_iff.mp h1'
    have q9 : K ≤ Subgroup.normalizer P := fun k _ =>
      Subgroup.mem_normalizer_iff.mpr fun x =>
        ⟨fun hx => hPN.conj_mem x hx k,
         fun hx => by simpa [mul_assoc] using hPN.conj_mem _ hx k⁻¹⟩
    have ra : P = ⊥ := an hsn hcent q9 q8
    rw [ra,Subgroup.card_bot]
    exact Nat.factorial_pos _
def ay {G : Type*} [Group G] (Q : Subgroup G) : Prop :=
 _root_.commutator Q = ⊤ ∧ IsSimpleGroup (Q ⧸ Subgroup.center Q)
lemma isQuasisimple_iff_commutator {G : Type*} [Group G] {Q : Subgroup G} :
  ay Q ↔ ⁅Q,Q⁆ = Q ∧ IsSimpleGroup (Q ⧸ Subgroup.center Q) := by
 rw [ay]
 constructor
 ·
  rintro ⟨h1,h2⟩
  refine ⟨?_,h2⟩
  rw [← Q.map_subtype_commutator,h1,← MonoidHom.range_eq_map,Subgroup.range_subtype]
 ·
  rintro ⟨h1,h2⟩
  refine ⟨?_,h2⟩
  apply Subgroup.map_injective Q.subtype_injective
  rw [Q.map_subtype_commutator,h1,← MonoidHom.range_eq_map,Subgroup.range_subtype]
lemma az {G : Type*} [Group G] {N : Subgroup G} [hN : N.Normal]
    (n₁ n₂ : G) (_hn₁ : n₁ ∈ N) (hn₂ : n₂ ∈ N) (z₁ z₂ : G)
    (hz₁ : z₁ ∈ Subgroup.center G) (hz₂ : z₂ ∈ Subgroup.center G) :
    ⁅n₁ * z₁,n₂ * z₂⁆ ∈ N := by
  have h1 : Commute z₁ n₂ := (Subgroup.mem_center_iff.mp hz₁ n₂).symm
  have h3 : Commute z₁ z₂ := (Subgroup.mem_center_iff.mp hz₁ z₂).symm
  have rb : z₁ * (n₂ * z₂) * z₁⁻¹ = n₂ * z₂ := by
    rw [← mul_assoc,h1.eq,mul_assoc n₂ z₁ z₂,h3.eq];simp [mul_assoc]
  have heq : ⁅n₁ * z₁,n₂ * z₂⁆ = ⁅n₁,n₂⁆ := by
    simp only [commutatorElement_def,mul_inv_rev]
    calc n₁ * z₁ * (n₂ * z₂) * (z₁⁻¹ * n₁⁻¹) * (z₂⁻¹ * n₂⁻¹)
        = n₁ * (z₁ * (n₂ * z₂) * z₁⁻¹) * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by simp [mul_assoc]
      _ = n₁ * (n₂ * z₂) * n₁⁻¹ * z₂⁻¹ * n₂⁻¹ := by rw [rb]
      _ = n₁ * n₂ * (z₂ * n₁⁻¹ * z₂⁻¹) * n₂⁻¹ := by simp [mul_assoc]
      _ = n₁ * n₂ * n₁⁻¹ * n₂⁻¹ := by
          have h2' : z₂ * n₁⁻¹ = n₁⁻¹ * z₂ := (Subgroup.mem_center_iff.mp hz₂ n₁⁻¹).symm
          rw [h2'];simp [mul_assoc]
  rw [heq,commutatorElement_def]
  exact N.mul_mem (by simpa [mul_assoc] using hN.conj_mem n₂ hn₂ n₁) (N.inv_mem hn₂)
lemma a4 {H : Type*} [Group H] :
  ∀ (s : ℕ) (f : ℕ → Subgroup H) (K : Subgroup H),
   Monotone f → (∀ i,((f i).subgroupOf (f (i + 1))).Normal) → f s = K →
   ∀ {Q N : Subgroup H},f 0 = Q → ay Q →
    N ≤ K → (N.subgroupOf K).Normal → ¬ Q ≤ N → ⁅Q,N⁆ = ⊥ := by
 intro s
 induction s with
 | zero =>
  intro f K _ _ hfn Q N hf0 hQ hNK hN_norm ri
  have hQK : Q = K := by rw [← hf0,hfn]
  subst hQK
  let NK : Subgroup Q := N.subgroupOf Q
  have : NK.Normal := hN_norm
  have rc : NK ≠ ⊤ := by
   intro qbh
   apply ri
   intro q hq
   have hmem : (⟨q,hq⟩ : Q) ∈ NK := by rw [qbh];exact Subgroup.mem_top _
   simpa [NK,Subgroup.mem_subgroupOf] using hmem
  have : IsSimpleGroup (Q ⧸ Subgroup.center Q) := hQ.2
  have hN_q := Subgroup.Normal.map hN_norm (QuotientGroup.mk' (Subgroup.center Q))
   (QuotientGroup.mk'_surjective (Subgroup.center Q))
  rcases hN_q.eq_bot_or_eq_top with vq | qbh
  ·
   have rd : NK ≤ Subgroup.center Q := by
    intro x hx
    have hx1 : QuotientGroup.mk' (Subgroup.center Q) x ∈
      NK.map (QuotientGroup.mk' (Subgroup.center Q)) := Subgroup.mem_map_of_mem _ hx
    rw [vq,Subgroup.mem_bot,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff] at hx1
    exact hx1
   rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
   intro q hq
   rw [Subgroup.mem_centralizer_iff]
   intro x hx
   have re : (⟨x,hNK hx⟩ : Q) ∈ NK := hx
   have hcomm := Subgroup.mem_center_iff.mp (rd re) ⟨q,hq⟩
   exact congrArg Subtype.val hcomm.symm
  ·
   exfalso
   have rf : NK ⊔ Subgroup.center Q = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx1 : QuotientGroup.mk' (Subgroup.center Q) x ∈
      (⊤ : Subgroup (Q ⧸ Subgroup.center Q)) := Subgroup.mem_top _
    rw [← qbh,Subgroup.mem_map] at hx1
    rcases hx1 with ⟨y,hy,hyx⟩
    have hxy : y⁻¹ * x ∈ Subgroup.center Q := by
     rw [QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq] at hyx
     exact hyx
    have : x = y * (y⁻¹ * x) := by group
    rw [this]
    exact Subgroup.mul_mem_sup hy hxy
   have rg : _root_.commutator Q ≤ NK := by
    rw [_root_.commutator_def,← rf,Subgroup.commutator_le]
    intro a ha b hb
    have ha' : a ∈ (NK : Set Q) * (Subgroup.center Q : Set Q) := by
     rw [← Subgroup.normal_mul NK (Subgroup.center Q),SetLike.mem_coe]
     exact ha
    have hb' : b ∈ (NK : Set Q) * (Subgroup.center Q : Set Q) := by
     rw [← Subgroup.normal_mul NK (Subgroup.center Q),SetLike.mem_coe]
     exact hb
    rcases ha' with ⟨n₁,hn₁,z₁,hz₁,rfl⟩
    rcases hb' with ⟨n₂,hn₂,z₂,hz₂,rfl⟩
    exact az n₁ n₂ hn₁ hn₂ z₁ z₂ hz₁ hz₂
   rw [hQ.1,top_le_iff] at rg
   exact rc rg
 | succ s ih =>
  intro f K hf_mono hf_norm hfn Q N hf0 hQ hNK hN_norm ri
  let M := f s
  have hMK : M ≤ K := hfn ▸ hf_mono (Nat.le_succ s)
  have hQM : Q ≤ M := hf0 ▸ hf_mono (Nat.zero_le s)
  have hM_norm : (M.subgroupOf K).Normal := hfn ▸ hf_norm s
  have rh : ((M ⊓ N).subgroupOf M).Normal := by
   rw [Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left]
   intro m hm y
   have hmK : m ∈ K := hMK hm
   have hN_m := (Subgroup.normal_subgroupOf_iff_le_normalizer hNK).mp hN_norm hmK
   rw [Subgroup.mem_normalizer_iff] at hN_m
   constructor
   ·
    intro hy
    exact ⟨M.mul_mem (M.mul_mem hm hy.1) (M.inv_mem hm),(hN_m y).mp hy.2⟩
   ·
    intro hy
    have hy' : y = m⁻¹ * (m * y * m⁻¹) * (m⁻¹)⁻¹ := by group
    refine ⟨?_,(hN_m y).mpr hy.2⟩
    rw [hy']
    exact M.mul_mem (M.mul_mem (M.inv_mem hm) hy.1) (M.inv_mem (M.inv_mem hm))
  have ri' : ¬ Q ≤ M ⊓ N := fun h => ri (h.trans inf_le_right)
  have hih : ⁅Q,M ⊓ N⁆ = ⊥ :=
   ih f M hf_mono hf_norm rfl hf0 hQ inf_le_left rh ri'
  have rj : ⁅Q,N⁆ ≤ M ⊓ N := by
   rw [Subgroup.commutator_le]
   intro q hq n hn
   have hqM : q ∈ M := hQM hq
   have hqK : q ∈ K := hMK hqM
   have hnK : n ∈ K := hNK hn
   refine ⟨?_,?_⟩
   ·
    have hconj : n * q⁻¹ * n⁻¹ ∈ M := by
     have h1 := hM_norm.conj_mem ⟨q⁻¹,hMK (M.inv_mem hqM)⟩
      (by simpa [Subgroup.mem_subgroupOf] using M.inv_mem hqM) ⟨n,hnK⟩
     simpa [Subgroup.mem_subgroupOf] using h1
    change q * n * q⁻¹ * n⁻¹ ∈ M
    rw [mul_assoc q n q⁻¹,mul_assoc q (n * q⁻¹) n⁻¹]
    exact M.mul_mem hqM hconj
   ·
    have hconj : q * n * q⁻¹ ∈ N := by
     have h1 := hN_norm.conj_mem ⟨n,hnK⟩
      (by simpa [Subgroup.mem_subgroupOf] using hn) ⟨q,hqK⟩
     simpa [Subgroup.mem_subgroupOf] using h1
    change q * n * q⁻¹ * n⁻¹ ∈ N
    exact N.mul_mem hconj (N.inv_mem hn)
  have h1 : ⁅⁅Q,N⁆,Q⁆ = ⊥ := by
   rw [le_bot_iff.mp ((Subgroup.commutator_mono rj le_rfl).trans
    (by rw [Subgroup.commutator_comm,hih]))]
  have h2 : ⁅⁅N,Q⁆,Q⁆ = ⊥ := by
   rwa [Subgroup.commutator_comm N Q]
  have h3 : ⁅⁅Q,Q⁆,N⁆ = ⊥ := Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
  have hQQ : ⁅Q,Q⁆ = Q := (isQuasisimple_iff_commutator.mp hQ).1
  rwa [hQQ] at h3
lemma a5 {H : Type*} [Group H] {K Q : Subgroup H}
  (hsnK : K.IsSubnormal) (hcent : Subgroup.centralizer (K : Set H) = ⊥)
  (hsnQ : Q.IsSubnormal) (hQ : ay Q) : Q ≤ K := by
 by_contra ri
 rcases Subgroup.IsSubnormal.isSubnormal_iff.mp hsnK with ⟨n,f,hf_mono,hf_norm,hf0,hfn⟩
 have hex : ∃ i,Q ≤ f i := ⟨n,by rw [hfn];exact le_top⟩
 classical
 let i := Nat.find hex
 have rk : Q ≤ f i := Nat.find_spec hex
 have p3 : 0 < i := by
  by_contra hi0
  have hi0' : i = 0 := Nat.eq_zero_of_not_pos hi0
  rw [hi0',hf0] at rk
  exact ri rk
 obtain ⟨j,hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p3)
 have p5 : j < i := hj_eq ▸ Nat.lt_succ_self j
 have rl : ¬ Q ≤ f j := Nat.find_min hex p5
 have hsnQ_fi : (Q.subgroupOf (f i)).IsSubnormal := hsnQ.subgroupOf
 rcases Subgroup.IsSubnormal.isSubnormal_iff.mp hsnQ with ⟨s,g,hg_mono,hg_norm,hg0,hgs⟩
 let g' : ℕ → Subgroup H := fun m => g m ⊓ f i
 have hg'_mono : Monotone g' := fun a b hab => inf_le_inf_right _ (hg_mono hab)
 have hg'_norm : ∀ m,((g' m).subgroupOf (g' (m + 1))).Normal := by
  intro m
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer (hg'_mono (Nat.le_succ m))]
  intro x hx y
  have hgm := (Subgroup.normal_subgroupOf_iff_le_normalizer (hg_mono (Nat.le_succ m))).mp
   (hg_norm m) hx.1
  rw [Subgroup.mem_normalizer_iff] at hgm
  constructor
  ·
   intro hy
   exact ⟨(hgm y).mp hy.1,(f i).mul_mem ((f i).mul_mem hx.2 hy.2) ((f i).inv_mem hx.2)⟩
  ·
   intro hy
   have hy' : y = x⁻¹ * (x * y * x⁻¹) * (x⁻¹)⁻¹ := by group
   refine ⟨(hgm y).mpr hy.1,?_⟩
   rw [hy']
   exact (f i).mul_mem ((f i).mul_mem ((f i).inv_mem hx.2) hy.2) ((f i).inv_mem ((f i).inv_mem hx.2))
 have hg'0 : g' 0 = Q := by
  change g 0 ⊓ f i = Q
  rw [hg0]
  exact inf_of_le_left rk
 have hg's : g' s = f i := by
  change g s ⊓ f i = f i
  rw [hgs,top_inf_eq]
 have rm : f j ≤ f i := hj_eq ▸ hf_mono (Nat.le_succ j)
 have rn : ((f j).subgroupOf (f i)).Normal := hj_eq ▸ hf_norm j
 have hcomm : ⁅Q,f j⁆ = ⊥ :=
  a4 s g' (f i) hg'_mono hg'_norm hg's hg'0 hQ rm rn rl
 have ro : K ≤ f j := hf0 ▸ hf_mono (Nat.zero_le j)
 have hQK_bot : ⁅Q,K⁆ = ⊥ := le_bot_iff.mp ((Subgroup.commutator_mono le_rfl ro).trans hcomm.le)
 rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at hQK_bot
 have rp : Q = ⊥ := le_bot_iff.mp (hQK_bot.trans hcent.le)
 have : IsSimpleGroup (Q ⧸ Subgroup.center Q) := hQ.2
 have hsub : Subsingleton (Q ⧸ Subgroup.center Q) := by
  have : Subsingleton Q := ⟨fun a b => Subtype.ext (by
   have ha : (a : H) = 1 := by rw [← Subgroup.mem_bot,← rp];exact a.2
   have hb : (b : H) = 1 := by rw [← Subgroup.mem_bot,← rp];exact b.2
   rw [ha,hb])⟩
  exact ⟨fun x y => by
   obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ x
   obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective _ y
   rw [Subsingleton.elim a b]⟩
 exact false_of_nontrivial_of_subsingleton (Q ⧸ Subgroup.center Q)
lemma a6 {H : Type*} [Group H] [Finite H] (A B : Subgroup H) [A.Normal] :
    Nat.card (↥(A ⊔ B)) ≤ Nat.card A * Nat.card B := by
  let f : A × B → ↥(A ⊔ B) := fun ⟨a,b⟩ =>
    ⟨a.1 * b.1,(A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) a.2) ((le_sup_right : B ≤ A ⊔ B) b.2)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨x,hx⟩
    have hx' : x ∈ (A : Set H) * (B : Set H) := by
      rw [← Subgroup.normal_mul A B,SetLike.mem_coe]
      exact hx
    rcases hx' with ⟨a,ha,b,hb,rfl⟩
    exact ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,rfl⟩
  calc Nat.card (↥(A ⊔ B)) ≤ Nat.card (A × B) := Nat.card_le_card_of_surjective f hsurj
    _ = Nat.card A * Nat.card B := Nat.card_prod A B
lemma a7 {H : Type*} [Group H] [Finite H] (p : ℕ) [Fact p.Prime]
    {A B : Subgroup H} [hAN : A.Normal] [B.Normal] (hA : IsPGroup p A) (hB : IsPGroup p B) :
    IsPGroup p (↥(A ⊔ B)) := by
  intro ⟨x,hx⟩
  have hx' : x ∈ (A : Set H) * (B : Set H) := by
    rw [← Subgroup.normal_mul A B,SetLike.mem_coe]
    exact hx
  rcases hx' with ⟨a,ha,b,hb,rfl⟩
  obtain ⟨k,hk⟩ := hB ⟨b,hb⟩
  have hbk : b ^ p ^ k = 1 := congrArg Subtype.val hk
  have rq : ∀ m : ℕ,∃ u ∈ A,(a * b) ^ m = u * b ^ m := by
    intro m
    induction m with
    | zero => exact ⟨1,A.one_mem,by simp⟩
    | succ m ih =>
      rcases ih with ⟨u,hu,qfj⟩
      have hconj : b ^ m * a * (b ^ m)⁻¹ ∈ A := hAN.conj_mem a ha (b ^ m)
      refine ⟨u * (b ^ m * a * (b ^ m)⁻¹),A.mul_mem hu hconj,?_⟩
      calc (a * b) ^ (m + 1) = (a * b) ^ m * (a * b) := pow_succ _ m
        _ = (u * b ^ m) * (a * b) := by rw [qfj]
        _ = (u * (b ^ m * a * (b ^ m)⁻¹)) * b ^ (m + 1) := by
            rw [pow_succ];group
  rcases rq (p ^ k) with ⟨u,hu,qfj⟩
  have rr : (a * b) ^ p ^ k ∈ A := by
    rw [qfj,hbk,mul_one];exact hu
  obtain ⟨r,hr⟩ := hA ⟨(a * b) ^ p ^ k,rr⟩
  refine ⟨k + r,Subtype.ext ?_⟩
  simp only [Subgroup.coe_pow,OneMemClass.coe_one,pow_add,pow_mul]
  simpa using congrArg Subtype.val hr
def Op (H : Type*) [Group H] (p : ℕ) : Subgroup H :=
 sSup {P : Subgroup H | P.Normal ∧ IsPGroup p P}
lemma a8 {H : Type*} [Group H] (p : ℕ) : (Op H p).Normal :=
 Subgroup.sSup_normal _ (fun _ h => h.1)
lemma a9 {H : Type*} [Group H] [Finite H] (p : ℕ) [Fact p.Prime] :
  IsPGroup p (Op H p) := by
 classical
 have hfin : Finite (Subgroup H) :=
  Finite.of_injective (fun P : Subgroup H => (P : Set H)) SetLike.coe_injective
 have : Fintype (Subgroup H) := Fintype.ofFinite (Subgroup H)
 let S : Finset (Subgroup H) := Finset.univ.filter (fun P => P.Normal ∧ IsPGroup p P)
 have hs : ∀ T : Finset (Subgroup H),(∀ P ∈ T,P.Normal ∧ IsPGroup p P) →
   (T.sup id).Normal ∧ IsPGroup p (↥(T.sup id)) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
   intro _
   rw [Finset.sup_empty]
   exact ⟨Subgroup.normal_bot,fun x => ⟨0,by simp [Subsingleton.elim x 1]⟩⟩
  | @insert P T hPT ih =>
   intro hT
   have hP := hT P (Finset.mem_insert_self P T)
   have hT' := ih (fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ))
   rw [Finset.sup_insert,id_eq]
   have := hP.1
   have := hT'.1
   exact ⟨Subgroup.sup_normal P (T.sup id),a7 p hP.2 hT'.2⟩
 have rs : Op H p = S.sup id := by
  apply le_antisymm
  ·
   rw [Op,sSup_le_iff]
   intro P hP
   exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ P,hP⟩)
  ·
   refine Finset.sup_le fun P hP => le_sSup (Finset.mem_filter.mp hP).2
 rw [rs]
 exact (hs S (fun P hP => (Finset.mem_filter.mp hP).2)).2
lemma ba {H : Type*} [Group H] (p : ℕ) {P : Subgroup H}
  (hPN : P.Normal) (hPp : IsPGroup p P) : P ≤ Op H p :=
 le_sSup ⟨hPN,hPp⟩
def bb (H : Type*) [Group H] : Subgroup H :=
 ⨆ p ∈ (Nat.card H).primeFactors,Op H p
lemma bc {H : Type*} [Group H] : (bb H).Normal := by
 have : bb H = sSup {Q : Subgroup H | ∃ p ∈ (Nat.card H).primeFactors,Q = Op H p} := by
  apply le_antisymm
  ·
   refine iSup₂_le fun p hp => le_sSup ⟨p,hp,rfl⟩
  ·
   exact sSup_le fun Q ⟨p,hp,hQ⟩ => hQ ▸ le_iSup₂ (f := fun p (_ : p ∈ (Nat.card H).primeFactors) => Op H p) p hp
 rw [this]
 exact Subgroup.sSup_normal _ (fun _ ⟨p,_,hQ⟩ => hQ ▸ a8 p)
lemma bd {H : Type*} [Group H] [Finite H] {M : Subgroup H}
    (hMN : M.Normal) (hMnil : Group.IsNilpotent M) : M ≤ bb H := by
  have rt : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p M),P.Normal :=
    (Group.isNilpotent_of_finite_tfae.out 0 3 rfl rfl).mp hMnil
  let M' : Subgroup M := (bb H).comap M.subtype
  have ru : ∀ p ∈ (Nat.card M).primeFactors,p ^ (Nat.card M).factorization p ∣ Nat.card M' := by
    intro p hp
    have rv : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨rv⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p M))
    have rx : P.toSubgroup.Characteristic := Sylow.characteristic_of_normal P (rt p P)
    have ry : (P.toSubgroup.map M.subtype).Normal := by
      constructor
      intro x hx g
      rcases hx with ⟨y,hy,rfl⟩
      let φ : MulAut M :=
        { toFun := fun z => ⟨g * z * g⁻¹,hMN.conj_mem z z.2 g⟩
          invFun := fun z => ⟨g⁻¹ * z * g,by simpa using hMN.conj_mem z z.2 g⁻¹⟩
          left_inv := fun z => by ext;simp [mul_assoc]
          right_inv := fun z => by ext;simp [mul_assoc]
          map_mul' := fun z₁ z₂ => by ext;simp [mul_assoc] }
      have hy' : φ y ∈ P.toSubgroup := by
        have hmap := Subgroup.characteristic_iff_map_eq.mp rx φ
        rw [← hmap]
        exact Subgroup.mem_map_of_mem _ hy
      exact ⟨φ y,hy',rfl⟩
    have rz : IsPGroup p (P.toSubgroup.map M.subtype) := by
      intro ⟨x,hx⟩
      rw [Subgroup.mem_map] at hx
      rcases hx with ⟨y,hy,rfl⟩
      obtain ⟨k,hk⟩ := P.isPGroup' ⟨y,hy⟩
      refine ⟨k,Subtype.ext ?_⟩
      simpa using congrArg (fun z : P => ((z : M) : H)) hk
    have r0 : p ∈ (Nat.card H).primeFactors := by
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1,dvd_trans hp.2.1 (Subgroup.card_subgroup_dvd_card M),(Nat.card_pos (α := H)).ne'⟩
    have r3 : P.toSubgroup ≤ M' := by
      rw [← Subgroup.map_le_iff_le_comap]
      exact (ba p ry rz).trans
        (le_iSup₂ (f := fun p (_ : p ∈ (Nat.card H).primeFactors) => Op H p) p r0)
    have r4 : Nat.card P.toSubgroup = p ^ (Nat.card M).factorization p := P.card_eq_multiplicity
    rw [← r4]
    exact Subgroup.card_dvd_of_le r3
  have hM'_top : M' = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card M')
    have hprod : ∏ p ∈ (Nat.card M).primeFactors,p ^ (Nat.card M).factorization p ∣ Nat.card M' := by
      have r5 : ∀ S : Finset ℕ,(∀ p ∈ S,p ∈ (Nat.card M).primeFactors) →
          ∏ p ∈ S,p ^ (Nat.card M).factorization p ∣ Nat.card M' := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp
        | @insert p S hpS ih =>
          rw [Finset.prod_insert hpS]
          apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
          · apply Nat.Coprime.prod_right
            intro q hq
            have hp' := Nat.prime_of_mem_primeFactors (hS p (Finset.mem_insert_self p S))
            have hq' := Nat.prime_of_mem_primeFactors (hS q (Finset.mem_insert_of_mem hq))
            have hpq : p ≠ q := fun h => hpS (h ▸ hq)
            exact (hp'.coprime_iff_not_dvd.mpr fun h =>
              hpq ((Nat.prime_dvd_prime_iff_eq hp' hq').mp h)).pow _ _
          · exact ru p (hS p (Finset.mem_insert_self p S))
          · exact ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
      exact r5 _ fun _ h => h
    have hfact := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := M)).ne'
    change ((Nat.card M).factorization.prod fun p k => p ^ k) = Nat.card M at hfact
    rw [Finsupp.prod,Nat.support_factorization] at hfact
    rwa [hfact] at hprod
  intro m hm
  have hm' : (⟨m,hm⟩ : M) ∈ M' := by rw [hM'_top];exact Subgroup.mem_top _
  exact hm'
lemma be {H : Type*} [Group H] (φ : MulAut H) {Q : Subgroup H}
  (hQ : ay Q) : ay (Q.map φ.toMonoidHom) := by
 let e : Q ≃* (Q.map φ.toMonoidHom) := φ.subgroupMap Q
 have hc1 : _root_.commutator (Q.map φ.toMonoidHom) = ⊤ := by
  rw [_root_.commutator_def,← Subgroup.map_top_of_surjective e.toMonoidHom e.surjective,
   ← Subgroup.map_commutator,← _root_.commutator_def,hQ.1,
   Subgroup.map_top_of_surjective e.toMonoidHom e.surjective]
 have hZ : (Subgroup.center Q).map e.toMonoidHom =
   Subgroup.center (Q.map φ.toMonoidHom) := by
  ext z
  simp only [Subgroup.mem_map,Subgroup.mem_center_iff]
  constructor
  ·
   rintro ⟨w,hw,rfl⟩ u
   obtain ⟨v,rfl⟩ := e.surjective u
   change e v * e w = e w * e v
   rw [← map_mul,← map_mul,hw v]
  ·
   intro hz
   refine ⟨e.symm z,fun v => ?_,e.apply_symm_apply z⟩
   apply e.injective
   rw [map_mul,map_mul,e.apply_symm_apply]
   exact hz (e v)
 have hc2 : IsSimpleGroup ((Q.map φ.toMonoidHom) ⧸ Subgroup.center (Q.map φ.toMonoidHom)) := by
  have := hQ.2
  exact (QuotientGroup.congr (Subgroup.center Q)
   (Subgroup.center (Q.map φ.toMonoidHom)) e hZ).symm.isSimpleGroup
 exact ⟨hc1,hc2⟩
def bf (H : Type*) [Group H] : Subgroup H :=
 sSup {Q : Subgroup H | Q.IsSubnormal ∧ ay Q}
lemma bg {H : Type*} [Group H] : (bf H).Normal := by
 constructor
 intro x hx g
 have hmap : (bf H).map (MulAut.conj g).toMonoidHom = bf H := by
  apply le_antisymm
  ·
   rw [Subgroup.map_le_iff_le_comap,bf,sSup_le_iff]
   intro Q ⟨hQ_sn,tj⟩
   rw [← Subgroup.map_le_iff_le_comap]
   exact le_sSup ⟨hQ_sn.map (MulAut.conj g).surjective,be (MulAut.conj g) tj⟩
  ·
   rw [bf,sSup_le_iff]
   intro Q ⟨hQ_sn,tj⟩
   have hle : Q.map (MulAut.conj g⁻¹).toMonoidHom ≤ bf H :=
    le_sSup ⟨hQ_sn.map (MulAut.conj g⁻¹).surjective,be (MulAut.conj g⁻¹) tj⟩
   intro y hy
   rw [Subgroup.mem_map]
   refine ⟨(MulAut.conj g⁻¹) y,hle (Subgroup.mem_map_of_mem (MulAut.conj g⁻¹).toMonoidHom hy),?_⟩
   simp [MulAut.conj_apply,mul_assoc]
 have hx' : (MulAut.conj g) x ∈ (bf H).map (MulAut.conj g).toMonoidHom :=
  Subgroup.mem_map_of_mem _ hx
 rwa [hmap] at hx'
lemma bh {H : Type*} [Group H] {K : Subgroup H}
  (hsn : K.IsSubnormal) (hcent : Subgroup.centralizer (K : Set H) = ⊥) :
  bf H ≤ K := by
 rw [bf,sSup_le_iff]
 intro Q ⟨hQ_sn,tj⟩
 exact a5 hsn hcent hQ_sn tj
def bi (H : Type*) [Group H] : Subgroup H := bb H ⊔ bf H
lemma Fstar_normal {H : Type*} [Group H] : (bi H).Normal := by
 have := bc (H := H)
 have := bg (H := H)
 exact Subgroup.sup_normal (bb H) (bf H)
lemma bj {G : Type*} [Group G] [Finite G] (P : Subgroup G → Prop)
  {N : Subgroup G} (hN_ne : N ≠ ⊥) (hPN : P N) :
  ∃ M ≤ N,M ≠ ⊥ ∧ P M ∧ ∀ M' ≤ M,M' ≠ ⊥ → P M' → M' = M := by
 classical
 have hex : ∃ k : ℕ,∃ M ≤ N,M ≠ ⊥ ∧ P M ∧ Nat.card M = k := ⟨Nat.card N,N,le_rfl,hN_ne,hPN,rfl⟩
 let k := Nat.find hex
 obtain ⟨M,hMN,qcq,hPM,r6⟩ := Nat.find_spec hex
 refine ⟨M,hMN,qcq,hPM,fun M' hM'M hM'_ne hPM' => ?_⟩
 have hle : Nat.card M' ≤ Nat.card M := Subgroup.card_le_of_le hM'M
 have r6' : Nat.card M = k := r6
 have hge : Nat.card M ≤ Nat.card M' := by
  rw [r6']
  exact Nat.find_min' hex ⟨M',hM'M.trans hMN,hM'_ne,hPM',rfl⟩
 exact Subgroup.eq_of_le_of_card_ge hM'M (le_antisymm hle hge).ge
lemma bk {G : Type*} [Group G] [Finite G]
    {Mbar Tbar : Subgroup G} (hMbar_norm : Mbar.Normal)
    (hMbar_min : ∀ M' ≤ Mbar,M' ≠ ⊥ → M'.Normal → M' = Mbar)
    (hTM : Tbar ≤ Mbar) (sj : Tbar ≠ ⊥) (hT_norm : (Tbar.subgroupOf Mbar).Normal)
    (hT_min : ∀ T' ≤ Tbar,T' ≠ ⊥ → (T'.subgroupOf Mbar).Normal → T' = Tbar) :
    let S : Set (Subgroup G) := {A | ∃ g : G,A = Tbar.map (MulAut.conj g).toMonoidHom}
    sSup S = Mbar ∧
    (∀ A ∈ S,∀ B ∈ S,A ≠ B → ∀ a ∈ A,∀ b ∈ B,Commute a b) := by
  intro S
  have r7 : ∀ A ∈ S,A ≤ Mbar := by
    rintro A ⟨g,rfl⟩ x hx
    rw [Subgroup.mem_map] at hx
    rcases hx with ⟨y,hy,rfl⟩
    exact hMbar_norm.conj_mem y (hTM hy) g
  have hS_ne : ∀ A ∈ S,A ≠ ⊥ := by
    rintro A ⟨g,rfl⟩ vq
    apply sj
    rw [Subgroup.eq_bot_iff_forall]
    intro y hy
    have hy1 : (MulAut.conj g) y ∈ Tbar.map (MulAut.conj g).toMonoidHom := Subgroup.mem_map_of_mem _ hy
    rw [vq,Subgroup.mem_bot] at hy1
    exact (MulAut.conj g).injective (by simpa using hy1)
  have r8 : ∀ A ∈ S,(A.subgroupOf Mbar).Normal := by
    rintro A ⟨g,rfl⟩
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer (r7 _ ⟨g,rfl⟩)]
    intro m hm y
    have hm' : g⁻¹ * m * g ∈ Mbar := by simpa using hMbar_norm.conj_mem m hm g⁻¹
    have hm_norm := (Subgroup.normal_subgroupOf_iff_le_normalizer hTM).mp hT_norm hm'
    rw [Subgroup.mem_normalizer_iff] at hm_norm
    constructor
    · intro hy
      rw [SetLike.mem_coe,Subgroup.mem_map] at hy ⊢
      rcases hy with ⟨z,hz,rfl⟩
      have hz' : (g⁻¹ * m * g) * z * (g⁻¹ * m * g)⁻¹ ∈ Tbar := (hm_norm z).mp hz
      refine ⟨_,hz',?_⟩
      change g * ((g⁻¹ * m * g) * z * (g⁻¹ * m * g)⁻¹) * g⁻¹ = m * (g * z * g⁻¹) * m⁻¹
      group
    · intro hy
      rw [SetLike.mem_coe,Subgroup.mem_map] at hy ⊢
      rcases hy with ⟨z,hz,hzy⟩
      have hzy' : g⁻¹ * (m * y * m⁻¹) * g = z := by
        rw [← hzy];simp [MulAut.conj_apply,mul_assoc]
      have r9 : g⁻¹ * y * g ∈ Tbar := by
        refine (hm_norm (g⁻¹ * y * g)).mpr ?_
        have heq : (g⁻¹ * m * g) * (g⁻¹ * y * g) * (g⁻¹ * m * g)⁻¹ = z := by
          rw [← hzy'];group
        rwa [heq]
      exact ⟨g⁻¹ * y * g,r9,by simp [MulAut.conj_apply,mul_assoc]⟩
  have sa : ∀ A ∈ S,∀ A' ≤ A,A' ≠ ⊥ → (A'.subgroupOf Mbar).Normal → A' = A := by
    rintro A ⟨g,rfl⟩ A' hA'A hA'_ne hA'_norm
    let B' := A'.map (MulAut.conj g⁻¹).toMonoidHom
    have hB'T : B' ≤ Tbar := by
      intro x hx
      rw [Subgroup.mem_map] at hx
      rcases hx with ⟨y,hy,rfl⟩
      obtain ⟨z,hz,hzy⟩ := Subgroup.mem_map.mp (hA'A hy)
      have hzy' : (MulAut.conj g⁻¹).toMonoidHom y = z := by
        rw [← hzy];simp [MulAut.conj_apply,mul_assoc]
      rwa [hzy']
    have hB'_ne : B' ≠ ⊥ := by
      intro vq
      apply hA'_ne
      rw [Subgroup.eq_bot_iff_forall]
      intro y hy
      have hy1 : (MulAut.conj g⁻¹) y ∈ B' := Subgroup.mem_map_of_mem _ hy
      rw [vq,Subgroup.mem_bot] at hy1
      exact (MulAut.conj g⁻¹).injective (by simpa using hy1)
    have hB'_norm : (B'.subgroupOf Mbar).Normal := by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer (hB'T.trans hTM)]
      intro m hm y
      have hm' : g * m * g⁻¹ ∈ Mbar := hMbar_norm.conj_mem m hm g
      have hA'_m := (Subgroup.normal_subgroupOf_iff_le_normalizer (hA'A.trans (r7 _ ⟨g,rfl⟩))).mp
        hA'_norm hm'
      rw [Subgroup.mem_normalizer_iff] at hA'_m
      constructor
      · intro hy
        rw [SetLike.mem_coe,Subgroup.mem_map] at hy ⊢
        rcases hy with ⟨z,hz,rfl⟩
        have hz' : (g * m * g⁻¹) * z * (g * m * g⁻¹)⁻¹ ∈ A' := (hA'_m z).mp hz
        refine ⟨_,hz',?_⟩
        change (MulAut.conj g⁻¹) ((g * m * g⁻¹) * z * (g * m * g⁻¹)⁻¹) =
          m * ((MulAut.conj g⁻¹) z) * m⁻¹
        simp only [MulAut.conj_apply]
        group
      · intro hy
        rw [SetLike.mem_coe,Subgroup.mem_map] at hy ⊢
        rcases hy with ⟨z,hz,hzy⟩
        have sb : g * y * g⁻¹ ∈ A' := by
          refine (hA'_m (g * y * g⁻¹)).mpr ?_
          have hzy' : g⁻¹ * z * g = m * y * m⁻¹ := by simpa [MulAut.conj_apply] using hzy
          have heq : (g * m * g⁻¹) * (g * y * g⁻¹) * (g * m * g⁻¹)⁻¹ = z := by
            calc (g * m * g⁻¹) * (g * y * g⁻¹) * (g * m * g⁻¹)⁻¹
                = g * (m * y * m⁻¹) * g⁻¹ := by group
              _ = g * (g⁻¹ * z * g) * g⁻¹ := by rw [← hzy']
              _ = z := by group
          rwa [heq]
        exact ⟨g * y * g⁻¹,sb,by simp [mul_assoc]⟩
    have hB'_eq : B' = Tbar := hT_min B' hB'T hB'_ne hB'_norm
    apply le_antisymm hA'A
    intro y hy
    rw [Subgroup.mem_map] at hy
    rcases hy with ⟨z,hz,rfl⟩
    rw [← hB'_eq,Subgroup.mem_map] at hz
    rcases hz with ⟨w,hw,hzw⟩
    have : (MulAut.conj g).toMonoidHom z = w := by rw [← hzw];simp [MulAut.conj_apply,mul_assoc]
    rwa [this]
  have rs : sSup S = Mbar := by
    have sc : sSup S ≤ Mbar := sSup_le r7
    have sd : sSup S ≠ ⊥ := by
      intro vq
      apply sj
      rw [← le_bot_iff,← vq]
      exact le_sSup ⟨1,by ext x;simp⟩
    have se : (sSup S).Normal := by
      constructor
      intro x hx g
      have hmap : (sSup S).map (MulAut.conj g).toMonoidHom = sSup S := by
        apply le_antisymm
        · rw [Subgroup.map_le_iff_le_comap,sSup_le_iff]
          rintro A ⟨h,rfl⟩
          rw [← Subgroup.map_le_iff_le_comap,Subgroup.map_map]
          have hmem : Tbar.map ((MulAut.conj g).toMonoidHom.comp (MulAut.conj h).toMonoidHom) ∈ S := by
            refine ⟨g * h,?_⟩
            ext z;simp [MulAut.conj_apply,mul_assoc]
          exact le_sSup hmem
        · rw [sSup_le_iff]
          rintro A ⟨h,rfl⟩
          have hmem : Tbar.map (MulAut.conj (g⁻¹ * h)).toMonoidHom ∈ S := ⟨g⁻¹ * h,rfl⟩
          intro y hy
          rw [Subgroup.mem_map] at hy ⊢
          rcases hy with ⟨z,hz,rfl⟩
          have hy' : (MulAut.conj g⁻¹) ((MulAut.conj h) z) ∈ Tbar.map (MulAut.conj (g⁻¹ * h)).toMonoidHom := by
            rw [Subgroup.mem_map]
            exact ⟨z,hz,by simp [MulAut.conj_apply,mul_assoc]⟩
          refine ⟨(MulAut.conj g⁻¹) ((MulAut.conj h) z),le_sSup hmem hy',?_⟩
          simp [MulAut.conj_apply,mul_assoc]
      have hx' : (MulAut.conj g) x ∈ (sSup S).map (MulAut.conj g).toMonoidHom :=
        Subgroup.mem_map_of_mem _ hx
      rwa [hmap] at hx'
    exact hMbar_min (sSup S) sc sd se
  refine ⟨rs,?_⟩
  intro A hA B hB hAB a ha b hb
  have sf : A ⊓ B = ⊥ := by
    by_contra hne
    have sg : ((A ⊓ B).subgroupOf Mbar).Normal := by
      have := r8 A hA
      have := r8 B hB
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer (inf_le_left.trans (r7 A hA))]
      intro m hm y
      have hAm := (Subgroup.normal_subgroupOf_iff_le_normalizer (r7 A hA)).mp (r8 A hA) hm
      have hBm := (Subgroup.normal_subgroupOf_iff_le_normalizer (r7 B hB)).mp (r8 B hB) hm
      rw [Subgroup.mem_normalizer_iff] at hAm hBm
      exact ⟨fun hy => ⟨(hAm y).mp hy.1,(hBm y).mp hy.2⟩,
             fun hy => ⟨(hAm y).mpr hy.1,(hBm y).mpr hy.2⟩⟩
    have h1 := sa A hA (A ⊓ B) inf_le_left hne sg
    have h2 := sa B hB (A ⊓ B) inf_le_right hne sg
    exact hAB (h1.symm.trans h2)
  have p7 : ⁅a,b⁆ ∈ A ⊓ B := by
    have hAN := r8 A hA
    have hBN := r8 B hB
    refine ⟨?_,?_⟩
    · have hbM : b ∈ Mbar := r7 B hB hb
      have h1 := hAN.conj_mem ⟨a⁻¹,Mbar.inv_mem (r7 A hA ha)⟩
        (by simpa [Subgroup.mem_subgroupOf] using A.inv_mem ha) ⟨b,hbM⟩
      have ha' : b * a⁻¹ * b⁻¹ ∈ A := by simpa [Subgroup.mem_subgroupOf] using h1
      simpa [commutatorElement_def,mul_assoc] using A.mul_mem ha ha'
    · have haM : a ∈ Mbar := r7 A hA ha
      have h1 := hBN.conj_mem ⟨b,r7 B hB hb⟩
        (by simpa [Subgroup.mem_subgroupOf] using hb) ⟨a,haM⟩
      have hb' : a * b * a⁻¹ ∈ B := by simpa [Subgroup.mem_subgroupOf] using h1
      simpa [commutatorElement_def] using B.mul_mem hb' (B.inv_mem hb)
  rw [sf,Subgroup.mem_bot,commutatorElement_eq_one_iff_commute] at p7
  exact p7
lemma bm {G : Type*} [Group G] [Finite G]
  {Mbar Tbar : Subgroup G} (hMbar_norm : Mbar.Normal)
  (hMbar_min : ∀ M' ≤ Mbar,M' ≠ ⊥ → M'.Normal → M' = Mbar)
  (hTM : Tbar ≤ Mbar) (sj : Tbar ≠ ⊥) (hT_norm : (Tbar.subgroupOf Mbar).Normal)
  (hT_min : ∀ T' ≤ Tbar,T' ≠ ⊥ → (T'.subgroupOf Mbar).Normal → T' = Tbar)
  (hT_comm : IsMulCommutative Tbar) : IsMulCommutative Mbar := by
 obtain ⟨rs,hS_comm⟩ :=
  bk hMbar_norm hMbar_min hTM sj hT_norm hT_min
 let S : Set (Subgroup G) := {A | ∃ g : G,A = Tbar.map (MulAut.conj g).toMonoidHom}
 have sh : ∀ A ∈ S,∀ B ∈ S,∀ a ∈ A,∀ b ∈ B,Commute a b := by
  intro A hA B hB a ha b hb
  by_cases hAB : A = B
  ·
   subst hAB
   rcases hA with ⟨g,rfl⟩
   rw [Subgroup.mem_map] at ha hb
   rcases ha with ⟨x,hx,rfl⟩
   rcases hb with ⟨y,hy,rfl⟩
   have hxy : x * y = y * x := congrArg Subtype.val (hT_comm.1.1 ⟨x,hx⟩ ⟨y,hy⟩)
   change (MulAut.conj g) x * (MulAut.conj g) y = (MulAut.conj g) y * (MulAut.conj g) x
   rw [← map_mul,← map_mul,hxy]
  ·
   exact hS_comm A hA B hB hAB a ha b hb
 have si : Mbar ≤ Subgroup.centralizer (Mbar : Set G) := by
  rw [← rs,sSup_le_iff]
  intro A hA
  rw [← Subgroup.le_centralizer_iff]
  change sSup S ≤ Subgroup.centralizer (A : Set G)
  rw [sSup_le_iff]
  intro B hB b hb
  rw [Subgroup.mem_centralizer_iff]
  intro a ha
  exact (sh B hB A hA b hb a ha).eq.symm
 exact ⟨⟨fun ⟨x,hx⟩ ⟨y,hy⟩ => Subtype.ext ((Subgroup.mem_centralizer_iff.mp
  (si hy) x hx))⟩⟩
lemma bn {G : Type*} [Group G] [Finite G]
    {Mbar Tbar : Subgroup G} (hMbar_norm : Mbar.Normal)
    (hMbar_min : ∀ M' ≤ Mbar,M' ≠ ⊥ → M'.Normal → M' = Mbar)
    (hTM : Tbar ≤ Mbar) (sj : Tbar ≠ ⊥) (hT_norm : (Tbar.subgroupOf Mbar).Normal)
    (hT_min : ∀ T' ≤ Tbar,T' ≠ ⊥ → (T'.subgroupOf Mbar).Normal → T' = Tbar)
    (_hT_noncomm : ¬ IsMulCommutative Tbar) : IsSimpleGroup Tbar := by
  obtain ⟨rs,hS_comm⟩ :=
    bk hMbar_norm hMbar_min hTM sj hT_norm hT_min
  let S : Set (Subgroup G) := {A | ∃ g : G,A = Tbar.map (MulAut.conj g).toMonoidHom}
  have hnt : Nontrivial Tbar := by
    have sj' := sj
    rw [ne_eq,Subgroup.eq_bot_iff_forall] at sj'
    push Not at sj'
    rcases sj' with ⟨x,hx,hx1⟩
    exact ⟨⟨1,⟨x,hx⟩,fun h => hx1 (congrArg Subtype.val h).symm⟩⟩
  refine ⟨fun U hUN => ?_⟩
  let U' : Subgroup G := U.map Tbar.subtype
  have hU'_le : U' ≤ Tbar := Subgroup.map_subtype_le U
  by_cases hU'_bot : U' = ⊥
  · left
    rw [Subgroup.eq_bot_iff_forall]
    intro u hu
    have hu' : (u : G) ∈ U' := Subgroup.mem_map_of_mem _ hu
    rw [hU'_bot,Subgroup.mem_bot] at hu'
    exact Subtype.ext hu'
  · right
    have hU'_norm : (U'.subgroupOf Mbar).Normal := by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer (hU'_le.trans hTM)]
      rw [← rs,sSup_le_iff]
      intro A hA m hm
      rw [Subgroup.mem_normalizer_iff]
      intro y
      by_cases hAT : A = Tbar
      · have hmT : m ∈ Tbar := hAT ▸ hm
        constructor
        · intro hy
          rw [Subgroup.mem_map] at hy ⊢
          rcases hy with ⟨z,hz,rfl⟩
          refine ⟨⟨m,hmT⟩ * z * ⟨m,hmT⟩⁻¹,hUN.conj_mem z hz ⟨m,hmT⟩,rfl⟩
        · intro hy
          rw [Subgroup.mem_map] at hy ⊢
          rcases hy with ⟨z,hz,hzy⟩
          have sk : ⟨m,hmT⟩⁻¹ * z * ⟨m,hmT⟩ ∈ U := by
            have := hUN.conj_mem z hz ⟨m,hmT⟩⁻¹
            simpa using this
          refine ⟨⟨m,hmT⟩⁻¹ * z * ⟨m,hmT⟩,sk,?_⟩
          have hzy' : m * y * m⁻¹ = (z : G) := hzy.symm
          calc ((⟨m,hmT⟩⁻¹ * z * ⟨m,hmT⟩ : Tbar) : G) = m⁻¹ * (z : G) * m := rfl
            _ = m⁻¹ * (m * y * m⁻¹) * m := by rw [hzy']
            _ = y := by group
      · have sm : ∀ z ∈ Tbar,m * z * m⁻¹ = z := fun z hz => by
          have hc := hS_comm A hA Tbar ⟨1,by ext w;simp⟩ hAT m hm z hz
          calc m * z * m⁻¹ = (z * m) * m⁻¹ := by rw [hc.eq]
            _ = z := by group
        have sm' : ∀ z ∈ Tbar,m⁻¹ * z * m = z := fun z hz => by
          have hc := hS_comm A hA Tbar ⟨1,by ext w;simp⟩ hAT m hm z hz
          calc m⁻¹ * z * m = m⁻¹ * (m * z) := by rw [mul_assoc,hc.eq]
            _ = z := by group
        constructor
        · intro hy
          change y ∈ U' at hy
          rwa [sm y (hU'_le hy)]
        · intro hy
          change m * y * m⁻¹ ∈ U' at hy
          have hy' : m⁻¹ * (m * y * m⁻¹) * m = y := by group
          rw [← hy',sm' _ (hU'_le hy)]
          exact hy
    have hU'_eq : U' = Tbar := hT_min U' hU'_le hU'_bot hU'_norm
    rw [eq_top_iff]
    intro x _
    have hx : (x : G) ∈ U' := by rw [hU'_eq];exact x.2
    rw [Subgroup.mem_map] at hx
    rcases hx with ⟨y,hy,hyx⟩
    exact Subtype.ext hyx ▸ hy
lemma bo {H : Type*} [Group H] [Finite H] :
    Subgroup.centralizer (bi H : Set H) ≤ bi H := by
  by_contra x9
  let C := Subgroup.centralizer (bi H : Set H)
  let Z := C ⊓ bi H
  have hFstar_norm : (bi H).Normal := Fstar_normal
  have sn : C.Normal := by
    constructor
    intro c hc g
    rw [Subgroup.mem_centralizer_iff]
    intro f hf
    have hf' : g⁻¹ * f * g ∈ bi H := by simpa using hFstar_norm.conj_mem f hf g⁻¹
    have hcomm := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * f * g) hf'
    calc f * (g * c * g⁻¹) = g * ((g⁻¹ * f * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * f * g)) * g⁻¹ := by rw [hcomm]
      _ = (g * c * g⁻¹) * f := by group
  have hZ_norm : Z.Normal := Subgroup.normal_inf_normal C (bi H)
  let Hbar := H ⧸ Z
  let π : H →* Hbar := QuotientGroup.mk' Z
  let Cbar := C.map π
  have so : Cbar.Normal := Subgroup.Normal.map sn π (QuotientGroup.mk'_surjective Z)
  have sp : Cbar ≠ ⊥ := by
    intro vq
    apply x9
    intro c hc
    have hc1 : π c ∈ Cbar := Subgroup.mem_map_of_mem _ hc
    rw [vq,Subgroup.mem_bot,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff] at hc1
    exact hc1.2
  obtain ⟨Mbar,hMbar_le,hMbar_ne,hMbar_norm,hMbar_min⟩ :=
    bj (fun K : Subgroup Hbar => K.Normal) sp so
  have ss : ∃ Tbar ≤ Mbar,Tbar ≠ ⊥ ∧ (Tbar.subgroupOf Mbar).Normal ∧
      ∀ T' ≤ Tbar,T' ≠ ⊥ → (T'.subgroupOf Mbar).Normal → T' = Tbar :=
    bj (fun K : Subgroup Hbar => (K.subgroupOf Mbar).Normal) hMbar_ne
      Subgroup.normal_subgroupOf
  obtain ⟨Tbar,hTM,sj,hT_norm,hT_min⟩ := ss
  let M : Subgroup H := Mbar.comap π
  have hM_norm : M.Normal := Subgroup.Normal.comap hMbar_norm π
  have su : M ≤ C := by
    intro m hm
    have hm1 : π m ∈ Cbar := hMbar_le hm
    rw [Subgroup.mem_map] at hm1
    rcases hm1 with ⟨c,hc,hcm⟩
    have hinv : c⁻¹ * m ∈ Z := by
      rw [← QuotientGroup.eq_one_iff,← QuotientGroup.mk'_apply,map_mul,map_inv,hcm,inv_mul_cancel]
    have : m = c * (c⁻¹ * m) := by group
    rw [this]
    exact C.mul_mem hc hinv.1
  have hZ_le_M : Z ≤ M := fun z hz => by
    change π z ∈ Mbar
    rw [QuotientGroup.mk'_apply,(QuotientGroup.eq_one_iff z).mpr hz]
    exact Mbar.one_mem
  have sv : Z.subgroupOf M ≤ Subgroup.center M := by
    intro z hz
    rw [Subgroup.mem_center_iff]
    intro m
    ext
    have hcomm := Subgroup.mem_centralizer_iff.mp (su m.2) z.1 hz.2
    exact hcomm.symm
  by_cases hT_comm : IsMulCommutative Tbar
  · have hMbar_comm : IsMulCommutative Mbar :=
      bm hMbar_norm hMbar_min hTM sj hT_norm hT_min hT_comm
    have hM_quot_comm : IsMulCommutative (M ⧸ Subgroup.center M) := by
      have hM_Z_comm : IsMulCommutative (M ⧸ Z.subgroupOf M) := by
        let φ : M ⧸ Z.subgroupOf M →* Mbar :=
          QuotientGroup.lift (Z.subgroupOf M)
            (MonoidHom.codRestrict (π.comp M.subtype) Mbar fun m => (m.2 : π m.1 ∈ Mbar))
            (fun z hz => by
              ext
              change π z.1 = 1
              rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
              exact hz)
        have hinj : Function.Injective φ := by
          rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
          intro q hq
          obtain ⟨m,rfl⟩ := QuotientGroup.mk'_surjective _ q
          rw [MonoidHom.mem_ker] at hq
          have hmz : π m.1 = 1 := congrArg Subtype.val hq
          rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff] at hmz
          rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
          exact hmz
        exact ⟨⟨fun a b => hinj (by
          rw [map_mul,map_mul]
          exact hMbar_comm.1.1 (φ a) (φ b))⟩⟩
      let ψ : M ⧸ Z.subgroupOf M →* M ⧸ Subgroup.center M :=
        QuotientGroup.map (Z.subgroupOf M) (Subgroup.center M) (MonoidHom.id M) sv
      have hsurj : Function.Surjective ψ := by
        intro q
        obtain ⟨m,rfl⟩ := QuotientGroup.mk'_surjective _ q
        exact ⟨QuotientGroup.mk' _ m,rfl⟩
      exact ⟨⟨fun a b => by
        obtain ⟨a',rfl⟩ := hsurj a
        obtain ⟨b',rfl⟩ := hsurj b
        rw [← map_mul,← map_mul,hM_Z_comm.1.1 a' b']⟩⟩
    have sw : Group.IsNilpotent M := by
      let : CommGroup (M ⧸ Subgroup.center M) :=
        { (inferInstance : Group (M ⧸ Subgroup.center M)) with mul_comm := hM_quot_comm.1.1 }
      exact Group.of_quotient_center_nilpotent CommGroup.isNilpotent
    have sz : M ≤ bi H := (bd hM_norm sw).trans le_sup_left
    have s0 : M ≤ Z := le_inf su sz
    apply hMbar_ne
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨m,rfl⟩ := QuotientGroup.mk'_surjective Z x
    have hmZ : m ∈ Z := s0 hx
    rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    exact hmZ
  · have s3 : IsSimpleGroup Tbar :=
      bn hMbar_norm hMbar_min hTM sj hT_norm hT_min hT_comm
    have s4 : _root_.commutator Tbar = ⊤ := by
      rcases (inferInstance : (_root_.commutator Tbar).Normal).eq_bot_or_eq_top with vq | qbh
      · exfalso;apply hT_comm;exact (commutator_eq_bot_iff Tbar).mp vq
      · exact qbh
    have s5 : Subgroup.center Tbar = ⊥ := by
      rcases (inferInstance : (Subgroup.center Tbar).Normal).eq_bot_or_eq_top with vq | qbh
      · exact vq
      · exfalso;apply hT_comm;exact ⟨⟨fun a b => Subgroup.mem_center_iff.mp (qbh ▸ Subgroup.mem_top b) a⟩⟩
    let T : Subgroup H := Tbar.comap π
    have s6 : T ≤ M := fun t ht => hTM ht
    have s7 : (T.subgroupOf M).Normal := by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer s6]
      intro m hm t
      have hm_norm := (Subgroup.normal_subgroupOf_iff_le_normalizer hTM).mp hT_norm hm
      rw [Subgroup.mem_normalizer_iff] at hm_norm
      change t ∈ T ↔ m * t * m⁻¹ ∈ T
      change π t ∈ Tbar ↔ π (m * t * m⁻¹) ∈ Tbar
      rw [map_mul,map_mul,map_inv]
      exact hm_norm (π t)
    have s8 : Z ≤ T := fun z hz => by
      change π z ∈ Tbar
      rw [QuotientGroup.mk'_apply,(QuotientGroup.eq_one_iff z).mpr hz]
      exact Tbar.one_mem
    let Q : Subgroup H := ⁅T,T⁆
    have hQ_le_T : Q ≤ T := Subgroup.commutator_le_self T
    have s9 : (Q.subgroupOf M).Normal := by
      have ta : (Q.subgroupOf T).Characteristic := by
        have : Q.subgroupOf T = _root_.commutator T := by
          apply Subgroup.map_injective T.subtype_injective
          rw [T.map_subtype_commutator,Subgroup.map_subgroupOf_eq_of_le hQ_le_T]
        rw [this]
        exact inferInstance
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer (hQ_le_T.trans s6)]
      intro m hm y
      have hTm := (Subgroup.normal_subgroupOf_iff_le_normalizer s6).mp s7 hm
      have tb : ∀ w ∈ Q,m * w * m⁻¹ ∈ Q := by
        intro w hw
        let φ : MulAut T :=
          { toFun := fun z => ⟨m * z * m⁻¹,(Subgroup.mem_normalizer_iff.mp hTm z.1).mp z.2⟩
            invFun := fun z => ⟨m⁻¹ * z * m,(Subgroup.mem_normalizer_iff.mp hTm _).mpr (by simpa [mul_assoc] using z.2)⟩
            left_inv := fun z => by ext;simp [mul_assoc]
            right_inv := fun z => by ext;simp [mul_assoc]
            map_mul' := fun z₁ z₂ => by ext;simp [mul_assoc] }
        have hw' : φ ⟨w,hQ_le_T hw⟩ ∈ Q.subgroupOf T := by
          have hmap := Subgroup.characteristic_iff_map_eq.mp ta φ
          rw [← hmap]
          exact Subgroup.mem_map_of_mem _ hw
        exact hw'
      constructor
      · intro hy;exact tb y hy
      · intro hy
        have hy' : y = m⁻¹ * (m * y * m⁻¹) * (m⁻¹)⁻¹ := by group
        rw [hy']
        have hTm' := (Subgroup.normal_subgroupOf_iff_le_normalizer s6).mp
          s7 (M.inv_mem hm)
        have tb' : ∀ w ∈ Q,m⁻¹ * w * (m⁻¹)⁻¹ ∈ Q := by
          intro w hw
          let φ : MulAut T :=
            { toFun := fun z => ⟨m⁻¹ * z * (m⁻¹)⁻¹,(Subgroup.mem_normalizer_iff.mp hTm' z.1).mp z.2⟩
              invFun := fun z => ⟨(m⁻¹)⁻¹ * z * m⁻¹,(Subgroup.mem_normalizer_iff.mp hTm' _).mpr (by simpa [mul_assoc] using z.2)⟩
              left_inv := fun z => by ext;simp [mul_assoc]
              right_inv := fun z => by ext;simp [mul_assoc]
              map_mul' := fun z₁ z₂ => by ext;simp [mul_assoc] }
          have hw' : φ ⟨w,hQ_le_T hw⟩ ∈ Q.subgroupOf T := by
            have hmap := Subgroup.characteristic_iff_map_eq.mp ta φ
            rw [← hmap]
            exact Subgroup.mem_map_of_mem _ hw
          exact hw'
        exact tb' _ hy
    have hQ_sn : Q.IsSubnormal :=
      Subgroup.IsSubnormal.step Q M (hQ_le_T.trans s6) hM_norm.isSubnormal s9
    let π_T : T →* Tbar := MonoidHom.codRestrict (π.comp T.subtype) Tbar fun t => t.2
    have hπT_surj : Function.Surjective π_T := by
      rintro ⟨x,hx⟩
      obtain ⟨h,hh⟩ := QuotientGroup.mk'_surjective Z x
      have hhT : h ∈ T := by change π h ∈ Tbar;rwa [hh]
      exact ⟨⟨h,hhT⟩,Subtype.ext hh⟩
    have tc : ∀ t ∈ T,∃ q ∈ Q,∃ z ∈ Z,q * z = t := by
      intro t ht
      have td : (_root_.commutator T).map π_T = _root_.commutator Tbar := by
        rw [_root_.commutator_def,Subgroup.map_commutator,Subgroup.map_top_of_surjective _ hπT_surj,
          ← _root_.commutator_def]
      have te : π_T ⟨t,ht⟩ ∈ (_root_.commutator T).map π_T := by
        rw [td,s4];exact Subgroup.mem_top _
      rw [Subgroup.mem_map] at te
      rcases te with ⟨q,hq,hqt⟩
      have hqQ : (q : H) ∈ Q := by
        have h1 := Subgroup.map_subtype_commutator T
        have h2 : (q : H) ∈ (_root_.commutator T).map T.subtype := Subgroup.mem_map_of_mem _ hq
        rwa [h1] at h2
      have hinv : (q : H)⁻¹ * t ∈ Z := by
        have hqt' : π q = π t := congrArg Subtype.val hqt
        rw [← QuotientGroup.eq_one_iff,← QuotientGroup.mk'_apply,map_mul,map_inv,hqt',inv_mul_cancel]
      exact ⟨q,hqQ,(q : H)⁻¹ * t,hinv,by group⟩
    have tf : Z.subgroupOf T ≤ Subgroup.center T := by
      intro z hz
      rw [Subgroup.mem_center_iff]
      intro t
      have hzM : (⟨z.1,s6 z.2⟩ : M) ∈ Z.subgroupOf M := hz
      have := Subgroup.mem_center_iff.mp (sv hzM) ⟨t.1,s6 t.2⟩
      exact Subtype.ext (congrArg (Subtype.val : M → H) this)
    have tg : _root_.commutator Q = ⊤ := by
      apply Subgroup.map_injective Q.subtype_injective
      rw [Q.map_subtype_commutator,← MonoidHom.range_eq_map,Subgroup.range_subtype]
      apply le_antisymm (Subgroup.commutator_le_self Q)
      change ⁅T,T⁆ ≤ ⁅Q,Q⁆
      rw [Subgroup.commutator_le]
      intro a ha b hb
      rcases tc a ha with ⟨q₁,hq₁,z₁,hz₁,rfl⟩
      rcases tc b hb with ⟨q₂,hq₂,z₂,hz₂,rfl⟩
      have heq : ⁅(⟨q₁ * z₁,ha⟩ : T),(⟨q₂ * z₂,hb⟩ : T)⁆ =
          ⁅(⟨q₁,hQ_le_T hq₁⟩ : T),(⟨q₂,hQ_le_T hq₂⟩ : T)⁆ := by
        have hz₁' : (⟨z₁,s8 hz₁⟩ : T) ∈ Subgroup.center T := tf hz₁
        have hz₂' : (⟨z₂,s8 hz₂⟩ : T) ∈ Subgroup.center T := tf hz₂
        have h1 : Commute (⟨z₁,s8 hz₁⟩ : T) ⟨q₂,hQ_le_T hq₂⟩ :=
          (Subgroup.mem_center_iff.mp hz₁' ⟨q₂,hQ_le_T hq₂⟩).symm
        have h3 : Commute (⟨z₁,s8 hz₁⟩ : T) ⟨z₂,s8 hz₂⟩ :=
          (Subgroup.mem_center_iff.mp hz₁' ⟨z₂,s8 hz₂⟩).symm
        have h2 : Commute (⟨z₂,s8 hz₂⟩ : T) ⟨q₁,hQ_le_T hq₁⟩ :=
          (Subgroup.mem_center_iff.mp hz₂' ⟨q₁,hQ_le_T hq₁⟩).symm
        ext
        have hz₁_q₂ : z₁ * q₂ = q₂ * z₁ := congrArg Subtype.val h1.eq
        have hz₁_z₂ : z₁ * z₂ = z₂ * z₁ := congrArg Subtype.val h3.eq
        have hz₂_q₁ : z₂ * q₁ = q₁ * z₂ := congrArg Subtype.val h2.eq
        simp only [commutatorElement_def,mul_inv_rev,Subgroup.coe_mul,InvMemClass.coe_inv]
        calc q₁ * z₁ * (q₂ * z₂) * (z₁⁻¹ * q₁⁻¹) * (z₂⁻¹ * q₂⁻¹)
            = q₁ * ((z₁ * q₂) * z₂ * z₁⁻¹) * q₁⁻¹ * z₂⁻¹ * q₂⁻¹ := by simp [mul_assoc]
          _ = q₁ * (q₂ * (z₁ * z₂) * z₁⁻¹) * q₁⁻¹ * z₂⁻¹ * q₂⁻¹ := by rw [hz₁_q₂];simp [mul_assoc]
          _ = q₁ * q₂ * (z₂ * q₁⁻¹ * z₂⁻¹) * q₂⁻¹ := by rw [hz₁_z₂];simp [mul_assoc]
          _ = q₁ * q₂ * q₁⁻¹ * q₂⁻¹ := by
              have hz₂_q₁' : z₂ * q₁⁻¹ = q₁⁻¹ * z₂ := by
                calc z₂ * q₁⁻¹ = q₁⁻¹ * (q₁ * z₂) * q₁⁻¹ := by group
                  _ = q₁⁻¹ * (z₂ * q₁) * q₁⁻¹ := by rw [hz₂_q₁]
                  _ = q₁⁻¹ * z₂ := by group
              rw [hz₂_q₁'];simp [mul_assoc]
      have heq' : ⁅q₁ * z₁,q₂ * z₂⁆ = ⁅q₁,q₂⁆ := congrArg Subtype.val heq
      rw [heq']
      exact Subgroup.commutator_mem_commutator hq₁ hq₂
    let ψ : Q →* Tbar := MonoidHom.codRestrict (π.comp Q.subtype) Tbar fun q => hQ_le_T q.2
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨x,hx⟩
      obtain ⟨t,ht⟩ := hπT_surj ⟨x,hx⟩
      rcases tc t.1 t.2 with ⟨q,hq,z,hz,hqz⟩
      refine ⟨⟨q,hq⟩,Subtype.ext ?_⟩
      have ht' : π t.1 = x := congrArg Subtype.val ht
      have hqz' : π q * π z = π t.1 := by rw [← map_mul,hqz]
      have hz1 : π z = 1 := by rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff];exact hz
      rw [hz1,mul_one] at hqz'
      exact hqz'.trans ht'
    have hψ_ker : ψ.ker = Subgroup.center Q := by
      apply le_antisymm
      · intro q hq
        rw [MonoidHom.mem_ker] at hq
        have hqz : (q : H) ∈ Z := by
          have : π q = 1 := congrArg Subtype.val hq
          rwa [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff] at this
        rw [Subgroup.mem_center_iff]
        intro q'
        have hqz' : (⟨q.1,s6 (hQ_le_T q.2)⟩ : M) ∈ Z.subgroupOf M := hqz
        have := Subgroup.mem_center_iff.mp (sv hqz') ⟨q'.1,s6 (hQ_le_T q'.2)⟩
        exact Subtype.ext (congrArg (Subtype.val : M → H) this)
      · intro q hq
        rw [MonoidHom.mem_ker]
        have th : ψ q ∈ Subgroup.center Tbar := by
          rw [Subgroup.mem_center_iff]
          intro y
          obtain ⟨q',rfl⟩ := hψ_surj y
          rw [← map_mul,← map_mul,(Subgroup.mem_center_iff.mp hq q').symm]
        rw [s5,Subgroup.mem_bot] at th
        exact th
    have ti : IsSimpleGroup (Q ⧸ Subgroup.center Q) := by
      have : IsSimpleGroup Tbar := s3
      let e1 : Q ⧸ Subgroup.center Q ≃* Q ⧸ ψ.ker := QuotientGroup.quotientMulEquivOfEq hψ_ker.symm
      let e2 : Q ⧸ ψ.ker ≃* Tbar := QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
      exact MulEquiv.isSimpleGroup (e1.trans e2)
    have tj : ay Q := ⟨tg,ti⟩
    have hQ_le_E : Q ≤ bf H := le_sSup ⟨hQ_sn,tj⟩
    have tk : Q ≤ Z := le_inf (fun q hq => su (s6 (hQ_le_T hq))) (hQ_le_E.trans le_sup_right)
    apply sj
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective Z x
    have htT : t ∈ T := hx
    rcases tc t htT with ⟨q,hq,z,hz,hqz⟩
    have htz : t ∈ Z := by rw [← hqz];exact Z.mul_mem (tk hq) hz
    rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    exact htz
lemma bp {H : Type*} [Group H] [Finite H] {K : Subgroup H}
    (hsn : K.IsSubnormal) (hcent : Subgroup.centralizer (K : Set H) = ⊥) :
    Nat.card H ≤ ((Nat.card K).factorial ^ Nat.card K * Nat.card K) *
      ((Nat.card K).factorial ^ Nat.card K * Nat.card K).factorial := by
  have tl : bb H ≤ ⨆ p ∈ (Nat.card K).primeFactors,Op H p := by
    refine iSup₂_le fun p hp => ?_
    have rv : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨rv⟩
    by_cases qbc : p ∣ Nat.card K
    · exact le_iSup₂ (f := fun q (_ : q ∈ (Nat.card K).primeFactors) => Op H q) p
        (Nat.mem_primeFactors.mpr ⟨rv,qbc,(Nat.card_pos (α := K)).ne'⟩)
    · have q8 : Op H p ⊓ K = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro x hx
        obtain ⟨k,hk⟩ := (a9 p).exists_orderOf_eq_pow ⟨x,hx.1⟩
        have h1 : orderOf x = p ^ k := by simpa [Subgroup.orderOf_coe] using hk
        have h2 : orderOf x ∣ Nat.card K := by
          simpa [Subgroup.orderOf_coe] using orderOf_dvd_natCard (⟨x,hx.2⟩ : K)
        have hk0 : k = 0 := by
          by_contra hne
          exact qbc (dvd_trans (dvd_pow_self p hne) (h1 ▸ h2))
        rw [hk0,pow_zero] at h1
        exact orderOf_eq_one_iff.mp h1
      have tm : K ≤ Subgroup.normalizer (Op H p) := fun k _ =>
        Subgroup.mem_normalizer_iff.mpr fun x =>
          ⟨fun hx => (a8 p).conj_mem x hx k,
           fun hx => by simpa [mul_assoc] using (a8 p).conj_mem _ hx k⁻¹⟩
      rw [an hsn hcent tm q8]
      exact bot_le
  have hsupK_card : Nat.card (↥(⨆ p ∈ (Nat.card K).primeFactors,Op H p)) ≤
      (Nat.card K).factorial ^ (Nat.card K).primeFactors.card := by
    have r5 : ∀ S : Finset ℕ,(∀ p ∈ S,p ∈ (Nat.card K).primeFactors) →
        Nat.card (↥(⨆ p ∈ S,Op H p)) ≤ (Nat.card K).factorial ^ S.card := by
      intro S hS
      classical
      induction S using Finset.induction_on with
      | empty => simp [Subgroup.card_bot]
      | @insert p S hpS ih =>
        rw [Finset.card_insert_of_notMem hpS,pow_succ']
        have tn : (⨆ q ∈ insert p S,Op H q) = Op H p ⊔ (⨆ q ∈ S,Op H q) := by
          apply le_antisymm
          · refine iSup₂_le fun q hq => ?_
            rcases Finset.mem_insert.mp hq with rfl | hqS
            · exact le_sup_left
            · exact (le_iSup₂ (f := fun q (_ : q ∈ S) => Op H q) q hqS).trans le_sup_right
          · refine sup_le (le_iSup₂ (f := fun q (_ : q ∈ insert p S) => Op H q) p
              (Finset.mem_insert_self p S)) (iSup₂_le fun q hq =>
              le_iSup₂ (f := fun q (_ : q ∈ insert p S) => Op H q) q (Finset.mem_insert_of_mem hq))
        rw [tn]
        have := a8 (H := H) p
        have rv : p.Prime := Nat.prime_of_mem_primeFactors (hS p (Finset.mem_insert_self p S))
        have : Fact p.Prime := ⟨rv⟩
        have tp : Nat.card (Op H p) ≤ (Nat.card K).factorial :=
          ax hsn hcent p (a8 p) (a9 p)
        have ih' := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
        exact (a6 (Op H p) (⨆ q ∈ S,Op H q)).trans (Nat.mul_le_mul tp ih')
    exact r5 _ fun _ h => h
  have tq : (Nat.card K).primeFactors.card ≤ Nat.card K := by
    have hsub : (Nat.card K).primeFactors ⊆ Finset.Icc 1 (Nat.card K) := by
      intro p hp
      rw [Finset.mem_Icc]
      exact ⟨(Nat.prime_of_mem_primeFactors hp).pos,
        Nat.le_of_dvd (Nat.card_pos (α := K)) (Nat.dvd_of_mem_primeFactors hp)⟩
    simpa using (Finset.card_le_card hsub).trans (by simp)
  have tr : Nat.card (bb H) ≤ (Nat.card K).factorial ^ Nat.card K :=
    (Subgroup.card_le_of_le tl).trans
      (hsupK_card.trans (Nat.pow_le_pow_right (Nat.factorial_pos _) tq))
  have ts : Nat.card (bf H) ≤ Nat.card K :=
    Subgroup.card_le_of_le (bh hsn hcent)
  have tt : Nat.card (bi H) ≤ (Nat.card K).factorial ^ Nat.card K * Nat.card K := by
    have := bc (H := H)
    exact (a6 (bb H) (bf H)).trans (Nat.mul_le_mul tr ts)
  let φ : H →* MulAut (bi H) :=
    { toFun := fun g =>
        { toFun := fun x => ⟨g * x * g⁻¹,Fstar_normal.conj_mem x.1 x.2 g⟩
          invFun := fun x => ⟨g⁻¹ * x * g,by simpa using Fstar_normal.conj_mem x.1 x.2 g⁻¹⟩
          left_inv := fun x => by ext;simp [mul_assoc]
          right_inv := fun x => by ext;simp [mul_assoc]
          map_mul' := fun x y => by ext;simp [mul_assoc] }
      map_one' := by ext x;simp
      map_mul' := fun g₁ g₂ => by ext x;simp [mul_assoc] }
  have tu : φ.ker ≤ bi H := by
    refine le_trans ?_ (bo (H := H))
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have h1 : g * x * g⁻¹ = x := congrArg Subtype.val (DFunLike.congr_fun hg ⟨x,hx⟩)
    calc x * g = (g * x * g⁻¹) * g := by rw [h1]
      _ = g * x := by group
  have hH_card : Nat.card H ≤ Nat.card (bi H) * (Nat.card (bi H)).factorial := by
    have hmul : Nat.card φ.range * Nat.card φ.ker = Nat.card H := by
      have heq := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
      have tv : Nat.card (H ⧸ φ.ker) = Nat.card φ.range :=
        Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
      rw [← tv,heq]
    have tw : Nat.card φ.ker ≤ Nat.card (bi H) := Subgroup.card_le_of_le tu
    have tx : Nat.card φ.range ≤ (Nat.card (bi H)).factorial :=
      calc Nat.card φ.range ≤ Nat.card (MulAut (bi H)) :=
            Subgroup.card_le_card_group _
        _ ≤ Nat.card (Equiv.Perm (bi H)) :=
            Nat.card_le_card_of_injective (fun ψ : MulAut (bi H) => (ψ : Equiv.Perm (bi H)))
              (fun _ _ h => MulEquiv.toEquiv_injective h)
        _ = (Nat.card (bi H)).factorial := Nat.card_perm
    rw [← hmul,mul_comm]
    exact Nat.mul_le_mul tw tx
  exact hH_card.trans (Nat.mul_le_mul tt (Nat.factorial_le tt))
theorem bq (G : Type) [Group G] [Finite G]
  (hZ : Subgroup.center G = ⊥) :
  ∃ m : ℕ,IterIso G m (m + 1) := by
 let a : ℕ → ℕ := fun n => Nat.card (tower G n).1
 have ty : ∀ n : ℕ,a n ≤ a (n + 1) := by
  intro n
  let := (tower G n).2
  haveI : Finite (tower G n).1 := ac n
  haveI : Finite (tower G (n + 1)).1 := ac (n + 1)
  obtain ⟨_,_,_,hZn⟩ := am G hZ n
  exact Nat.card_le_card_of_injective (MulAut.conj : (tower G n).1 →* MulAut (tower G n).1)
   (af hZn)
 let B := ((Nat.card G).factorial ^ Nat.card G * Nat.card G) *
  ((Nat.card G).factorial ^ Nat.card G * Nat.card G).factorial
 have tz : ∀ n : ℕ,a n ≤ B := by
  intro n
  let := (tower G n).2
  haveI : Finite (tower G n).1 := ac n
  obtain ⟨hinj,hsn,hcent,_⟩ := am G hZ n
  have t0 : Nat.card ((ak G n).range : Subgroup (tower G n).1) = Nat.card G :=
   Nat.card_congr (Equiv.ofBijective (MonoidHom.rangeRestrict (ak G n))
    ⟨fun x y h => hinj (congrArg Subtype.val h),MonoidHom.rangeRestrict_surjective _⟩).symm
  have hb := bp (H := (tower G n).1) hsn hcent
  rwa [t0] at hb
 have hex : ∃ m ≤ B,a m = a (m + 1) := by
  by_contra hstrict
  push Not at hstrict
  have hge : ∀ k ≤ B + 1,a 0 + k ≤ a k := by
   intro k hk
   induction k with
   | zero => simp
   | succ k ih =>
    have hk' : k ≤ B := Nat.le_of_lt_succ hk
    have hlt : a k < a (k + 1) := lt_of_le_of_ne (ty k) (hstrict k hk')
    omega
  have hcontra := hge (B + 1) le_rfl
  have hb := tz (B + 1)
  omega
 obtain ⟨m,_,hm⟩ := hex
 refine ⟨m,?_⟩
 let := (tower G m).2
 have hfin1 : Finite (tower G m).1 := ac m
 have hfin2 : Finite (MulAut (tower G m).1) := ac (m + 1)
 let : Fintype (tower G m).1 := Fintype.ofFinite (tower G m).1
 let : Fintype (MulAut (tower G m).1) := Fintype.ofFinite (MulAut (tower G m).1)
 obtain ⟨_,_,_,hZm⟩ := am G hZ m
 have hinj := af hZm
 have hm' : Nat.card (tower G m).1 = Nat.card (MulAut (tower G m).1) := hm
 have ua : Fintype.card (tower G m).1 = Fintype.card (MulAut (tower G m).1) := by
  simpa [Nat.card_eq_fintype_card] using hm'
 have ub : Function.Bijective (MulAut.conj : (tower G m).1 →* MulAut (tower G m).1) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,ua⟩
 change Nonempty ((tower G m).1 ≃* MulAut (tower G m).1)
 exact ⟨MulEquiv.ofBijective _ ub⟩
end Wielandt
section Steps0To2
lemma bs (n : ℕ) [NeZero n] (ψ : MulAut (Multiplicative (ZMod n))) (x : ZMod n) :
  (ψ (Multiplicative.ofAdd 1)).toAdd * x = (ψ (Multiplicative.ofAdd x)).toAdd := by
 rw [mul_comm,← ZMod.natCast_zmod_val x,← nsmul_eq_mul,← toAdd_pow,← map_pow,← ofAdd_nsmul]
 simp
def bu (n : ℕ) [NeZero n] :
    MulAut (Multiplicative (ZMod n)) ≃* (ZMod n)ˣ where
  toFun φ :=
    let u : ZMod n := (φ (Multiplicative.ofAdd 1)).toAdd
    let v : ZMod n := (φ.symm (Multiplicative.ofAdd 1)).toAdd
    Units.mkOfMulEqOne u v (by
      have h1 := bs n φ v
      change u * v = (φ (Multiplicative.ofAdd (φ.symm (Multiplicative.ofAdd 1)).toAdd)).toAdd at h1
      simpa [u,v] using h1)
  invFun u :=
    { toFun := fun x => Multiplicative.ofAdd ((u : ZMod n) * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x.toAdd)
      left_inv := fun x => by simp [← mul_assoc]
      right_inv := fun x => by simp [← mul_assoc]
      map_mul' := fun x y => by simp [mul_add] }
  left_inv φ := by
    ext x
    change Multiplicative.ofAdd ((φ (Multiplicative.ofAdd 1)).toAdd * x.toAdd) = φ x
    rw [bs]
    simp
  right_inv u := by
    ext
    simp
  map_mul' φ ψ := by
    ext
    change (φ (ψ (Multiplicative.ofAdd 1))).toAdd =
      (φ (Multiplicative.ofAdd 1)).toAdd * (ψ (Multiplicative.ofAdd 1)).toAdd
    rw [bs]
    rfl
private def bv : (ZMod 41)ˣ := Units.mkOfMulEqOne 6 7 (by decide)
lemma bw : bv ^ 40 = 1 := by
 ext;change ((6 : ZMod 41) ^ 40) = 1;decide
noncomputable def e1 : MulAut (Multiplicative (ZMod 41)) ≃* Multiplicative (ZMod 40) := by
  refine (bu 41).trans ?_
  let φ : Multiplicative (ZMod 40) →* (ZMod 41)ˣ :=
    { toFun := fun k => bv ^ k.toAdd.val
      map_one' := by simp
      map_mul' := fun x y => by
        change bv ^ (x.toAdd + y.toAdd).val = bv ^ x.toAdd.val * bv ^ y.toAdd.val
        rw [← pow_add,ZMod.val_add]
        have hmod := Nat.div_add_mod (x.toAdd.val + y.toAdd.val) 40
        conv_rhs => rw [← hmod,pow_add,pow_mul,bw,one_pow,one_mul] }
  refine (MulEquiv.ofBijective φ ?_).symm
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by decide⟩
  rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
  intro k hk
  rw [MonoidHom.mem_ker] at hk
  have hk' : (6 : ZMod 41) ^ k.toAdd.val = 1 := congrArg Units.val hk
  have h0 : ∀ a : Fin 40,(6 : ZMod 41) ^ a.val = 1 → a.val = 0 := by decide
  have hv : k.toAdd.val = 0 := h0 ⟨k.toAdd.val,k.toAdd.val_lt⟩ hk'
  have hk0 : k.toAdd = 0 := by rw [← ZMod.natCast_zmod_val k.toAdd,hv,Nat.cast_zero]
  exact Multiplicative.toAdd.injective hk0
private def bx : (ZMod 40)ˣ := Units.mkOfMulEqOne 3 27 (by decide)
private def bz : (ZMod 40)ˣ := Units.mkOfMulEqOne 39 39 (by decide)
private def b3 : (ZMod 40)ˣ := Units.mkOfMulEqOne 11 11 (by decide)
noncomputable def e2 : MulAut (Multiplicative (ZMod 40)) ≃* Multiplicative (ZMod 4 × ZMod 2 × ZMod 2) := by
  refine (bu 40).trans ?_
  have h3 : bx ^ 4 = 1 := by ext;change (3 : ZMod 40) ^ 4 = 1;decide
  have h39 : bz ^ 2 = 1 := by ext;change (39 : ZMod 40) ^ 2 = 1;decide
  have h11 : b3 ^ 2 = 1 := by ext;change (11 : ZMod 40) ^ 2 = 1;decide
  let φ : Multiplicative (ZMod 4 × ZMod 2 × ZMod 2) →* (ZMod 40)ˣ :=
    { toFun := fun x =>
        bx ^ x.toAdd.1.val * bz ^ x.toAdd.2.1.val * b3 ^ x.toAdd.2.2.val
      map_one' := by
        change bx ^ (0 : ZMod 4).val * bz ^ (0 : ZMod 2).val * b3 ^ (0 : ZMod 2).val = 1
        simp
      map_mul' := fun x y => by
        rcases x with ⟨a1,b1,c1⟩
        rcases y with ⟨a2,b2,c2⟩
        change bx ^ (a1 + a2).val * bz ^ (b1 + b2).val * b3 ^ (c1 + c2).val =
          (bx ^ a1.val * bz ^ b1.val * b3 ^ c1.val) *
            (bx ^ a2.val * bz ^ b2.val * b3 ^ c2.val)
        have ha : bx ^ (a1 + a2).val = bx ^ a1.val * bx ^ a2.val := by
          rw [← pow_add,ZMod.val_add]
          have hm := Nat.div_add_mod (a1.val + a2.val) 4
          conv_rhs => rw [← hm,pow_add,pow_mul,h3,one_pow,one_mul]
        have hb : bz ^ (b1 + b2).val = bz ^ b1.val * bz ^ b2.val := by
          rw [← pow_add,ZMod.val_add]
          have hm := Nat.div_add_mod (b1.val + b2.val) 2
          conv_rhs => rw [← hm,pow_add,pow_mul,h39,one_pow,one_mul]
        have hc : b3 ^ (c1 + c2).val = b3 ^ c1.val * b3 ^ c2.val := by
          rw [← pow_add,ZMod.val_add]
          have hm := Nat.div_add_mod (c1.val + c2.val) 2
          conv_rhs => rw [← hm,pow_add,pow_mul,h11,one_pow,one_mul]
        rw [ha,hb,hc]
        ac_rfl }
  refine (MulEquiv.ofBijective φ ?_).symm
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by decide⟩
  rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  rcases x with ⟨a,b,c⟩
  have hx' : (3 : ZMod 40) ^ a.val * (39 : ZMod 40) ^ b.val * (11 : ZMod 40) ^ c.val = 1 :=
    congrArg Units.val hx
  have h0 : ∀ (p : Fin 4) (q : Fin 2) (r : Fin 2),
      (3 : ZMod 40) ^ p.val * (39 : ZMod 40) ^ q.val * (11 : ZMod 40) ^ r.val = 1 →
        p.val = 0 ∧ q.val = 0 ∧ r.val = 0 := by decide
  obtain ⟨ha0,hb0,hc0⟩ := h0 ⟨a.val,a.val_lt⟩ ⟨b.val,b.val_lt⟩ ⟨c.val,c.val_lt⟩ hx'
  have ha0' : a.val = 0 := ha0
  have hb0' : b.val = 0 := hb0
  have hc0' : c.val = 0 := hc0
  have ha' : a = 0 := by rw [← ZMod.natCast_zmod_val a,ha0',Nat.cast_zero]
  have hb' : b = 0 := by rw [← ZMod.natCast_zmod_val b,hb0',Nat.cast_zero]
  have hc' : c = 0 := by rw [← ZMod.natCast_zmod_val c,hc0',Nat.cast_zero]
  subst ha' hb' hc'
  rfl
end Steps0To2
section Step3
abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 2)
abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 2)
@[simp]
lemma b4 (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
@[simp]
lemma b5 (x : ZMod 2) : -x = x := by fin_cases x <;> rfl
@[simp]
lemma b6 (x : ZMod 2) : x * 2 = 0 := by fin_cases x <;> rfl
@[simp]
lemma b7 (x : ZMod 2) : 2 * x = 0 := by fin_cases x <;> rfl
lemma b8 (M : SL2) :
  M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0 = 1 := by
 have h := M.2
 rw [Matrix.det_fin_two] at h
 simpa [sub_eq_add_neg] using h
@[simp]
lemma b9 (M : SL2) :
    M⁻¹.1 = !![M.1 1 1,M.1 0 1;M.1 1 0,M.1 0 0] := by
  have hdet := b8 M
  let N : SL2 := ⟨!![M.1 1 1,M.1 0 1;M.1 1 0,M.1 0 0],by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
      Matrix.cons_val_fin_one,sub_eq_add_neg,b5]
    calc M.1 1 1 * M.1 0 0 + M.1 0 1 * M.1 1 0
        = M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0 := by ring
      _ = 1 := hdet⟩
  have uc : M.1 * N.1 = 1 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,N,Matrix.of_apply,
        Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_fin_one]
    · exact hdet
    · calc M.1 0 0 * M.1 0 1 + M.1 0 1 * M.1 0 0 = 2 * (M.1 0 0 * M.1 0 1) := by ring
        _ = 0 := b7 _
    · calc M.1 1 0 * M.1 1 1 + M.1 1 1 * M.1 1 0 = 2 * (M.1 1 0 * M.1 1 1) := by ring
        _ = 0 := b7 _
    · calc M.1 1 0 * M.1 0 1 + M.1 1 1 * M.1 0 0
          = M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0 := by ring
        _ = 1 := hdet
  have hmul : M * N = 1 := Subtype.ext uc
  have hinv : M⁻¹ = N := inv_eq_of_mul_eq_one_right hmul
  rw [hinv]
def b2 (X Y : M2) : ZMod 2 := X 1 1 * Y 0 0 + X 0 1 * Y 1 0
lemma ca (X₁ X₂ Y : M2) : b2 (X₁ + X₂) Y = b2 X₁ Y + b2 X₂ Y := by
 simp only [b2,Matrix.add_apply];ring
lemma cb (X Y₁ Y₂ : M2) : b2 X (Y₁ + Y₂) = b2 X Y₁ + b2 X Y₂ := by
 simp only [b2,Matrix.add_apply];ring
lemma cc (X : M2) : b2 X X = X.det := by
 rw [Matrix.det_fin_two,b2]
 simp only [sub_eq_add_neg,b5]
 ring
lemma cd (M : SL2) (X Y : M2) : b2 (M.1 * X) (M.1 * Y) = b2 X Y := by
 have hdet := b8 M
 simp only [b2,Matrix.mul_apply,Fin.sum_univ_two]
 have h1 : (M.1 1 0 * X 0 1 + M.1 1 1 * X 1 1) * (M.1 0 0 * Y 0 0 + M.1 0 1 * Y 1 0) +
   (M.1 0 0 * X 0 1 + M.1 0 1 * X 1 1) * (M.1 1 0 * Y 0 0 + M.1 1 1 * Y 1 0) =
   (M.1 0 0 * M.1 1 1 + M.1 0 1 * M.1 1 0) * (X 1 1 * Y 0 0 + X 0 1 * Y 1 0) +
   2 * (M.1 0 0 * M.1 1 0 * (X 0 1 * Y 0 0) + M.1 0 1 * M.1 1 1 * (X 1 1 * Y 1 0)) := by ring
 rw [h1,hdet,b7]
 ring
structure G3 where
 eps : ZMod 2
 mat : M2
 lin : SL2
 deriving DecidableEq,Fintype
theorem G3.ext {x y : G3} (h1 : x.eps = y.eps) (h2 : x.mat = y.mat) (h3 : x.lin = y.lin) : x = y := by
 cases x;cases y;cases h1;cases h2;cases h3;rfl
private def ce (g₁ g₂ : G3) : G3 :=
 ⟨g₁.eps + g₂.eps + b2 g₁.mat (g₁.lin.1 * g₂.mat),
  g₁.mat + g₁.lin.1 * g₂.mat,g₁.lin * g₂.lin⟩
private def cf : G3 := ⟨0,0,1⟩
private def cg (g : G3) : G3 :=
 ⟨g.eps + b2 g.mat g.mat,g.lin⁻¹.1 * g.mat,g.lin⁻¹⟩
instance : Group G3 where
  mul := ce
  one := cf
  inv := cg
  mul_assoc a b c := by
    change ce (ce a b) c = ce a (ce b c)
    apply G3.ext
    · dsimp only [ce]
      have hmul : (a.lin * b.lin).1 = a.lin.1 * b.lin.1 := rfl
      rw [hmul,Matrix.mul_add,Matrix.mul_assoc,ca,cb,cd]
      ring
    · dsimp only [ce]
      have hmul : (a.lin * b.lin).1 = a.lin.1 * b.lin.1 := rfl
      rw [hmul,Matrix.mul_add,Matrix.mul_assoc,add_assoc]
    · dsimp only [ce]
      exact mul_assoc a.lin b.lin c.lin
  one_mul a := by
    change ce cf a = a
    apply G3.ext <;> simp [ce,cf,b2]
  mul_one a := by
    change ce a cf = a
    apply G3.ext <;> simp [ce,cf,b2]
  inv_mul_cancel a := by
    change ce (cg a) a = cf
    apply G3.ext
    · dsimp only [ce,cg,cf]
      rw [cd]
      calc a.eps + b2 a.mat a.mat + a.eps + b2 a.mat a.mat
          = 2 * (a.eps + b2 a.mat a.mat) := by ring
        _ = 0 := b7 _
    · dsimp only [ce,cg,cf]
      apply Matrix.ext;intro i j
      simp only [Matrix.add_apply,Matrix.zero_apply]
      calc (a.lin⁻¹.1 * a.mat) i j + (a.lin⁻¹.1 * a.mat) i j
          = 2 * (a.lin⁻¹.1 * a.mat) i j := by ring
        _ = 0 := b7 _
    · dsimp only [ce,cg,cf]
      exact inv_mul_cancel a.lin
private lemma ch (g₁ g₂ : G3) :
  g₁ * g₂ = ⟨g₁.eps + g₂.eps + b2 g₁.mat (g₁.lin.1 * g₂.mat),
   g₁.mat + g₁.lin.1 * g₂.mat,g₁.lin * g₂.lin⟩ := rfl
private lemma ci : (1 : G3) = ⟨0,0,1⟩ := rfl
private def cj (g : G3) (pt : ZMod 4 × ZMod 2 × ZMod 2) : ZMod 4 × ZMod 2 × ZMod 2 :=
 let (x,y0,y1) := pt
 let my0 := g.lin.1 0 0 * y0 + g.lin.1 0 1 * y1
 let my1 := g.lin.1 1 0 * y0 + g.lin.1 1 1 * y1
 let dot := g.mat 1 1 * my0 + g.mat 0 1 * my1
 ((1 + 2 * g.eps.val) * x + 2 * dot.val,
  (x.val : ZMod 2) * g.mat 0 0 + my0,
  (x.val : ZMod 2) * g.mat 1 0 + my1)
private lemma ck (a b : ZMod 2) :
  (2 : ZMod 4) * ((a + b).val : ZMod 4) = (2 : ZMod 4) * (a.val : ZMod 4) + (2 : ZMod 4) * (b.val : ZMod 4) := by
 fin_cases a <;> fin_cases b <;> rfl
private lemma cm (x y : ZMod 4) :
  (((x + y).val : ZMod 2)) = (x.val : ZMod 2) + (y.val : ZMod 2) := by
 fin_cases x <;> fin_cases y <;> rfl
private lemma cn (a : ZMod 2) : (((2 * (a.val : ZMod 4)).val : ZMod 2)) = 0 := by
 fin_cases a <;> rfl
private lemma co (e : ZMod 2) (x : ZMod 4) :
  ((((1 + 2 * (e.val : ZMod 4)) * x).val : ZMod 2)) = (x.val : ZMod 2) := by
 fin_cases e <;> fin_cases x <;> rfl
private lemma cp (g : G3) (p₁ p₂ : ZMod 4 × ZMod 2 × ZMod 2) :
    cj g (p₁ + p₂) = cj g p₁ + cj g p₂ := by
  rcases p₁ with ⟨x1,y10,y11⟩
  rcases p₂ with ⟨x2,y20,y21⟩
  change cj g (x1 + x2,y10 + y20,y11 + y21) =
    ((cj g (x1,y10,y11)).1 + (cj g (x2,y20,y21)).1,
     (cj g (x1,y10,y11)).2.1 + (cj g (x2,y20,y21)).2.1,
     (cj g (x1,y10,y11)).2.2 + (cj g (x2,y20,y21)).2.2)
  dsimp only [cj]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · have ud : g.mat 1 1 * (g.lin.1 0 0 * (y10 + y20) + g.lin.1 0 1 * (y11 + y21)) +
        g.mat 0 1 * (g.lin.1 1 0 * (y10 + y20) + g.lin.1 1 1 * (y11 + y21)) =
        (g.mat 1 1 * (g.lin.1 0 0 * y10 + g.lin.1 0 1 * y11) +
          g.mat 0 1 * (g.lin.1 1 0 * y10 + g.lin.1 1 1 * y11)) +
        (g.mat 1 1 * (g.lin.1 0 0 * y20 + g.lin.1 0 1 * y21) +
          g.mat 0 1 * (g.lin.1 1 0 * y20 + g.lin.1 1 1 * y21)) := by ring
    rw [ud,ck]
    ring
  · rw [cm];ring
  · rw [cm];ring
private lemma cq (p : ZMod 4 × ZMod 2 × ZMod 2) :
  cj 1 p = p := by
 rcases p with ⟨x,y0,y1⟩
 simp [cj,ci]
private lemma cs (g₁ g₂ : G3) (p : ZMod 4 × ZMod 2 × ZMod 2) :
    cj (g₁ * g₂) p = cj g₁ (cj g₂ p) := by
  rcases p with ⟨x,y0,y1⟩
  rcases g₁ with ⟨e1,X1,M1⟩
  rcases g₂ with ⟨e2,X2,M2_⟩
  rw [ch]
  dsimp only [cj]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · have ue : (1 + 2 * (e1.val : ZMod 4)) * ((1 + 2 * (e2.val : ZMod 4)) * x) =
        (1 + 2 * ((e1 + e2).val : ZMod 4)) * x := by
      fin_cases e1 <;> fin_cases e2 <;> fin_cases x <;> rfl
    have h2 : ∀ e a : ZMod 2,
        (1 + 2 * (e.val : ZMod 4)) * (2 * (a.val : ZMod 4)) = 2 * (a.val : ZMod 4) := by
      intro e a;fin_cases e <;> fin_cases a <;> rfl
    have uf : b2 X1 (M1.1 * X2) * (x.val : ZMod 2) +
        ((X1 + M1.1 * X2) 1 1 * ((M1 * M2_).1 0 0 * y0 + (M1 * M2_).1 0 1 * y1) +
         (X1 + M1.1 * X2) 0 1 * ((M1 * M2_).1 1 0 * y0 + (M1 * M2_).1 1 1 * y1)) =
        (X2 1 1 * (M2_.1 0 0 * y0 + M2_.1 0 1 * y1) + X2 0 1 * (M2_.1 1 0 * y0 + M2_.1 1 1 * y1)) +
        (X1 1 1 * (M1.1 0 0 * ((x.val : ZMod 2) * X2 0 0 + (M2_.1 0 0 * y0 + M2_.1 0 1 * y1)) +
          M1.1 0 1 * ((x.val : ZMod 2) * X2 1 0 + (M2_.1 1 0 * y0 + M2_.1 1 1 * y1))) +
        X1 0 1 * (M1.1 1 0 * ((x.val : ZMod 2) * X2 0 0 + (M2_.1 0 0 * y0 + M2_.1 0 1 * y1)) +
          M1.1 1 1 * ((x.val : ZMod 2) * X2 1 0 + (M2_.1 1 0 * y0 + M2_.1 1 1 * y1)))) := by
      let u0 : ZMod 2 := M2_.1 0 0 * y0 + M2_.1 0 1 * y1
      let u1 : ZMod 2 := M2_.1 1 0 * y0 + M2_.1 1 1 * y1
      let Y : M2 := !![u0,0;u1,0]
      have ug : ∀ i j,(M1 * M2_).1 i j = M1.1 i 0 * M2_.1 0 j + M1.1 i 1 * M2_.1 1 j := by
        intro i j
        have hc : (M1 * M2_).1 = M1.1 * M2_.1 := rfl
        rw [hc,Matrix.mul_apply,Fin.sum_univ_two]
      have hY0 : (M1.1 * Y) 0 0 = (M1 * M2_).1 0 0 * y0 + (M1 * M2_).1 0 1 * y1 := by
        rw [Matrix.mul_apply,Fin.sum_univ_two,ug 0 0,ug 0 1]
        have uh : Y 0 0 = u0 := rfl
        have ui : Y 1 0 = u1 := rfl
        rw [uh,ui]
        dsimp only [u0,u1];ring
      have hY1 : (M1.1 * Y) 1 0 = (M1 * M2_).1 1 0 * y0 + (M1 * M2_).1 1 1 * y1 := by
        rw [Matrix.mul_apply,Fin.sum_univ_two,ug 1 0,ug 1 1]
        have uh : Y 0 0 = u0 := rfl
        have ui : Y 1 0 = u1 := rfl
        rw [uh,ui]
        dsimp only [u0,u1];ring
      have uj : (M1.1 * X2) 1 1 * ((M1 * M2_).1 0 0 * y0 + (M1 * M2_).1 0 1 * y1) +
          (M1.1 * X2) 0 1 * ((M1 * M2_).1 1 0 * y0 + (M1 * M2_).1 1 1 * y1) =
          X2 1 1 * u0 + X2 0 1 * u1 := by
        rw [← hY0,← hY1]
        exact cd M1 X2 Y
      have uk : X1 1 1 * ((M1 * M2_).1 0 0 * y0 + (M1 * M2_).1 0 1 * y1) +
          X1 0 1 * ((M1 * M2_).1 1 0 * y0 + (M1 * M2_).1 1 1 * y1) =
          X1 1 1 * (M1.1 0 0 * u0 + M1.1 0 1 * u1) +
          X1 0 1 * (M1.1 1 0 * u0 + M1.1 1 1 * u1) := by
        rw [ug 0 0,ug 0 1,ug 1 0,ug 1 1]
        dsimp only [u0,u1];ring
      rw [Matrix.add_apply,Matrix.add_apply,add_mul,add_mul]
      calc b2 X1 (M1.1 * X2) * (x.val : ZMod 2) +
            ((X1 1 1 * ((M1 * M2_).1 0 0 * y0 + (M1 * M2_).1 0 1 * y1) +
              (M1.1 * X2) 1 1 * ((M1 * M2_).1 0 0 * y0 + (M1 * M2_).1 0 1 * y1)) +
             (X1 0 1 * ((M1 * M2_).1 1 0 * y0 + (M1 * M2_).1 1 1 * y1) +
              (M1.1 * X2) 0 1 * ((M1 * M2_).1 1 0 * y0 + (M1 * M2_).1 1 1 * y1)))
          = b2 X1 (M1.1 * X2) * (x.val : ZMod 2) +
              (X1 1 1 * ((M1 * M2_).1 0 0 * y0 + (M1 * M2_).1 0 1 * y1) +
               X1 0 1 * ((M1 * M2_).1 1 0 * y0 + (M1 * M2_).1 1 1 * y1)) +
              ((M1.1 * X2) 1 1 * ((M1 * M2_).1 0 0 * y0 + (M1 * M2_).1 0 1 * y1) +
               (M1.1 * X2) 0 1 * ((M1 * M2_).1 1 0 * y0 + (M1 * M2_).1 1 1 * y1)) := by ring
        _ = b2 X1 (M1.1 * X2) * (x.val : ZMod 2) +
              (X1 1 1 * (M1.1 0 0 * u0 + M1.1 0 1 * u1) +
               X1 0 1 * (M1.1 1 0 * u0 + M1.1 1 1 * u1)) +
              (X2 1 1 * u0 + X2 0 1 * u1) := by rw [uk,uj]
        _ = _ := by
          simp only [b2,Matrix.mul_apply,Fin.sum_univ_two,u0,u1]
          ring
    have ul : (2 : ZMod 4) * ((b2 X1 (M1.1 * X2) * ((x.val : ZMod 2))).val : ZMod 4) =
        (2 : ZMod 4) * ((e1 + e2 + b2 X1 (M1.1 * X2)).val : ZMod 4) * x -
          (2 : ZMod 4) * ((e1 + e2).val : ZMod 4) * x := by
      have h1 : ∀ a b : ZMod 2,
          (2 : ZMod 4) * ((a + b).val : ZMod 4) * x =
            (2 : ZMod 4) * (a.val : ZMod 4) * x + (2 : ZMod 4) * (b.val : ZMod 4) * x := by
        intro a b;fin_cases a <;> fin_cases b <;> fin_cases x <;> rfl
      rw [h1 (e1 + e2) (b2 X1 (M1.1 * X2)),add_sub_cancel_left]
      have h2' : ∀ a : ZMod 2,
          (2 : ZMod 4) * ((a * (x.val : ZMod 2)).val : ZMod 4) = (2 : ZMod 4) * (a.val : ZMod 4) * x := by
        intro a;fin_cases a <;> fin_cases x <;> rfl
      exact h2' _
    have h_mul := congrArg (fun z : ZMod 2 => (2 : ZMod 4) * (z.val : ZMod 4)) uf
    rw [ck,ul] at h_mul
    conv_rhs at h_mul => rw [ck]
    rw [mul_add (1 + 2 * (e1.val : ZMod 4)),ue,h2 e1]
    have um : (1 + 2 * ((e1 + e2).val : ZMod 4)) * x =
        x + (2 : ZMod 4) * ((e1 + e2).val : ZMod 4) * x := by ring
    have un : (1 + 2 * ((e1 + e2 + b2 X1 (M1.1 * X2)).val : ZMod 4)) * x =
        x + (2 : ZMod 4) * ((e1 + e2 + b2 X1 (M1.1 * X2)).val : ZMod 4) * x := by ring
    rw [um,un]
    linear_combination h_mul
  · rw [cm,cn,co,add_zero]
    have ug : ∀ i j,(M1 * M2_).1 i j = M1.1 i 0 * M2_.1 0 j + M1.1 i 1 * M2_.1 1 j := by
      intro i j;have hc : (M1 * M2_).1 = M1.1 * M2_.1 := rfl;rw [hc,Matrix.mul_apply,Fin.sum_univ_two]
    rw [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,ug 0 0,ug 0 1]
    ring
  · rw [cm,cn,co,add_zero]
    have ug : ∀ i j,(M1 * M2_).1 i j = M1.1 i 0 * M2_.1 0 j + M1.1 i 1 * M2_.1 1 j := by
      intro i j;have hc : (M1 * M2_).1 = M1.1 * M2_.1 := rfl;rw [hc,Matrix.mul_apply,Fin.sum_univ_two]
    rw [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,ug 1 0,ug 1 1]
    ring
def cu : G3 →* MulAut (Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)) where
  toFun g :=
    { toFun := fun x => Multiplicative.ofAdd (cj g x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (cj g⁻¹ x.toAdd)
      left_inv := fun x => by
        change Multiplicative.ofAdd (cj g⁻¹ (cj g x.toAdd)) = x
        rw [← cs,inv_mul_cancel,cq]
        rfl
      right_inv := fun x => by
        change Multiplicative.ofAdd (cj g (cj g⁻¹ x.toAdd)) = x
        rw [← cs,mul_inv_cancel,cq]
        rfl
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (cj g (x.toAdd + y.toAdd)) =
          Multiplicative.ofAdd (cj g x.toAdd) * Multiplicative.ofAdd (cj g y.toAdd)
        rw [cp]
        rfl }
  map_one' := by
    apply MulEquiv.ext;intro x
    change Multiplicative.ofAdd (cj 1 x.toAdd) = x
    rw [cq]
    rfl
  map_mul' g₁ g₂ := by
    apply MulEquiv.ext;intro x
    change Multiplicative.ofAdd (cj (g₁ * g₂) x.toAdd) =
      Multiplicative.ofAdd (cj g₁ (cj g₂ x.toAdd))
    rw [cs]
private lemma cv (e : ZMod 2) (h : (1 + 2 * (e.val : ZMod 4) : ZMod 4) = 1) :
  e = 0 := by
 fin_cases e
 ·
  rfl
 ·
  exact absurd h (by decide)
private lemma cw (v : ZMod 2) (h : (2 : ZMod 4) * (v.val : ZMod 4) = 0) :
  v = 0 := by
 fin_cases v
 ·
  rfl
 ·
  exact absurd h (by decide)
private lemma cx : Function.Injective cu := by
 rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
 intro g hg
 rw [MonoidHom.mem_ker] at hg
 have uo : cj g (1,0,0) = (1,0,0) :=
  congrArg (fun f : MulAut (Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)) =>
   (f (Multiplicative.ofAdd (1,0,0))).toAdd) hg
 have up : cj g (0,1,0) = (0,1,0) :=
  congrArg (fun f : MulAut (Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)) =>
   (f (Multiplicative.ofAdd (0,1,0))).toAdd) hg
 have uq : cj g (0,0,1) = (0,0,1) :=
  congrArg (fun f : MulAut (Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)) =>
   (f (Multiplicative.ofAdd (0,0,1))).toAdd) hg
 dsimp only [cj] at uo up uq
 have ur : g.eps = 0 := by
  have hx := congrArg Prod.fst uo
  dsimp only at hx
  simp only [mul_zero,add_zero,mul_one,ZMod.val_zero,Nat.cast_zero] at hx
  exact cv g.eps hx
 have h_M : g.lin = 1 := by
  apply Subtype.ext
  apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;>
   simp only [Matrix.SpecialLinearGroup.coe_one,Matrix.one_apply]
  ·
   exact by simpa using congrArg (fun p => p.2.1) up
  ·
   exact by simpa using congrArg (fun p => p.2.1) uq
  ·
   exact by simpa using congrArg (fun p => p.2.2) up
  ·
   exact by simpa using congrArg (fun p => p.2.2) uq
 have h_X : g.mat = 0 := by
  have hu0 : g.mat 0 0 = 0 := by simpa using congrArg (fun p => p.2.1) uo
  have hu1 : g.mat 1 0 = 0 := by simpa using congrArg (fun p => p.2.2) uo
  have hv1 : g.mat 1 1 = 0 := by
   have hx := congrArg Prod.fst up
   dsimp only at hx
   rw [h_M] at hx
   simp [Matrix.one_apply] at hx
   exact cw (g.mat 1 1) hx
  have hv0 : g.mat 0 1 = 0 := by
   have hx := congrArg Prod.fst uq
   dsimp only at hx
   rw [h_M] at hx
   simp [Matrix.one_apply] at hx
   exact cw (g.mat 0 1) hx
  apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> assumption
 apply G3.ext
 ·
  exact ur
 ·
  exact h_X
 ·
  exact h_M
private lemma cy (z : ZMod 4) (h : (2 : ℕ) • z = 0) :
  z = 0 ∨ z = 2 := by
 revert z h;decide
private lemma cz (z : ZMod 4) (h : ¬ (z = 1 ∨ z = 3)) :
  z = 0 ∨ z = 2 := by
 revert z h;decide
private lemma c4 (a b c d : ZMod 2) (h : a * d - b * c ≠ 1) :
  ∃ x y : ZMod 2,(x ≠ 0 ∨ y ≠ 0) ∧ x * a + y * b = 0 ∧ x * c + y * d = 0 := by
 revert a b c d h;decide
private lemma c5 (a b x y : ZMod 2) (h : a * x + b * y = 0) :
  a.val • x + b.val • y = 0 := by
 revert a b x y h;decide
private lemma c6 : Function.Surjective cu := by
  intro φ
  let p100 := (φ (Multiplicative.ofAdd (1,0,0))).toAdd
  let p010 := (φ (Multiplicative.ofAdd (0,1,0))).toAdd
  let p001 := (φ (Multiplicative.ofAdd (0,0,1))).toAdd
  have us : (2 : ℕ) • p010 = 0 := by
    have h2 : (Multiplicative.ofAdd (0,1,0) : Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)) ^ 2 = 1 := by decide
    have hmap := congrArg Multiplicative.toAdd (map_pow φ (Multiplicative.ofAdd (0,1,0)) 2)
    rw [h2,map_one] at hmap
    simpa [p010] using hmap.symm
  have ut : (2 : ℕ) • p001 = 0 := by
    have h2 : (Multiplicative.ofAdd (0,0,1) : Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)) ^ 2 = 1 := by decide
    have hmap := congrArg Multiplicative.toAdd (map_pow φ (Multiplicative.ofAdd (0,0,1)) 2)
    rw [h2,map_one] at hmap
    simpa [p001] using hmap.symm
  have uu : p010.1 = 0 ∨ p010.1 = 2 :=
    cy p010.1 (congrArg Prod.fst us)
  have uv : p001.1 = 0 ∨ p001.1 = 2 :=
    cy p001.1 (congrArg Prod.fst ut)
  have uw : p100.1 = 1 ∨ p100.1 = 3 := by
    by_contra h
    have hz : p100.1 = 0 ∨ p100.1 = 2 := cz p100.1 h
    have h2 : (2 : ℕ) • p100 = 0 := by
      apply Prod.ext
      · change (2 : ℕ) • p100.1 = 0
        rcases hz with h0 | h2
        · simp [h0]
        · simp [h2];decide
      · apply Prod.ext
        · change (2 : ℕ) • p100.2.1 = 0;generalize p100.2.1 = z;fin_cases z <;> rfl
        · change (2 : ℕ) • p100.2.2 = 0;generalize p100.2.2 = z;fin_cases z <;> rfl
    have h2' : φ (Multiplicative.ofAdd (1,0,0) ^ 2) = 1 := by
      apply Multiplicative.toAdd.injective
      simpa [p100] using h2
    have h1 : (Multiplicative.ofAdd (1,0,0) : Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)) ^ 2 = 1 :=
      φ.injective (by simpa using h2')
    have uz : ((2 : ZMod 4),(0 : ZMod 2),(0 : ZMod 2)) = (0,0,0) :=
      congrArg Multiplicative.toAdd h1
    have h20 : (2 : ZMod 4) = 0 := congrArg Prod.fst uz
    exact absurd h20 (by decide)
  let e : ZMod 2 := if p100.1 = 1 then 0 else 1
  let Mmat : M2 := !![p010.2.1,p001.2.1;p010.2.2,p001.2.2]
  have u3 : Mmat.det = 1 := by
    by_contra hdet
    rw [Matrix.det_fin_two] at hdet
    simp only [Mmat,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
      Matrix.cons_val_one] at hdet
    rcases c4 p010.2.1 p001.2.1 p010.2.2 p001.2.2 hdet with ⟨a,b,hab,qaz,hcol1⟩
    have him : (φ (Multiplicative.ofAdd ((0 : ZMod 4),a,b))).toAdd.2 = (0,0) := by
      have u4 : (Multiplicative.ofAdd ((0 : ZMod 4),a,b)) =
          Multiplicative.ofAdd (0,1,0) ^ a.val * Multiplicative.ofAdd (0,0,1) ^ b.val := by
        fin_cases a <;> fin_cases b <;> rfl
      rw [u4,map_mul,map_pow,map_pow]
      change (a.val • p010 + b.val • p001).2 = (0,0)
      apply Prod.ext
      · exact c5 a b p010.2.1 p001.2.1 qaz
      · exact c5 a b p010.2.2 p001.2.2 hcol1
    have u5 : (φ (Multiplicative.ofAdd ((0 : ZMod 4),a,b))).toAdd = (0,0,0) ∨
        (φ (Multiplicative.ofAdd ((0 : ZMod 4),a,b))).toAdd = (2,0,0) := by
      have h2 : (2 : ℕ) • (φ (Multiplicative.ofAdd ((0 : ZMod 4),a,b))).toAdd = 0 := by
        have hsq : (Multiplicative.ofAdd ((0 : ZMod 4),a,b)) ^ 2 = 1 := by
          fin_cases a <;> fin_cases b <;> rfl
        have hmap := congrArg Multiplicative.toAdd (map_pow φ (Multiplicative.ofAdd ((0 : ZMod 4),a,b)) 2)
        rw [hsq,map_one] at hmap
        simpa using hmap.symm
      have hfst := cy (φ (Multiplicative.ofAdd ((0 : ZMod 4),a,b))).toAdd.1
        (congrArg Prod.fst h2)
      rcases hfst with hf0 | hf2
      · left;exact Prod.ext hf0 him
      · right;exact Prod.ext hf2 him
    have h200 : (φ (Multiplicative.ofAdd ((2 : ZMod 4),(0 : ZMod 2),(0 : ZMod 2)))).toAdd = (2,0,0) := by
      have heq : (Multiplicative.ofAdd ((2 : ZMod 4),(0 : ZMod 2),(0 : ZMod 2))) =
          Multiplicative.ofAdd (1,0,0) ^ 2 := rfl
      rw [heq,map_pow]
      change (2 : ℕ) • p100 = (2,0,0)
      apply Prod.ext
      · change (2 : ℕ) • p100.1 = 2
        rcases uw with h1 | h3
        · simp [h1]
        · simp [h3];decide
      · apply Prod.ext
        · change (2 : ℕ) • p100.2.1 = 0;generalize p100.2.1 = z;fin_cases z <;> rfl
        · change (2 : ℕ) • p100.2.2 = 0;generalize p100.2.2 = z;fin_cases z <;> rfl
    rcases u5 with h0 | h2
    · have h1 : φ (Multiplicative.ofAdd ((0 : ZMod 4),a,b)) = 1 := by
        apply Multiplicative.toAdd.injective
        exact h0
      have hinj : Multiplicative.ofAdd ((0 : ZMod 4),a,b) = 1 := φ.injective (h1.trans (map_one φ).symm)
      rcases hab with ha | hb
      · exact ha (congrArg (fun x : Multiplicative (ZMod 4 × ZMod 2 × ZMod 2) => x.toAdd.2.1) hinj)
      · exact hb (congrArg (fun x : Multiplicative (ZMod 4 × ZMod 2 × ZMod 2) => x.toAdd.2.2) hinj)
    · have hinj : Multiplicative.ofAdd ((0 : ZMod 4),a,b) =
          Multiplicative.ofAdd ((2 : ZMod 4),(0 : ZMod 2),(0 : ZMod 2)) :=
        φ.injective (Multiplicative.toAdd.injective (h2.trans h200.symm))
      have uz : (0 : ZMod 4) = 2 :=
        congrArg (fun x : Multiplicative (ZMod 4 × ZMod 2 × ZMod 2) => x.toAdd.1) hinj
      exact absurd uz (by decide)
  let M : SL2 := ⟨Mmat,u3⟩
  let v1 : ZMod 2 := if p010.1 = 0 then 0 else 1
  let v0 : ZMod 2 := if p001.1 = 0 then 0 else 1
  let X : M2 := !![p100.2.1,Mmat 0 1 * v1 + Mmat 0 0 * v0;p100.2.2,Mmat 1 1 * v1 + Mmat 1 0 * v0]
  refine ⟨⟨e,X,M⟩,?_⟩
  apply MulEquiv.ext;intro pt
  have hpt : pt = Multiplicative.ofAdd (1,0,0) ^ pt.toAdd.1.val *
      Multiplicative.ofAdd (0,1,0) ^ pt.toAdd.2.1.val *
      Multiplicative.ofAdd (0,0,1) ^ pt.toAdd.2.2.val := by
    rcases pt with ⟨x,y0,y1⟩
    fin_cases x <;> fin_cases y0 <;> fin_cases y1 <;> rfl
  have u6 : cu ⟨e,X,M⟩ (Multiplicative.ofAdd (1,0,0)) = φ (Multiplicative.ofAdd (1,0,0)) := by
    apply Multiplicative.toAdd.injective
    change cj ⟨e,X,M⟩ (1,0,0) = p100
    simp only [cj,mul_zero,add_zero,mul_one,X]
    apply Prod.ext
    · rcases uw with h1 | h3
      · simp [e,h1]
      · simp [e,h3];decide
    · apply Prod.ext <;> simp
  have u7 : cu ⟨e,X,M⟩ (Multiplicative.ofAdd (0,1,0)) = φ (Multiplicative.ofAdd (0,1,0)) := by
    apply Multiplicative.toAdd.injective
    change cj ⟨e,X,M⟩ (0,1,0) = p010
    have hdet := b8 M
    have ud : X 1 1 * M.1 0 0 + X 0 1 * M.1 1 0 = v1 := by
      simp only [X,M,Mmat,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
        Matrix.cons_val_one] at hdet ⊢
      calc (p001.2.2 * v1 + p010.2.2 * v0) * p010.2.1 + (p001.2.1 * v1 + p010.2.1 * v0) * p010.2.2
          = (p010.2.1 * p001.2.2 + p001.2.1 * p010.2.2) * v1 +
              2 * (p010.2.1 * p010.2.2 * v0) := by ring
        _ = v1 := by rw [hdet,b7];ring
    simp only [cj,mul_zero,add_zero,mul_one,zero_add,ZMod.val_zero,Nat.cast_zero]
    rw [ud]
    apply Prod.ext
    · rcases uu with h0 | h2
      · simp [v1,h0]
      · simp [v1,h2];decide
    · apply Prod.ext <;> simp [M,Mmat]
  have u8 : cu ⟨e,X,M⟩ (Multiplicative.ofAdd (0,0,1)) = φ (Multiplicative.ofAdd (0,0,1)) := by
    apply Multiplicative.toAdd.injective
    change cj ⟨e,X,M⟩ (0,0,1) = p001
    have hdet := b8 M
    have ud : X 1 1 * M.1 0 1 + X 0 1 * M.1 1 1 = v0 := by
      simp only [X,M,Mmat,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
        Matrix.cons_val_one] at hdet ⊢
      calc (p001.2.2 * v1 + p010.2.2 * v0) * p001.2.1 + (p001.2.1 * v1 + p010.2.1 * v0) * p001.2.2
          = (p010.2.1 * p001.2.2 + p001.2.1 * p010.2.2) * v0 +
              2 * (p001.2.1 * p001.2.2 * v1) := by ring
        _ = v0 := by rw [hdet,b7];ring
    simp only [cj,mul_zero,zero_add,mul_one,ZMod.val_zero,Nat.cast_zero]
    rw [ud]
    apply Prod.ext
    · rcases uv with h0 | h2
      · simp [v0,h0]
      · simp [v0,h2];decide
    · apply Prod.ext <;> simp [M,Mmat]
  conv_lhs => rw [hpt]
  conv_rhs => rw [hpt]
  simp only [map_mul,map_pow,u6,u7,u8]
noncomputable def e3 : G3 ≃* MulAut (Multiplicative (ZMod 4 × ZMod 2 × ZMod 2)) :=
 MulEquiv.ofBijective cu ⟨cx,c6⟩
end Step3
section Step4
@[simp]
lemma c7 : (2 : ZMod 2) = 0 := rfl
@[simp]
lemma c8 (x : ZMod 2) : x ^ 2 = x := by fin_cases x <;> rfl
private lemma c9 : ((0 : ZMod 2) = 1) = False := propext (by decide)
private lemma da : ((1 : ZMod 2) = 0) = False := propext (by decide)
private lemma db (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t;decide
private lemma dc (a b c d : ZMod 2) (h : a * d + b * c = 1) :
  (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
  (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨
  (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
  (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
  (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
  (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0) := by
 revert a b c d h;decide
lemma dd (B : SL2) :
  (B.1 0 0 = 1 ∧ B.1 0 1 = 0 ∧ B.1 1 0 = 0 ∧ B.1 1 1 = 1) ∨
  (B.1 0 0 = 0 ∧ B.1 0 1 = 1 ∧ B.1 1 0 = 1 ∧ B.1 1 1 = 0) ∨
  (B.1 0 0 = 1 ∧ B.1 0 1 = 0 ∧ B.1 1 0 = 1 ∧ B.1 1 1 = 1) ∨
  (B.1 0 0 = 1 ∧ B.1 0 1 = 1 ∧ B.1 1 0 = 0 ∧ B.1 1 1 = 1) ∨
  (B.1 0 0 = 0 ∧ B.1 0 1 = 1 ∧ B.1 1 0 = 1 ∧ B.1 1 1 = 1) ∨
  (B.1 0 0 = 1 ∧ B.1 0 1 = 1 ∧ B.1 1 0 = 1 ∧ B.1 1 1 = 0) :=
 dc (B.1 0 0) (B.1 0 1) (B.1 1 0) (B.1 1 1) (b8 B)
def de (M : SL2) : ZMod 2 :=
 if M.1 0 0 = 1 ∧ M.1 0 1 = 0 ∧ M.1 1 0 = 0 ∧ M.1 1 1 = 1 then 0
 else 1 + M.1 0 0 + M.1 1 1
lemma df : de 1 = 0 := by
 simp [de,Matrix.one_apply]
lemma dg (A B : SL2) : de (A * B) = de A + de B := by
 rcases dd A with ⟨ha0,ha1,ha2,ha3⟩ | ⟨ha0,ha1,ha2,ha3⟩ | ⟨ha0,ha1,ha2,ha3⟩ |
   ⟨ha0,ha1,ha2,ha3⟩ | ⟨ha0,ha1,ha2,ha3⟩ | ⟨ha0,ha1,ha2,ha3⟩ <;>
  rcases dd B with ⟨hb0,hb1,hb2,hb3⟩ | ⟨hb0,hb1,hb2,hb3⟩ | ⟨hb0,hb1,hb2,hb3⟩ |
   ⟨hb0,hb1,hb2,hb3⟩ | ⟨hb0,hb1,hb2,hb3⟩ | ⟨hb0,hb1,hb2,hb3⟩ <;>
  ·
   simp only [de,show (A * B).1 = A.1 * B.1 from rfl,Matrix.mul_apply,Fin.sum_univ_two,
    ha0,ha1,ha2,ha3,hb0,hb1,hb2,hb3]
   decide
@[simp]
lemma dh (M : SL2) : de M⁻¹ = de M := by
  have h := dg M M⁻¹
  rw [mul_inv_cancel,df] at h
  have h2 : de M⁻¹ + de M = 0 := by rw [add_comm];exact h.symm
  calc de M⁻¹ = de M⁻¹ + (de M + de M) := by rw [b4,add_zero]
    _ = (de M⁻¹ + de M) + de M := by ring
    _ = de M := by rw [h2,zero_add]
@[simp]
lemma di (M : SL2) :
  de ⟨Matrix.transpose M.1,by rw [Matrix.det_transpose];exact M.2⟩ = de M := by
 rcases dd M with ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ |
   ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ <;>
  ·
   simp only [de,Matrix.transpose_apply,h0,h1,h2,h3]
   try decide
def qB (B : SL2) (X : M2) : ZMod 2 :=
 let a := X 0 0
 let b := X 0 1
 let c := X 1 0
 let d := X 1 1
 if B.1 0 0 = 1 ∧ B.1 0 1 = 0 ∧ B.1 1 0 = 0 ∧ B.1 1 1 = 1 then 0
 else if B.1 0 0 = 0 ∧ B.1 0 1 = 1 ∧ B.1 1 0 = 1 ∧ B.1 1 1 = 0 then a * d + b * c
 else if B.1 0 0 = 1 ∧ B.1 0 1 = 0 ∧ B.1 1 0 = 1 ∧ B.1 1 1 = 1 then b + d + b * d
 else if B.1 0 0 = 1 ∧ B.1 0 1 = 1 ∧ B.1 1 0 = 0 ∧ B.1 1 1 = 1 then a + c + a * c
 else if B.1 0 0 = 0 ∧ B.1 0 1 = 1 ∧ B.1 1 0 = 1 ∧ B.1 1 1 = 1 then a + c + a * c + a * d + b * c
 else b + d + a * d + b * c + b * d
@[simp]
lemma dj (X : M2) : qB 1 X = 0 := by
 simp [qB,Matrix.one_apply]
@[simp]
lemma dk (B : SL2) : qB B 0 = 0 := by
 simp only [qB,Matrix.zero_apply]
 split_ifs <;> simp
lemma dm (B : SL2) (X Y : M2) :
  qB B (X + Y) + qB B X + qB B Y = b2 (X * B⁻¹.1) (Y * B⁻¹.1) + b2 X Y := by
 rcases dd B with ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ |
   ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ <;>
  ·
   apply sub_eq_zero.mp
   simp only [qB,b2,b9,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two,
    h0,h1,h2,h3,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,c9,da,
    and_true,true_and,and_false,false_and,if_true,if_false]
   try ring_nf
   try simp only [c8]
   try ring_nf
   try norm_num
   all_goals try simp only [mul_zero,zero_mul,add_zero,zero_add,sub_self]
lemma dn (B M : SL2) (X : M2) : qB B (M.1 * X) = qB B X := by
 rcases dd B with ⟨hb0,hb1,hb2,hb3⟩ | ⟨hb0,hb1,hb2,hb3⟩ | ⟨hb0,hb1,hb2,hb3⟩ |
   ⟨hb0,hb1,hb2,hb3⟩ | ⟨hb0,hb1,hb2,hb3⟩ | ⟨hb0,hb1,hb2,hb3⟩ <;>
  rcases dd M with ⟨hm0,hm1,hm2,hm3⟩ | ⟨hm0,hm1,hm2,hm3⟩ | ⟨hm0,hm1,hm2,hm3⟩ |
   ⟨hm0,hm1,hm2,hm3⟩ | ⟨hm0,hm1,hm2,hm3⟩ | ⟨hm0,hm1,hm2,hm3⟩ <;>
  ·
   apply sub_eq_zero.mp
   simp only [qB,Matrix.mul_apply,Fin.sum_univ_two,hb0,hb1,hb2,hb3,hm0,hm1,hm2,hm3,
    c9,da,and_true,true_and,and_false,
    false_and,if_true,if_false]
   try ring_nf
   try simp only [c8]
   try ring_nf
   try norm_num
   all_goals try simp only [mul_zero,zero_mul,add_zero,zero_add,sub_self]
private lemma dp (x : ZMod 2) : x * 3 = x := by fin_cases x <;> rfl
private lemma dq (x : ZMod 2) : x * 4 = 0 := by fin_cases x <;> rfl
private lemma ds (a b : ZMod 2) : a = b ↔ a + b = 0 := by revert a b;decide
private lemma du : (1 : ZMod 2) + 1 = 0 := rfl
lemma dv (B₁ B₂ : SL2) (X : M2) :
  qB (B₁ * B₂) X = qB B₁ (X * B₂⁻¹.1) + qB B₂ X := by
 rw [ds]
 rcases dd B₁ with ⟨ha0,ha1,ha2,ha3⟩ | ⟨ha0,ha1,ha2,ha3⟩ | ⟨ha0,ha1,ha2,ha3⟩ |
   ⟨ha0,ha1,ha2,ha3⟩ | ⟨ha0,ha1,ha2,ha3⟩ | ⟨ha0,ha1,ha2,ha3⟩ <;>
  rcases dd B₂ with ⟨hb0,hb1,hb2,hb3⟩ | ⟨hb0,hb1,hb2,hb3⟩ | ⟨hb0,hb1,hb2,hb3⟩ |
   ⟨hb0,hb1,hb2,hb3⟩ | ⟨hb0,hb1,hb2,hb3⟩ | ⟨hb0,hb1,hb2,hb3⟩ <;>
  ·
   simp only [qB,b9,show (B₁ * B₂).1 = B₁.1 * B₂.1 from rfl,
    Matrix.mul_apply,Fin.sum_univ_two,ha0,ha1,ha2,ha3,hb0,hb1,hb2,hb3,
    Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,mul_one,one_mul,mul_zero,zero_mul,add_zero,zero_add,
    du,c7,c9,da,
    eq_self_iff_true,and_true,true_and,and_false,false_and,if_true,if_false]
   try ring_nf
   try simp only [c8,b6,dp,dq,
    b5,mul_zero,zero_mul,add_zero,zero_add,
    c7,c9,da,
    eq_self_iff_true,and_true,true_and,and_false,false_and,if_true,if_false]
   try ring_nf
   try simp only [c8,b6,dp,dq,
    b5,mul_zero,zero_mul,add_zero,zero_add]
structure H where
 mat : M2
 left : SL2
 right : SL2
 deriving DecidableEq,Fintype
theorem H.ext {x y : H} (h1 : x.mat = y.mat) (h2 : x.left = y.left) (h3 : x.right = y.right) : x = y := by
 cases x;cases y;cases h1;cases h2;cases h3;rfl
private def dw (x y : H) : H :=
 ⟨x.mat + x.left.1 * y.mat * x.right⁻¹.1,x.left * y.left,x.right * y.right⟩
private def dx : H := ⟨0,1,1⟩
private def dy (x : H) : H :=
 ⟨x.left⁻¹.1 * x.mat * x.right.1,x.left⁻¹,x.right⁻¹⟩
private lemma dz (M : SL2) : M.1 * M⁻¹.1 = 1 := by
 change (M * M⁻¹).1 = 1;rw [mul_inv_cancel];rfl
private lemma d0 (M : SL2) : M⁻¹.1 * M.1 = 1 := by
 change (M⁻¹ * M).1 = 1;rw [inv_mul_cancel];rfl
instance : Group H where
  mul := dw
  one := dx
  inv := dy
  mul_assoc a b c := by
    change dw (dw a b) c = dw a (dw b c)
    apply H.ext
    · dsimp only [dw]
      have hl : (a.left * b.left).1 = a.left.1 * b.left.1 := rfl
      have hr : (a.right * b.right)⁻¹.1 = b.right⁻¹.1 * a.right⁻¹.1 := by
        rw [mul_inv_rev];rfl
      rw [hl,hr,Matrix.mul_add,Matrix.add_mul,add_assoc]
      simp only [Matrix.mul_assoc]
    · dsimp only [dw];exact mul_assoc a.left b.left c.left
    · dsimp only [dw];exact mul_assoc a.right b.right c.right
  one_mul a := by
    change dw dx a = a
    apply H.ext <;> simp [dw,dx]
  mul_one a := by
    change dw a dx = a
    apply H.ext <;> simp [dw,dx]
  inv_mul_cancel a := by
    change dw (dy a) a = dx
    apply H.ext
    · dsimp only [dw,dy,dx]
      rw [inv_inv]
      apply Matrix.ext;intro i j
      simp only [Matrix.add_apply,Matrix.zero_apply]
      calc (a.left⁻¹.1 * a.mat * a.right.1) i j + (a.left⁻¹.1 * a.mat * a.right.1) i j
          = 2 * (a.left⁻¹.1 * a.mat * a.right.1) i j := by ring
        _ = 0 := b7 _
    · dsimp only [dw,dy,dx];exact inv_mul_cancel a.left
    · dsimp only [dw,dy,dx];exact inv_mul_cancel a.right
private lemma d3 (x y : H) :
  x * y = ⟨x.mat + x.left.1 * y.mat * x.right⁻¹.1,x.left * y.left,x.right * y.right⟩ := rfl
private lemma d4 : (1 : H) = ⟨0,1,1⟩ := rfl
private def d5 (A B : SL2) (η : ZMod 2) (g : G3) : G3 :=
 ⟨g.eps + qB B g.mat + η * de g.lin,A.1 * g.mat * B⁻¹.1,A * g.lin * A⁻¹⟩
private lemma d6 (A B : SL2) (η : ZMod 2) (g₁ g₂ : G3) :
    d5 A B η (g₁ * g₂) = d5 A B η g₁ * d5 A B η g₂ := by
  apply G3.ext
  · dsimp only [d5]
    rw [ch,ch]
    dsimp only
    have hmul : (A * g₁.lin * A⁻¹).1 * (A.1 * g₂.mat * B⁻¹.1) =
        A.1 * (g₁.lin.1 * g₂.mat) * B⁻¹.1 := by
      have h1 : (A * g₁.lin * A⁻¹).1 = A.1 * g₁.lin.1 * A⁻¹.1 := rfl
      rw [h1]
      calc A.1 * g₁.lin.1 * A⁻¹.1 * (A.1 * g₂.mat * B⁻¹.1)
          = A.1 * g₁.lin.1 * (A⁻¹.1 * A.1) * g₂.mat * B⁻¹.1 := by simp only [Matrix.mul_assoc]
        _ = A.1 * (g₁.lin.1 * g₂.mat) * B⁻¹.1 := by
          rw [d0,Matrix.mul_one];simp only [Matrix.mul_assoc]
    rw [hmul,Matrix.mul_assoc A.1 g₁.mat B⁻¹.1,Matrix.mul_assoc A.1 (g₁.lin.1 * g₂.mat) B⁻¹.1,
      cd A (g₁.mat * B⁻¹.1) ((g₁.lin.1 * g₂.mat) * B⁻¹.1)]
    have hq := dm B g₁.mat (g₁.lin.1 * g₂.mat)
    have hs := dg g₁.lin g₂.lin
    rw [hs]
    have hql := dn B g₁.lin g₂.mat
    rw [hql] at hq
    have h0 : ∀ x a b c : ZMod 2,x + a + b = c → x = a + b + c := by decide
    have hsub := h0 _ _ _ _ hq
    rw [hsub]
    apply sub_eq_zero.mp
    try ring_nf
    try norm_num
    all_goals try simp only [mul_zero,zero_mul,add_zero,zero_add,sub_self]
  · dsimp only [d5]
    rw [ch,ch]
    dsimp only
    have h1 : (A * g₁.lin * A⁻¹).1 * (A.1 * g₂.mat * B⁻¹.1) =
        A.1 * (g₁.lin.1 * g₂.mat) * B⁻¹.1 := by
      have h' : (A * g₁.lin * A⁻¹).1 = A.1 * g₁.lin.1 * A⁻¹.1 := rfl
      rw [h']
      calc A.1 * g₁.lin.1 * A⁻¹.1 * (A.1 * g₂.mat * B⁻¹.1)
          = A.1 * g₁.lin.1 * (A⁻¹.1 * A.1) * g₂.mat * B⁻¹.1 := by simp only [Matrix.mul_assoc]
        _ = A.1 * (g₁.lin.1 * g₂.mat) * B⁻¹.1 := by
          rw [d0,Matrix.mul_one];simp only [Matrix.mul_assoc]
    rw [h1,Matrix.mul_add,Matrix.add_mul]
  · dsimp only [d5]
    rw [ch,ch]
    dsimp only
    group
private lemma d7 (a b : ZMod 2) (h : 0 = a + b) : a = b := by
 revert a b h;decide
private lemma d8 (B : SL2) (X : M2) : qB B⁻¹ (X * B⁻¹.1) = qB B X := by
 have h1 := dv B⁻¹ B X
 rw [inv_mul_cancel,dj] at h1
 exact d7 _ _ h1
private lemma d9 (B : SL2) (X : M2) : qB B (X * B.1) = qB B⁻¹ X := by
 have h1 := d8 B⁻¹ X
 simpa [inv_inv] using h1
private def ea (A B : SL2) (η : ZMod 2) : MulAut G3 where
  toFun := d5 A B η
  invFun := d5 A⁻¹ B⁻¹ η
  left_inv g := by
    apply G3.ext
    · dsimp only [d5]
      rw [Matrix.mul_assoc,dn B⁻¹ A,d8 B g.mat]
      rw [dg,dg,dh]
      apply sub_eq_zero.mp
      try ring_nf
      try norm_num
      all_goals try simp only [mul_zero,zero_mul,add_zero,zero_add,sub_self]
    · dsimp only [d5]
      rw [inv_inv]
      calc A⁻¹.1 * (A.1 * g.mat * B⁻¹.1) * B.1
          = (A⁻¹.1 * A.1) * g.mat * (B⁻¹.1 * B.1) := by simp only [Matrix.mul_assoc]
        _ = g.mat := by rw [d0,d0,Matrix.one_mul,Matrix.mul_one]
    · dsimp only [d5];group
  right_inv g := by
    apply G3.ext
    · dsimp only [d5]
      rw [inv_inv,Matrix.mul_assoc,dn B A⁻¹,d9 B g.mat]
      rw [dg,dg,dh]
      apply sub_eq_zero.mp
      try ring_nf
      try norm_num
      all_goals try simp only [mul_zero,zero_mul,add_zero,zero_add,sub_self]
    · dsimp only [d5]
      rw [inv_inv]
      calc A.1 * (A⁻¹.1 * g.mat * B.1) * B⁻¹.1
          = (A.1 * A⁻¹.1) * g.mat * (B.1 * B⁻¹.1) := by simp only [Matrix.mul_assoc]
        _ = g.mat := by rw [dz,dz,Matrix.one_mul,Matrix.mul_one]
    · dsimp only [d5];group
  map_mul' := d6 A B η
private lemma eb (A₁ B₁ A₂ B₂ : SL2) (η₁ η₂ : ZMod 2) :
  ea A₁ B₁ η₁ * ea A₂ B₂ η₂ = ea (A₁ * A₂) (B₁ * B₂) (η₁ + η₂) := by
 apply MulEquiv.ext;intro g
 apply G3.ext
 ·
  change (d5 A₁ B₁ η₁ (d5 A₂ B₂ η₂ g)).eps = (d5 (A₁ * A₂) (B₁ * B₂) (η₁ + η₂) g).eps
  dsimp only [d5]
  rw [dg,dg,dh,Matrix.mul_assoc A₂.1 g.mat B₂⁻¹.1,
   dn B₁ A₂,dv B₁ B₂]
  apply sub_eq_zero.mp
  try ring_nf
  try norm_num
  all_goals try simp only [mul_zero,zero_mul,add_zero,zero_add,sub_self]
 ·
  change (d5 A₁ B₁ η₁ (d5 A₂ B₂ η₂ g)).mat = (d5 (A₁ * A₂) (B₁ * B₂) (η₁ + η₂) g).mat
  dsimp only [d5]
  have hl : (A₁ * A₂).1 = A₁.1 * A₂.1 := rfl
  have hr : (B₁ * B₂)⁻¹.1 = B₂⁻¹.1 * B₁⁻¹.1 := by rw [mul_inv_rev];rfl
  rw [hl,hr];simp only [Matrix.mul_assoc]
 ·
  change (d5 A₁ B₁ η₁ (d5 A₂ B₂ η₂ g)).lin = (d5 (A₁ * A₂) (B₁ * B₂) (η₁ + η₂) g).lin
  dsimp only [d5];group
private lemma ec : ea 1 1 0 = 1 := by
 apply MulEquiv.ext;intro g
 apply G3.ext <;> simp [ea,d5,df]
private lemma ed (e : ZMod 2) (g : G3) :
  (⟨e,0,1⟩ : G3) * g = g * ⟨e,0,1⟩ := by
 apply G3.ext <;> simp [ch,b2] <;> ring
private lemma ee (e : ZMod 2) (Y : M2) :
    MulAut.conj (⟨e,Y,1⟩ : G3) = MulAut.conj (⟨0,Y,1⟩ : G3) := by
  apply MulEquiv.ext;intro g
  have h2 : (⟨e,Y,1⟩ : G3) = ⟨e,0,1⟩ * ⟨0,Y,1⟩ := by
    apply G3.ext <;> simp [ch,b2]
  have hc1 : (⟨e,0,1⟩ : G3) * ((⟨0,Y,1⟩ : G3) * (g * ((⟨0,Y,1⟩ : G3)⁻¹ * (⟨e,0,1⟩ : G3)⁻¹))) =
      ((⟨0,Y,1⟩ : G3) * (g * (⟨0,Y,1⟩ : G3)⁻¹ * (⟨e,0,1⟩ : G3)⁻¹)) * ⟨e,0,1⟩ := by
    calc (⟨e,0,1⟩ : G3) * ((⟨0,Y,1⟩ : G3) * (g * ((⟨0,Y,1⟩ : G3)⁻¹ * (⟨e,0,1⟩ : G3)⁻¹)))
        = ((⟨0,Y,1⟩ : G3) * (g * ((⟨0,Y,1⟩ : G3)⁻¹ * (⟨e,0,1⟩ : G3)⁻¹))) * ⟨e,0,1⟩ :=
            ed e _
      _ = ((⟨0,Y,1⟩ : G3) * (g * (⟨0,Y,1⟩ : G3)⁻¹ * (⟨e,0,1⟩ : G3)⁻¹)) * ⟨e,0,1⟩ := by
            simp only [mul_assoc]
  rw [MulAut.conj_apply,MulAut.conj_apply,h2,mul_inv_rev,mul_assoc,mul_assoc,hc1]
  simp only [mul_assoc,inv_mul_cancel,mul_one]
private lemma ef (A B : SL2) (η : ZMod 2) (Y : M2) :
    ea A B η * MulAut.conj (⟨0,Y,1⟩ : G3) =
      MulAut.conj (⟨0,A.1 * Y * B⁻¹.1,1⟩ : G3) * ea A B η := by
  apply MulEquiv.ext;intro g
  have u9 : (ea A B η) (⟨0,Y,1⟩ : G3) = ⟨qB B Y,A.1 * Y * B⁻¹.1,1⟩ := by
    apply G3.ext <;> simp [ea,d5,df]
  calc (ea A B η * MulAut.conj (⟨0,Y,1⟩ : G3)) g
      = ea A B η ((⟨0,Y,1⟩ : G3) * g * (⟨0,Y,1⟩ : G3)⁻¹) := rfl
    _ = (ea A B η (⟨0,Y,1⟩ : G3)) * (ea A B η g) *
          (ea A B η (⟨0,Y,1⟩ : G3))⁻¹ := by rw [map_mul,map_mul,map_inv]
    _ = MulAut.conj (ea A B η (⟨0,Y,1⟩ : G3)) (ea A B η g) := rfl
    _ = (MulAut.conj (⟨0,A.1 * Y * B⁻¹.1,1⟩ : G3) * ea A B η) g := by
          rw [u9,ee];rfl
private lemma eg (Y₁ Y₂ : M2) :
  MulAut.conj (⟨0,Y₁,1⟩ : G3) * MulAut.conj (⟨0,Y₂,1⟩ : G3) =
   MulAut.conj (⟨0,Y₁ + Y₂,1⟩ : G3) := by
 rw [← map_mul]
 have hprod : (⟨0,Y₁,1⟩ : G3) * ⟨0,Y₂,1⟩ = ⟨b2 Y₁ Y₂,Y₁ + Y₂,1⟩ := by
  apply G3.ext <;> simp [ch]
 rw [hprod,ee]
def eh : H × Multiplicative (ZMod 2) →* MulAut G3 where
 toFun p := MulAut.conj (⟨0,p.1.mat,1⟩ : G3) * ea p.1.left p.1.right p.2.toAdd
 map_one' := by
  have h0 : (⟨0,(0 : M2),(1 : SL2)⟩ : G3) = 1 := rfl
  change MulAut.conj (⟨0,(0 : M2),(1 : SL2)⟩ : G3) * ea 1 1 0 = 1
  rw [h0,map_one,ec,mul_one]
 map_mul' x y := by
  rcases x with ⟨⟨Y₁,A₁,B₁⟩,η₁⟩
  rcases y with ⟨⟨Y₂,A₂,B₂⟩,η₂⟩
  change MulAut.conj (⟨0,Y₁ + A₁.1 * Y₂ * B₁⁻¹.1,1⟩ : G3) *
    ea (A₁ * A₂) (B₁ * B₂) (η₁.toAdd + η₂.toAdd) =
   (MulAut.conj (⟨0,Y₁,1⟩ : G3) * ea A₁ B₁ η₁.toAdd) *
    (MulAut.conj (⟨0,Y₂,1⟩ : G3) * ea A₂ B₂ η₂.toAdd)
  rw [mul_assoc (MulAut.conj (⟨0,Y₁,1⟩ : G3)),← mul_assoc (ea A₁ B₁ η₁.toAdd),
   ef,mul_assoc (MulAut.conj (⟨0,A₁.1 * Y₂ * B₁⁻¹.1,1⟩ : G3)),
   ← mul_assoc (MulAut.conj (⟨0,Y₁,1⟩ : G3)),eg,eb]
private lemma ei (x : ZMod 2) (h : x + 1 = x) : False := by
 revert x h;decide
private lemma ej (A : SL2) (h : ∀ M : SL2,A * M * A⁻¹ = M) :
  A = 1 := by
 have h1 := congrArg (fun M : SL2 => M * A) (h ⟨!![0,1;1,0],by decide⟩)
 have h2 := congrArg (fun M : SL2 => M * A) (h ⟨!![1,0;1,1],by decide⟩)
 simp only [mul_assoc,inv_mul_cancel,mul_one] at h1 h2
 have h1' : A.1 * !![0,1;1,0] = !![0,1;1,0] * A.1 := congrArg Subtype.val h1
 have h2' : A.1 * !![1,0;1,1] = !![1,0;1,1] * A.1 := congrArg Subtype.val h2
 have c00 := congrArg (fun M : M2 => M 0 0) h1'
 have c01 := congrArg (fun M : M2 => M 0 1) h1'
 have d00 := congrArg (fun M : M2 => M 0 0) h2'
 simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val',
  Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
  mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add] at c00 c01 d00
 rcases dd A with ⟨h0,h1e,h2e,h3⟩ | ⟨h0,h1e,h2e,h3⟩ | ⟨h0,h1e,h2e,h3⟩ |
   ⟨h0,h1e,h2e,h3⟩ | ⟨h0,h1e,h2e,h3⟩ | ⟨h0,h1e,h2e,h3⟩
 ·
  apply Subtype.ext;apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;> simp [h0,h1e,h2e,h3]
 ·
  exfalso;rw [h1e] at d00;exact ei _ d00
 ·
  exfalso;rw [h1e,h2e] at c00;exact absurd c00 (by decide)
 ·
  exfalso;rw [h1e,h2e] at c00;exact absurd c00 (by decide)
 ·
  exfalso;rw [h0,h3] at c01;exact absurd c01 (by decide)
 ·
  exfalso;rw [h0,h3] at c01;exact absurd c01 (by decide)
private lemma ek (p : H × Multiplicative (ZMod 2)) (g : G3) :
  eh p g = (⟨0,p.1.mat,1⟩ : G3) * d5 p.1.left p.1.right p.2.toAdd g *
   (⟨0,p.1.mat,1⟩ : G3)⁻¹ := rfl
private lemma el : Function.Injective eh := by
 rw [← MonoidHom.ker_eq_bot_iff (f := eh),Subgroup.eq_bot_iff_forall]
 intro p hp
 rw [MonoidHom.mem_ker] at hp
 rcases p with ⟨⟨Y,A,B⟩,η⟩
 have va : ∀ g : G3,eh (⟨Y,A,B⟩,η) g = g := fun g =>
  congrArg (fun f : MulAut G3 => f g) hp
 have hM : ∀ M : SL2,
   (⟨0,Y,1⟩ : G3) * d5 A B η.toAdd ⟨0,0,M⟩ * (⟨0,Y,1⟩ : G3)⁻¹ = ⟨0,0,M⟩ :=
  fun M => va ⟨0,0,M⟩
 have vb : (⟨0,Y,1⟩ : G3)⁻¹.lin = 1 := by
  change (1 : SL2)⁻¹ = 1;exact inv_one
 have vc : A = 1 := by
  apply ej
  intro M
  have h' := congrArg G3.lin (hM M)
  dsimp only [d5] at h'
  rw [ch,ch] at h'
  dsimp only at h'
  rw [vb,one_mul,mul_one] at h'
  exact h'
 have vd : ∀ M : SL2,Y + M.1 * Y = 0 := by
  intro M
  have h' := congrArg G3.mat (hM M)
  dsimp only [d5] at h'
  rw [vc,one_mul] at h'
  have hinv : (⟨0,Y,1⟩ : G3)⁻¹ = ⟨b2 Y Y,Y,1⟩ := by
   apply G3.ext
   ·
    change 0 + b2 Y Y = b2 Y Y;ring
   ·
    change (1 : SL2)⁻¹.1 * Y = Y
    rw [inv_one,Matrix.SpecialLinearGroup.coe_one,Matrix.one_mul]
   ·
    exact vb
  rw [hinv,ch,ch] at h'
  dsimp only at h'
  rw [inv_one,one_mul,mul_one] at h'
  simp only [Matrix.mul_zero,Matrix.zero_mul,Matrix.SpecialLinearGroup.coe_one,
   Matrix.one_mul,add_zero] at h'
  exact h'
 have h_Y : Y = 0 := by
  have hR := vd ⟨!![0,1;1,1],by decide⟩
  have hR2 : (!![(0 : ZMod 2),1;1,1] * !![(0 : ZMod 2),1;1,1] +
    !![(0 : ZMod 2),1;1,1]) = 1 := by decide
  have h' := congrArg (fun Z : M2 => !![(0 : ZMod 2),1;1,1] * Z) hR
  simp only [Matrix.mul_add,Matrix.mul_zero,← Matrix.mul_assoc] at h'
  have hsum : !![(0 : ZMod 2),1;1,1] * Y +
    (!![(0 : ZMod 2),1;1,1] * !![(0 : ZMod 2),1;1,1]) * Y =
    (!![(0 : ZMod 2),1;1,1] * !![(0 : ZMod 2),1;1,1] +
     !![(0 : ZMod 2),1;1,1]) * Y := by
   rw [Matrix.add_mul,add_comm]
  rw [hsum,hR2,Matrix.one_mul] at h'
  exact h'
 have h_B : B = 1 := by
  have hX := va ⟨0,1,1⟩
  have h' := congrArg G3.mat hX
  rw [ek] at h'
  dsimp only [d5] at h'
  rw [h_Y,vc] at h'
  have h0 : (⟨0,(0 : M2),(1 : SL2)⟩ : G3) = 1 := rfl
  rw [h0,one_mul,inv_one,mul_one] at h'
  have hBi : B⁻¹ = 1 := Subtype.ext (by simpa using h')
  exact inv_eq_one.mp hBi
 have ve : η = 1 := by
  have hM2 := va ⟨0,0,⟨!![0,1;1,0],by decide⟩⟩
  have h' := congrArg G3.eps hM2
  have hs : de ⟨!![0,1;1,0],by decide⟩ = 1 := by
   simp only [de,Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one]
   decide
  have h0 : (⟨0,(0 : M2),(1 : SL2)⟩ : G3) = 1 := rfl
  rw [ek] at h'
  simp only [h_Y,vc,h_B,inv_one,mul_one,h0,one_mul,d5,
   dk,add_zero,zero_add,hs] at h'
  exact Multiplicative.toAdd.injective h'
 apply Prod.ext
 ·
  apply H.ext <;> assumption
 ·
  exact ve
private lemma em (A B : SL2) (η : ZMod 2) (g : G3) :
  ea A B η g = d5 A B η g := rfl
@[simp] private lemma b2_zero_left (Y : M2) : b2 0 Y = 0 := by simp [b2]
@[simp] private lemma b2_zero_right (X : M2) : b2 X 0 = 0 := by simp [b2]
@[simp] private lemma g3_inv_eps (g : G3) : g⁻¹.eps = g.eps + b2 g.mat g.mat := rfl
@[simp] private lemma g3_inv_mat (g : G3) : g⁻¹.mat = g.lin⁻¹.1 * g.mat := rfl
@[simp] private lemma g3_inv_lin (g : G3) : g⁻¹.lin = g.lin⁻¹ := rfl
private lemma en (A B : SL2) : (A * B).1 = A.1 * B.1 := rfl
private lemma eo (A : SL2) : (A ^ 2).1 = A.1 * A.1 := by rw [sq];rfl
private lemma ep : (1 : SL2).1 = 1 := rfl
private def R_SL2 : SL2 := ⟨!![0,1;1,1],by decide⟩
private def S_SL2 : SL2 := ⟨!![0,1;1,0],by decide⟩
private def T01_SL2 : SL2 := ⟨!![1,0;1,1],by decide⟩
private def T10_SL2 : SL2 := ⟨!![1,1;0,1],by decide⟩
private lemma er (A B : SL2) :
  A = B ↔ A.1 0 0 = B.1 0 0 ∧ A.1 0 1 = B.1 0 1 ∧ A.1 1 0 = B.1 1 0 ∧ A.1 1 1 = B.1 1 1 := by
 constructor
 ·
  rintro rfl;exact ⟨rfl,rfl,rfl,rfl⟩
 ·
  rintro ⟨h00,h01,h10,h11⟩
  apply Subtype.ext;apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;> assumption
private lemma es (M : SL2) :
  M = 1 ∨ M = S_SL2 ∨ M = T01_SL2 ∨ M = T10_SL2 ∨ M = R_SL2 ∨ M = R_SL2 * R_SL2 := by
 rcases dd M with ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ |
   ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩
 ·
  left;exact (er _ _).mpr ⟨h0,h1,h2,h3⟩
 ·
  right;left;exact (er _ _).mpr ⟨h0,h1,h2,h3⟩
 ·
  right;right;left;exact (er _ _).mpr ⟨h0,h1,h2,h3⟩
 ·
  right;right;right;left;exact (er _ _).mpr ⟨h0,h1,h2,h3⟩
 ·
  right;right;right;right;left;exact (er _ _).mpr ⟨h0,h1,h2,h3⟩
 ·
  right;right;right;right;right;rw [er]
  simp [R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two,h0,h1,h2,h3];decide
private lemma et : R_SL2 ^ 3 = 1 := by
 rw [er,show (3 : ℕ) = 2 + 1 from rfl,pow_succ,en,eo,ep]
 simp only [R_SL2,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.of_apply,
  Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
 decide
private lemma eu : (R_SL2 * R_SL2) ^ 3 = 1 := by
 rw [← sq,← pow_mul,mul_comm 2 3,pow_mul,et,one_pow]
private lemma ev : S_SL2 ^ 2 = 1 := by
 rw [er]
 simp only [S_SL2,eo,ep,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,
  Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
 decide
private lemma ew : T01_SL2 = R_SL2 * S_SL2 := by
 rw [er]
 simp only [T01_SL2,R_SL2,S_SL2,en,Matrix.mul_apply,Fin.sum_univ_two,
  Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
 decide
private lemma ex : T10_SL2 = S_SL2 * R_SL2 := by
 rw [er]
 simp only [T10_SL2,R_SL2,S_SL2,en,Matrix.mul_apply,Fin.sum_univ_two,
  Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
 decide
private lemma ey : R_SL2 * S_SL2 * R_SL2⁻¹ = T10_SL2 := by
 rw [er]
 simp [T10_SL2,R_SL2,S_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two]
 decide
private lemma ez : R_SL2 * T10_SL2 * R_SL2⁻¹ = T01_SL2 := by
 rw [er]
 simp [T01_SL2,T10_SL2,R_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two]
 decide
private lemma fa : R_SL2 * T01_SL2 * R_SL2⁻¹ = S_SL2 := by
 rw [er]
 simp [T01_SL2,S_SL2,R_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two]
 decide
private lemma fb : S_SL2 * T10_SL2 = R_SL2 := by
 rw [er]
 simp only [S_SL2,T10_SL2,R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two,
  Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
 decide
private lemma fc : S_SL2 * R_SL2 * S_SL2⁻¹ = R_SL2⁻¹ := by
 rw [er]
 simp [S_SL2,R_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two]
 decide
private lemma fd : R_SL2 ≠ 1 := by
 intro h;have c := congrArg (fun M : SL2 => M.1 0 0) h
 simp [R_SL2] at c
private lemma fe : R_SL2 * R_SL2 ≠ 1 := by
 intro h;have c := congrArg (fun M : SL2 => M.1 0 1) h
 simp only [R_SL2,en,ep,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,
  Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
  Matrix.cons_val_fin_one] at c
 revert c;decide
private lemma ff : S_SL2 ≠ 1 := by
 intro h;have c := congrArg (fun M : SL2 => M.1 0 0) h
 simp [S_SL2] at c
private lemma fg {G : Type} [Group G] (f g : SL2 →* G)
  (hR : f R_SL2 = g R_SL2) (hS : f S_SL2 = g S_SL2) : f = g := by
 ext M
 rcases es M with rfl | rfl | rfl | rfl | rfl | rfl
 ·
  simp
 ·
  exact hS
 ·
  rw [ew,map_mul,map_mul,hR,hS]
 ·
  rw [ex,map_mul,map_mul,hS,hR]
 ·
  exact hR
 ·
  rw [map_mul,map_mul,hR]
private lemma fh (M : SL2) (hne : M ≠ 1) (hsq : M ^ 2 = 1) :
  M = S_SL2 ∨ M = T01_SL2 ∨ M = T10_SL2 := by
 rcases es M with rfl | rfl | rfl | rfl | rfl | rfl
 ·
  exact absurd rfl hne
 ·
  left;rfl
 ·
  right;left;rfl
 ·
  right;right;rfl
 ·
  exfalso;have c := congrArg (fun X : SL2 => X.1 0 1) hsq
  rw [eo,ep] at c
  simp only [R_SL2,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.of_apply,
   Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one] at c
  revert c;decide
 ·
  exfalso;have c := congrArg (fun X : SL2 => X.1 0 1) hsq
  rw [eo,ep] at c
  simp only [R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,
   Matrix.of_apply,Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
   Matrix.cons_val_fin_one] at c
  revert c;decide
private lemma fi (M : SL2) (hne : M ≠ 1) (hcub : M ^ 3 = 1) :
  M = R_SL2 ∨ M = R_SL2 * R_SL2 := by
 rcases es M with rfl | rfl | rfl | rfl | rfl | rfl
 ·
  exact absurd rfl hne
 ·
  exfalso;have c := congrArg (fun X : SL2 => X.1 0 1) hcub
  rw [show (3 : ℕ) = 2 + 1 from rfl,pow_succ,en,eo] at c
  simp [S_SL2,Matrix.mul_apply,Fin.sum_univ_two] at c
 ·
  exfalso;have c := congrArg (fun X : SL2 => X.1 1 0) hcub
  rw [show (3 : ℕ) = 2 + 1 from rfl,pow_succ,en,eo] at c
  simp [T01_SL2,Matrix.mul_apply,Fin.sum_univ_two] at c
 ·
  exfalso;have c := congrArg (fun X : SL2 => X.1 0 1) hcub
  rw [show (3 : ℕ) = 2 + 1 from rfl,pow_succ,en,eo] at c
  simp [T10_SL2,Matrix.mul_apply,Fin.sum_univ_two] at c
 ·
  left;rfl
 ·
  right;rfl
private lemma fj (α : MulAut SL2) : ∃ A : SL2,α = MulAut.conj A := by
 have hS : α S_SL2 ≠ 1 := fun h => ff (α.injective (h.trans (map_one α).symm))
 have hS2 : (α S_SL2) ^ 2 = 1 := by rw [← map_pow,ev,map_one]
 have hR : α R_SL2 ≠ 1 := fun h => fd (α.injective (h.trans (map_one α).symm))
 have hR3 : (α R_SL2) ^ 3 = 1 := by rw [← map_pow,et,map_one]
 have vf : ∀ A : SL2,A * S_SL2 * A⁻¹ = α S_SL2 → A * R_SL2 * A⁻¹ = α R_SL2 →
   α = MulAut.conj A := by
  intro A hAS hAR
  apply MulEquiv.ext;intro M
  exact congrArg (fun f : SL2 →* SL2 => f M)
   (fg α.toMonoidHom (MulAut.conj A).toMonoidHom hAR.symm hAS.symm)
 rcases fh (α S_SL2) hS hS2 with hs | hs | hs <;>
  rcases fi (α R_SL2) hR hR3 with hr | hr
 ·
  refine ⟨1,vf 1 (by rw [one_mul,inv_one,mul_one,hs])
   (by rw [one_mul,inv_one,mul_one,hr])⟩
 ·
  refine ⟨S_SL2,vf S_SL2 ?_ ?_⟩
  ·
   rw [hs,er]
   simp [S_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two]
   decide
  ·
   rw [hr,er]
   simp [S_SL2,R_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two];decide
 ·
  refine ⟨R_SL2 * R_SL2,vf (R_SL2 * R_SL2) ?_ ?_⟩
  ·
   rw [hs,er]
   simp [T01_SL2,R_SL2,S_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two]
   decide
  ·
   rw [hr,er]
   simp [R_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two];decide
 ·
  refine ⟨T10_SL2,vf T10_SL2 ?_ ?_⟩
  ·
   rw [hs,er]
   simp [T01_SL2,T10_SL2,S_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two]
   decide
  ·
   rw [hr,er]
   simp [T10_SL2,R_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two];decide
 ·
  refine ⟨R_SL2,vf R_SL2 ?_ ?_⟩
  ·
   rw [hs,er]
   simp [T10_SL2,R_SL2,S_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two]
   decide
  ·
   rw [hr,er]
   simp [R_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two];decide
 ·
  refine ⟨T01_SL2,vf T01_SL2 ?_ ?_⟩
  ·
   rw [hs,er]
   simp [T01_SL2,T10_SL2,S_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two]
   decide
  ·
   rw [hr,er]
   simp [T01_SL2,R_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two];decide
private lemma fk {G : Type} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
  (φ : MulAut G) : (Op G p).map φ.toMonoidHom = Op G p := by
 apply le_antisymm
 ·
  apply ba p
  ·
   exact Subgroup.Normal.map (a8 p) φ.toMonoidHom φ.surjective
  ·
   exact (a9 p).map φ.toMonoidHom
 ·
  have hinv : (Op G p).map φ⁻¹.toMonoidHom ≤ Op G p := by
   apply ba p
   ·
    exact Subgroup.Normal.map (a8 p) φ⁻¹.toMonoidHom φ⁻¹.surjective
   ·
    exact (a9 p).map φ⁻¹.toMonoidHom
  intro x hx
  refine ⟨φ⁻¹ x,hinv ⟨x,hx,rfl⟩,φ.apply_symm_apply x⟩
private lemma fl {G : Type} [Group G] {N : Subgroup G}
    (hN : IsPGroup 2 N) {x : G} (hx : x ∈ N) (hx3 : x ^ 3 = 1) : x = 1 := by
  obtain ⟨k,hk⟩ := hN ⟨x,hx⟩
  have hnd : ¬ 3 ∣ 2 ^ k := fun hd => by
    have hp := (by decide : Nat.Prime 3).dvd_of_dvd_pow hd;revert hp;decide
  have hmod : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
    have hlt := Nat.mod_lt (2 ^ k) (by decide : 0 < 3)
    have hne : 2 ^ k % 3 ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have vg : x ^ (2 ^ k) = 1 := congrArg Subtype.val hk
  have hdiv := Nat.div_add_mod (2 ^ k) 3
  rw [← hdiv,pow_add,pow_mul,hx3,one_pow,one_mul] at vg
  rcases hmod with h1 | h2
  · rw [h1,pow_one] at vg;exact vg
  · rw [h2] at vg
    calc x = x ^ 3 * (x ^ 2)⁻¹ := by group
      _ = 1 := by rw [hx3,vg,inv_one,mul_one]
private lemma fm (N : Subgroup SL2) [hNorm : N.Normal] (hN : IsPGroup 2 N) :
  N = ⊥ := by
 rw [Subgroup.eq_bot_iff_forall]
 intro M hM
 have vh : R_SL2 ∉ N := fun hR => fd (fl hN hR et)
 rcases es M with rfl | hS | vj | vi | rfl | rfl
 ·
  rfl
 ·
  subst hS
  have vi : T10_SL2 ∈ N := by rw [← ey];exact hNorm.conj_mem _ hM R_SL2
  exact absurd (fb ▸ N.mul_mem hM vi) vh
 ·
  subst vj
  have hS : S_SL2 ∈ N := by rw [← fa];exact hNorm.conj_mem _ hM R_SL2
  have vi : T10_SL2 ∈ N := by rw [← ey];exact hNorm.conj_mem _ hS R_SL2
  exact absurd (fb ▸ N.mul_mem hS vi) vh
 ·
  subst vi
  have vj : T01_SL2 ∈ N := by rw [← ez];exact hNorm.conj_mem _ hM R_SL2
  have hS : S_SL2 ∈ N := by rw [← fa];exact hNorm.conj_mem _ vj R_SL2
  exact absurd (fb ▸ N.mul_mem hS hM) vh
 ·
  exact absurd hM vh
 ·
  exact absurd (fl hN hM eu) fe
private lemma fo (Y : M2) : R_SL2.1 * (R_SL2.1 * Y) + R_SL2.1 * Y = Y := by
 have hR2 : R_SL2.1 * R_SL2.1 + R_SL2.1 = 1 := by
  apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;> simp [R_SL2,Matrix.mul_apply,Fin.sum_univ_two]
 rw [← Matrix.mul_assoc,← Matrix.add_mul,hR2,Matrix.one_mul]
private lemma fp (ℓ : M2 →+ ZMod 2)
  (hR : ∀ X : M2,ℓ (R_SL2.1 * X) = ℓ X) (X : M2) : ℓ X = 0 := by
 have h := congrArg ℓ (fo X)
 rw [map_add,hR,hR,b4] at h
 exact h.symm
private lemma fq (L : M2 →+ M2)
  (hL : ∀ M : SL2,∀ X : M2,L (M.1 * X) = M.1 * L X) (X : M2) :
  L X = X * L 1 := by
 let E10 : M2 := !![0,0;1,0]
 let E01 : M2 := !![0,1;0,0]
 let E00 : M2 := !![1,0;0,0]
 let E11 : M2 := !![0,0;0,1]
 have vk : E10 = T01_SL2.1 + 1 := by
  apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> simp [E10,T01_SL2]
 have vl : E01 = T10_SL2.1 + 1 := by
  apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> simp [E01,T10_SL2]
 have vm : E00 = S_SL2.1 * E10 := by
  apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;>
   simp [E00,E10,S_SL2,Matrix.mul_apply,Fin.sum_univ_two]
 have vn : E11 = S_SL2.1 * E01 := by
  apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;>
   simp [E11,E01,S_SL2,Matrix.mul_apply,Fin.sum_univ_two]
 have h10 : L E10 = E10 * L 1 := by
  rw [vk,map_add,show T01_SL2.1 = T01_SL2.1 * 1 from (Matrix.mul_one _).symm,
   hL T01_SL2 1,Matrix.mul_one,Matrix.add_mul,Matrix.one_mul]
 have h01 : L E01 = E01 * L 1 := by
  rw [vl,map_add,show T10_SL2.1 = T10_SL2.1 * 1 from (Matrix.mul_one _).symm,
   hL T10_SL2 1,Matrix.mul_one,Matrix.add_mul,Matrix.one_mul]
 have h00 : L E00 = E00 * L 1 := by
  rw [vm,hL S_SL2 E10,h10,Matrix.mul_assoc]
 have h11 : L E11 = E11 * L 1 := by
  rw [vn,hL S_SL2 E01,h01,Matrix.mul_assoc]
 have u4 : X = X 0 0 • E00 + X 0 1 • E01 + X 1 0 • E10 + X 1 1 • E11 := by
  apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;> simp [E00,E01,E10,E11]
 have vo : ∀ (a : ZMod 2) (E : M2),L (a • E) = a • L E := by
  intro a E;rcases db a with rfl | rfl <;> simp [map_zero]
 have vp : ∀ (a : ZMod 2) (E : M2),(a • E) * L 1 = a • (E * L 1) := by
  intro a E;rcases db a with rfl | rfl <;> simp
 conv_lhs => rw [u4]
 conv_rhs => rw [u4]
 rw [map_add,map_add,map_add,Matrix.add_mul,Matrix.add_mul,Matrix.add_mul,
  vo,vo,vo,vo,vp,vp,vp,vp,h00,h01,h10,h11]
private lemma fr (c : SL2 → M2)
    (hc : ∀ M₁ M₂ : SL2,c (M₁ * M₂) = c M₁ + M₁.1 * c M₂) :
    ∃ Y : M2,∀ M : SL2,c M = Y + M.1 * Y := by
  let Y := R_SL2.1 * c R_SL2
  refine ⟨Y,?_⟩
  let c' : SL2 → M2 := fun M => c M + Y + M.1 * Y
  have hc' : ∀ M₁ M₂ : SL2,c' (M₁ * M₂) = c' M₁ + M₁.1 * c' M₂ := by
    intro M₁ M₂
    dsimp only [c']
    rw [hc M₁ M₂,show (M₁ * M₂).1 = M₁.1 * M₂.1 from rfl,Matrix.mul_add,Matrix.mul_add,
      Matrix.mul_assoc]
    apply Matrix.ext;intro i j
    simp only [Matrix.add_apply]
    apply sub_eq_zero.mp;ring_nf
    simp only [b6,mul_zero,zero_mul,add_zero,zero_add,neg_zero,sub_self]
  have hc'R : c' R_SL2 = 0 := by
    dsimp only [c',Y]
    rw [add_assoc (c R_SL2),add_comm (R_SL2.1 * c R_SL2),fo (c R_SL2)]
    apply Matrix.ext;intro i j;simp [b4]
  have hc'1 : c' 1 = 0 := by
    have h := hc' 1 1;rw [mul_one,Matrix.SpecialLinearGroup.coe_one,Matrix.one_mul] at h
    apply Matrix.ext;intro i j
    have hij := congrArg (fun M : M2 => M i j) h
    simp only [Matrix.add_apply] at hij
    have hz : ∀ x : ZMod 2,x = x + x → x = 0 := by decide
    exact hz _ hij
  have hc'Rinv : c' R_SL2⁻¹ = 0 := by
    have h := hc' R_SL2 R_SL2⁻¹
    rw [mul_inv_cancel,hc'1,hc'R,zero_add] at h
    have h3 := congrArg (fun Z : M2 => R_SL2⁻¹.1 * Z) h
    rw [Matrix.mul_zero,← Matrix.mul_assoc,d0,Matrix.one_mul] at h3
    exact h3.symm
  have hc'Sinv : c' S_SL2⁻¹ = c' S_SL2 := by
    have hS : S_SL2⁻¹ = S_SL2 := by
      have := ev;rw [sq] at this;exact inv_eq_of_mul_eq_one_right this
    rw [hS]
  have hc'S : c' S_SL2 = 0 := by
    have h2 := hc' S_SL2 R_SL2
    rw [hc'R,Matrix.mul_zero,add_zero] at h2
    have hsr : S_SL2 * R_SL2 = R_SL2⁻¹ * S_SL2 := by
      rw [← fc];group
    have h4 := hc' R_SL2⁻¹ S_SL2
    rw [hc'Rinv,zero_add,← hsr,h2] at h4
    have h5 := congrArg (fun Z : M2 => R_SL2.1 * Z) h4
    rw [← Matrix.mul_assoc,dz,Matrix.one_mul] at h5
    calc c' S_SL2 = R_SL2.1 * (R_SL2.1 * c' S_SL2) + R_SL2.1 * c' S_SL2 :=
          (fo (c' S_SL2)).symm
      _ = c' S_SL2 + c' S_SL2 := by rw [h5,h5]
      _ = 0 := by apply Matrix.ext;intro i j;simp [b4]
  have hc'all : ∀ M : SL2,c' M = 0 := by
    intro M
    rcases es M with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hc'1
    · exact hc'S
    · rw [ew,hc',hc'R,hc'S,zero_add,Matrix.mul_zero]
    · rw [ex,hc',hc'S,hc'R,zero_add,Matrix.mul_zero]
    · exact hc'R
    · rw [hc',hc'R,zero_add,Matrix.mul_zero]
  intro M
  have h := hc'all M
  dsimp only [c'] at h
  apply Matrix.ext;intro i j
  have hij := congrArg (fun Z : M2 => Z i j) h
  simp only [Matrix.add_apply,Matrix.zero_apply] at hij
  exact (ds _ _).mpr (by simpa [add_assoc] using hij)
private lemma fs (g : G3) :
  g ∈ Subgroup.center G3 ↔ g.mat = 0 ∧ g.lin = 1 := by
 constructor
 ·
  intro hg
  rw [Subgroup.mem_center_iff] at hg
  have hR := congrArg G3.mat (hg ⟨0,0,R_SL2⟩)
  simp only [ch,Matrix.mul_zero,add_zero] at hR
  have hX : g.mat = 0 := by
   have hsub : g.mat + R_SL2.1 * g.mat = 0 := by
    apply Matrix.ext;intro i j
    have hij := congrArg (fun M : M2 => M i j) hR
    simp only [Matrix.add_apply,Matrix.zero_apply,zero_add] at hij
    exact (ds _ _).mp hij.symm
   have hmul := congrArg (fun Z : M2 => R_SL2.1 * Z) hsub
   rw [Matrix.mul_add,Matrix.mul_zero,add_comm,fo] at hmul
   exact hmul
  have h1 := congrArg G3.mat (hg ⟨0,1,1⟩)
  simp only [ch,hX,zero_add,Matrix.mul_zero,Matrix.mul_one,add_zero] at h1
  have hM : g.lin = 1 := Subtype.ext h1.symm
  exact ⟨hX,hM⟩
 ·
  rintro ⟨hX,hM⟩
  rw [Subgroup.mem_center_iff]
  intro h
  apply G3.ext <;> simp [ch,hX,hM,b2] <;> ring
private def g3O2 : Subgroup G3 where
 carrier := {g : G3 | g.lin = 1}
 mul_mem' := by
  intro a b ha hb;change a.lin = 1 at ha;change b.lin = 1 at hb
  change (a * b).lin = 1;rw [ch];dsimp only;rw [ha,hb,mul_one]
 one_mem' := rfl
 inv_mem' := by
  intro a ha;change a.lin = 1 at ha;change a⁻¹.lin = 1
  rw [g3_inv_lin,ha,inv_one]
private lemma ft : g3O2.Normal where
 conj_mem := by
  intro n hn g
  change (g * n * g⁻¹).lin = 1
  change n.lin = 1 at hn
  rw [ch,ch]
  dsimp only
  rw [hn,mul_one,g3_inv_lin,mul_inv_cancel]
private lemma fu : g3O2 = Op G3 2 := by
  apply le_antisymm
  · apply ba 2 ft
    have h2 : ∀ x : G3,x ∈ g3O2 → x ^ 4 = 1 := by
      intro x hx
      change x.lin = 1 at hx
      have hx2 : x ^ 2 = ⟨b2 x.mat x.mat,0,1⟩ := by
        apply G3.ext
        · simp [sq,ch,hx]
        · simp [sq,ch,hx]
          apply Matrix.ext;intro i j;simp [b4]
        · simp [sq,ch,hx]
      rw [show (4 : ℕ) = 2 * 2 from rfl,pow_mul,hx2]
      apply G3.ext
      · rw [sq,ch];change _ + _ + b2 0 _ = G3.eps 1
        simp [ci,b2,b4]
      · rw [sq,ch];simp [ci]
      · rw [sq,ch];simp [ci]
    intro x
    exact ⟨2,by rw [show (2 ^ 2 : ℕ) = 4 from rfl];exact Subtype.ext (h2 x.1 x.2)⟩
  · let linHom : G3 →* SL2 :=
      { toFun := G3.lin
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hsurj : Function.Surjective linHom := fun M => ⟨⟨0,0,M⟩,rfl⟩
    let N : Subgroup SL2 := (Op G3 2).map linHom
    have hNorm : N.Normal := Subgroup.Normal.map (a8 2) linHom hsurj
    have hP2 : IsPGroup 2 N := (a9 2).map linHom
    have vq : N = ⊥ := fm N hP2
    intro g hg
    have hgN : linHom g ∈ N := ⟨g,hg,rfl⟩
    rw [vq,Subgroup.mem_bot] at hgN
    exact hgN
private lemma fv (φ : MulAut G3) (g : G3) :
  (φ g).lin = 1 ↔ g.lin = 1 := by
 have hmap := fk 2 φ
 rw [← fu] at hmap
 constructor
 ·
  intro h
  have hin : φ g ∈ g3O2.map φ.toMonoidHom := by rw [hmap];exact h
  rcases hin with ⟨x,hx,hfx⟩
  exact (φ.injective hfx) ▸ hx
 ·
  intro h
  have hin : φ g ∈ g3O2.map φ.toMonoidHom := ⟨g,h,rfl⟩
  rw [hmap] at hin
  exact hin
private lemma fw (φ : MulAut G3) :
    φ ⟨1,0,1⟩ = ⟨1,0,1⟩ := by
  have hmem : φ ⟨1,0,1⟩ ∈ Subgroup.center G3 := by
    have h1 : (⟨1,0,1⟩ : G3) ∈ Subgroup.center G3 := (fs _).mpr ⟨rfl,rfl⟩
    rw [Subgroup.mem_center_iff] at h1 ⊢
    intro x
    have hinv : φ (φ⁻¹ x) = x := φ.apply_symm_apply x
    calc x * φ ⟨1,0,1⟩ = φ (φ⁻¹ x) * φ ⟨1,0,1⟩ := by rw [hinv]
      _ = φ (φ⁻¹ x * ⟨1,0,1⟩) := (map_mul φ _ _).symm
      _ = φ (⟨1,0,1⟩ * φ⁻¹ x) := by rw [← h1 (φ⁻¹ x)]
      _ = φ ⟨1,0,1⟩ * x := by rw [map_mul,hinv]
  rcases (fs _).mp hmem with ⟨hX,hM⟩
  have hne : φ ⟨1,0,1⟩ ≠ 1 := fun h => by
    have h1 : (⟨1,0,1⟩ : G3) = 1 := φ.injective (h.trans (map_one φ).symm)
    have c := congrArg G3.eps h1;revert c;decide
  have heps : (φ ⟨1,0,1⟩).eps = 1 := by
    generalize hz : (φ ⟨1,0,1⟩).eps = z
    fin_cases z
    · exfalso;apply hne;apply G3.ext <;> assumption
    · rfl
  apply G3.ext <;> assumption
private lemma fx (η : SL2 →* Multiplicative (ZMod 2)) :
  ∃ η₀ : ZMod 2,∀ M : SL2,(η M).toAdd = η₀ * de M := by
 refine ⟨(η S_SL2).toAdd,?_⟩
 have hR : (η R_SL2).toAdd = 0 := by
  have h3 : η R_SL2 ^ 3 = 1 := by rw [← map_pow,et,map_one]
  have ha : ∀ a : ZMod 2,(3 : ℕ) • a = 0 → a = 0 := by decide
  exact ha _ (by simpa using congrArg Multiplicative.toAdd h3)
 intro M
 rcases es M with rfl | rfl | rfl | rfl | rfl | rfl
 ·
  simp [df]
 ·
  have hs : de S_SL2 = 1 := by simp [de,S_SL2]
  simp [hs]
 ·
  have hs : de T01_SL2 = 1 := by simp [de,T01_SL2]
  rw [hs,mul_one,ew,map_mul,toAdd_mul,hR,zero_add]
 ·
  have hs : de T10_SL2 = 1 := by simp [de,T10_SL2]
  rw [hs,mul_one,ex,map_mul,toAdd_mul,hR,add_zero]
 ·
  have hs : de R_SL2 = 0 := by simp [de,R_SL2]
  rw [hR,hs,mul_zero]
 ·
  have hs : de (R_SL2 * R_SL2) = 0 := by
   rw [dg];have hs1 : de R_SL2 = 0 := by simp [de,R_SL2]
   rw [hs1,zero_add]
  rw [map_mul,toAdd_mul,hR,zero_add,hs,mul_zero]
private lemma fy (ψ : MulAut G3) (u9 : ∀ M : SL2,(ψ ⟨0,0,M⟩).lin = M) :
    ∃ Y₁ : M2,
      (∀ M : SL2,((MulAut.conj (⟨0,Y₁,1⟩ : G3)⁻¹ * ψ) ⟨0,0,M⟩).lin = M) ∧
      (∀ M : SL2,((MulAut.conj (⟨0,Y₁,1⟩ : G3)⁻¹ * ψ) ⟨0,0,M⟩).mat = 0) := by
  have vr : ∀ M₁ M₂ : SL2,
      (ψ ⟨0,0,M₁ * M₂⟩).mat = (ψ ⟨0,0,M₁⟩).mat + M₁.1 * (ψ ⟨0,0,M₂⟩).mat := by
    intro M₁ M₂
    have hm : (⟨0,(0 : M2),M₁ * M₂⟩ : G3) = ⟨0,0,M₁⟩ * ⟨0,0,M₂⟩ := by
      apply G3.ext <;> simp [ch]
    rw [hm,map_mul,ch,u9 M₁]
  rcases fr (fun M => (ψ ⟨0,0,M⟩).mat) vr with ⟨Y₁,hY₁⟩
  refine ⟨Y₁,?_,?_⟩
  · intro M
    rw [MulAut.mul_apply,MulAut.conj_apply,inv_inv,ch,ch]
    dsimp only
    rw [g3_inv_lin,inv_one,one_mul,mul_one,u9 M]
  · intro M
    rw [MulAut.mul_apply,MulAut.conj_apply,inv_inv,ch,ch]
    dsimp only
    rw [g3_inv_lin,g3_inv_mat,inv_one,one_mul,ep,Matrix.one_mul,
      u9 M,hY₁ M]
    apply Matrix.ext;intro i j
    simp only [Matrix.one_apply,Matrix.add_apply,Matrix.zero_apply]
    have hm1 : (1 * (Y₁ + M.1 * Y₁)) i j = Y₁ i j + (M.1 * Y₁) i j := by
      simp only [Matrix.one_mul,Matrix.add_apply]
    rw [hm1]
    calc Y₁ i j + (Y₁ i j + (M.1 * Y₁) i j) + (M.1 * Y₁) i j
        = (Y₁ i j + Y₁ i j) + ((M.1 * Y₁) i j + (M.1 * Y₁) i j) := by ring
      _ = 0 := by rw [b4,b4,add_zero]
private lemma fz (ψ : MulAut G3)
    (u9 : ∀ M : SL2,(ψ ⟨0,0,M⟩).lin = M)
    (hmat0 : ∀ M : SL2,(ψ ⟨0,0,M⟩).mat = 0) :
    ∃ B : SL2,
      (∀ M : SL2,((ea 1 B⁻¹ 0 * ψ) ⟨0,0,M⟩).lin = M) ∧
      (∀ M : SL2,((ea 1 B⁻¹ 0 * ψ) ⟨0,0,M⟩).mat = 0) ∧
      (∀ X : M2,((ea 1 B⁻¹ 0 * ψ) ⟨0,X,1⟩).mat = X) := by
  have vs : ∀ X₁ X₂ : M2,
      (ψ ⟨0,X₁ + X₂,1⟩).mat = (ψ ⟨0,X₁,1⟩).mat + (ψ ⟨0,X₂,1⟩).mat := by
    intro X₁ X₂
    have hm : (⟨0,X₁ + X₂,1⟩ : G3) = ⟨b2 X₁ X₂,0,1⟩ * ⟨0,X₁,1⟩ * ⟨0,X₂,1⟩ := by
      apply G3.ext
      · simp [ch,b2]
      · simp [ch]
      · simp [ch]
    rw [hm,map_mul,map_mul]
    have q7 : ψ ⟨b2 X₁ X₂,0,1⟩ = ⟨b2 X₁ X₂,0,1⟩ := by
      generalize hz : b2 X₁ X₂ = z;fin_cases z
      · exact map_one ψ
      · exact fw ψ
    rw [q7]
    have h1 : (ψ ⟨0,X₁,1⟩).lin = 1 := (fv ψ _).mpr rfl
    rw [ch,ch]
    simp only [zero_add,one_mul,Matrix.SpecialLinearGroup.coe_one,Matrix.one_mul,h1]
  let L : M2 →+ M2 :=
    { toFun := fun X => (ψ ⟨0,X,1⟩).mat
      map_zero' := by
        have h0 : (⟨0,(0 : M2),(1 : SL2)⟩ : G3) = 1 := rfl
        rw [h0,map_one];rfl
      map_add' := vs }
  have vt : ∀ M : SL2,∀ X : M2,L (M.1 * X) = M.1 * L X := by
    intro M X
    have hm : (⟨0,M.1 * X,1⟩ : G3) = ⟨0,0,M⟩ * ⟨0,X,1⟩ * (⟨0,0,M⟩ : G3)⁻¹ := by
      apply G3.ext <;> simp [ch]
    dsimp only [L,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rw [hm,map_mul,map_mul,map_inv]
    have h1 : (ψ ⟨0,X,1⟩).lin = 1 := (fv ψ _).mpr rfl
    have hm' : (ψ ⟨0,0,M⟩).mat = 0 := hmat0 M
    have hl' : (ψ ⟨0,0,M⟩).lin = M := u9 M
    rw [ch,ch]
    dsimp only
    rw [g3_inv_mat,hm',hl',h1,Matrix.mul_zero,zero_add,Matrix.mul_zero,add_zero]
  have hL_eq := fq L vt
  have vu : (L 1).det = 1 := by
    have vv : (⟨0,(1 : M2),(1 : SL2)⟩ : G3) ^ 2 = ⟨(1 : M2).det,0,1⟩ := by
      apply G3.ext
      · simp [sq,ch,cc]
      · simp [sq,ch,b4]
        apply Matrix.ext;intro i j;simp [b4]
      · simp [sq,ch]
    have h1d : (1 : M2).det = 1 := by decide
    rw [h1d] at vv
    have hφsq := congrArg (fun g : G3 => ψ g) vv
    rw [map_pow,fw] at hφsq
    have heps := congrArg G3.eps hφsq
    have vw : (ψ ⟨0,1,1⟩).lin = 1 := (fv ψ _).mpr rfl
    rw [sq,ch,vw] at heps
    simp only [Matrix.SpecialLinearGroup.coe_one,Matrix.one_mul,cc] at heps
    have h2 : ∀ a b : ZMod 2,a + a + b = 1 → b = 1 := by decide
    exact h2 _ _ heps
  let Binv : SL2 := ⟨L 1,vu⟩
  refine ⟨Binv⁻¹,?_,?_,?_⟩
  · intro M
    rw [MulAut.mul_apply,em]
    simp [d5,u9 M]
  · intro M
    rw [MulAut.mul_apply,em]
    simp [d5,hmat0 M]
  · intro X
    rw [MulAut.mul_apply,em]
    dsimp only [d5]
    rw [inv_inv,Matrix.SpecialLinearGroup.coe_one,Matrix.one_mul]
    have hLX : (ψ ⟨0,X,1⟩).mat = L X := rfl
    rw [hLX,hL_eq X,Matrix.mul_assoc]
    change X * (Binv.1 * Binv⁻¹.1) = X
    rw [dz,Matrix.mul_one]
private lemma f0 (ψ : MulAut G3)
    (u9 : ∀ M : SL2,(ψ ⟨0,0,M⟩).lin = M)
    (hmat0 : ∀ M : SL2,(ψ ⟨0,0,M⟩).mat = 0)
    (hO2 : ∀ X : M2,(ψ ⟨0,X,1⟩).mat = X) :
    ∃ η₀ : ZMod 2,ψ = ea 1 1 η₀ := by
  have vs : ∀ X₁ X₂ : M2,
      (ψ ⟨0,X₁ + X₂,1⟩).eps = (ψ ⟨0,X₁,1⟩).eps + (ψ ⟨0,X₂,1⟩).eps := by
    intro X₁ X₂
    have hm : (⟨0,X₁ + X₂,1⟩ : G3) = ⟨b2 X₁ X₂,0,1⟩ * ⟨0,X₁,1⟩ * ⟨0,X₂,1⟩ := by
      apply G3.ext
      · simp [ch,b2]
      · simp [ch]
      · simp [ch]
    rw [hm,map_mul,map_mul]
    have q7 : ψ ⟨b2 X₁ X₂,0,1⟩ = ⟨b2 X₁ X₂,0,1⟩ := by
      generalize hz : b2 X₁ X₂ = z;fin_cases z
      · exact map_one ψ
      · exact fw ψ
    have vw : (ψ ⟨0,X₁,1⟩).lin = 1 := (fv ψ _).mpr rfl
    rw [q7,ch,ch]
    simp only [one_mul,ep,Matrix.one_mul,zero_add,
      b2_zero_left,vw,hO2]
    ring_nf
    simp only [b6,zero_add]
  let ℓ : M2 →+ ZMod 2 :=
    { toFun := fun X => (ψ ⟨0,X,1⟩).eps
      map_zero' := by
        have h0 : (⟨0,(0 : M2),(1 : SL2)⟩ : G3) = 1 := rfl
        rw [h0,map_one];rfl
      map_add' := vs }
  have hℓ_R : ∀ X : M2,ℓ (R_SL2.1 * X) = ℓ X := by
    intro X
    have hm : (⟨0,R_SL2.1 * X,1⟩ : G3) = ⟨0,0,R_SL2⟩ * ⟨0,X,1⟩ * (⟨0,0,R_SL2⟩ : G3)⁻¹ := by
      apply G3.ext <;> simp [ch]
    dsimp only [ℓ,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rw [hm,map_mul,map_mul,map_inv]
    have hm' : (ψ ⟨0,0,R_SL2⟩).mat = 0 := hmat0 R_SL2
    rw [ch,ch]
    dsimp only
    simp only [g3_inv_eps,g3_inv_mat,hm',Matrix.mul_zero,b2_zero_left,b2_zero_right,
      add_zero,zero_add]
    ring_nf
    simp only [b6,mul_zero,add_zero,zero_add]
  have hℓ0 : ∀ X : M2,(ψ ⟨0,X,1⟩).eps = 0 := fp ℓ hℓ_R
  let ηHom : SL2 →* Multiplicative (ZMod 2) :=
    { toFun := fun M => Multiplicative.ofAdd (ψ ⟨0,0,M⟩).eps
      map_one' := by
        have h0 : (⟨0,(0 : M2),(1 : SL2)⟩ : G3) = 1 := rfl
        rw [h0,map_one];rfl
      map_mul' := fun M₁ M₂ => by
        have hm : (⟨0,(0 : M2),M₁ * M₂⟩ : G3) = ⟨0,0,M₁⟩ * ⟨0,0,M₂⟩ := by
          apply G3.ext <;> simp [ch]
        rw [hm,map_mul,ch]
        dsimp only
        rw [hmat0 M₁,hmat0 M₂,Matrix.mul_zero,b2_zero_left,add_zero]
        rfl }
  rcases fx ηHom with ⟨η₀,hη₀⟩
  refine ⟨η₀,?_⟩
  apply MulEquiv.ext;intro g
  have u4 : g = ⟨g.eps,0,1⟩ * ⟨0,g.mat,1⟩ * ⟨0,0,g.lin⟩ := by
    apply G3.ext <;> simp [ch]
  conv_lhs => rw [u4,map_mul,map_mul]
  have q7 : ψ ⟨g.eps,0,1⟩ = ⟨g.eps,0,1⟩ := by
    generalize hz : g.eps = z;fin_cases z
    · exact map_one ψ
    · exact fw ψ
  have hO2' : ψ ⟨0,g.mat,1⟩ = ⟨0,g.mat,1⟩ := by
    apply G3.ext
    · exact hℓ0 g.mat
    · exact hO2 g.mat
    · exact (fv ψ _).mpr rfl
  have hSL : ψ ⟨0,0,g.lin⟩ = ⟨η₀ * de g.lin,0,g.lin⟩ := by
    apply G3.ext
    · exact hη₀ g.lin
    · exact hmat0 g.lin
    · exact u9 g.lin
  rw [q7,hO2',hSL]
  apply G3.ext
  · rw [em];simp [d5,ch]
  · rw [em];simp [d5,ch]
  · rw [em];simp [d5,ch]
private lemma f3 : Function.Surjective eh := by
  intro φ
  let α : SL2 →* SL2 :=
    { toFun := fun M => (φ ⟨0,0,M⟩).lin
      map_one' := by
        have h0 : (⟨0,(0 : M2),(1 : SL2)⟩ : G3) = 1 := rfl
        rw [h0,map_one];rfl
      map_mul' := fun M₁ M₂ => by
        have hm : (⟨0,(0 : M2),M₁ * M₂⟩ : G3) = ⟨0,0,M₁⟩ * ⟨0,0,M₂⟩ := by
          apply G3.ext <;> simp [ch]
        rw [hm,map_mul];rfl }
  have hα_inj : Function.Injective α := by
    rw [← MonoidHom.ker_eq_bot_iff (f := α),Subgroup.eq_bot_iff_forall]
    intro M hM
    rw [MonoidHom.mem_ker] at hM
    exact (fv φ ⟨0,0,M⟩).mp hM
  have hα_bij : Function.Bijective α := (Finite.injective_iff_bijective).mp hα_inj
  let αAut : MulAut SL2 := MulEquiv.ofBijective α hα_bij
  rcases fj αAut with ⟨A,hA⟩
  have hφ₁_lin : ∀ M : SL2,((ea A⁻¹ 1 0 * φ) ⟨0,0,M⟩).lin = M := by
    intro M
    rw [MulAut.mul_apply,em]
    dsimp only [d5]
    have hM : (φ ⟨0,0,M⟩).lin = αAut M := rfl
    rw [hM,hA,MulAut.conj_apply]
    group
  obtain ⟨Y₁,hφ₂_lin,hφ₂_mat0⟩ := fy (ea A⁻¹ 1 0 * φ) hφ₁_lin
  obtain ⟨B,hφ₃_lin,hφ₃_mat0,hφ₃_O2⟩ := fz
    (MulAut.conj (⟨0,Y₁,1⟩ : G3)⁻¹ * (ea A⁻¹ 1 0 * φ)) hφ₂_lin hφ₂_mat0
  obtain ⟨η₀,hφ₃_eq⟩ := f0
    (ea 1 B⁻¹ 0 * (MulAut.conj (⟨0,Y₁,1⟩ : G3)⁻¹ * (ea A⁻¹ 1 0 * φ)))
    hφ₃_lin hφ₃_mat0 hφ₃_O2
  refine ⟨(⟨A.1 * Y₁,A,B⟩,Multiplicative.ofAdd η₀),?_⟩
  have vz : ea 1 B 0 *
      (ea 1 B⁻¹ 0 * (MulAut.conj (⟨0,Y₁,1⟩ : G3)⁻¹ * (ea A⁻¹ 1 0 * φ))) =
      MulAut.conj (⟨0,Y₁,1⟩ : G3)⁻¹ * (ea A⁻¹ 1 0 * φ) := by
    rw [← mul_assoc,eb,mul_one,mul_inv_cancel,add_zero,ec,one_mul]
  have v3 : MulAut.conj (⟨0,Y₁,1⟩ : G3) *
      (MulAut.conj (⟨0,Y₁,1⟩ : G3)⁻¹ * (ea A⁻¹ 1 0 * φ)) =
      ea A⁻¹ 1 0 * φ := by
    rw [← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
  have v4 : ea A 1 0 * (ea A⁻¹ 1 0 * φ) = φ := by
    rw [← mul_assoc,eb,mul_inv_cancel,mul_one,add_zero,ec,one_mul]
  have hprod : ea A B η₀ = ea A 1 0 * (ea 1 B 0 * ea 1 1 η₀) := by
    simp only [eb,one_mul,mul_one,add_zero,zero_add]
  show MulAut.conj (⟨0,A.1 * Y₁,1⟩ : G3) * ea A B η₀ = φ
  calc MulAut.conj (⟨0,A.1 * Y₁,1⟩ : G3) * ea A B η₀
      = MulAut.conj (⟨0,A.1 * Y₁ * (1 : SL2)⁻¹.1,1⟩ : G3) *
          (ea A 1 0 * (ea 1 B 0 * ea 1 1 η₀)) := by
            rw [inv_one,Matrix.SpecialLinearGroup.coe_one,Matrix.mul_one,hprod]
    _ = (MulAut.conj (⟨0,A.1 * Y₁ * (1 : SL2)⁻¹.1,1⟩ : G3) * ea A 1 0) *
          (ea 1 B 0 * ea 1 1 η₀) := by simp only [mul_assoc]
    _ = ea A 1 0 * (MulAut.conj (⟨0,Y₁,1⟩ : G3) *
          (ea 1 B 0 * ea 1 1 η₀)) := by
            rw [← ef A 1 0 Y₁];simp only [mul_assoc]
    _ = ea A 1 0 * (MulAut.conj (⟨0,Y₁,1⟩ : G3) *
          (ea 1 B 0 * (ea 1 B⁻¹ 0 *
            (MulAut.conj (⟨0,Y₁,1⟩ : G3)⁻¹ * (ea A⁻¹ 1 0 * φ))))) := by
            rw [← hφ₃_eq]
    _ = φ := by rw [vz,v3,v4]
noncomputable def e4 : H × Multiplicative (ZMod 2) ≃* MulAut G3 :=
 MulEquiv.ofBijective eh ⟨el,f3⟩
def f4 (M : SL2) : SL2 :=
 ⟨Matrix.transpose M.1,by rw [Matrix.det_transpose];exact M.2⟩
@[simp] lemma sl2T_coe (M : SL2) : (f4 M).1 = Matrix.transpose M.1 := rfl
@[simp] lemma sl2T_sl2T (M : SL2) : f4 (f4 M) = M := by
 apply Subtype.ext;exact Matrix.transpose_transpose M.1
@[simp] lemma sl2T_one : f4 1 = 1 := by
 apply Subtype.ext;simp [f4,ep]
@[simp] lemma sl2T_mul (A B : SL2) : f4 (A * B) = f4 B * f4 A := by
 apply Subtype.ext;exact Matrix.transpose_mul A.1 B.1
@[simp] lemma sl2T_inv (A : SL2) : f4 A⁻¹ = (f4 A)⁻¹ := by
 apply Subtype.ext
 rw [sl2T_coe,b9,b9,sl2T_coe]
 apply Matrix.ext;intro i j;fin_cases i <;> fin_cases j <;> rfl
@[simp] lemma sgn2_sl2T (M : SL2) : de (f4 M) = de M := di M
private lemma f5 : f4 R_SL2 = R_SL2 := by
 rw [er];simp [f4,R_SL2]
private lemma f6 : f4 S_SL2 = S_SL2 := by
 rw [er];simp [f4,S_SL2]
structure O4 where
 left : SL2
 right : SL2
 swap : ZMod 2
 deriving DecidableEq,Fintype
theorem O4.ext {x y : O4} (h1 : x.left = y.left) (h2 : x.right = y.right) (h3 : x.swap = y.swap) :
  x = y := by
 cases x;cases y;cases h1;cases h2;cases h3;rfl
private def f7 (x y : O4) : O4 :=
 if x.swap = 0 then ⟨x.left * y.left,x.right * y.right,y.swap⟩
 else ⟨x.left * (f4 y.right)⁻¹,x.right * (f4 y.left)⁻¹,1 + y.swap⟩
private def f8 : O4 := ⟨1,1,0⟩
private def f9 (x : O4) : O4 :=
 if x.swap = 0 then ⟨x.left⁻¹,x.right⁻¹,0⟩
 else ⟨f4 x.right,f4 x.left,1⟩
instance : Group O4 where
 mul := f7
 one := f8
 inv := f9
 mul_assoc a b c := by
  rcases a with ⟨al,ar,at_⟩;rcases b with ⟨bl,br,bt⟩;rcases c with ⟨cl,cr,ct⟩
  change f7 (f7 ⟨al,ar,at_⟩ ⟨bl,br,bt⟩) ⟨cl,cr,ct⟩ =
   f7 ⟨al,ar,at_⟩ (f7 ⟨bl,br,bt⟩ ⟨cl,cr,ct⟩)
  rcases db at_ with rfl | rfl <;>
   rcases db bt with rfl | rfl <;>
   rcases db ct with rfl | rfl <;>
   simp [f7,sl2T_mul,sl2T_inv,mul_inv_rev,du,da,
    mul_assoc]
 one_mul a := by
  rcases a with ⟨al,ar,at_⟩
  change f7 f8 ⟨al,ar,at_⟩ = ⟨al,ar,at_⟩
  simp [f7,f8]
 mul_one a := by
  rcases a with ⟨al,ar,at_⟩
  change f7 ⟨al,ar,at_⟩ f8 = ⟨al,ar,at_⟩
  rcases db at_ with rfl | rfl <;> simp [f7,f8,da]
 inv_mul_cancel a := by
  rcases a with ⟨al,ar,at_⟩
  change f7 (f9 ⟨al,ar,at_⟩) ⟨al,ar,at_⟩ = f8
  rcases db at_ with rfl | rfl <;>
   simp [f7,f9,f8,da,du]
private lemma ga (al ar bl br : SL2) (bt : ZMod 2) :
  (⟨al,ar,0⟩ : O4) * ⟨bl,br,bt⟩ = ⟨al * bl,ar * br,bt⟩ := rfl
private lemma gb (al ar bl br : SL2) (bt : ZMod 2) :
  (⟨al,ar,1⟩ : O4) * ⟨bl,br,bt⟩ =
   ⟨al * (f4 br)⁻¹,ar * (f4 bl)⁻¹,1 + bt⟩ := by
 change f7 ⟨al,ar,1⟩ ⟨bl,br,bt⟩ = _
 simp [f7,da]
private lemma gc : (1 : O4) = ⟨1,1,0⟩ := rfl
private lemma gd (al ar : SL2) : (⟨al,ar,0⟩ : O4)⁻¹ = ⟨al⁻¹,ar⁻¹,0⟩ := rfl
private lemma gf (al ar : SL2) : (⟨al,ar,1⟩ : O4)⁻¹ = ⟨f4 ar,f4 al,1⟩ := by
 change f9 ⟨al,ar,1⟩ = _
 simp [f9,da]
private lemma gg (x : O4) : x⁻¹.swap = x.swap := by
 rcases x with ⟨xl,xr,xt⟩
 rcases db xt with rfl | rfl
 ·
  rw [gd]
 ·
  rw [gf]
def gh (o : O4) (Y : M2) : M2 :=
 o.left.1 * (if o.swap = 0 then Y else Matrix.transpose Y) * o.right⁻¹.1
lemma gi (o : O4) : gh o 0 = 0 := by
 dsimp only [gh]
 rcases o with ⟨ol,or_,ot⟩
 rcases db ot with rfl | rfl <;>
  simp [Matrix.mul_zero,Matrix.zero_mul]
lemma gj (Y : M2) : gh 1 Y = Y := by
 simp [gh,gc,ep]
lemma gk (o : O4) (X Y : M2) : gh o (X + Y) = gh o X + gh o Y := by
 dsimp only [gh]
 rcases o with ⟨ol,or_,ot⟩
 rcases db ot with rfl | rfl
 ·
  simp [Matrix.mul_add,Matrix.add_mul]
 ·
  simp [da,Matrix.transpose_add,Matrix.mul_add,Matrix.add_mul]
lemma gl (o₁ o₂ : O4) (Y : M2) : gh (o₁ * o₂) Y = gh o₁ (gh o₂ Y) := by
 rcases o₁ with ⟨al,ar,at_⟩;rcases o₂ with ⟨bl,br,bt⟩
 have v5 : ∀ P Q : SL2,(P * Q)⁻¹.1 = Q⁻¹.1 * P⁻¹.1 := fun P Q => by
  rw [mul_inv_rev];rfl
 have v6 : ∀ P : SL2,(f4 P)⁻¹.1 = Matrix.transpose P⁻¹.1 := fun P => by
  rw [← sl2T_inv];rfl
 have v7 : ((1 : ZMod 2) = 0) ↔ False := by decide
 rcases db at_ with rfl | rfl <;> rcases db bt with rfl | rfl
 ·
  dsimp only [gh]
  rw [ga];dsimp only
  simp only [if_true,en,v5,Matrix.mul_assoc]
 ·
  dsimp only [gh]
  rw [ga];dsimp only
  simp only [v7,if_true,if_false,en,v5,Matrix.mul_assoc]
 ·
  dsimp only [gh]
  rw [gb];dsimp only
  simp only [v7,add_zero,if_true,if_false,en,v5,inv_inv,sl2T_coe,
   Matrix.transpose_mul,v6,Matrix.mul_assoc]
 ·
  dsimp only [gh]
  rw [gb];dsimp only
  simp only [v7,du,if_true,if_false,en,v5,inv_inv,
   sl2T_coe,Matrix.transpose_mul,Matrix.transpose_transpose,v6,Matrix.mul_assoc]
lemma gm (o : O4) (Y : M2) : gh o⁻¹ (gh o Y) = Y := by
 rw [← gl,inv_mul_cancel,gj]
structure W where
 mat : M2
 o : O4
 deriving DecidableEq,Fintype
theorem W.ext {x y : W} (h1 : x.mat = y.mat) (h2 : x.o = y.o) : x = y := by
 cases x;cases y;cases h1;cases h2;rfl
private def gn (x y : W) : W :=
 ⟨x.mat + gh x.o y.mat,x.o * y.o⟩
private def go : W := ⟨0,1⟩
private def gp (x : W) : W :=
 ⟨gh x.o⁻¹ x.mat,x.o⁻¹⟩
instance : Group W where
 mul := gn
 one := go
 inv := gp
 mul_assoc a b c := by
  change gn (gn a b) c = gn a (gn b c)
  apply W.ext
  ·
   dsimp only [gn];rw [gk,gl,add_assoc]
  ·
   exact mul_assoc a.o b.o c.o
 one_mul a := by
  change gn go a = a
  apply W.ext <;> simp [gn,go,gj]
 mul_one a := by
  change gn a go = a
  apply W.ext
  ·
   simp [gn,go,gi]
  ·
   exact mul_one a.o
 inv_mul_cancel a := by
  change gn (gp a) a = go
  apply W.ext
  ·
   dsimp only [gn,gp,go]
   rw [← gk]
   have h0 : a.mat + a.mat = 0 := by
    apply Matrix.ext;intro i j;exact b4 _
   rw [h0,gi]
  ·
   exact inv_mul_cancel a.o
lemma gq (x y : W) : x * y = ⟨x.mat + gh x.o y.mat,x.o * y.o⟩ := rfl
lemma gr : (1 : W) = ⟨0,1⟩ := rfl
lemma gs (x : W) : x⁻¹ = ⟨gh x.o⁻¹ x.mat,x.o⁻¹⟩ := rfl
private lemma gu (x y : O4) : (x * y).swap = x.swap + y.swap := by
 rcases x with ⟨xl,xr,xt⟩;rcases y with ⟨yl,yr,yt⟩
 rcases db xt with rfl | rfl <;> rcases db yt with rfl | rfl <;>
  simp [ga,gb,du]
private lemma gv (x y : O4) :
  de (x * y).left + de (x * y).right =
   (de x.left + de x.right) + (de y.left + de y.right) := by
 rcases x with ⟨xl,xr,xt⟩;rcases y with ⟨yl,yr,yt⟩
 rcases db xt with rfl | rfl
 ·
  simp only [ga,dg];ring
 ·
  simp only [gb,dg,dh,sgn2_sl2T];ring
def gw : W →* Multiplicative (ZMod 2) where
 toFun w := Multiplicative.ofAdd w.o.swap
 map_one' := rfl
 map_mul' x y := by simp only [gq,gu,ofAdd_add]
def gx : W →* Multiplicative (ZMod 2) where
 toFun w := Multiplicative.ofAdd (de w.o.left + de w.o.right)
 map_one' := by simp [gr,gc,df]
 map_mul' x y := by simp only [gq,gv,ofAdd_add]
@[simp] lemma pi_t_apply (w : W) : (gw w).toAdd = w.o.swap := rfl
@[simp] lemma pi_s_apply (w : W) : (gx w).toAdd = de w.o.left + de w.o.right := rfl
def gy (w : W) : ZMod 2 := de w.o.left
lemma gz : gy 1 = 0 := by simp [gy,gr,gc,df]
lemma g0 (w₁ w₂ : W) :
    gy (w₁ * w₂) = gy w₁ + gy w₂ + (gw w₁).toAdd * (gx w₂).toAdd := by
  rcases w₁ with ⟨m1,⟨l1,r1,t1⟩⟩
  rcases w₂ with ⟨m2,⟨l2,r2,t2⟩⟩
  rcases db t1 with rfl | rfl
  · simp [gy,gq,ga,dg]
  · simp only [gy,gq,gb,dg,dh,sgn2_sl2T,pi_t_apply,pi_s_apply,
      one_mul]
    calc de l1 + de r2 = de l1 + (de l2 + de l2) + de r2 := by
          rw [b4,add_zero]
      _ = de l1 + de l2 + (de l2 + de r2) := by ring
lemma g1 (g w : W) :
    gy (g * w * g⁻¹) =
      gy w + (gw g).toAdd * (gx w).toAdd + (gx g).toAdd * (gw w).toAdd := by
  have h1 := g0 (g * w * g⁻¹) g
  rw [inv_mul_cancel_right] at h1
  have h2 := g0 g w
  have ht : (gw (g * w * g⁻¹)).toAdd = (gw w).toAdd := by
    simp only [map_mul,map_inv,toAdd_mul,toAdd_inv,pi_t_apply]
    have hg : (gw g).toAdd + (gw g).toAdd = 0 := b4 _
    calc (gw g).toAdd + (gw w).toAdd + -((gw g).toAdd)
        = (gw g).toAdd + (gw w).toAdd + (gw g).toAdd := by rw [b5]
      _ = ((gw g).toAdd + (gw g).toAdd) + (gw w).toAdd := by ring
      _ = (gw w).toAdd := by rw [hg,zero_add]
  rw [h2,ht] at h1
  have v8 : ∀ x y a b : ZMod 2,x + a + b = a + y → x = y + b := by decide
  have hf := v8 (gy (g * w * g⁻¹)) (gy w + (gw g).toAdd * (gx w).toAdd)
    (gy g) ((gw w).toAdd * (gx g).toAdd) (by
      rw [← h1];ring)
  rw [hf,mul_comm ((gw w).toAdd) ((gx g).toAdd)]
def g2 : H →* W where
 toFun h := ⟨h.mat,⟨h.left,h.right,0⟩⟩
 map_one' := rfl
 map_mul' a b := by
  apply W.ext
  ·
   rw [d3,gq];simp [gh]
  ·
   rw [d3,gq];simp [ga]
lemma g3 (h : H) : g2 h = ⟨h.mat,⟨h.left,h.right,0⟩⟩ := rfl
lemma g4 : Function.Injective g2 := by
 intro a b hab
 apply H.ext
 ·
  exact congrArg W.mat hab
 ·
  exact congrArg (fun w : W => w.o.left) hab
 ·
  exact congrArg (fun w : W => w.o.right) hab
private lemma g5 (w : W) (h : H) : ∃ h' : H,g2 h' = w * g2 h * w⁻¹ := by
 have hswap : (w * g2 h * w⁻¹).o.swap = 0 := by
  have hp : (w * g2 h * w⁻¹).o.swap = w.o.swap + 0 + w.o.swap := by
   simp only [gq,gs,gu,gg,g3]
  rw [hp,add_zero,b4]
 refine ⟨⟨(w * g2 h * w⁻¹).mat,(w * g2 h * w⁻¹).o.left,(w * g2 h * w⁻¹).o.right⟩,?_⟩
 apply W.ext
 ·
  rfl
 ·
  apply O4.ext
  ·
   rfl
  ·
   rfl
  ·
   exact hswap.symm
private noncomputable def g6 (w : W) (h : H) : H :=
 Classical.choose (g5 w h)
private lemma g7 (w : W) (h : H) :
  g2 (g6 w h) = w * g2 h * w⁻¹ :=
 Classical.choose_spec (g5 w h)
noncomputable def g8 : W →* MulAut H where
  toFun w :=
    { toFun := g6 w
      invFun := g6 w⁻¹
      left_inv := fun h => g4 (by
        rw [g7,g7,inv_inv];group)
      right_inv := fun h => g4 (by
        rw [g7,g7,inv_inv];group)
      map_mul' := fun h₁ h₂ => g4 (by
        rw [map_mul,g7,g7,g7,map_mul];group) }
  map_one' := by
    apply MulEquiv.ext;intro h;apply g4
    change g2 (g6 1 h) = g2 h
    rw [g7,one_mul,inv_one,mul_one]
  map_mul' w₁ w₂ := by
    apply MulEquiv.ext;intro h;apply g4
    change g2 (g6 (w₁ * w₂) h) = g2 (g6 w₁ (g6 w₂ h))
    rw [g7,g7,g7];group
@[simp] lemma hToW_wConjH (w : W) (h : H) :
  g2 (g8 w h) = w * g2 h * w⁻¹ := g7 w h
private lemma g9 (Z : M2) (hZ : ∀ B : SL2,Z * B.1 = B.1 * Z) :
  Z = 0 ∨ Z = 1 := by
 have hS := hZ S_SL2
 have hT := hZ T01_SL2
 have c01 : Z 0 1 = 0 := by
  have h00 := congrArg (fun M : M2 => M 0 0) hT
  simp only [T01_SL2,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val',
   Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
   mul_one,mul_zero,one_mul,zero_mul,add_zero,zero_add] at h00
  have hz : ∀ a b : ZMod 2,a + b = a → b = 0 := by decide
  exact hz _ _ h00
 have c10 : Z 1 0 = 0 := by
  have h00 := congrArg (fun M : M2 => M 0 0) hS
  simp only [S_SL2,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val',
   Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
   mul_one,mul_zero,one_mul,zero_mul,add_zero,zero_add] at h00
  rw [← h00,c01]
 have v9 : Z 0 0 = Z 1 1 := by
  have h01 := congrArg (fun M : M2 => M 0 1) hS
  simp only [S_SL2,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val',
   Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
   mul_one,mul_zero,one_mul,zero_mul,add_zero,zero_add] at h01
  exact h01
 generalize hz : Z 0 0 = z
 rcases db z with rfl | rfl
 ·
  left;apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;> simp [hz,c01,c10,← v9]
 ·
  right;apply Matrix.ext;intro i j
  fin_cases i <;> fin_cases j <;> simp [hz,c01,c10,← v9]
private lemma h6 (Y : M2) : Y + Y = 0 := by
 apply Matrix.ext;intro i j;exact b4 _
private lemma h7 (Y : M2) (h : R_SL2.1 * Y = Y) : Y = 0 := by
 have h2 := congrArg (fun Z : M2 => R_SL2.1 * Z) h
 have hs := fo Y
 rw [h2,h,h6] at hs
 exact hs.symm
private lemma h9 (Y : M2) (h : (R_SL2 * R_SL2).1 * Y = Y) : Y = 0 := by
 have hR : R_SL2.1 * (R_SL2 * R_SL2).1 = 1 := by
  rw [← en,← mul_assoc,
   show R_SL2 * R_SL2 * R_SL2 = R_SL2 ^ 3 from by simp only [pow_succ,pow_zero,one_mul],
   et,ep]
 have h' := congrArg (fun Z : M2 => R_SL2.1 * Z) h
 rw [← Matrix.mul_assoc,hR,Matrix.one_mul] at h'
 exact h7 Y h'.symm
private lemma ia (X : SL2) (h : X * R_SL2 = R_SL2 * X) :
  X = 1 ∨ X = R_SL2 ∨ X = R_SL2 * R_SL2 := by
 rcases es X with rfl | rfl | rfl | rfl | rfl | rfl
 ·
  left;rfl
 ·
  exfalso;have c := congrArg (fun M : SL2 => M.1 0 1) h
  simp [S_SL2,R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two] at c
  try (revert c;decide)
 ·
  exfalso;have c := congrArg (fun M : SL2 => M.1 0 0) h
  simp [T01_SL2,R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two] at c
  try (revert c;decide)
 ·
  exfalso;have c := congrArg (fun M : SL2 => M.1 0 1) h
  simp [T10_SL2,R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two] at c
  try (revert c;decide)
 ·
  right;left;rfl
 ·
  right;right;rfl
private lemma ib (X : SL2) (h : X * (R_SL2 * R_SL2) = (R_SL2 * R_SL2) * X) :
    X = 1 ∨ X = R_SL2 ∨ X = R_SL2 * R_SL2 := by
  have hR : X * R_SL2 = R_SL2 * X := by
    have hr3 : (R_SL2 * R_SL2) * (R_SL2 * R_SL2) = R_SL2 := by
      have h3 : (R_SL2 * R_SL2) * (R_SL2 * R_SL2) = R_SL2 * R_SL2 ^ 3 := by
        rw [pow_succ,pow_succ,pow_succ,pow_zero,one_mul];simp only [mul_assoc]
      rw [h3,et,mul_one]
    calc X * R_SL2 = X * ((R_SL2 * R_SL2) * (R_SL2 * R_SL2)) := by rw [hr3]
      _ = (R_SL2 * R_SL2) * X * (R_SL2 * R_SL2) := by rw [← mul_assoc,h]
      _ = (R_SL2 * R_SL2) * (X * (R_SL2 * R_SL2)) := by rw [mul_assoc]
      _ = ((R_SL2 * R_SL2) * (R_SL2 * R_SL2)) * X := by rw [h];simp only [mul_assoc]
      _ = R_SL2 * X := by rw [hr3]
  exact ia X hR
private lemma ic (w : W) (hw : ∀ h : H,w * g2 h = g2 h * w) : w = 1 := by
  have hR := hw ⟨0,R_SL2,1⟩
  rcases w with ⟨Y,⟨L,R,t⟩⟩
  rcases db t with rfl | rfl
  · have wa : R_SL2.1 * Y = Y := by
      have hm := (congrArg W.mat hR).symm
      simp only [gq,g3] at hm
      rw [gi,add_zero] at hm
      simpa [gh,gi] using hm
    have hY : Y = 0 := h7 Y wa
    have wb : L * R_SL2 = R_SL2 * L := by
      have h' := congrArg (fun x : W => x.o.left) hR
      simp only [gq,g3] at h'
      exact h'
    have hS := hw ⟨0,S_SL2,1⟩
    have wc : L * S_SL2 = S_SL2 * L := by
      have h' := congrArg (fun x : W => x.o.left) hS
      simp only [gq,g3] at h'
      exact h'
    have hL : L = 1 := by
      apply ej
      intro M
      have h' : ∀ X : SL2,L * X = X * L := by
        intro X
        rcases es X with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · exact wc
        · rw [ew,← mul_assoc,wb,mul_assoc,wc,← mul_assoc]
        · rw [ex,← mul_assoc,wc,mul_assoc,wb,← mul_assoc]
        · exact wb
        · rw [← mul_assoc,wb,mul_assoc,wb,← mul_assoc]
      calc L * M * L⁻¹ = M * L * L⁻¹ := by rw [← h' M]
        _ = M := by group
    have hRR : R * R_SL2 = R_SL2 * R := by
      have h' := congrArg (fun x : W => x.o.right) (hw ⟨0,1,R_SL2⟩)
      simp only [gq,g3] at h'
      exact h'
    have hRS : R * S_SL2 = S_SL2 * R := by
      have h' := congrArg (fun x : W => x.o.right) (hw ⟨0,1,S_SL2⟩)
      simp only [gq,g3] at h'
      exact h'
    have hR' : R = 1 := by
      apply ej
      intro M
      have h' : R * M = M * R := by
        rcases es M with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · exact hRS
        · rw [ew,← mul_assoc,hRR,mul_assoc,hRS,← mul_assoc]
        · rw [ex,← mul_assoc,hRS,mul_assoc,hRR,← mul_assoc]
        · exact hRR
        · rw [← mul_assoc,hRR,mul_assoc,hRR,← mul_assoc]
      calc R * M * R⁻¹ = M * R * R⁻¹ := by rw [h']
        _ = M := by group
    apply W.ext
    · exact hY
    · apply O4.ext <;> simp [gr,gc,hL,hR']
  · exfalso
    have hr := congrArg (fun x : W => x.o.right) hR
    simp only [gq,g3] at hr
    rw [gb,ga,f5] at hr
    dsimp only at hr
    rw [one_mul] at hr
    have hr1 : R_SL2⁻¹ = 1 := by
      calc R_SL2⁻¹ = R⁻¹ * (R * R_SL2⁻¹) := by group
        _ = R⁻¹ * R := by rw [hr]
        _ = 1 := inv_mul_cancel R
    exact fd (inv_eq_one.mp hr1)
lemma ie : Subgroup.center H = ⊥ := by
 rw [Subgroup.eq_bot_iff_forall]
 intro h hh
 apply g4
 rw [map_one]
 apply ic
 intro x
 rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hh x]
lemma ig : Subgroup.center W = ⊥ := by
 rw [Subgroup.eq_bot_iff_forall]
 intro w hw
 apply ic
 intro h
 exact (Subgroup.mem_center_iff.mp hw (g2 h)).symm
private lemma ii (p : SL2 × SL2)
  (hp3 : p ^ 3 = 1) (hp1 : p ≠ 1) :
  (∃ x y : SL2 × SL2,x * p = p * x ∧ y * p = p * y ∧ x * y ≠ y * x) ↔
   p.1 = 1 ∨ p.2 = 1 := by
 have wd : p.1 ^ 3 = 1 := congrArg Prod.fst hp3
 have we : p.2 ^ 3 = 1 := congrArg Prod.snd hp3
 constructor
 ·
  rintro ⟨⟨x1,x2⟩,⟨y1,y2⟩,hxp,hyp,hxy⟩
  by_contra hne
  push_neg at hne
  rcases fi p.1 hne.1 wd with h1 | h1 <;>
   rcases fi p.2 hne.2 we with h2 | h2
  all_goals
   have hx1 : x1 = 1 ∨ x1 = R_SL2 ∨ x1 = R_SL2 * R_SL2 := by
    have := congrArg Prod.fst hxp
    first | exact ia x1 (h1 ▸ this) | exact ib x1 (h1 ▸ this)
   have hx2 : x2 = 1 ∨ x2 = R_SL2 ∨ x2 = R_SL2 * R_SL2 := by
    have := congrArg Prod.snd hxp
    first | exact ia x2 (h2 ▸ this) | exact ib x2 (h2 ▸ this)
   have hy1 : y1 = 1 ∨ y1 = R_SL2 ∨ y1 = R_SL2 * R_SL2 := by
    have := congrArg Prod.fst hyp
    first | exact ia y1 (h1 ▸ this) | exact ib y1 (h1 ▸ this)
   have hy2 : y2 = 1 ∨ y2 = R_SL2 ∨ y2 = R_SL2 * R_SL2 := by
    have := congrArg Prod.snd hyp
    first | exact ia y2 (h2 ▸ this) | exact ib y2 (h2 ▸ this)
   have hc1 : x1 * y1 = y1 * x1 := by
    rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl <;> group
   have hc2 : x2 * y2 = y2 * x2 := by
    rcases hx2 with rfl | rfl | rfl <;> rcases hy2 with rfl | rfl | rfl <;> group
   exact hxy (Prod.ext hc1 hc2)
 ·
  rintro (h1 | h2)
  ·
   refine ⟨(S_SL2,1),(R_SL2,1),?_,?_,?_⟩
   ·
    exact Prod.ext (by change S_SL2 * p.1 = p.1 * S_SL2;rw [h1,one_mul,mul_one]) (by simp)
   ·
    exact Prod.ext (by change R_SL2 * p.1 = p.1 * R_SL2;rw [h1,one_mul,mul_one]) (by simp)
   ·
    intro hc
    have := congrArg Prod.fst hc
    change S_SL2 * R_SL2 = R_SL2 * S_SL2 at this
    have c := congrArg (fun M : SL2 => M.1 0 1) this
    rw [en,en] at c
    simp only [Matrix.mul_apply,Fin.sum_univ_two,S_SL2,R_SL2,Matrix.of_apply,
     Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
     Matrix.cons_val_fin_one] at c
    revert c;decide
  ·
   refine ⟨(1,S_SL2),(1,R_SL2),?_,?_,?_⟩
   ·
    exact Prod.ext (by simp) (by change S_SL2 * p.2 = p.2 * S_SL2;rw [h2,one_mul,mul_one])
   ·
    exact Prod.ext (by simp) (by change R_SL2 * p.2 = p.2 * R_SL2;rw [h2,one_mul,mul_one])
   ·
    intro hc
    have := congrArg Prod.snd hc
    change S_SL2 * R_SL2 = R_SL2 * S_SL2 at this
    have c := congrArg (fun M : SL2 => M.1 0 1) this
    rw [en,en] at c
    simp only [Matrix.mul_apply,Fin.sum_univ_two,S_SL2,R_SL2,Matrix.of_apply,
     Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
     Matrix.cons_val_fin_one] at c
    revert c;decide
private lemma ij (α : MulAut (SL2 × SL2))
    (hfst : (α (R_SL2,1)).2 = 1) :
    ∃ P Q : SL2,∀ A B : SL2,α (A,B) = (P * A * P⁻¹,Q * B * Q⁻¹) := by
  have wf : (R_SL2,(1 : SL2)) ≠ 1 := fun h => fd (congrArg Prod.fst h)
  have wg : (R_SL2,(1 : SL2)) ^ 3 = 1 := by ext <;> simp [et]
  have hαR1_ne : α (R_SL2,1) ≠ 1 := fun h => wf (α.injective (h.trans (map_one α).symm))
  have hαR1_3 : α (R_SL2,1) ^ 3 = 1 := by rw [← map_pow,wg,map_one]
  have hαR1_fst_cases : (α (R_SL2,1)).1 = R_SL2 ∨ (α (R_SL2,1)).1 = R_SL2 * R_SL2 := by
    apply fi
    · intro h;apply hαR1_ne;exact Prod.ext h hfst
    · exact congrArg Prod.fst hαR1_3
  have wh : ((1 : SL2),R_SL2) ≠ 1 := fun h => fd (congrArg Prod.snd h)
  have wi : ((1 : SL2),R_SL2) ^ 3 = 1 := by ext <;> simp [et]
  have hαR2_ne : α (1,R_SL2) ≠ 1 := fun h => wh (α.injective (h.trans (map_one α).symm))
  have hαR2_3 : α (1,R_SL2) ^ 3 = 1 := by rw [← map_pow,wi,map_one]
  have wj : ∃ x y : SL2 × SL2,
      x * α (1,R_SL2) = α (1,R_SL2) * x ∧ y * α (1,R_SL2) = α (1,R_SL2) * y ∧
      x * y ≠ y * x := by
    refine ⟨α (S_SL2,1),α (R_SL2,1),?_,?_,?_⟩
    · rw [← map_mul,← map_mul];congr 1;ext <;> simp
    · rw [← map_mul,← map_mul];congr 1;ext <;> simp
    · intro h;exfalso
      have h' : ((S_SL2,(1 : SL2)) * (R_SL2,(1 : SL2))) = (R_SL2,(1 : SL2)) * (S_SL2,1) :=
        α.injective (by rw [map_mul,map_mul];exact h)
      have hsr := congrArg Prod.fst h'
      change S_SL2 * R_SL2 = R_SL2 * S_SL2 at hsr
      have c := congrArg (fun M : SL2 => M.1 0 1) hsr
      rw [en,en] at c
      simp only [Matrix.mul_apply,Fin.sum_univ_two,S_SL2,R_SL2,Matrix.of_apply,
        Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at c
      revert c;decide
  have hαR2_fac := (ii (α (1,R_SL2)) hαR2_3 hαR2_ne).mp wj
  have wk : (α (1,R_SL2)).1 = 1 := by
    rcases hαR2_fac with h | h
    · exact h
    · exfalso
      have h13 : (α (1,R_SL2)).1 ^ 3 = 1 := congrArg Prod.fst hαR2_3
      have wf' : (α (1,R_SL2)).1 ≠ 1 := fun hf => hαR2_ne (Prod.ext hf h)
      have hr4 : (R_SL2 * R_SL2) * (R_SL2 * R_SL2) = R_SL2 := by
        have h3 : (R_SL2 * R_SL2) * (R_SL2 * R_SL2) = R_SL2 * R_SL2 ^ 3 := by
          rw [pow_succ,pow_succ,pow_succ,pow_zero,one_mul];simp only [mul_assoc]
        rw [h3,et,mul_one]
      have wl : R_SL2 * R_SL2 ≠ 1 := fun heq => by
        have hR : R_SL2 = 1 := by rw [← hr4,heq,mul_one]
        exact fd hR
      rcases fi _ wf' h13 with hf | hf <;>
        rcases hαR1_fst_cases with hg | hg
      · have : α (1,R_SL2) = α (R_SL2,1) := Prod.ext (hf.trans hg.symm) (h.trans hfst.symm)
        exact fd (congrArg Prod.fst (α.injective this)).symm
      · have hmul : α (1,R_SL2) = α ((R_SL2,1) * (R_SL2,1)) := by
          rw [map_mul]
          refine Prod.ext ?_ (by rw [Prod.snd_mul,hfst,mul_one,h])
          rw [Prod.fst_mul,hg,hr4,hf]
        exact wl (congrArg Prod.fst (α.injective hmul)).symm
      · have hmul : α (1,R_SL2) = α ((R_SL2,1) * (R_SL2,1)) := by
          rw [map_mul]
          refine Prod.ext ?_ (by rw [Prod.snd_mul,hfst,mul_one,h])
          rw [Prod.fst_mul,hg,hf]
        exact wl (congrArg Prod.fst (α.injective hmul)).symm
      · have : α (1,R_SL2) = α (R_SL2,1) := Prod.ext (hf.trans hg.symm) (h.trans hfst.symm)
        exact fd (congrArg Prod.fst (α.injective this)).symm
  have hαR2_snd_cases : (α (1,R_SL2)).2 = R_SL2 ∨ (α (1,R_SL2)).2 = R_SL2 * R_SL2 := by
    apply fi
    · intro h;apply hαR2_ne;exact Prod.ext wk h
    · exact congrArg Prod.snd hαR2_3
  have hαS1_snd : (α (S_SL2,1)).2 = 1 := by
    have hcomm : α (S_SL2,1) * α (1,R_SL2) = α (1,R_SL2) * α (S_SL2,1) := by
      rw [← map_mul,← map_mul];congr 1;ext <;> simp
    have hsq : (α (S_SL2,1)).2 ^ 2 = 1 := by
      have : α (S_SL2,1) ^ 2 = 1 := by
        rw [← map_pow];have : (S_SL2,(1 : SL2)) ^ 2 = 1 := by ext <;> simp [ev]
        rw [this,map_one]
      exact congrArg Prod.snd this
    have hc : (α (S_SL2,1)).2 * (α (1,R_SL2)).2 = (α (1,R_SL2)).2 * (α (S_SL2,1)).2 :=
      congrArg Prod.snd hcomm
    rcases hαR2_snd_cases with hb | hb
    · rw [hb] at hc
      rcases ia _ hc with h | h | h
      · exact h
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c
        simp [R_SL2,Matrix.mul_apply,Fin.sum_univ_two] at c
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c
        simp [R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two] at c;revert c;decide
    · rw [hb] at hc
      rcases ib _ hc with h | h | h
      · exact h
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c
        simp [R_SL2,Matrix.mul_apply,Fin.sum_univ_two] at c
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c
        simp [R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two] at c;revert c;decide
  have hαS2_fst : (α (1,S_SL2)).1 = 1 := by
    have hcomm : α (1,S_SL2) * α (R_SL2,1) = α (R_SL2,1) * α (1,S_SL2) := by
      rw [← map_mul,← map_mul];congr 1;ext <;> simp
    have hsq : (α (1,S_SL2)).1 ^ 2 = 1 := by
      have : α (1,S_SL2) ^ 2 = 1 := by
        rw [← map_pow];have : ((1 : SL2),S_SL2) ^ 2 = 1 := by ext <;> simp [ev]
        rw [this,map_one]
      exact congrArg Prod.fst this
    have hc : (α (1,S_SL2)).1 * (α (R_SL2,1)).1 = (α (R_SL2,1)).1 * (α (1,S_SL2)).1 :=
      congrArg Prod.fst hcomm
    rcases hαR1_fst_cases with ha | ha
    · rw [ha] at hc
      rcases ia _ hc with h | h | h
      · exact h
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c
        simp [R_SL2,Matrix.mul_apply,Fin.sum_univ_two] at c
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c
        simp [R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two] at c;revert c;decide
    · rw [ha] at hc
      rcases ib _ hc with h | h | h
      · exact h
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c
        simp [R_SL2,Matrix.mul_apply,Fin.sum_univ_two] at c
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c
        simp [R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two] at c;revert c;decide
  have wm : ∀ A : SL2,(α (A,1)).2 = 1 := by
    let f1 : SL2 →* SL2 :=
      { toFun := fun A => (α (A,1)).2
        map_one' := by change (α 1).2 = 1;rw [map_one];rfl
        map_mul' := fun x y => by
          have : (x * y,(1 : SL2)) = (x,1) * (y,1) := by ext <;> simp
          rw [this,map_mul];rfl }
    have heq : f1 = 1 := fg f1 1 hfst hαS1_snd
    intro A;exact congrArg (fun g : SL2 →* SL2 => g A) heq
  have wn : ∀ B : SL2,(α (1,B)).1 = 1 := by
    let f2 : SL2 →* SL2 :=
      { toFun := fun B => (α (1,B)).1
        map_one' := by change (α 1).1 = 1;rw [map_one];rfl
        map_mul' := fun x y => by
          have : ((1 : SL2),x * y) = (1,x) * (1,y) := by ext <;> simp
          rw [this,map_mul];rfl }
    have heq : f2 = 1 := fg f2 1 wk hαS2_fst
    intro B;exact congrArg (fun g : SL2 →* SL2 => g B) heq
  let αL_hom : SL2 →* SL2 :=
    { toFun := fun A => (α (A,1)).1
      map_one' := by change (α 1).1 = 1;rw [map_one];rfl
      map_mul' := fun x y => by
        have : (x * y,(1 : SL2)) = (x,1) * (y,1) := by ext <;> simp
        rw [this,map_mul];rfl }
  have hαL_inj : Function.Injective αL_hom := by
    intro A₁ A₂ hA
    have : α (A₁,1) = α (A₂,1) := Prod.ext hA ((wm A₁).trans (wm A₂).symm)
    exact congrArg Prod.fst (α.injective this)
  let αR_hom : SL2 →* SL2 :=
    { toFun := fun B => (α (1,B)).2
      map_one' := by change (α 1).2 = 1;rw [map_one];rfl
      map_mul' := fun x y => by
        have : ((1 : SL2),x * y) = (1,x) * (1,y) := by ext <;> simp
        rw [this,map_mul];rfl }
  have hαR_inj : Function.Injective αR_hom := by
    intro B₁ B₂ hB
    have : α (1,B₁) = α (1,B₂) := Prod.ext ((wn B₁).trans (wn B₂).symm) hB
    exact congrArg Prod.snd (α.injective this)
  rcases fj (MulEquiv.ofBijective αL_hom ((Finite.injective_iff_bijective).mp hαL_inj)) with ⟨P,hP⟩
  rcases fj (MulEquiv.ofBijective αR_hom ((Finite.injective_iff_bijective).mp hαR_inj)) with ⟨Q,hQ⟩
  refine ⟨P,Q,fun A B => ?_⟩
  have hAB : (A,B) = (A,1) * (1,B) := by ext <;> simp
  rw [hAB,map_mul]
  have h1 : α (A,1) = (P * A * P⁻¹,1) := by
    refine Prod.ext ?_ (wm A)
    exact congrArg (fun f : MulAut SL2 => f A) hP
  have h2 : α (1,B) = (1,Q * B * Q⁻¹) := by
    refine Prod.ext (wn B) ?_
    exact congrArg (fun f : MulAut SL2 => f B) hQ
  rw [h1,h2];ext <;> simp
private lemma ik (x : H) :
  x⁻¹ = ⟨x.left⁻¹.1 * x.mat * x.right.1,x.left⁻¹,x.right⁻¹⟩ := rfl
private def hO2 : Subgroup H where
 carrier := {h : H | h.left = 1 ∧ h.right = 1}
 mul_mem' := by
  rintro a b ⟨ha1,ha2⟩ ⟨hb1,hb2⟩
  exact ⟨by simp [d3,ha1,hb1],by simp [d3,ha2,hb2]⟩
 one_mem' := ⟨rfl,rfl⟩
 inv_mem' := by
  rintro a ⟨ha1,ha2⟩
  exact ⟨by simp [ik,ha1],by simp [ik,ha2]⟩
private lemma il : hO2.Normal where
 conj_mem := by
  rintro n ⟨hn1,hn2⟩ g
  have hg1 : (g * n * g⁻¹).left = g.left * n.left * g⁻¹.left := rfl
  have hg2 : (g * n * g⁻¹).right = g.right * n.right * g⁻¹.right := rfl
  exact ⟨by rw [hg1,hn1,mul_one,ik,mul_inv_cancel],
   by rw [hg2,hn2,mul_one,ik,mul_inv_cancel]⟩
private lemma im : hO2 = Op H 2 := by
 apply le_antisymm
 ·
  apply ba 2 il
  intro ⟨x,hx1,hx2⟩
  refine ⟨1,Subtype.ext ?_⟩
  have hx' : x = ⟨x.mat,1,1⟩ := H.ext rfl hx1 hx2
  have hx2' : x * x = 1 := by
   rw [hx']
   apply H.ext <;> simp [d3,d4,h6]
  rw [pow_one,sq]
  exact hx2'
 ·
  let projL : H →* SL2 := { toFun := H.left,map_one' := rfl,map_mul' := fun _ _ => rfl }
  let projR : H →* SL2 := { toFun := H.right,map_one' := rfl,map_mul' := fun _ _ => rfl }
  have hsL : Function.Surjective projL := fun M => ⟨⟨0,M,1⟩,rfl⟩
  have hsR : Function.Surjective projR := fun M => ⟨⟨0,1,M⟩,rfl⟩
  have hNormL : ((Op H 2).map projL).Normal := Subgroup.Normal.map (a8 2) projL hsL
  have hNormR : ((Op H 2).map projR).Normal := Subgroup.Normal.map (a8 2) projR hsR
  have hL : (Op H 2).map projL = ⊥ :=
   fm _ ((a9 2).map projL)
  have hR : (Op H 2).map projR = ⊥ :=
   fm _ ((a9 2).map projR)
  intro h hh
  have h1 : projL h ∈ (Op H 2).map projL := ⟨h,hh,rfl⟩
  have h2 : projR h ∈ (Op H 2).map projR := ⟨h,hh,rfl⟩
  rw [hL,Subgroup.mem_bot] at h1
  rw [hR,Subgroup.mem_bot] at h2
  exact ⟨h1,h2⟩
private lemma io (φ : MulAut H) (h : H) :
  ((φ h).left = 1 ∧ (φ h).right = 1) ↔ (h.left = 1 ∧ h.right = 1) := by
 have hmap := fk 2 φ
 rw [← im] at hmap
 constructor
 ·
  intro h'
  have hin : φ h ∈ hO2.map φ.toMonoidHom := by rw [hmap];exact h'
  rcases hin with ⟨x,hx,hfx⟩
  exact (φ.injective hfx) ▸ hx
 ·
  intro h'
  have hin : φ h ∈ hO2.map φ.toMonoidHom := ⟨h,h',rfl⟩
  rw [hmap] at hin
  exact hin
private lemma ip (ψ : MulAut H)
    (u9 : ∀ h : H,(ψ h).left = h.left ∧ (ψ h).right = h.right) :
    ∃ Y₁ : M2,ψ = g8 ⟨Y₁,1⟩ := by
  have vr : ∀ M₁ M₂ : SL2,
      (ψ ⟨0,M₁ * M₂,1⟩).mat = (ψ ⟨0,M₁,1⟩).mat + M₁.1 * (ψ ⟨0,M₂,1⟩).mat := by
    intro M₁ M₂
    have hm : (⟨0,M₁ * M₂,1⟩ : H) = ⟨0,M₁,1⟩ * ⟨0,M₂,1⟩ := by
      apply H.ext <;> simp [d3]
    rw [hm,map_mul,d3,(u9 ⟨0,M₁,1⟩).1,(u9 ⟨0,M₁,1⟩).2,inv_one,
      ep,Matrix.mul_one]
  rcases fr (fun M => (ψ ⟨0,M,1⟩).mat) vr with ⟨Y₁,hY₁⟩
  refine ⟨Y₁,?_⟩
  let φ := g8 ⟨Y₁,1⟩⁻¹ * ψ
  have hφ_lin : ∀ h : H,(φ h).left = h.left ∧ (φ h).right = h.right := by
    intro h
    have hinj : g2 (φ h) = ⟨Y₁,1⟩⁻¹ * g2 (ψ h) * ⟨Y₁,1⟩⁻¹⁻¹ := by
      change g2 (g8 ⟨Y₁,1⟩⁻¹ (ψ h)) = _
      exact hToW_wConjH ⟨Y₁,1⟩⁻¹ (ψ h)
    have h1 : (⟨Y₁,1⟩ : W)⁻¹.o = 1 := by rw [gs];exact inv_one
    have hL := congrArg (fun w : W => w.o.left) hinj
    have hR := congrArg (fun w : W => w.o.right) hinj
    rw [gq,gq,inv_inv] at hL hR
    dsimp only at hL hR
    rw [h1,g3,one_mul,mul_one] at hL hR
    exact ⟨hL.trans (u9 h).1,hR.trans (u9 h).2⟩
  have hφ_left0 : ∀ A : SL2,(φ ⟨0,A,1⟩).mat = 0 := by
    intro A
    have hinj : g2 (φ ⟨0,A,1⟩) = ⟨Y₁,1⟩⁻¹ * g2 (ψ ⟨0,A,1⟩) * ⟨Y₁,1⟩⁻¹⁻¹ := by
      change g2 (g8 ⟨Y₁,1⟩⁻¹ (ψ ⟨0,A,1⟩)) = _
      exact hToW_wConjH ⟨Y₁,1⟩⁻¹ (ψ ⟨0,A,1⟩)
    have hm := congrArg W.mat hinj
    have h1 : (⟨Y₁,1⟩ : W)⁻¹ = ⟨Y₁,1⟩ := by
      apply W.ext <;> simp [gs,inv_one,gj]
    rw [inv_inv,h1,gq,gq,g3,g3] at hm
    dsimp only at hm
    rw [gj,one_mul,gh] at hm
    dsimp only at hm
    rw [if_pos rfl,(u9 ⟨0,A,1⟩).1,(u9 ⟨0,A,1⟩).2] at hm
    change (φ ⟨0,A,1⟩).mat = Y₁ + (ψ ⟨0,A,1⟩).mat + A.1 * Y₁ * (1 : SL2)⁻¹.1 at hm
    rw [inv_one,ep,Matrix.mul_one,hY₁ A] at hm
    rw [hm]
    apply Matrix.ext;intro i j
    simp only [Matrix.add_apply,Matrix.zero_apply]
    calc Y₁ i j + (Y₁ i j + (A.1 * Y₁) i j) + (A.1 * Y₁) i j
        = (Y₁ i j + Y₁ i j) + ((A.1 * Y₁) i j + (A.1 * Y₁) i j) := by ring
      _ = 0 := by rw [b4,b4,add_zero]
  have hφ_right0 : ∀ B : SL2,(φ ⟨0,1,B⟩).mat = 0 := by
    intro B
    have hcomm : (⟨0,R_SL2,1⟩ : H) * ⟨0,1,B⟩ = ⟨0,1,B⟩ * ⟨0,R_SL2,1⟩ := by
      apply H.ext <;> simp [d3]
    have hm := congrArg H.mat (congrArg φ hcomm)
    rw [map_mul,map_mul,d3,d3] at hm
    dsimp only at hm
    rw [(hφ_lin ⟨0,R_SL2,1⟩).1,(hφ_lin ⟨0,R_SL2,1⟩).2,
      (hφ_lin ⟨0,1,B⟩).1,(hφ_lin ⟨0,1,B⟩).2,
      hφ_left0 R_SL2,inv_one,ep] at hm
    simp only [Matrix.mul_one,Matrix.one_mul,zero_add,Matrix.mul_zero,Matrix.zero_mul,
      add_zero] at hm
    exact h7 _ hm
  have hφ_SL0 : ∀ A B : SL2,(φ ⟨0,A,B⟩).mat = 0 := by
    intro A B
    have hab : (⟨0,A,B⟩ : H) = ⟨0,A,1⟩ * ⟨0,1,B⟩ := by
      apply H.ext <;> simp [d3]
    rw [hab,map_mul,d3,hφ_left0 A,hφ_right0 B]
    simp [Matrix.mul_zero]
  let L : M2 →+ M2 :=
    { toFun := fun X => (φ ⟨X,1,1⟩).mat
      map_zero' := by
        have h0 : (⟨(0 : M2),(1 : SL2),1⟩ : H) = 1 := rfl
        rw [h0,map_one];rfl
      map_add' := fun X₁ X₂ => by
        have hm : (⟨X₁ + X₂,(1 : SL2),1⟩ : H) = ⟨X₁,1,1⟩ * ⟨X₂,1,1⟩ := by
          apply H.ext <;> simp [d3]
        rw [hm,map_mul,d3,(hφ_lin ⟨X₁,1,1⟩).1,(hφ_lin ⟨X₁,1,1⟩).2]
        simp }
  have wo : ∀ A B : SL2,∀ X : M2,L (A.1 * X * B⁻¹.1) = A.1 * L X * B⁻¹.1 := by
    intro A B X
    have hm : (⟨A.1 * X * B⁻¹.1,1,1⟩ : H) =
        ⟨0,A,B⟩ * ⟨X,1,1⟩ * (⟨0,A,B⟩ : H)⁻¹ := by
      apply H.ext <;> simp [d3,ik]
    dsimp only [L,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rw [hm,map_mul,map_mul,map_inv,d3,d3]
    dsimp only
    rw [hφ_SL0 A B,ik,hφ_SL0 A B,(hφ_lin ⟨0,A,B⟩).1,(hφ_lin ⟨0,A,B⟩).2,
      (hφ_lin ⟨X,1,1⟩).1,(hφ_lin ⟨X,1,1⟩).2]
    simp [Matrix.mul_zero]
  have hL_left := fq L (fun M X => by simpa using wo M 1 X)
  have wp : ∀ B : SL2,L 1 * B.1 = B.1 * L 1 := by
    intro B
    have h1 := wo 1 B⁻¹ 1
    simp only [inv_inv,ep,Matrix.one_mul,Matrix.mul_one] at h1
    rw [hL_left B.1] at h1
    exact h1.symm
  have wq : L 1 ≠ 0 := by
    intro h0
    have heq : (⟨1,1,1⟩ : H) = 1 := φ.injective (by
      rw [map_one]
      apply H.ext
      · change L 1 = 0;exact h0
      · exact (hφ_lin ⟨1,1,1⟩).1
      · exact (hφ_lin ⟨1,1,1⟩).2)
    have c := congrArg (fun h : H => h.mat 0 0) heq
    simp [d4] at c
  have hL1 : L 1 = 1 := (g9 (L 1) wp).resolve_left wq
  have hφ_eq1 : φ = 1 := by
    apply MulEquiv.ext;intro h
    have u4 : h = ⟨h.mat,1,1⟩ * ⟨0,h.left,h.right⟩ := by
      apply H.ext <;> simp [d3]
    conv_lhs => rw [u4,map_mul]
    have hm1 : φ ⟨h.mat,1,1⟩ = ⟨h.mat,1,1⟩ := by
      apply H.ext
      · change L h.mat = h.mat;rw [hL_left,hL1,Matrix.mul_one]
      · exact (hφ_lin ⟨h.mat,1,1⟩).1
      · exact (hφ_lin ⟨h.mat,1,1⟩).2
    have hm2 : φ ⟨0,h.left,h.right⟩ = ⟨0,h.left,h.right⟩ := by
      apply H.ext
      · exact hφ_SL0 h.left h.right
      · exact (hφ_lin ⟨0,h.left,h.right⟩).1
      · exact (hφ_lin ⟨0,h.left,h.right⟩).2
    rw [hm1,hm2,← u4];rfl
  rw [show ψ = g8 ⟨Y₁,1⟩ * φ from by simp [φ],hφ_eq1,mul_one]
private lemma iq : Function.Injective g8 := by
 rw [← MonoidHom.ker_eq_bot_iff (f := g8),Subgroup.eq_bot_iff_forall]
 intro w hw
 rw [MonoidHom.mem_ker] at hw
 apply ic
 intro h
 have := congrArg g2 (congrArg (fun f : MulAut H => f h) hw)
 rw [hToW_wConjH] at this
 exact mul_inv_eq_iff_eq_mul.mp this
private lemma ir : Function.Surjective g8 := by
  intro φ
  let proj : H →* SL2 × SL2 :=
    { toFun := fun h => (h.left,h.right)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let lift : SL2 × SL2 → H := fun p => ⟨0,p.1,p.2⟩
  let α : SL2 × SL2 →* SL2 × SL2 :=
    { toFun := fun p => proj (φ (lift p))
      map_one' := by
        have : lift 1 = 1 := rfl
        rw [this,map_one,map_one]
      map_mul' := fun p q => by
        have hm : lift (p * q) = lift p * lift q := by apply H.ext <;> simp [lift,d3]
        rw [hm,map_mul,map_mul] }
  have hα_inj : Function.Injective α := by
    intro p q hpq
    have q5 : φ (lift p * (lift q)⁻¹) ∈ hO2 := by
      rw [map_mul,map_inv]
      have hp' : (φ (lift p)).left = (φ (lift q)).left := congrArg Prod.fst hpq
      have hq' : (φ (lift p)).right = (φ (lift q)).right := congrArg Prod.snd hpq
      exact ⟨by change (φ (lift p)).left * (φ (lift q))⁻¹.left = 1;rw [ik,hp',mul_inv_cancel],
        by change (φ (lift p)).right * (φ (lift q))⁻¹.right = 1;rw [ik,hq',mul_inv_cancel]⟩
    have hin : lift p * (lift q)⁻¹ ∈ hO2 :=
      (io φ (lift p * (lift q)⁻¹)).mp q5
    rcases hin with ⟨hl,hr⟩
    exact Prod.ext (mul_inv_eq_one.mp hl) (mul_inv_eq_one.mp hr)
  let αAut : MulAut (SL2 × SL2) := MulEquiv.ofBijective α ((Finite.injective_iff_bijective).mp hα_inj)
  have wr : ∃ x y : SL2 × SL2,
      x * αAut (R_SL2,1) = αAut (R_SL2,1) * x ∧ y * αAut (R_SL2,1) = αAut (R_SL2,1) * y ∧
      x * y ≠ y * x := by
    refine ⟨αAut (1,S_SL2),αAut (1,R_SL2),?_,?_,?_⟩
    · rw [← map_mul,← map_mul];congr 1;ext <;> simp
    · rw [← map_mul,← map_mul];congr 1;ext <;> simp
    · intro h
      have h' : ((1 : SL2),S_SL2) * ((1 : SL2),R_SL2) = ((1 : SL2),R_SL2) * (1,S_SL2) :=
        αAut.injective (by rw [map_mul,map_mul];exact h)
      have hsr := congrArg Prod.snd h'
      change S_SL2 * R_SL2 = R_SL2 * S_SL2 at hsr
      have c := congrArg (fun M : SL2 => M.1 0 1) hsr
      rw [en,en] at c
      simp only [Matrix.mul_apply,Fin.sum_univ_two,S_SL2,R_SL2,Matrix.of_apply,
        Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at c
      revert c;decide
  have hα1_ne : αAut (R_SL2,1) ≠ 1 := fun h => by
    have : (R_SL2,(1 : SL2)) = 1 := αAut.injective (h.trans (map_one αAut).symm)
    exact fd (congrArg Prod.fst this)
  have hα1_3 : αAut (R_SL2,1) ^ 3 = 1 := by
    rw [← map_pow];have : (R_SL2,(1 : SL2)) ^ 3 = 1 := by ext <;> simp [et]
    rw [this,map_one]
  have hfac := (ii (αAut (R_SL2,1)) hα1_3 hα1_ne).mp wr
  let t : ZMod 2 := if (αAut (R_SL2,1)).2 = 1 then 0 else 1
  let oT : O4 := ⟨1,1,t⟩
  let φ₁ : MulAut H := g8 ⟨0,oT⟩⁻¹ * φ
  have hproj_φ₁ : ∀ h : H,(φ₁ h).left = (φ₁ (lift (proj h))).left ∧
      (φ₁ h).right = (φ₁ (lift (proj h))).right := by
    intro h
    have hd : h = ⟨h.mat,1,1⟩ * lift (proj h) :=
      H.ext (by simp [d3,lift,proj,Matrix.mul_zero,Matrix.zero_mul])
        (by change h.left = 1 * h.left;rw [one_mul]) (by change h.right = 1 * h.right;rw [one_mul])
    have h0 : (φ₁ ⟨h.mat,1,1⟩).left = 1 ∧ (φ₁ ⟨h.mat,1,1⟩).right = 1 :=
      (io φ₁ _).mpr ⟨rfl,rfl⟩
    constructor
    · conv_lhs => rw [hd,map_mul]
      have ha : (φ₁ ⟨h.mat,1,1⟩ * φ₁ (lift (proj h))).left =
          (φ₁ ⟨h.mat,1,1⟩).left * (φ₁ (lift (proj h))).left := rfl
      rw [ha,h0.1,one_mul]
    · conv_lhs => rw [hd,map_mul]
      have hb : (φ₁ ⟨h.mat,1,1⟩ * φ₁ (lift (proj h))).right =
          (φ₁ ⟨h.mat,1,1⟩).right * (φ₁ (lift (proj h))).right := rfl
      rw [hb,h0.2,one_mul]
  let α₁ : SL2 × SL2 →* SL2 × SL2 :=
    { toFun := fun p => proj (φ₁ (lift p))
      map_one' := by
        have : lift 1 = 1 := rfl
        rw [this,map_one,map_one]
      map_mul' := fun p q => by
        have hm : lift (p * q) = lift p * lift q := by apply H.ext <;> simp [lift,d3]
        rw [hm,map_mul,map_mul] }
  have hα₁_inj : Function.Injective α₁ := by
    intro p q hpq
    have q5 : φ₁ (lift p * (lift q)⁻¹) ∈ hO2 := by
      rw [map_mul,map_inv]
      have hp' : (φ₁ (lift p)).left = (φ₁ (lift q)).left := congrArg Prod.fst hpq
      have hq' : (φ₁ (lift p)).right = (φ₁ (lift q)).right := congrArg Prod.snd hpq
      exact ⟨by change (φ₁ (lift p)).left * (φ₁ (lift q))⁻¹.left = 1;rw [ik,hp',mul_inv_cancel],
        by change (φ₁ (lift p)).right * (φ₁ (lift q))⁻¹.right = 1;rw [ik,hq',mul_inv_cancel]⟩
    rcases (io φ₁ (lift p * (lift q)⁻¹)).mp q5 with ⟨hl,hr⟩
    exact Prod.ext (mul_inv_eq_one.mp hl) (mul_inv_eq_one.mp hr)
  let α₁Aut : MulAut (SL2 × SL2) := MulEquiv.ofBijective α₁ ((Finite.injective_iff_bijective).mp hα₁_inj)
  have hfst₁ : (α₁Aut (R_SL2,1)).2 = 1 := by
    have hinj : g2 (g8 ⟨0,oT⟩⁻¹ (φ ⟨0,R_SL2,1⟩)) =
        ⟨0,oT⟩⁻¹ * g2 (φ ⟨0,R_SL2,1⟩) * ⟨0,oT⟩⁻¹⁻¹ :=
      hToW_wConjH ⟨0,oT⟩⁻¹ (φ ⟨0,R_SL2,1⟩)
    have hR := congrArg (fun w : W => w.o.right) hinj
    have hα₁_eval : (α₁Aut (R_SL2,1)).2 = (φ₁ (lift (R_SL2,1))).right := rfl
    rw [hα₁_eval]
    change (g8 ⟨0,oT⟩⁻¹ (φ ⟨0,R_SL2,1⟩)).right = 1
    have hr' : (g8 ⟨0,oT⟩⁻¹ (φ ⟨0,R_SL2,1⟩)).right =
        (⟨0,oT⟩⁻¹ * g2 (φ ⟨0,R_SL2,1⟩) * ⟨0,oT⟩⁻¹⁻¹).o.right := hR
    rw [hr',inv_inv]
    by_cases hc : (αAut (R_SL2,1)).2 = 1
    · have ht0 : t = 0 := by dsimp only [t];exact if_pos hc
      have ws : oT = 1 := by simp [oT,ht0,gc]
      have hw1 : (⟨0,oT⟩ : W) = 1 := by rw [ws];rfl
      rw [hw1,inv_one,one_mul,mul_one,g3]
      exact hc
    · have ht1 : t = 1 := by dsimp only [t];exact if_neg hc
      have wt : (αAut (R_SL2,1)).1 = 1 := hfac.resolve_right hc
      have wu : oT = ⟨1,1,1⟩ := by simp [oT,ht1]
      have wv : oT⁻¹ = ⟨1,1,1⟩ := by rw [wu,gf,sl2T_one]
      have hm1 : (⟨0,oT⟩⁻¹ * g2 (φ ⟨0,R_SL2,1⟩) * ⟨0,oT⟩).o =
          oT⁻¹ * (g2 (φ ⟨0,R_SL2,1⟩)).o * oT := by simp [gq,gs]
      rw [hm1,wv,wu,g3]
      dsimp only
      rw [gb,add_zero,gb]
      simp only [du,ga,mul_one,one_mul,sl2T_one,inv_one,
        show (φ ⟨0,R_SL2,1⟩).left = (αAut (R_SL2,1)).1 from rfl,wt]
  rcases ij α₁Aut hfst₁ with ⟨P,Q,hPQ⟩
  let φ₂ : MulAut H := g8 ⟨0,⟨P⁻¹,Q⁻¹,0⟩⟩ * φ₁
  have hφ₂_lin : ∀ h : H,(φ₂ h).left = h.left ∧ (φ₂ h).right = h.right := by
    intro h
    have hinj : g2 (φ₂ h) = ⟨0,⟨P⁻¹,Q⁻¹,0⟩⟩ * g2 (φ₁ h) * ⟨0,⟨P⁻¹,Q⁻¹,0⟩⟩⁻¹ :=
      hToW_wConjH ⟨0,⟨P⁻¹,Q⁻¹,0⟩⟩ (φ₁ h)
    have hL := congrArg (fun w : W => w.o.left) hinj
    have hR := congrArg (fun w : W => w.o.right) hinj
    have hp := hproj_φ₁ h
    have hαp := hPQ h.left h.right
    have h1 : (φ₁ (lift (proj h))).left = P * h.left * P⁻¹ := congrArg Prod.fst hαp
    have h2 : (φ₁ (lift (proj h))).right = Q * h.right * Q⁻¹ := congrArg Prod.snd hαp
    rw [gq,gq,gs,g3,g3] at hL hR
    dsimp only at hL hR
    rw [gd,ga,ga,inv_inv] at hL hR
    dsimp only at hL hR
    rw [hp.1,h1] at hL;rw [hp.2,h2] at hR
    exact ⟨by rw [hL];group,by rw [hR];group⟩
  obtain ⟨Y₁,hY₁⟩ := ip φ₂ hφ₂_lin
  refine ⟨⟨0,oT⟩ * (⟨0,⟨P,Q,0⟩⟩ * ⟨Y₁,1⟩),?_⟩
  rw [map_mul,map_mul,← hY₁]
  have ha : (⟨0,⟨P⁻¹,Q⁻¹,0⟩⟩ : W) = (⟨0,⟨P,Q,0⟩⟩ : W)⁻¹ := by
    apply W.ext <;> simp [gs,gd,gi]
  dsimp only [φ₂,φ₁]
  rw [ha,map_inv,map_inv]
  group
noncomputable def autH_equiv_W : W ≃* MulAut H :=
 MulEquiv.ofBijective g8 ⟨iq,ir⟩
private lemma it (N : Subgroup O4) [hNorm : N.Normal] (hN : IsPGroup 2 N) :
    N = ⊥ := by
  let incl : SL2 × SL2 →* O4 :=
    { toFun := fun p => ⟨p.1,p.2,0⟩,map_one' := rfl,map_mul' := fun _ _ => rfl }
  let K : Subgroup (SL2 × SL2) := N.comap incl
  have tm : K.Normal := Subgroup.Normal.comap hNorm incl
  have hK_2 : IsPGroup 2 K := fun ⟨p,hp⟩ => by
    obtain ⟨k,hk⟩ := hN ⟨incl p,hp⟩
    refine ⟨k,Subtype.ext ?_⟩
    have hval := congrArg Subtype.val hk
    have hincl : incl (p ^ 2 ^ k) = incl p ^ 2 ^ k := map_pow incl p (2 ^ k)
    have h' : incl (p ^ 2 ^ k) = 1 := hincl.trans hval
    exact Prod.ext (congrArg O4.left h') (congrArg O4.right h')
  let fstH : SL2 × SL2 →* SL2 := MonoidHom.fst SL2 SL2
  let sndH : SL2 × SL2 →* SL2 := MonoidHom.snd SL2 SL2
  have hNorm1 : (K.map fstH).Normal := Subgroup.Normal.map tm fstH Prod.fst_surjective
  have hNorm2 : (K.map sndH).Normal := Subgroup.Normal.map tm sndH Prod.snd_surjective
  have hK1 : K.map fstH = ⊥ := fm _ (hK_2.map fstH)
  have hK2 : K.map sndH = ⊥ := fm _ (hK_2.map sndH)
  have ww : ∀ o ∈ N,o.swap = 0 → o = 1 := by
    intro ⟨ol,or_,ot⟩ ho hst
    subst hst
    have hin : (ol,or_) ∈ K := ho
    have h1 : ol ∈ K.map fstH := ⟨(ol,or_),hin,rfl⟩
    have h2 : or_ ∈ K.map sndH := ⟨(ol,or_),hin,rfl⟩
    rw [hK1,Subgroup.mem_bot] at h1
    rw [hK2,Subgroup.mem_bot] at h2
    exact O4.ext h1 h2 rfl
  rw [Subgroup.eq_bot_iff_forall]
  intro o ho
  rcases db o.swap with hst | hst
  · exact ww o ho hst
  · exfalso
    let m : O4 := o * (⟨R_SL2,1,0⟩ * o⁻¹ * ⟨R_SL2,1,0⟩⁻¹)
    have hmN : m ∈ N := N.mul_mem ho (hNorm.conj_mem _ (N.inv_mem ho) ⟨R_SL2,1,0⟩)
    have hms : m.swap = 0 := by
      simp only [m,gu,gg,hst]
      change 1 + (0 + 1 + 0) = 0
      rw [zero_add,add_zero,du]
    have hm1 : m = 1 := ww m hmN hms
    have hcomm : o * ⟨R_SL2,1,0⟩ = ⟨R_SL2,1,0⟩ * o := by
      calc o * ⟨R_SL2,1,0⟩ = m * ⟨R_SL2,1,0⟩ * o * ⟨R_SL2,1,0⟩⁻¹ * ⟨R_SL2,1,0⟩ := by
            simp only [m,mul_assoc];group
        _ = ⟨R_SL2,1,0⟩ * o := by rw [hm1,one_mul];group
    have hr := congrArg O4.right hcomm
    rcases o with ⟨ol,or_,ot⟩
    simp only at hst;subst hst
    rw [gb,ga,f5] at hr
    dsimp only at hr
    have hr1 : R_SL2⁻¹ = 1 := by
      calc R_SL2⁻¹ = or_⁻¹ * (or_ * R_SL2⁻¹) := by group
        _ = or_⁻¹ * (1 * or_) := by rw [hr]
        _ = 1 := by group
    exact fd (inv_eq_one.mp hr1)
private def wO2 : Subgroup W where
  carrier := {w : W | w.o = 1}
  mul_mem' := by intro a b ha hb;change a.o = 1 at ha;change b.o = 1 at hb
                 change (a * b).o = 1;simp [gq,ha,hb]
  one_mem' := rfl
  inv_mem' := by intro a ha;change a.o = 1 at ha;change a⁻¹.o = 1;simp [gs,ha]
private lemma iu : wO2.Normal where
 conj_mem := by
  intro n hn g
  change n.o = 1 at hn
  change (g * n * g⁻¹).o = 1
  simp [gq,gs,hn]
private lemma iv : wO2 = Op W 2 := by
 apply le_antisymm
 ·
  apply ba 2 iu
  intro ⟨x,hx⟩
  change x.o = 1 at hx
  have hx' : x = ⟨x.mat,1⟩ := W.ext rfl hx
  have hx2 : x ^ 2 = 1 := by
   rw [sq,hx'];apply W.ext <;> simp [gq,gr,gj,h6]
  refine ⟨1,Subtype.ext ?_⟩
  rw [pow_one]
  exact hx2
 ·
  let projO : W →* O4 := { toFun := W.o,map_one' := rfl,map_mul' := fun _ _ => rfl }
  have hsO : Function.Surjective projO := fun o => ⟨⟨0,o⟩,rfl⟩
  have hNorm : ((Op W 2).map projO).Normal := Subgroup.Normal.map (a8 2) projO hsO
  have vq : (Op W 2).map projO = ⊥ := it _ ((a9 2).map projO)
  intro w hw
  have hwN : projO w ∈ (Op W 2).map projO := ⟨w,hw,rfl⟩
  rw [vq,Subgroup.mem_bot] at hwN
  exact hwN
private lemma iw (φ : MulAut W) (w : W) :
  (φ w).o = 1 ↔ w.o = 1 := by
 have hmap := fk 2 φ
 rw [← iv] at hmap
 constructor
 ·
  intro h
  have hin : φ w ∈ wO2.map φ.toMonoidHom := by rw [hmap];exact h
  rcases hin with ⟨x,hx,hfx⟩
  exact (φ.injective hfx) ▸ hx
 ·
  intro h
  have hin : φ w ∈ wO2.map φ.toMonoidHom := ⟨w,h,rfl⟩
  rw [hmap] at hin
  exact hin
private lemma ix (w : W) (m : M2) :
    w * ⟨m,1⟩ * w⁻¹ = ⟨gh w.o m,1⟩ := by
  apply W.ext
  · simp only [gq,gs,mul_one]
    rw [← gl,mul_inv_cancel,gj]
    calc w.mat + gh w.o m + w.mat = (w.mat + w.mat) + gh w.o m := by
          apply Matrix.ext;intro i j;simp only [Matrix.add_apply];ring
      _ = gh w.o m := by rw [h6,zero_add]
  · simp [gq,gs]
private lemma iy : (⟨R_SL2,1,0⟩ : O4) ^ 3 = 1 := by
 rw [show (3 : ℕ) = 2 + 1 from rfl,pow_succ,sq]
 apply O4.ext <;> simp only [ga,gc,mul_one]
 rw [← show R_SL2 ^ 3 = R_SL2 * R_SL2 * R_SL2 from by rw [pow_succ,pow_succ,pow_one,mul_assoc],
  et]
private lemma iz : (⟨1,R_SL2,0⟩ : O4) ^ 3 = 1 := by
 rw [show (3 : ℕ) = 2 + 1 from rfl,pow_succ,sq]
 apply O4.ext <;> simp only [ga,gc,mul_one]
 rw [← show R_SL2 ^ 3 = R_SL2 * R_SL2 * R_SL2 from by rw [pow_succ,pow_succ,pow_one,mul_assoc],
  et]
private lemma i0 (A B : SL2) (hA3 : A ^ 3 = 1) (hB3 : B ^ 3 = 1)
  (hAne : A ≠ 1) (hBne : B ≠ 1) :
  ∃ m : M2,m ≠ 0 ∧ gh ⟨A,B,0⟩ m = m := by
 rcases fi A hAne hA3 with rfl | rfl <;>
  rcases fi B hBne hB3 with rfl | rfl
 ·
  refine ⟨1,fun h => by have := congrArg (fun M : M2 => M 0 0) h;simp at this,?_⟩
  rw [gh,if_pos rfl,Matrix.mul_one,← en,mul_inv_cancel,ep]
 ·
  refine ⟨S_SL2.1,fun h => ff (Subtype.ext (by
    have h0 : S_SL2.1 0 1 = 0 := congrArg (fun M : M2 => M 0 1) h
    simp [S_SL2] at h0)),?_⟩
  have hmul : R_SL2 * S_SL2 * (R_SL2 * R_SL2)⁻¹ = S_SL2 := by
   apply Subtype.ext;apply Matrix.ext;intro i j
   fin_cases i <;> fin_cases j <;>
    simp [R_SL2,S_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two] <;> decide
  simp only [gh,if_true]
  simpa [en] using congrArg Subtype.val hmul
 ·
  refine ⟨S_SL2.1,fun h => ff (Subtype.ext (by
    have h0 : S_SL2.1 0 1 = 0 := congrArg (fun M : M2 => M 0 1) h
    simp [S_SL2] at h0)),?_⟩
  have hmul : (R_SL2 * R_SL2) * S_SL2 * R_SL2⁻¹ = S_SL2 := by
   apply Subtype.ext;apply Matrix.ext;intro i j
   fin_cases i <;> fin_cases j <;>
    simp [R_SL2,S_SL2,en,b9,Matrix.mul_apply,Fin.sum_univ_two] <;> decide
  simp only [gh,if_true]
  simpa [en] using congrArg Subtype.val hmul
 ·
  refine ⟨1,fun h => by have := congrArg (fun M : M2 => M 0 0) h;simp at this,?_⟩
  rw [gh,if_pos rfl,Matrix.mul_one,← en,mul_inv_cancel,ep]
private lemma i1 (β₁ : MulAut O4)
    (hβ₁R1 : β₁ ⟨R_SL2,1,0⟩ = ⟨(β₁ ⟨R_SL2,1,0⟩).left,1,0⟩)
    (hβ₁1R : β₁ ⟨1,R_SL2,0⟩ = ⟨1,(β₁ ⟨1,R_SL2,0⟩).right,0⟩) :
    ∃ P Q : SL2,β₁ = MulAut.conj ⟨P,Q,0⟩ := by
  have wz : (β₁ ⟨1,R_SL2,0⟩).right = R_SL2 ∨ (β₁ ⟨1,R_SL2,0⟩).right = R_SL2 * R_SL2 := by
    apply fi
    · intro h;apply fd
      have : β₁ ⟨1,R_SL2,0⟩ = 1 := by rw [hβ₁1R,h];rfl
      exact congrArg O4.right (β₁.injective (this.trans (map_one β₁).symm))
    · have h' : β₁ ⟨1,R_SL2,0⟩ ^ 3 = 1 := by rw [← map_pow,iz,map_one]
      rw [hβ₁1R,show (3 : ℕ) = 2 + 1 from rfl,pow_succ,sq] at h'
      simpa [ga,gc,pow_succ,sq] using congrArg O4.right h'
  have w3 : (β₁ ⟨R_SL2,1,0⟩).left = R_SL2 ∨ (β₁ ⟨R_SL2,1,0⟩).left = R_SL2 * R_SL2 := by
    apply fi
    · intro h;apply fd
      have : β₁ ⟨R_SL2,1,0⟩ = 1 := by rw [hβ₁R1,h];rfl
      exact congrArg O4.left (β₁.injective (this.trans (map_one β₁).symm))
    · have h' : β₁ ⟨R_SL2,1,0⟩ ^ 3 = 1 := by rw [← map_pow,iy,map_one]
      rw [hβ₁R1,show (3 : ℕ) = 2 + 1 from rfl,pow_succ,sq] at h'
      simpa [ga,gc,pow_succ,sq] using congrArg O4.left h'
  have hβ₁S1 : (β₁ ⟨S_SL2,1,0⟩).swap = 0 ∧ (β₁ ⟨S_SL2,1,0⟩).right = 1 := by
    have hcomm : β₁ ⟨S_SL2,1,0⟩ * β₁ ⟨1,R_SL2,0⟩ = β₁ ⟨1,R_SL2,0⟩ * β₁ ⟨S_SL2,1,0⟩ := by
      rw [← map_mul,← map_mul];congr 1;apply O4.ext <;> simp [ga]
    rcases wz with hB | hB
    · have w4 : β₁ ⟨1,R_SL2,0⟩ = ⟨1,R_SL2,0⟩ := by rw [hβ₁1R,hB]
      rw [w4] at hcomm
      have hsw : (β₁ ⟨S_SL2,1,0⟩).swap = 0 := by
        rcases hS : β₁ ⟨S_SL2,1,0⟩ with ⟨sl,sr,st⟩
        rcases db st with rfl | rfl
        · rfl
        · exfalso;rw [hS,gb,ga,f5,sl2T_one,inv_one,mul_one,one_mul] at hcomm
          have hl := congrArg O4.left hcomm;dsimp only at hl
          have hr1 : R_SL2⁻¹ = 1 := by
            calc R_SL2⁻¹ = sl⁻¹ * (sl * R_SL2⁻¹) := by group
              _ = sl⁻¹ * sl := by rw [hl]
              _ = 1 := inv_mul_cancel sl
          exact fd (inv_eq_one.mp hr1)
      refine ⟨hsw,?_⟩
      have w5 : β₁ ⟨S_SL2,1,0⟩ = ⟨(β₁ ⟨S_SL2,1,0⟩).left,(β₁ ⟨S_SL2,1,0⟩).right,0⟩ :=
        O4.ext rfl rfl hsw
      rw [w5,ga,ga] at hcomm
      have hr := congrArg O4.right hcomm
      have hsq : (β₁ ⟨S_SL2,1,0⟩).right ^ 2 = 1 := by
        have hS2 : (⟨S_SL2,1,0⟩ : O4) ^ 2 = 1 := by
          rw [sq];apply O4.ext <;> simp only [ga,gc,mul_one]
          rw [← sq];exact ev
        have h' : β₁ ⟨S_SL2,1,0⟩ ^ 2 = 1 := by rw [← map_pow,hS2,map_one]
        rw [w5,sq] at h';simpa [sq,ga,gc] using congrArg O4.right h'
      rcases ia _ hr with h | h | h
      · exact h
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c;simp [R_SL2,Matrix.mul_apply,Fin.sum_univ_two] at c
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c;simp [R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two] at c
        revert c;decide
    · have w4 : β₁ ⟨1,R_SL2,0⟩ = ⟨1,R_SL2 * R_SL2,0⟩ := by rw [hβ₁1R,hB]
      rw [w4] at hcomm
      have hsw : (β₁ ⟨S_SL2,1,0⟩).swap = 0 := by
        rcases hS : β₁ ⟨S_SL2,1,0⟩ with ⟨sl,sr,st⟩
        rcases db st with rfl | rfl
        · rfl
        · exfalso;rw [hS,gb,ga,sl2T_mul,f5,sl2T_one,inv_one,mul_one,
            one_mul] at hcomm
          have hl := congrArg O4.left hcomm;dsimp only at hl
          have hr1 : (R_SL2 * R_SL2)⁻¹ = 1 := by
            calc (R_SL2 * R_SL2)⁻¹ = sl⁻¹ * (sl * (R_SL2 * R_SL2)⁻¹) := by group
              _ = sl⁻¹ * sl := by rw [hl]
              _ = 1 := inv_mul_cancel sl
          exact fe (inv_eq_one.mp hr1)
      refine ⟨hsw,?_⟩
      have w5 : β₁ ⟨S_SL2,1,0⟩ = ⟨(β₁ ⟨S_SL2,1,0⟩).left,(β₁ ⟨S_SL2,1,0⟩).right,0⟩ :=
        O4.ext rfl rfl hsw
      rw [w5,ga,ga] at hcomm
      have hr := congrArg O4.right hcomm
      have hsq : (β₁ ⟨S_SL2,1,0⟩).right ^ 2 = 1 := by
        have hS2 : (⟨S_SL2,1,0⟩ : O4) ^ 2 = 1 := by
          rw [sq];apply O4.ext <;> simp only [ga,gc,mul_one]
          rw [← sq];exact ev
        have h' : β₁ ⟨S_SL2,1,0⟩ ^ 2 = 1 := by rw [← map_pow,hS2,map_one]
        rw [w5,sq] at h';simpa [sq,ga,gc] using congrArg O4.right h'
      rcases ib _ hr with h | h | h
      · exact h
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c;simp [R_SL2,Matrix.mul_apply,Fin.sum_univ_two] at c
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c;simp [R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two] at c
        revert c;decide
  have hβ₁1S : (β₁ ⟨1,S_SL2,0⟩).swap = 0 ∧ (β₁ ⟨1,S_SL2,0⟩).left = 1 := by
    have hcomm : β₁ ⟨1,S_SL2,0⟩ * β₁ ⟨R_SL2,1,0⟩ = β₁ ⟨R_SL2,1,0⟩ * β₁ ⟨1,S_SL2,0⟩ := by
      rw [← map_mul,← map_mul];congr 1;apply O4.ext <;> simp [ga]
    rcases w3 with hA | hA
    · have w6 : β₁ ⟨R_SL2,1,0⟩ = ⟨R_SL2,1,0⟩ := by rw [hβ₁R1,hA]
      rw [w6] at hcomm
      have hsw : (β₁ ⟨1,S_SL2,0⟩).swap = 0 := by
        rcases hS : β₁ ⟨1,S_SL2,0⟩ with ⟨sl,sr,st⟩
        rcases db st with rfl | rfl
        · rfl
        · exfalso;rw [hS,gb,ga,f5,sl2T_one,inv_one,mul_one,one_mul] at hcomm
          have hr := congrArg O4.right hcomm;dsimp only at hr
          have hr1 : R_SL2⁻¹ = 1 := by
            calc R_SL2⁻¹ = sr⁻¹ * (sr * R_SL2⁻¹) := by group
              _ = sr⁻¹ * sr := by rw [hr]
              _ = 1 := inv_mul_cancel sr
          exact fd (inv_eq_one.mp hr1)
      refine ⟨hsw,?_⟩
      have w5 : β₁ ⟨1,S_SL2,0⟩ = ⟨(β₁ ⟨1,S_SL2,0⟩).left,(β₁ ⟨1,S_SL2,0⟩).right,0⟩ :=
        O4.ext rfl rfl hsw
      rw [w5,ga,ga] at hcomm
      have hl := congrArg O4.left hcomm
      have hsq : (β₁ ⟨1,S_SL2,0⟩).left ^ 2 = 1 := by
        have hS2 : (⟨1,S_SL2,0⟩ : O4) ^ 2 = 1 := by
          rw [sq];apply O4.ext <;> simp only [ga,gc,mul_one]
          rw [← sq];exact ev
        have h' : β₁ ⟨1,S_SL2,0⟩ ^ 2 = 1 := by rw [← map_pow,hS2,map_one]
        rw [w5,sq] at h';simpa [sq,ga,gc] using congrArg O4.left h'
      rcases ia _ hl with h | h | h
      · exact h
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c;simp [R_SL2,Matrix.mul_apply,Fin.sum_univ_two] at c
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c;simp [R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two] at c
        revert c;decide
    · have w6 : β₁ ⟨R_SL2,1,0⟩ = ⟨R_SL2 * R_SL2,1,0⟩ := by rw [hβ₁R1,hA]
      rw [w6] at hcomm
      have hsw : (β₁ ⟨1,S_SL2,0⟩).swap = 0 := by
        rcases hS : β₁ ⟨1,S_SL2,0⟩ with ⟨sl,sr,st⟩
        rcases db st with rfl | rfl
        · rfl
        · exfalso;rw [hS,gb,ga,sl2T_mul,f5,sl2T_one,inv_one,mul_one,
            one_mul] at hcomm
          have hr := congrArg O4.right hcomm;dsimp only at hr
          have hr1 : (R_SL2 * R_SL2)⁻¹ = 1 := by
            calc (R_SL2 * R_SL2)⁻¹ = sr⁻¹ * (sr * (R_SL2 * R_SL2)⁻¹) := by group
              _ = sr⁻¹ * sr := by rw [hr]
              _ = 1 := inv_mul_cancel sr
          exact fe (inv_eq_one.mp hr1)
      refine ⟨hsw,?_⟩
      have w5 : β₁ ⟨1,S_SL2,0⟩ = ⟨(β₁ ⟨1,S_SL2,0⟩).left,(β₁ ⟨1,S_SL2,0⟩).right,0⟩ :=
        O4.ext rfl rfl hsw
      rw [w5,ga,ga] at hcomm
      have hl := congrArg O4.left hcomm
      have hsq : (β₁ ⟨1,S_SL2,0⟩).left ^ 2 = 1 := by
        have hS2 : (⟨1,S_SL2,0⟩ : O4) ^ 2 = 1 := by
          rw [sq];apply O4.ext <;> simp only [ga,gc,mul_one]
          rw [← sq];exact ev
        have h' : β₁ ⟨1,S_SL2,0⟩ ^ 2 = 1 := by rw [← map_pow,hS2,map_one]
        rw [w5,sq] at h';simpa [sq,ga,gc] using congrArg O4.left h'
      rcases ib _ hl with h | h | h
      · exact h
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c;simp [R_SL2,Matrix.mul_apply,Fin.sum_univ_two] at c
      · exfalso;rw [h] at hsq
        have c := congrArg (fun M : SL2 => M.1 0 1) hsq
        rw [eo,ep] at c;simp [R_SL2,en,Matrix.mul_apply,Fin.sum_univ_two] at c
        revert c;decide
  let incl : SL2 × SL2 →* O4 := { toFun := fun p => ⟨p.1,p.2,0⟩,map_one' := rfl,map_mul' := fun _ _ => rfl }
  have hβ₁_mem : ∀ p : SL2 × SL2,(β₁ (incl p)).swap = 0 := by
    intro p
    have w7 : ∀ A : SL2,(β₁ ⟨A,1,0⟩).swap = 0 := by
      let f : SL2 →* Multiplicative (ZMod 2) :=
        { toFun := fun A => Multiplicative.ofAdd (β₁ ⟨A,1,0⟩).swap
          map_one' := by change Multiplicative.ofAdd (β₁ 1).swap = 1;rw [map_one];rfl
          map_mul' := fun a b => by
            have : (⟨a * b,1,0⟩ : O4) = ⟨a,1,0⟩ * ⟨b,1,0⟩ := O4.ext rfl (mul_one 1).symm rfl
            rw [this,map_mul,gu];rfl }
      have hf : f = 1 := fg f 1
        (by apply Multiplicative.toAdd.injective;change (β₁ ⟨R_SL2,1,0⟩).swap = 0;rw [hβ₁R1])
        (by apply Multiplicative.toAdd.injective;change (β₁ ⟨S_SL2,1,0⟩).swap = 0;exact hβ₁S1.1)
      intro A;exact congrArg Multiplicative.toAdd (congrArg (fun g : SL2 →* _ => g A) hf)
    have w8 : ∀ B : SL2,(β₁ ⟨1,B,0⟩).swap = 0 := by
      let f : SL2 →* Multiplicative (ZMod 2) :=
        { toFun := fun B => Multiplicative.ofAdd (β₁ ⟨1,B,0⟩).swap
          map_one' := by change Multiplicative.ofAdd (β₁ 1).swap = 1;rw [map_one];rfl
          map_mul' := fun a b => by
            have : (⟨1,a * b,0⟩ : O4) = ⟨1,a,0⟩ * ⟨1,b,0⟩ := O4.ext (mul_one 1).symm rfl rfl
            rw [this,map_mul,gu];rfl }
      have hf : f = 1 := fg f 1
        (by apply Multiplicative.toAdd.injective;change (β₁ ⟨1,R_SL2,0⟩).swap = 0;rw [hβ₁1R])
        (by apply Multiplicative.toAdd.injective;change (β₁ ⟨1,S_SL2,0⟩).swap = 0;exact hβ₁1S.1)
      intro B;exact congrArg Multiplicative.toAdd (congrArg (fun g : SL2 →* _ => g B) hf)
    have hp : incl p = ⟨p.1,1,0⟩ * ⟨1,p.2,0⟩ := O4.ext (mul_one p.1).symm (one_mul p.2).symm rfl
    rw [hp,map_mul,gu,w7,w8,add_zero]
  let α_hom : SL2 × SL2 →* SL2 × SL2 :=
    { toFun := fun p => ((β₁ (incl p)).left,(β₁ (incl p)).right)
      map_one' := by change ((β₁ 1).left,(β₁ 1).right) = (1,1);rw [map_one];rfl
      map_mul' := fun p q => by
        rw [map_mul,map_mul]
        have hp := hβ₁_mem p;have hq := hβ₁_mem q
        have w9 : β₁ (incl p) = ⟨(β₁ (incl p)).left,(β₁ (incl p)).right,0⟩ := O4.ext rfl rfl hp
        have xa : β₁ (incl q) = ⟨(β₁ (incl q)).left,(β₁ (incl q)).right,0⟩ := O4.ext rfl rfl hq
        rw [w9,xa,ga];rfl }
  have hα_inj : Function.Injective α_hom := by
    intro p q hpq
    have : β₁ (incl p) = β₁ (incl q) :=
      O4.ext (congrArg Prod.fst hpq) (congrArg Prod.snd hpq) ((hβ₁_mem p).trans (hβ₁_mem q).symm)
    have hincl : incl p = incl q := β₁.injective this
    exact Prod.ext (congrArg O4.left hincl) (congrArg O4.right hincl)
  let α : MulAut (SL2 × SL2) := MulEquiv.ofBijective α_hom ((Finite.injective_iff_bijective).mp hα_inj)
  have hfst : (α (R_SL2,1)).2 = 1 := by change (β₁ ⟨R_SL2,1,0⟩).right = 1;rw [hβ₁R1]
  rcases ij α hfst with ⟨P,Q,hPQ⟩
  refine ⟨P,Q,?_⟩
  have hβ₂ : ∀ A B : SL2,(MulAut.conj (⟨P⁻¹,Q⁻¹,0⟩ : O4) * β₁) (⟨A,B,0⟩ : O4) = ⟨A,B,0⟩ := by
    intro A B
    have h1 : β₁ ⟨A,B,0⟩ = ⟨P * A * P⁻¹,Q * B * Q⁻¹,0⟩ := by
      have ha := hPQ A B
      exact O4.ext (congrArg Prod.fst ha) (congrArg Prod.snd ha) (hβ₁_mem (A,B))
    rw [MulAut.mul_apply,MulAut.conj_apply,h1,gd,ga,ga]
    apply O4.ext
    · change P⁻¹ * (P * A * P⁻¹) * P⁻¹⁻¹ = A;group
    · change Q⁻¹ * (Q * B * Q⁻¹) * Q⁻¹⁻¹ = B;group
    · simp
  have hβ₂T : (MulAut.conj (⟨P⁻¹,Q⁻¹,0⟩ : O4) * β₁) (⟨1,1,1⟩ : O4) = ⟨1,1,1⟩ := by
    let β₂ := MulAut.conj (⟨P⁻¹,Q⁻¹,0⟩ : O4) * β₁
    let d : O4 := β₂ ⟨1,1,1⟩ * (⟨1,1,1⟩ : O4)⁻¹
    have hcomm : ∀ A B : SL2,d * ⟨A,B,0⟩ = ⟨A,B,0⟩ * d := by
      intro A B
      have h' : β₂ ⟨1,1,1⟩ * ⟨(f4 B)⁻¹,(f4 A)⁻¹,0⟩ = ⟨A,B,0⟩ * β₂ ⟨1,1,1⟩ := by
        have hm : (⟨1,1,1⟩ : O4) * ⟨(f4 B)⁻¹,(f4 A)⁻¹,0⟩ = ⟨A,B,0⟩ * ⟨1,1,1⟩ := by
          rw [gb,ga];simp
        have hmap := congrArg β₂ hm
        rw [map_mul,map_mul,hβ₂,hβ₂] at hmap
        exact hmap
      calc d * ⟨A,B,0⟩ = β₂ ⟨1,1,1⟩ * (⟨1,1,1⟩⁻¹ * ⟨A,B,0⟩) := by simp [d,mul_assoc]
        _ = β₂ ⟨1,1,1⟩ * (⟨(f4 B)⁻¹,(f4 A)⁻¹,0⟩ * ⟨1,1,1⟩⁻¹) := by
            congr 1;rw [gf,gb,ga];simp [du]
        _ = (β₂ ⟨1,1,1⟩ * ⟨(f4 B)⁻¹,(f4 A)⁻¹,0⟩) * ⟨1,1,1⟩⁻¹ := by simp [mul_assoc]
        _ = ⟨A,B,0⟩ * d := by rw [h',mul_assoc]
    have hd1 : d = 1 := by
      rcases hd : d with ⟨dl,dr,dt⟩
      have hR := hcomm R_SL2 1
      rcases db dt with rfl | rfl
      · have hl : dl = 1 := by
          apply ej;intro M
          have hM := congrArg O4.left (hcomm M 1)
          simp [hd,ga] at hM;calc dl * M * dl⁻¹ = M * dl * dl⁻¹ := by rw [hM]
            _ = M := by group
        have hr : dr = 1 := by
          apply ej;intro M
          have hM := congrArg O4.right (hcomm 1 M)
          simp [hd,ga] at hM;calc dr * M * dr⁻¹ = M * dr * dr⁻¹ := by rw [hM]
            _ = M := by group
        rw [hl,hr];rfl
      · exfalso
        rw [hd,gb,ga,f5] at hR
        have hr := congrArg O4.right hR
        dsimp only at hr
        have hr1 : R_SL2⁻¹ = 1 := by
          calc R_SL2⁻¹ = dr⁻¹ * (dr * R_SL2⁻¹) := by group
            _ = dr⁻¹ * (1 * dr) := by rw [hr]
            _ = 1 := by group
        exact fd (inv_eq_one.mp hr1)
    change β₂ ⟨1,1,1⟩ = ⟨1,1,1⟩
    calc β₂ ⟨1,1,1⟩ = d * ⟨1,1,1⟩ := by simp [d,mul_assoc]
      _ = ⟨1,1,1⟩ := by rw [hd1,one_mul]
  have hβ₂_eq1 : MulAut.conj (⟨P⁻¹,Q⁻¹,0⟩ : O4) * β₁ = 1 := by
    apply MulEquiv.ext;intro o
    rcases o with ⟨A,B,ot⟩
    rcases db ot with rfl | rfl
    · exact hβ₂ A B
    · have hm : (⟨A,B,1⟩ : O4) = ⟨A,B,0⟩ * ⟨1,1,1⟩ := by rw [ga];simp
      rw [hm,map_mul,hβ₂,hβ₂T];rfl
  have xb : (⟨P⁻¹,Q⁻¹,0⟩ : O4) = (⟨P,Q,0⟩ : O4)⁻¹ := (gd P Q).symm
  rw [xb] at hβ₂_eq1
  calc β₁ = (MulAut.conj (⟨P,Q,0⟩ : O4)⁻¹)⁻¹ * (MulAut.conj (⟨P,Q,0⟩ : O4)⁻¹ * β₁) := by
        rw [← mul_assoc,inv_mul_cancel,one_mul]
    _ = MulAut.conj (⟨P,Q,0⟩ : O4) := by rw [hβ₂_eq1,mul_one,← map_inv,inv_inv]
private lemma i2 (β₁ : MulAut O4)
  (hβ₁R1 : β₁ ⟨R_SL2,1,0⟩ = ⟨(β₁ ⟨R_SL2,1,0⟩).left,1,0⟩)
  (h1R_eq : β₁ ⟨1,R_SL2,0⟩ = ⟨(β₁ ⟨1,R_SL2,0⟩).left,1,0⟩) : False := by
 have xc : β₁ ⟨R_SL2,1,0⟩ ≠ 1 := fun h => by
  have : (⟨R_SL2,1,0⟩ : O4) = 1 := β₁.injective (h.trans (map_one β₁).symm)
  exact fd (congrArg O4.left this)
 have xd : β₁ ⟨1,R_SL2,0⟩ ≠ 1 := fun h => by
  have : (⟨1,R_SL2,0⟩ : O4) = 1 := β₁.injective (h.trans (map_one β₁).symm)
  exact fd (congrArg O4.right this)
 have xe : (β₁ ⟨R_SL2,1,0⟩).left ^ 3 = 1 := by
  have h' : β₁ ⟨R_SL2,1,0⟩ ^ 3 = 1 := by rw [← map_pow,iy,map_one]
  rw [pow_three,hβ₁R1,ga,ga] at h'
  have hl := congrArg O4.left h'
  change (β₁ ⟨R_SL2,1,0⟩).left * ((β₁ ⟨R_SL2,1,0⟩).left * (β₁ ⟨R_SL2,1,0⟩).left) = 1 at hl
  rwa [pow_three]
 have xf : (β₁ ⟨1,R_SL2,0⟩).left ^ 3 = 1 := by
  have h' : β₁ ⟨1,R_SL2,0⟩ ^ 3 = 1 := by rw [← map_pow,iz,map_one]
  rw [pow_three,h1R_eq,ga,ga] at h'
  have hl := congrArg O4.left h'
  change (β₁ ⟨1,R_SL2,0⟩).left * ((β₁ ⟨1,R_SL2,0⟩).left * (β₁ ⟨1,R_SL2,0⟩).left) = 1 at hl
  rwa [pow_three]
 have hsq : R_SL2 * R_SL2 ≠ 1 := fun h => by
  have hc := et
  rw [pow_three,h,mul_one] at hc
  exact fd hc
 rcases fi _ (fun h => xc (by rw [hβ₁R1,h];rfl)) xe with hA | hA <;>
  rcases fi _ (fun h => xd (by rw [h1R_eq,h];rfl)) xf with hB | hB
 ·
  have : β₁ ⟨1,R_SL2,0⟩ = β₁ ⟨R_SL2,1,0⟩ := by rw [h1R_eq,hβ₁R1,hA,hB]
  exact fd (congrArg O4.left (β₁.injective this)).symm
 ·
  have heq : β₁ ⟨1,R_SL2,0⟩ = β₁ (⟨R_SL2,1,0⟩ * ⟨R_SL2,1,0⟩) := by
   rw [map_mul,h1R_eq,hβ₁R1,hA,hB,ga,mul_one]
  have hl := congrArg O4.left (β₁.injective heq)
  rw [ga] at hl
  exact hsq hl.symm
 ·
  have h2 : (R_SL2 * R_SL2) * (R_SL2 * R_SL2) = R_SL2 := by
   rw [← mul_assoc (R_SL2 * R_SL2) R_SL2 R_SL2,mul_assoc R_SL2 R_SL2 R_SL2,← pow_three,
    et,one_mul]
  have heq : β₁ ⟨1,R_SL2,0⟩ = β₁ (⟨R_SL2,1,0⟩ * ⟨R_SL2,1,0⟩) := by
   rw [map_mul,h1R_eq,hβ₁R1,hA,hB,ga,h2,mul_one]
  have hl := congrArg O4.left (β₁.injective heq)
  rw [ga] at hl
  exact hsq hl.symm
 ·
  have : β₁ ⟨1,R_SL2,0⟩ = β₁ ⟨R_SL2,1,0⟩ := by rw [h1R_eq,hβ₁R1,hA,hB]
  exact fd (congrArg O4.left (β₁.injective this)).symm
private lemma i3 (β : MulAut O4)
  (hR1_prop : (β ⟨R_SL2,1,0⟩).swap = 0 ∧
   ((β ⟨R_SL2,1,0⟩).left = 1 ∨ (β ⟨R_SL2,1,0⟩).right = 1))
  (h1R_prop : (β ⟨1,R_SL2,0⟩).swap = 0 ∧
   ((β ⟨1,R_SL2,0⟩).left = 1 ∨ (β ⟨1,R_SL2,0⟩).right = 1)) :
  ∃ g₀ : O4,β = MulAut.conj g₀ := by
 let t : ZMod 2 := if (β ⟨R_SL2,1,0⟩).right = 1 then 0 else 1
 let oT : O4 := ⟨1,1,t⟩
 let β₁ : MulAut O4 := MulAut.conj oT⁻¹ * β
 have hβ₁_def : ∀ x : O4,β₁ x = oT⁻¹ * β x * oT⁻¹⁻¹ := fun _ => rfl
 have hβ₁R1 : β₁ ⟨R_SL2,1,0⟩ = ⟨(β₁ ⟨R_SL2,1,0⟩).left,1,0⟩ := by
  have hsw : (β₁ ⟨R_SL2,1,0⟩).swap = 0 := by
   rw [hβ₁_def,inv_inv,gu,gu,gg,hR1_prop.1,add_zero]
   exact b4 _
  have hrt : (β₁ ⟨R_SL2,1,0⟩).right = 1 := by
   rw [hβ₁_def,inv_inv]
   by_cases hc : (β ⟨R_SL2,1,0⟩).right = 1
   ·
    have ht0 : t = 0 := by dsimp only [t];exact if_pos hc
    have ws : oT = 1 := by simp [oT,ht0,gc]
    rw [ws,inv_one,one_mul,mul_one,hc]
   ·
    have ht1 : t = 1 := by dsimp only [t];exact if_neg hc
    have hl1 : (β ⟨R_SL2,1,0⟩).left = 1 := hR1_prop.2.resolve_right hc
    have hbt : β ⟨R_SL2,1,0⟩ = ⟨1,(β ⟨R_SL2,1,0⟩).right,0⟩ :=
     O4.ext hl1 rfl hR1_prop.1
    rw [hbt,show oT = ⟨1,1,1⟩ from by simp [oT,ht1],gf,sl2T_one,gb,
     add_zero,gb]
    simp [sl2T_one,du]
  exact O4.ext rfl hrt hsw
 have hβ₁1R : β₁ ⟨1,R_SL2,0⟩ = ⟨1,(β₁ ⟨1,R_SL2,0⟩).right,0⟩ := by
  have hsw : (β₁ ⟨1,R_SL2,0⟩).swap = 0 := by
   rw [hβ₁_def,inv_inv,gu,gu,gg,h1R_prop.1,add_zero]
   exact b4 _
  have hor : (β₁ ⟨1,R_SL2,0⟩).left = 1 ∨ (β₁ ⟨1,R_SL2,0⟩).right = 1 := by
   by_cases hc : (β ⟨R_SL2,1,0⟩).right = 1
   ·
    have ht0 : t = 0 := by dsimp only [t];exact if_pos hc
    have ws : oT = 1 := by simp [oT,ht0,gc]
    rw [hβ₁_def,ws,inv_one,inv_one,one_mul,mul_one]
    exact h1R_prop.2
   ·
    have ht1 : t = 1 := by dsimp only [t];exact if_neg hc
    have hbt : β ⟨1,R_SL2,0⟩ = ⟨(β ⟨1,R_SL2,0⟩).left,(β ⟨1,R_SL2,0⟩).right,0⟩ :=
     O4.ext rfl rfl h1R_prop.1
    rw [hβ₁_def,inv_inv,hbt,show oT = ⟨1,1,1⟩ from by simp [oT,ht1],gf,
     sl2T_one,gb,add_zero,gb]
    simp only [du,ga,mul_one,one_mul,sl2T_one,inv_one,inv_inv]
    rcases h1R_prop.2 with hl | hr
    ·
     right;simp [hl]
    ·
     left;simp [hr]
  rcases hor with hl | hr
  ·
   exact O4.ext hl rfl hsw
  ·
   exact False.elim (i2 β₁ hβ₁R1 (O4.ext rfl hr hsw))
 obtain ⟨P,Q,hPQ⟩ := i1 β₁ hβ₁R1 hβ₁1R
 refine ⟨oT * ⟨P,Q,0⟩,?_⟩
 rw [map_mul,← hPQ]
 change β = MulAut.conj oT * (MulAut.conj oT⁻¹ * β)
 rw [← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
private lemma i4 (ψ : MulAut W) (β : MulAut O4)
    (hβ_o : ∀ w : W,(ψ w).o = β w.o)
    (o0 : O4) (ho3 : o0 ^ 3 = 1) (hone : o0 ≠ 1)
    (hfix0 : ∀ m : M2,gh o0 m = m → m = 0) :
    (β o0).swap = 0 ∧ ((β o0).left = 1 ∨ (β o0).right = 1) := by
  have xg : β o0 ^ 3 = 1 := by rw [← map_pow,ho3,map_one]
  have hbone : β o0 ≠ 1 := fun h => hone (β.injective (h.trans (map_one β).symm))
  have hswap : (β o0).swap = 0 := by
    have hs3 : (β o0 ^ 3).swap = 0 := by rw [xg];rfl
    rw [pow_three,gu,gu] at hs3
    have xh : (β o0).swap + ((β o0).swap + (β o0).swap) = 0 := hs3
    rw [b4,add_zero] at xh
    exact xh
  refine ⟨hswap,?_⟩
  by_contra hboth
  rw [not_or] at hboth
  have xi : β o0 = ⟨(β o0).left,(β o0).right,0⟩ := O4.ext rfl rfl hswap
  have hL3 : (β o0).left ^ 3 = 1 := by
    have h' := congrArg O4.left xg
    rw [xi,pow_three,ga,ga] at h'
    change (β o0).left * ((β o0).left * (β o0).left) = 1 at h'
    rwa [pow_three]
  have hR3 : (β o0).right ^ 3 = 1 := by
    have h' := congrArg O4.right xg
    rw [xi,pow_three,ga,ga] at h'
    change (β o0).right * ((β o0).right * (β o0).right) = 1 at h'
    rwa [pow_three]
  obtain ⟨m,hmne,hmfix⟩ := i0 _ _ hL3 hR3 hboth.1 hboth.2
  have hcomm : ψ ⟨0,o0⟩ * ⟨m,1⟩ = ⟨m,1⟩ * ψ ⟨0,o0⟩ := by
    have h' : ψ ⟨0,o0⟩ * ⟨m,1⟩ * (ψ ⟨0,o0⟩)⁻¹ = ⟨m,1⟩ := by
      rw [ix,show (ψ ⟨0,o0⟩).o = β o0 from hβ_o ⟨0,o0⟩,xi,hmfix]
    calc ψ ⟨0,o0⟩ * ⟨m,1⟩ = (ψ ⟨0,o0⟩ * ⟨m,1⟩ * (ψ ⟨0,o0⟩)⁻¹) * ψ ⟨0,o0⟩ :=
          (inv_mul_cancel_right _ _).symm
      _ = ⟨m,1⟩ * ψ ⟨0,o0⟩ := by rw [h']
  have xj : ⟨0,o0⟩ * ψ⁻¹ ⟨m,1⟩ = ψ⁻¹ ⟨m,1⟩ * ⟨0,o0⟩ := by
    apply ψ.injective
    have xk : ψ (ψ⁻¹ ⟨m,1⟩) = ⟨m,1⟩ := by
      change (ψ * ψ⁻¹) ⟨m,1⟩ = ⟨m,1⟩
      rw [mul_inv_cancel,MulAut.one_apply]
    rw [map_mul,map_mul,xk]
    exact hcomm
  have hmo : (ψ⁻¹ ⟨m,1⟩).o = 1 := (iw ψ⁻¹ _).mpr rfl
  have xm : ψ⁻¹ ⟨m,1⟩ = ⟨(ψ⁻¹ ⟨m,1⟩).mat,1⟩ := W.ext rfl hmo
  have hm'_ne : (ψ⁻¹ ⟨m,1⟩).mat ≠ 0 := by
    intro h0
    have h1 : ψ⁻¹ ⟨m,1⟩ = 1 := W.ext h0 hmo
    have h2 : (⟨m,1⟩ : W) = 1 := ψ⁻¹.injective (h1.trans (map_one ψ⁻¹).symm)
    exact hmne (congrArg W.mat h2)
  have va : (⟨gh o0 (ψ⁻¹ ⟨m,1⟩).mat,1⟩ : W) = ⟨(ψ⁻¹ ⟨m,1⟩).mat,1⟩ := by
    rw [← ix ⟨0,o0⟩ (ψ⁻¹ ⟨m,1⟩).mat,← xm,xj,mul_assoc,mul_inv_cancel,
      mul_one]
  exact hm'_ne (hfix0 _ (congrArg W.mat va))
private lemma i5 (ψ : MulAut W) (β : MulAut O4)
    (hβ_o : ∀ w : W,(ψ w).o = β w.o) :
    ∃ g₀ : O4,∀ o : O4,((MulAut.conj (⟨0,g₀⟩ : W)⁻¹ * ψ) ⟨0,o⟩).o = o := by
  have hR1_prop := i4 ψ β hβ_o ⟨R_SL2,1,0⟩ iy
    (fun h => fd (congrArg O4.left h))
    (fun m hm => h7 m (by simpa [gh] using hm))
  have h1R_prop := i4 ψ β hβ_o ⟨1,R_SL2,0⟩ iz
    (fun h => fd (congrArg O4.right h))
    (fun m hm => by
      have hm' : m * R_SL2⁻¹.1 = m := by simpa [gh,ep] using hm
      have hmR : m * R_SL2.1 = m := by
        have := congrArg (fun Z : M2 => Z * R_SL2.1) hm'
        rw [Matrix.mul_assoc,← en,inv_mul_cancel,ep,Matrix.mul_one] at this
        exact this.symm
      have hmT : R_SL2.1 * Matrix.transpose m = Matrix.transpose m := by
        have := congrArg Matrix.transpose hmR
        rwa [Matrix.transpose_mul,← sl2T_coe,f5] at this
      have h0 := h7 (Matrix.transpose m) hmT
      rw [← Matrix.transpose_transpose m,h0,Matrix.transpose_zero])
  obtain ⟨g₀,hg₀⟩ := i3 β hR1_prop h1R_prop
  refine ⟨g₀,fun o => ?_⟩
  rw [MulAut.mul_apply,MulAut.conj_apply,inv_inv,gq,gq,gs]
  dsimp only
  rw [hβ_o ⟨0,o⟩]
  have hb : β o = g₀ * o * g₀⁻¹ := by rw [hg₀];rfl
  rw [hb]
  calc g₀⁻¹ * (g₀ * o * g₀⁻¹) * g₀ = (g₀⁻¹ * g₀) * o * (g₀⁻¹ * g₀) := by simp only [mul_assoc]
    _ = o := by rw [inv_mul_cancel,one_mul,mul_one]
private lemma i6 (ψ : MulAut W) :
    ∃ g₀ : O4,∀ o : O4,((MulAut.conj (⟨0,g₀⟩ : W)⁻¹ * ψ) ⟨0,o⟩).o = o := by
  let β_hom : O4 →* O4 :=
    { toFun := fun o => (ψ ⟨0,o⟩).o
      map_one' := by
        have : (⟨0,(1 : O4)⟩ : W) = 1 := rfl
        rw [this,map_one];rfl
      map_mul' := fun o₁ o₂ => by
        have hm : (⟨0,o₁ * o₂⟩ : W) = ⟨0,o₁⟩ * ⟨0,o₂⟩ := by
          apply W.ext <;> simp [gq,gi]
        rw [hm,map_mul];rfl }
  have hβ_inj : Function.Injective β_hom := by
    intro o₁ o₂ ho
    have h1 : (ψ (⟨0,o₁⟩ * ⟨0,o₂⟩⁻¹)).o = 1 := by
      rw [map_mul,map_inv]
      change β_hom o₁ * (β_hom o₂)⁻¹ = 1
      rw [ho,mul_inv_cancel]
    have h2 : (⟨0,o₁⟩ * (⟨0,o₂⟩ : W)⁻¹).o = 1 := (iw ψ _).mp h1
    change o₁ * o₂⁻¹ = 1 at h2
    exact mul_inv_eq_one.mp h2
  let β : MulAut O4 := MulEquiv.ofBijective β_hom ((Finite.injective_iff_bijective).mp hβ_inj)
  have hβ_o : ∀ w : W,(ψ w).o = β w.o := by
    intro w
    have hd : w = ⟨w.mat,1⟩ * ⟨0,w.o⟩ := by
      apply W.ext <;> simp [gq,gj]
    conv_lhs => rw [hd,map_mul]
    have h1 : (ψ ⟨w.mat,1⟩).o = 1 := (iw ψ _).mpr rfl
    change (ψ ⟨w.mat,1⟩).o * β w.o = β w.o
    rw [h1,one_mul]
  exact i5 ψ β hβ_o
private lemma i7 (ψ : MulAut W) (ho : ∀ o : O4,(ψ ⟨0,o⟩).o = o) :
    ∃ Y₁ : M2,ψ = MulAut.conj ⟨Y₁,1⟩ := by
  have vr : ∀ M₁ M₂ : SL2,
      (ψ ⟨0,⟨M₁ * M₂,1,0⟩⟩).mat =
        (ψ ⟨0,⟨M₁,1,0⟩⟩).mat + M₁.1 * (ψ ⟨0,⟨M₂,1,0⟩⟩).mat := by
    intro M₁ M₂
    have hm : (⟨0,⟨M₁ * M₂,1,0⟩⟩ : W) = ⟨0,⟨M₁,1,0⟩⟩ * ⟨0,⟨M₂,1,0⟩⟩ := by
      apply W.ext <;> simp [gq,gh,ga]
    rw [hm,map_mul,gq,gh,ho ⟨M₁,1,0⟩]
    simp [ep]
  rcases fr (fun M => (ψ ⟨0,⟨M,1,0⟩⟩).mat) vr with ⟨Y₁,hY₁⟩
  refine ⟨Y₁,?_⟩
  let φ : MulAut W := MulAut.conj ⟨Y₁,1⟩⁻¹ * ψ
  have hφ_def : ∀ w : W,φ w = ⟨Y₁,1⟩⁻¹ * ψ w * ⟨Y₁,1⟩⁻¹⁻¹ := fun _ => rfl
  have hφ_o : ∀ w : W,(φ w).o = w.o := by
    intro w
    have hd : w = ⟨w.mat,1⟩ * ⟨0,w.o⟩ := by apply W.ext <;> simp [gq,gj]
    have hψ_w : (ψ w).o = w.o := by
      conv_lhs => rw [hd,map_mul]
      have h0 : (ψ ⟨w.mat,1⟩).o = 1 := (iw ψ _).mpr rfl
      change (ψ ⟨w.mat,1⟩).o * (ψ ⟨0,w.o⟩).o = w.o
      rw [h0,one_mul,ho w.o]
    have h1 : (⟨Y₁,1⟩ : W)⁻¹.o = 1 := by rw [gs];exact inv_one
    rw [hφ_def,inv_inv,gq,gq];dsimp only
    rw [h1,one_mul,mul_one,hψ_w]
  have hφ_left0 : ∀ A : SL2,(φ ⟨0,⟨A,1,0⟩⟩).mat = 0 := by
    intro A
    have h1 : (⟨Y₁,1⟩ : W)⁻¹ = ⟨Y₁,1⟩ := by apply W.ext <;> simp [gs,gj]
    rw [hφ_def,inv_inv,h1,gq,gq];dsimp only
    rw [gj,ho ⟨A,1,0⟩,one_mul,hY₁ A]
    simp only [gh,if_true,ep,inv_one,Matrix.one_mul,Matrix.mul_one]
    apply Matrix.ext;intro i j;simp only [Matrix.add_apply,Matrix.zero_apply]
    calc Y₁ i j + (Y₁ i j + (A.1 * Y₁) i j) + (A.1 * Y₁) i j
        = (Y₁ i j + Y₁ i j) + ((A.1 * Y₁) i j + (A.1 * Y₁) i j) := by ring
      _ = 0 := by rw [b4,b4,add_zero]
  have hφ_right0 : ∀ B : SL2,(φ ⟨0,⟨1,B,0⟩⟩).mat = 0 := by
    intro B
    have hc : (⟨0,⟨R_SL2,1,0⟩⟩ : W) * ⟨0,⟨1,B,0⟩⟩ = ⟨0,⟨1,B,0⟩⟩ * ⟨0,⟨R_SL2,1,0⟩⟩ := by
      apply W.ext <;> simp [gq,gh,ga]
    have hm := congrArg W.mat (congrArg φ hc)
    rw [map_mul,map_mul,gq,gq,hφ_left0 R_SL2,hφ_o,hφ_o,gi,
      zero_add,add_zero,gh] at hm
    dsimp only at hm
    rw [if_pos rfl,inv_one,ep,Matrix.mul_one] at hm
    exact h7 _ hm
  have hφ_T0 : (φ ⟨0,⟨1,1,1⟩⟩).mat = 0 := by
    have hc : (⟨0,⟨R_SL2,1,0⟩⟩ : W) * ⟨0,⟨1,1,1⟩⟩ = ⟨0,⟨1,1,1⟩⟩ * ⟨0,⟨1,R_SL2⁻¹,0⟩⟩ := by
      apply W.ext
      · simp [gq,gi]
      · simp [gq,ga,gb,f5]
    have hm := congrArg W.mat (congrArg φ hc)
    rw [map_mul,map_mul,gq,gq,hφ_left0 R_SL2,hφ_right0 R_SL2⁻¹,hφ_o,hφ_o,
      gi,zero_add,add_zero,gh] at hm
    dsimp only at hm
    rw [if_pos rfl,inv_one,ep,Matrix.mul_one] at hm
    exact h7 _ hm
  have hφ_O40 : ∀ o : O4,(φ ⟨0,o⟩).mat = 0 := by
    intro ⟨A,B,ot⟩
    have h0 : ∀ A B : SL2,(φ ⟨0,⟨A,B,0⟩⟩).mat = 0 := fun A B => by
      have hm : (⟨0,⟨A,B,0⟩⟩ : W) = ⟨0,⟨A,1,0⟩⟩ * ⟨0,⟨1,B,0⟩⟩ := by
        apply W.ext <;> simp [gq,gh,ga]
      rw [hm,map_mul,gq,hφ_left0,hφ_right0,hφ_o,gi,add_zero]
    rcases db ot with rfl | rfl
    · exact h0 A B
    · have hm : (⟨0,⟨A,B,1⟩⟩ : W) = ⟨0,⟨A,B,0⟩⟩ * ⟨0,⟨1,1,1⟩⟩ := by
        apply W.ext
        · simp [gq,gi]
        · simp [gq,ga]
      rw [hm,map_mul,gq,h0,hφ_T0,hφ_o,gi,add_zero]
  let L : M2 →+ M2 :=
    { toFun := fun X => (φ ⟨X,1⟩).mat
      map_zero' := by have h0 : (⟨(0 : M2),(1 : O4)⟩ : W) = 1 := rfl;rw [h0,map_one];rfl
      map_add' := fun X₁ X₂ => by
        have hm : (⟨X₁ + X₂,(1 : O4)⟩ : W) = ⟨X₁,1⟩ * ⟨X₂,1⟩ := by
          apply W.ext <;> simp [gq,gj]
        rw [hm,map_mul,gq,hφ_o];simp [gj] }
  have wo : ∀ A B : SL2,∀ X : M2,L (A.1 * X * B⁻¹.1) = A.1 * L X * B⁻¹.1 := by
    intro A B X
    have hm : (⟨A.1 * X * B⁻¹.1,1⟩ : W) = ⟨0,⟨A,B,0⟩⟩ * ⟨X,1⟩ * (⟨0,⟨A,B,0⟩⟩ : W)⁻¹ := by
      apply W.ext <;> simp [gq,gs,gh,gd,ga,gc]
    dsimp only [L,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rw [hm,map_mul,map_mul,map_inv,gq,gq,hφ_O40,hφ_o,hφ_o]
    have xn : (φ ⟨0,⟨A,B,0⟩⟩)⁻¹.mat = 0 := by
      simp [gs,hφ_O40,gi]
    rw [xn];simp [gh]
  have hL_left := fq L (fun M X => by simpa using wo M 1 X)
  have wp : ∀ B : SL2,L 1 * B.1 = B.1 * L 1 := by
    intro B
    have h1 := wo 1 B⁻¹ 1
    simp only [inv_inv,ep,Matrix.one_mul,Matrix.mul_one] at h1
    rw [hL_left B.1] at h1;exact h1.symm
  have wq : L 1 ≠ 0 := by
    intro h0
    have h1 : φ ⟨1,1⟩ = 1 := W.ext (by rw [show (1 : W).mat = 0 from rfl];exact h0) (hφ_o _)
    have h2 : (⟨1,1⟩ : W) = 1 := φ.injective (h1.trans (map_one φ).symm)
    have c := congrArg (fun w : W => w.mat 0 0) h2
    simp [gr] at c
  have hL1 : L 1 = 1 := (g9 (L 1) wp).resolve_left wq
  have hφ_eq1 : φ = 1 := by
    apply MulEquiv.ext;intro w
    have hd : w = ⟨w.mat,1⟩ * ⟨0,w.o⟩ := by apply W.ext <;> simp [gq,gj]
    conv_lhs => rw [hd,map_mul]
    have hm1 : φ ⟨w.mat,1⟩ = ⟨w.mat,1⟩ :=
      W.ext (by change L w.mat = w.mat;rw [hL_left,hL1,Matrix.mul_one]) (hφ_o _)
    have hm2 : φ ⟨0,w.o⟩ = ⟨0,w.o⟩ := W.ext (hφ_O40 w.o) (hφ_o _)
    rw [hm1,hm2,← hd];rfl
  rw [show ψ = MulAut.conj ⟨Y₁,1⟩ * φ from by
    dsimp only [φ];rw [← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul],hφ_eq1,mul_one]
noncomputable def autW_equiv_W : W ≃* MulAut W :=
 MulEquiv.ofBijective MulAut.conj ⟨af ig,fun φ => by
  obtain ⟨g₀,hg₀⟩ := i6 φ
  have hg₀' : ∀ o : O4,((MulAut.conj (⟨0,g₀⟩ : W)⁻¹ * φ) ⟨0,o⟩).o = o := hg₀
  obtain ⟨Y₁,hY₁⟩ := i7 (MulAut.conj (⟨0,g₀⟩ : W)⁻¹ * φ) hg₀'
  refine ⟨⟨0,g₀⟩ * ⟨Y₁,1⟩,?_⟩
  rw [map_mul,← hY₁,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]⟩
lemma i8 (f : H →* Multiplicative (ZMod 2)) :
    ∃ a b : ZMod 2,∀ h : H,(f h).toAdd = a * de h.left + b * de h.right := by
  let ℓ : M2 →+ ZMod 2 :=
    { toFun := fun X => (f ⟨X,1,1⟩).toAdd
      map_zero' := by have : (⟨(0 : M2),(1 : SL2),1⟩ : H) = 1 := rfl;rw [this,map_one];rfl
      map_add' := fun X₁ X₂ => by
        have hm : (⟨X₁ + X₂,(1 : SL2),1⟩ : H) = ⟨X₁,1,1⟩ * ⟨X₂,1,1⟩ := by
          apply H.ext <;> simp [d3]
        rw [hm,map_mul,toAdd_mul] }
  have hℓR : ∀ X : M2,ℓ (R_SL2.1 * X) = ℓ X := by
    intro X
    have hc : (⟨R_SL2.1 * X,1,1⟩ : H) = ⟨0,R_SL2,1⟩ * ⟨X,1,1⟩ * (⟨0,R_SL2,1⟩ : H)⁻¹ := by
      apply H.ext <;> simp [d3,ik,mul_inv_cancel,Matrix.mul_zero,Matrix.zero_mul]
    dsimp only [ℓ,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    rw [hc]
    simp only [map_mul,map_inv,toAdd_mul,toAdd_inv,b5]
    have := b4 ((f ⟨0,R_SL2,1⟩).toAdd)
    calc (f ⟨0,R_SL2,1⟩).toAdd + (f ⟨X,1,1⟩).toAdd + (f ⟨0,R_SL2,1⟩).toAdd
        = ((f ⟨0,R_SL2,1⟩).toAdd + (f ⟨0,R_SL2,1⟩).toAdd) + (f ⟨X,1,1⟩).toAdd := by ring
      _ = (f ⟨X,1,1⟩).toAdd := by rw [this,zero_add]
  have hℓ0 := fp ℓ hℓR
  let fL : SL2 →* Multiplicative (ZMod 2) :=
    { toFun := fun A => f ⟨0,A,1⟩,map_one' := map_one f
      map_mul' := fun a b => by
        have : (⟨0,a * b,1⟩ : H) = ⟨0,a,1⟩ * ⟨0,b,1⟩ := by apply H.ext <;> simp [d3]
        rw [this,map_mul] }
  let fR : SL2 →* Multiplicative (ZMod 2) :=
    { toFun := fun B => f ⟨0,1,B⟩,map_one' := map_one f
      map_mul' := fun a b => by
        have : (⟨0,1,a * b⟩ : H) = ⟨0,1,a⟩ * ⟨0,1,b⟩ := by apply H.ext <;> simp [d3]
        rw [this,map_mul] }
  obtain ⟨a,ha⟩ := fx fL
  obtain ⟨b,hb⟩ := fx fR
  refine ⟨a,b,fun h => ?_⟩
  have hd : h = ⟨h.mat,1,1⟩ * ⟨0,h.left,1⟩ * ⟨0,1,h.right⟩ := by
    apply H.ext <;> simp [d3]
  conv_lhs => rw [hd]
  simp only [map_mul,toAdd_mul]
  change ℓ h.mat + (fL h.left).toAdd + (fR h.right).toAdd = _
  rw [hℓ0,ha,hb,zero_add]
lemma i9 (f : W →* Multiplicative (ZMod 2)) :
    ∃ a b : ZMod 2,∀ w : W,(f w).toAdd = a * (gw w).toAdd + b * (gx w).toAdd := by
  let fH : H →* Multiplicative (ZMod 2) := f.comp g2
  obtain ⟨b,b',hb⟩ := i8 fH
  have xo : b' = b := by
    have hc : (⟨0,⟨S_SL2,1,0⟩⟩ : W) =
        ⟨0,⟨1,1,1⟩⟩ * ⟨0,⟨1,S_SL2,0⟩⟩ * (⟨0,⟨1,1,1⟩⟩ : W)⁻¹ := by
      apply W.ext
      · simp [gq,gs,gi]
      · simp [gq,gs,gf,gb,ga,f6,
          show S_SL2⁻¹ = S_SL2 from inv_eq_of_mul_eq_one_right (by simpa [sq] using ev),
          du]
    have hf := congrArg (fun z => Multiplicative.toAdd (f z)) hc
    simp only [map_mul,map_inv,toAdd_mul,toAdd_inv,b5] at hf
    have h1 : (f ⟨0,⟨S_SL2,1,0⟩⟩).toAdd = (fH ⟨0,S_SL2,1⟩).toAdd := rfl
    have h2 : (f ⟨0,⟨1,S_SL2,0⟩⟩).toAdd = (fH ⟨0,1,S_SL2⟩).toAdd := rfl
    rw [h1,h2,hb,hb] at hf
    have hs : de S_SL2 = 1 := by simp [de,S_SL2]
    simp [df,hs] at hf
    have h0 : (f ⟨0,⟨1,1,1⟩⟩).toAdd + b' + (f ⟨0,⟨1,1,1⟩⟩).toAdd = b' := by
      calc _ = ((f ⟨0,⟨1,1,1⟩⟩).toAdd + (f ⟨0,⟨1,1,1⟩⟩).toAdd) + b' := by ring
        _ = b' := by rw [b4,zero_add]
    rw [h0] at hf
    exact hf.symm
  refine ⟨(f ⟨0,⟨1,1,1⟩⟩).toAdd,b,fun w => ?_⟩
  rcases w with ⟨m,⟨ol,or_,ot⟩⟩
  rcases db ot with rfl | rfl
  · have hw : (⟨m,⟨ol,or_,0⟩⟩ : W) = g2 ⟨m,ol,or_⟩ := rfl
    rw [hw]
    change (fH ⟨m,ol,or_⟩).toAdd = _
    rw [hb,xo]
    simp only [pi_t_apply,pi_s_apply,g3]
    ring
  · have hw : (⟨m,⟨ol,or_,1⟩⟩ : W) = g2 ⟨m,ol,or_⟩ * ⟨0,⟨1,1,1⟩⟩ := by
      apply W.ext
      · rw [gq,g3];simp [gi]
      · rw [gq,g3];simp [ga]
    rw [hw,map_mul,toAdd_mul]
    change (fH ⟨m,ol,or_⟩).toAdd + (f ⟨0,⟨1,1,1⟩⟩).toAdd = _
    rw [hb,xo]
    simp only [pi_t_apply,pi_s_apply,gq,g3,ga,mul_one,add_zero,zero_add]
    ring
end Step4
section Steps5To7
private lemma ja (x : ZMod 2) : x * x = x := by
 rcases db x with rfl | rfl <;> rfl
private lemma jb : (3 : ZMod 2) = 1 := rfl
private lemma jc : (4 : ZMod 2) = 0 := rfl
private lemma jd : (5 : ZMod 2) = 1 := rfl
private lemma je : (6 : ZMod 2) = 0 := rfl
private lemma jf : (7 : ZMod 2) = 1 := rfl
private lemma jg : (8 : ZMod 2) = 0 := rfl
private lemma jh : (-1 : ZMod 2) = 1 := rfl
private def w_t : W := ⟨0,⟨1,1,1⟩⟩
private def w_s : W := ⟨0,⟨S_SL2,1,0⟩⟩
@[simp] private lemma sgn2_S_SL2 : de S_SL2 = 1 := by simp [de,S_SL2]
@[simp] private lemma pi_t_wt : (gw w_t).toAdd = 1 := rfl
@[simp] private lemma pi_s_wt : (gx w_t).toAdd = 0 := by simp [pi_s_apply,w_t,df]
@[simp] private lemma f_base_wt : gy w_t = 0 := by simp [gy,w_t,df]
@[simp] private lemma pi_t_ws : (gw w_s).toAdd = 0 := rfl
@[simp] private lemma pi_s_ws : (gx w_s).toAdd = 1 := by simp [pi_s_apply,w_s,df]
@[simp] private lemma f_base_ws : gy w_s = 1 := by simp [gy,w_s]
private lemma ji : w_t * w_t = 1 := by
 apply W.ext
 ·
  simp [gq,w_t,gi,gr]
 ·
  simp [gq,w_t,gb,sl2T_one,da,gc,gr]
private lemma jj {a b : ZMod 2} (h : a + b = a) : b = 0 := by
  have h' := congrArg (· + a) h
  have h1 : a + b + a = b := by
    calc a + b + a = (a + a) + b := by ring
      _ = b := by rw [b4,zero_add]
  have h2 : a + a = 0 := b4 a
  rwa [h1,h2] at h'
private lemma jk {a b : ZMod 2} (h : a = a + b) : b = 0 :=
 jj h.symm
structure G5 where
 a : ZMod 2
 b : ZMod 2
 w : W
 deriving DecidableEq,Fintype
theorem G5.ext {x y : G5} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.w = y.w) : x = y := by
 cases x;cases y;cases h1;cases h2;cases h3;rfl
private def jl (x y : G5) : G5 :=
 ⟨x.a + y.a,x.b + y.b + (gw x.w).toAdd * y.a,x.w * y.w⟩
private def jm : G5 := ⟨0,0,1⟩
private def jn (x : G5) : G5 :=
 ⟨x.a,x.b + (gw x.w).toAdd * x.a,x.w⁻¹⟩
instance : Group G5 where
  mul := jl
  one := jm
  inv := jn
  mul_assoc x y z := by
    apply G5.ext
    · exact add_assoc _ _ _
    · change (x.b + y.b + (gw x.w).toAdd * y.a) + z.b + (gw (x.w * y.w)).toAdd * z.a =
        x.b + (y.b + z.b + (gw y.w).toAdd * z.a) + (gw x.w).toAdd * (y.a + z.a)
      rw [map_mul,toAdd_mul];ring
    · exact mul_assoc _ _ _
  one_mul x := G5.ext (zero_add x.a)
    (by change 0 + x.b + (gw 1).toAdd * x.a = x.b;simp) (one_mul x.w)
  mul_one x := G5.ext (add_zero x.a)
    (by change x.b + 0 + (gw x.w).toAdd * 0 = x.b;simp) (mul_one x.w)
  inv_mul_cancel x := by
    apply G5.ext
    · change x.a + x.a = 0;exact b4 _
    · change x.b + (gw x.w).toAdd * x.a + x.b + (gw x.w⁻¹).toAdd * x.a = 0
      rw [map_inv,toAdd_inv,b5]
      calc x.b + (gw x.w).toAdd * x.a + x.b + (gw x.w).toAdd * x.a
          = (x.b + x.b) + ((gw x.w).toAdd * x.a + (gw x.w).toAdd * x.a) := by ring
        _ = 0 := by rw [b4,b4,add_zero]
    · exact inv_mul_cancel x.w
private lemma jo (x y : G5) :
  x * y = ⟨x.a + y.a,x.b + y.b + (gw x.w).toAdd * y.a,x.w * y.w⟩ := rfl
private lemma jp : (1 : G5) = ⟨0,0,1⟩ := rfl
private lemma jq (x : G5) :
  x⁻¹ = ⟨x.a,x.b + (gw x.w).toAdd * x.a,x.w⁻¹⟩ := rfl
private lemma jr (w : W) (h : H) :
  de (g8 w h).left + de (g8 w h).right = de h.left + de h.right := by
 have hp : gx (g2 (g8 w h)) = gx (g2 h) := by
  rw [hToW_wConjH,map_mul,map_mul,map_inv,mul_comm (gx w),mul_assoc,mul_inv_cancel,
   mul_one]
 have hp' := congrArg Multiplicative.toAdd hp
 simpa only [pi_s_apply,g3] using hp'
private lemma js (w : W) (h : H) :
  de (g8 w h).left = de h.left + (gw w).toAdd * (de h.left + de h.right) := by
 have hf := g1 w (g2 h)
 rw [← hToW_wConjH w h] at hf
 change de (g8 w h).left =
   de h.left + (gw w).toAdd * (de h.left + de h.right) +
    (gx w).toAdd * 0 at hf
 simpa using hf
private noncomputable def jt (x : G5) :
    MulAut (H × Multiplicative (ZMod 2)) :=
  { toFun := fun ⟨h,η⟩ =>
      (g8 x.w h,
       η * Multiplicative.ofAdd
         (x.a * de (g8 x.w h).left + x.b * (de h.left + de h.right)))
    invFun := fun ⟨h,η⟩ =>
      (g8 x.w⁻¹ h,
       η * Multiplicative.ofAdd
         (x.a * de (g8 x.w⁻¹ h).left +
           (x.b + (gw x.w).toAdd * x.a) * (de h.left + de h.right)))
    left_inv := fun ⟨h,η⟩ => by
      have hw : g8 x.w⁻¹ (g8 x.w h) = h := by
        rw [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply]
      apply Prod.ext
      · exact hw
      · dsimp only
        rw [hw,mul_assoc,← ofAdd_add,jr]
        have h0 :
            (x.a * de (g8 x.w h).left + x.b * (de h.left + de h.right)) +
              (x.a * de h.left + (x.b + (gw x.w).toAdd * x.a) * (de h.left + de h.right)) = 0 := by
          rw [js]
          ring_nf
          simp only [c8,c7,jb,jc,jd,je,jf,
            jg,jh,mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add]
          try ring
        rw [h0,ofAdd_zero,mul_one]
    right_inv := fun ⟨h,η⟩ => by
      have hw : g8 x.w (g8 x.w⁻¹ h) = h := by
        rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,MulAut.one_apply]
      apply Prod.ext
      · exact hw
      · dsimp only
        rw [hw,mul_assoc,← ofAdd_add,jr]
        have h0 :
            (x.a * de (g8 x.w⁻¹ h).left +
                (x.b + (gw x.w).toAdd * x.a) * (de h.left + de h.right)) +
              (x.a * de h.left + x.b * (de h.left + de h.right)) = 0 := by
          rw [js x.w⁻¹ h,map_inv,toAdd_inv,b5]
          ring_nf
          simp only [c8,c7,jb,jc,jd,je,jf,
            jg,jh,mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add]
          try ring
        rw [h0,ofAdd_zero,mul_one]
    map_mul' := fun ⟨h₁,η₁⟩ ⟨h₂,η₂⟩ => by
      apply Prod.ext
      · exact map_mul (g8 x.w) h₁ h₂
      · dsimp only [Prod.snd_mul]
        rw [map_mul,d3]
        dsimp only
        have xp : (h₁ * h₂).left = h₁.left * h₂.left := rfl
        have xq : (h₁ * h₂).right = h₁.right * h₂.right := rfl
        rw [xp,xq,dg,dg,dg]
        change (η₁ * η₂) * Multiplicative.ofAdd _ =
          (η₁ * Multiplicative.ofAdd _) * (η₂ * Multiplicative.ofAdd _)
        rw [mul_assoc η₁ η₂,mul_assoc η₁,mul_left_comm (Multiplicative.ofAdd _) η₂,
          ← ofAdd_add]
        apply congrArg (η₁ * ·)
        apply congrArg (η₂ * ·)
        apply congrArg Multiplicative.ofAdd
        ring_nf
        try norm_num
        try ring }
private noncomputable def ju : G5 →* MulAut (H × Multiplicative (ZMod 2)) where
 toFun := jt
 map_one' := by
  apply MulEquiv.ext;intro ⟨h,η⟩
  apply Prod.ext <;> simp [jt,jp]
 map_mul' x y := by
  apply MulEquiv.ext;intro ⟨h,η⟩
  dsimp only [MulAut.mul_apply,jt,MulEquiv.coe_mk,Equiv.coe_fn_mk]
  apply Prod.ext
  ·
   change g8 (x.w * y.w) h = g8 x.w (g8 y.w h)
   rw [map_mul,MulAut.mul_apply]
  ·
   dsimp only [jo]
   rw [mul_assoc,← ofAdd_add,jr]
   congr 2
   have hL : g8 x.w (g8 y.w h) = g8 (x.w * y.w) h := by
    rw [← MulAut.mul_apply,← map_mul]
   rw [hL]
   have hdiff := js x.w (g8 y.w h)
   rw [hL,jr] at hdiff
   rw [hdiff]
   ring_nf
   simp only [c8,c7,jb,jc,jd,je,jf,
    jg,jh,mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add]
   try ring
private lemma jv (x : G5) (p : H × Multiplicative (ZMod 2)) :
  ju x p = jt x p := rfl
private lemma jw : Function.Injective ju := by
 rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
 intro x hx
 rw [MonoidHom.mem_ker] at hx
 have hw : x.w = 1 := by
  apply iq
  apply MulEquiv.ext;intro h
  have he := congrArg (fun f : MulAut (H × Multiplicative (ZMod 2)) => (f (h,1)).1) hx
  simpa [jv,jt] using he
 have h1 := congrArg (fun f : MulAut (H × Multiplicative (ZMod 2)) =>
  (f (⟨0,S_SL2,1⟩,1)).2.toAdd) hx
 have h2 := congrArg (fun f : MulAut (H × Multiplicative (ZMod 2)) =>
  (f (⟨0,1,S_SL2⟩,1)).2.toAdd) hx
 rw [jv,MulAut.one_apply] at h1 h2
 dsimp only [jt,MulEquiv.coe_mk,Equiv.coe_fn_mk] at h1 h2
 simp only [hw,map_one,MulAut.one_apply,one_mul,toAdd_ofAdd,toAdd_one,
  sgn2_S_SL2,df,add_zero,zero_add,mul_one,mul_zero] at h1 h2
 have hb : x.b = 0 := h2
 have ha : x.a = 0 := by rwa [hb,add_zero] at h1
 exact G5.ext ha hb hw
private lemma jx : Function.Surjective ju := by
  intro φ
  have hcent : ∀ p : H × Multiplicative (ZMod 2),
      p ∈ Subgroup.center (H × Multiplicative (ZMod 2)) ↔ p.1 = 1 := by
    intro ⟨h,η⟩
    rw [Subgroup.mem_center_iff]
    constructor
    · intro hp
      have hh : h ∈ Subgroup.center H := Subgroup.mem_center_iff.mpr fun g =>
        congrArg Prod.fst (hp (g,1))
      rw [ie,Subgroup.mem_bot] at hh
      exact hh
    · intro h1 ⟨g,ζ⟩
      dsimp only at h1;subst h1
      apply Prod.ext
      · exact (mul_one g).trans (one_mul g).symm
      · exact mul_comm ζ η
  have hZ : ∀ η : Multiplicative (ZMod 2),φ (1,η) = (1,η) := by
    intro η
    have hmem : (1,η) ∈ Subgroup.center (H × Multiplicative (ZMod 2)) := (hcent _).mpr rfl
    have hmem' : φ (1,η) ∈ Subgroup.center (H × Multiplicative (ZMod 2)) :=
      Subgroup.mem_center_iff.mpr fun q => by
        have hφq : φ (φ⁻¹ q) = q := by
          change (φ * φ⁻¹) q = q;rw [mul_inv_cancel,MulAut.one_apply]
        have := congrArg φ (Subgroup.mem_center_iff.mp hmem (φ⁻¹ q))
        rwa [map_mul,map_mul,hφq] at this
    have h1 : (φ (1,η)).1 = 1 := (hcent _).mp hmem'
    rcases db η.toAdd with h0 | h1'
    · have : (1,η) = (1 : H × Multiplicative (ZMod 2)) :=
        Prod.ext rfl (by rw [← ofAdd_toAdd η,h0];rfl)
      rw [this,map_one]
    · have hne : φ (1,η) ≠ 1 := fun h0 => by
        have := φ.injective (h0.trans (map_one φ).symm)
        have hc := congrArg (fun p : H × Multiplicative (ZMod 2) => p.2.toAdd) this
        change η.toAdd = 0 at hc
        rw [h1'] at hc
        revert hc;decide
      rcases db (φ (1,η)).2.toAdd with h20 | h21
      · exfalso;apply hne
        apply Prod.ext
        · exact h1
        · rw [← ofAdd_toAdd (φ (1,η)).2,h20];rfl
      · apply Prod.ext
        · exact h1
        · calc (φ (1,η)).2 = Multiplicative.ofAdd (φ (1,η)).2.toAdd := (ofAdd_toAdd _).symm
            _ = Multiplicative.ofAdd η.toAdd := by rw [h21,h1']
            _ = η := ofAdd_toAdd η
  let ψH_hom : H →* H :=
    { toFun := fun h => (φ (h,1)).1
      map_one' := by change (φ 1).1 = 1;rw [map_one];rfl
      map_mul' := fun h₁ h₂ => by
        have hm : ((h₁ * h₂,(1 : Multiplicative (ZMod 2)))) = (h₁,1) * (h₂,1) := by
          apply Prod.ext <;> simp
        rw [hm,map_mul];rfl }
  have hψH_inj : Function.Injective ψH_hom := by
    intro h₁ h₂ heq
    have hin : φ (h₁ * h₂⁻¹,1) ∈ Subgroup.center (H × Multiplicative (ZMod 2)) := by
      rw [hcent]
      have hp : (h₁ * h₂⁻¹,(1 : Multiplicative (ZMod 2))) = (h₁,1) * (h₂,1)⁻¹ := by
        apply Prod.ext <;> simp
      rw [hp,map_mul,map_inv]
      change ψH_hom h₁ * (ψH_hom h₂)⁻¹ = 1
      rw [heq,mul_inv_cancel]
    have xs : (h₁ * h₂⁻¹,(1 : Multiplicative (ZMod 2))) ∈
        Subgroup.center (H × Multiplicative (ZMod 2)) := by
      rw [Subgroup.mem_center_iff]
      intro q
      apply φ.injective
      rw [map_mul,map_mul]
      exact Subgroup.mem_center_iff.mp hin (φ q)
    rw [hcent] at xs
    exact mul_inv_eq_one.mp xs
  let ψH : MulAut H := MulEquiv.ofBijective ψH_hom ((Finite.injective_iff_bijective).mp hψH_inj)
  obtain ⟨w,hw⟩ := autH_equiv_W.surjective ψH
  have xu : ∀ h : H,(φ (h,1)).1 = g8 w h := fun h => by
    have := congrArg (fun α : MulAut H => α h) hw
    exact this.symm
  let f : H →* Multiplicative (ZMod 2) :=
    { toFun := fun h => (φ (h,1)).2
      map_one' := by change (φ 1).2 = 1;rw [map_one];rfl
      map_mul' := fun h₁ h₂ => by
        have hm : ((h₁ * h₂,(1 : Multiplicative (ZMod 2)))) = (h₁,1) * (h₂,1) := by
          apply Prod.ext <;> simp
        rw [hm,map_mul];rfl }
  obtain ⟨c1,c2,hc⟩ := i8 f
  let a : ZMod 2 := c1 + c2
  let b : ZMod 2 := c2 + (gw w).toAdd * (c1 + c2)
  refine ⟨⟨a,b,w⟩,?_⟩
  apply MulEquiv.ext;intro ⟨h,η⟩
  have hd : (h,η) = (h,1) * (1,η) := by apply Prod.ext <;> simp
  have xv : ju ⟨a,b,w⟩ (1,η) = (1,η) := by
    rw [jv]
    apply Prod.ext
    · simp [jt]
    · dsimp only [jt,MulEquiv.coe_mk,Equiv.coe_fn_mk]
      rw [map_one (g8 w),show (1 : H).left = 1 from rfl,
        show (1 : H).right = 1 from rfl,df]
      simp
  have xx : φ (h,η) = φ (h,1) * (1,η) := by rw [hd,map_mul,hZ η]
  have xy : ju ⟨a,b,w⟩ (h,η) = ju ⟨a,b,w⟩ (h,1) * (1,η) := by
    rw [hd,map_mul,xv]
  rw [xx,xy]
  congr 1
  apply Prod.ext
  · rw [xu h];rfl
  · rw [jv]
    dsimp only [jt,MulEquiv.coe_mk,Equiv.coe_fn_mk]
    rw [one_mul,← ofAdd_toAdd (φ (h,1)).2]
    congr 1
    symm
    change (φ (h,1)).2.toAdd = _
    change (f h).toAdd = _
    rw [hc h,js]
    dsimp only [a,b]
    ring_nf
    simp only [c8,c7,jb,jc,jd,je,jf,
      jg,jh,mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add]
    try ring
noncomputable def e5 : G5 ≃* MulAut (H × Multiplicative (ZMod 2)) :=
 MulEquiv.ofBijective ju ⟨jw,jx⟩
structure G6 where
 c : ZMod 2
 p : ZMod 2
 r1 : ZMod 2
 r2 : ZMod 2
 g : W
 deriving DecidableEq,Fintype
theorem G6.ext {x y : G6} (h1 : x.c = y.c) (h2 : x.p = y.p) (h3 : x.r1 = y.r1)
  (h4 : x.r2 = y.r2) (h5 : x.g = y.g) : x = y := by
 cases x;cases y;cases h1;cases h2;cases h3;cases h4;cases h5;rfl
private def jy (x y : G6) : G6 :=
  ⟨x.c + y.c,
   x.p + y.p,
   x.r1 + y.r1 + x.p * (gx y.g).toAdd,
   x.r2 + y.r2 + x.c * y.p + x.p * (gw y.g).toAdd,
   x.g * y.g⟩
private def jz : G6 := ⟨0,0,0,0,1⟩
private def j0 (x : G6) : G6 :=
  ⟨x.c,
   x.p,
   x.r1 + x.p * (gx x.g).toAdd,
   x.r2 + x.c * x.p + x.p * (gw x.g).toAdd,
   x.g⁻¹⟩
instance : Group G6 where
  mul := jy
  one := jz
  inv := j0
  mul_assoc x y z := by
    apply G6.ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change (x.r1 + y.r1 + x.p * (gx y.g).toAdd) + z.r1 + (x.p + y.p) * (gx z.g).toAdd =
        x.r1 + (y.r1 + z.r1 + y.p * (gx z.g).toAdd) + x.p * (gx (y.g * z.g)).toAdd
      rw [map_mul,toAdd_mul];ring
    · change (x.r2 + y.r2 + x.c * y.p + x.p * (gw y.g).toAdd) + z.r2 +
          (x.c + y.c) * z.p + (x.p + y.p) * (gw z.g).toAdd =
        x.r2 + (y.r2 + z.r2 + y.c * z.p + y.p * (gw z.g).toAdd) +
          x.c * (y.p + z.p) + x.p * (gw (y.g * z.g)).toAdd
      rw [map_mul,toAdd_mul];ring
    · exact mul_assoc _ _ _
  one_mul x := G6.ext (zero_add x.c) (zero_add x.p)
    (by change 0 + x.r1 + 0 * _ = x.r1;simp)
    (by change 0 + x.r2 + 0 * _ + 0 * _ = x.r2;simp)
    (one_mul x.g)
  mul_one x := G6.ext (add_zero x.c) (add_zero x.p)
    (by change x.r1 + 0 + x.p * (gx 1).toAdd = x.r1;simp)
    (by change x.r2 + 0 + x.c * 0 + x.p * (gw 1).toAdd = x.r2;simp)
    (mul_one x.g)
  inv_mul_cancel x := by
    apply G6.ext
    · change x.c + x.c = 0;exact b4 _
    · change x.p + x.p = 0;exact b4 _
    · change x.r1 + x.p * (gx x.g).toAdd + x.r1 + x.p * (gx x.g).toAdd = 0
      calc _ = (x.r1 + x.r1) + (x.p * (gx x.g).toAdd + x.p * (gx x.g).toAdd) := by ring
        _ = 0 := by rw [b4,b4,add_zero]
    · change x.r2 + x.c * x.p + x.p * (gw x.g).toAdd + x.r2 + x.c * x.p +
        x.p * (gw x.g).toAdd = 0
      calc _ = (x.r2 + x.r2) + (x.c * x.p + x.c * x.p) +
            (x.p * (gw x.g).toAdd + x.p * (gw x.g).toAdd) := by ring
        _ = 0 := by simp [b4]
    · exact inv_mul_cancel x.g
private lemma j1 (x y : G6) :
  x * y = ⟨x.c + y.c,x.p + y.p,x.r1 + y.r1 + x.p * (gx y.g).toAdd,
   x.r2 + y.r2 + x.c * y.p + x.p * (gw y.g).toAdd,x.g * y.g⟩ := rfl
private lemma j2 : (1 : G6) = ⟨0,0,0,0,1⟩ := rfl
private lemma j3 (x : G6) :
  x⁻¹ = ⟨x.c,x.p,x.r1 + x.p * (gx x.g).toAdd,
   x.r2 + x.c * x.p + x.p * (gw x.g).toAdd,x.g⁻¹⟩ := rfl
private lemma j4 (g w : W) : (gw (g * w * g⁻¹)).toAdd = (gw w).toAdd := by
  simp only [map_mul,map_inv,toAdd_mul,toAdd_inv,b5]
  calc (gw g).toAdd + (gw w).toAdd + (gw g).toAdd
      = ((gw g).toAdd + (gw g).toAdd) + (gw w).toAdd := by ring
    _ = (gw w).toAdd := by rw [b4,zero_add]
private lemma j5 (g w : W) : (gx (g * w * g⁻¹)).toAdd = (gx w).toAdd := by
  simp only [map_mul,map_inv,toAdd_mul,toAdd_inv,b5]
  calc (gx g).toAdd + (gx w).toAdd + (gx g).toAdd
      = ((gx g).toAdd + (gx g).toAdd) + (gx w).toAdd := by ring
    _ = (gx w).toAdd := by rw [b4,zero_add]
private def j6 (x : G6) (y : G5) : G5 :=
  ⟨y.a + x.p * (gx y.w).toAdd,
   y.b + x.c * y.a + x.p * gy y.w + x.r1 * (gw y.w).toAdd + x.r2 * (gx y.w).toAdd,
   x.g * y.w * x.g⁻¹⟩
private lemma j7 (x₁ x₂ : G6) (y : G5) :
  j6 (x₁ * x₂) y = j6 x₁ (j6 x₂ y) := by
 apply G5.ext
 ·
  dsimp only [j6,j1]
  rw [j5];ring
 ·
  dsimp only [j6,j1]
  rw [g1,j4,j5];ring
 ·
  dsimp only [j6,j1];group
private lemma j8 (y : G5) : j6 1 y = y := by
 apply G5.ext <;> simp [j6,j2]
private def j9 (x : G6) : MulAut G5 where
 toFun := j6 x
 invFun := j6 x⁻¹
 left_inv y := by
  rw [← j7,inv_mul_cancel,j8]
 right_inv y := by
  rw [← j7,mul_inv_cancel,j8]
 map_mul' y₁ y₂ := by
  apply G5.ext <;> dsimp only [j6,jo]
  ·
   simp only [map_mul,toAdd_mul];ring
  ·
   rw [g0,j4]
   simp only [map_mul,toAdd_mul];ring
  ·
   group
private def ka : G6 →* MulAut G5 where
 toFun := j9
 map_one' := MulEquiv.ext j8
 map_mul' x₁ x₂ := MulEquiv.ext (j7 x₁ x₂)
private lemma kb (x : G6) (y : G5) : ka x y = j6 x y := rfl
private lemma kc : Function.Injective ka := by
 rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
 intro x hx
 rw [MonoidHom.mem_ker] at hx
 have hg : x.g = 1 := by
  rw [← Subgroup.mem_bot,← ig,Subgroup.mem_center_iff]
  intro w
  have hw := congrArg (fun f : MulAut G5 => (f ⟨0,0,w⟩).w) hx
  rw [kb,j6,MulAut.one_apply] at hw
  exact (mul_inv_eq_iff_eq_mul.mp hw).symm
 have hc : x.c = 0 := by
  have h1 := congrArg (fun f : MulAut G5 => (f ⟨1,0,1⟩).b) hx
  rw [kb,MulAut.one_apply] at h1
  simpa [j6,gz] using h1
 have hp_r2 : x.p = 0 ∧ x.r2 = 0 := by
  have ha := congrArg (fun f : MulAut G5 => (f ⟨0,0,w_s⟩).a) hx
  have hb := congrArg (fun f : MulAut G5 => (f ⟨0,0,w_s⟩).b) hx
  rw [kb,MulAut.one_apply] at ha hb
  dsimp only [j6] at ha hb
  simp only [pi_s_ws,pi_t_ws,f_base_ws,zero_add,mul_zero,mul_one,add_zero] at ha hb
  have hb' : x.r2 = 0 := by rwa [ha,zero_add] at hb
  exact ⟨ha,hb'⟩
 have hr1 : x.r1 = 0 := by
  have hb := congrArg (fun f : MulAut G5 => (f ⟨0,0,w_t⟩).b) hx
  rw [kb,MulAut.one_apply] at hb
  dsimp only [j6] at hb
  simpa only [pi_t_wt,pi_s_wt,f_base_wt,zero_add,mul_zero,mul_one,add_zero] using hb
 exact G6.ext hc hp_r2.1 hr1 hp_r2.2 hg
private lemma kd (x : G5) : x ∈ Subgroup.center G5 ↔ x.a = 0 ∧ x.w = 1 := by
 rw [Subgroup.mem_center_iff]
 constructor
 ·
  intro hx
  have hw : x.w = 1 := by
   rw [← Subgroup.mem_bot,← ig,Subgroup.mem_center_iff]
   intro w
   exact congrArg G5.w (hx ⟨0,0,w⟩)
  have ha : x.a = 0 := by
   have ht := congrArg G5.b (hx ⟨0,0,w_t⟩)
   simp only [jo,hw,map_one,toAdd_one,mul_zero,add_zero,zero_add,pi_t_wt,
    one_mul] at ht
   exact jj ht
  exact ⟨ha,hw⟩
 ·
  rintro ⟨ha,hw⟩ y
  apply G5.ext <;> simp [jo,ha,hw] <;> ring
private lemma ke (x : G5) :
    (∀ y : G5,x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center G5) ↔ x.w = 1 := by
  constructor
  · intro hx
    rw [← Subgroup.mem_bot,← ig,Subgroup.mem_center_iff]
    intro w
    have hmem := (kd _).mp (hx ⟨0,0,w⟩)
    have hw1 : x.w * w * x.w⁻¹ * w⁻¹ = 1 := hmem.2
    have hw2 : x.w * w * x.w⁻¹ = w := mul_inv_eq_one.mp hw1
    calc w * x.w = (x.w * w * x.w⁻¹) * x.w := by rw [hw2]
      _ = x.w * w := by group
  · intro hw y
    rw [kd]
    refine ⟨?_,?_⟩
    · simp [jo,jq,hw]
      calc x.a + y.a + x.a + y.a = (x.a + x.a) + (y.a + y.a) := by ring
        _ = 0 := by rw [b4,b4,add_zero]
    · simp [jo,jq,hw]
private lemma kf : Function.Surjective ka := by
  intro φ
  have xz : ∀ x : G5,φ x ∈ Subgroup.center G5 ↔ x ∈ Subgroup.center G5 := fun x => by
    constructor
    · intro h
      rw [Subgroup.mem_center_iff];intro y
      apply φ.injective;rw [map_mul,map_mul]
      exact Subgroup.mem_center_iff.mp h (φ y)
    · intro h
      rw [Subgroup.mem_center_iff];intro y
      have hφy : φ (φ⁻¹ y) = y := by
        change (φ * φ⁻¹) y = y;rw [mul_inv_cancel,MulAut.one_apply]
      have hc := congrArg φ (Subgroup.mem_center_iff.mp h (φ⁻¹ y))
      rwa [map_mul,map_mul,hφy] at hc
  have hZ1 : φ ⟨0,1,1⟩ = ⟨0,1,1⟩ := by
    have hmem : (φ ⟨0,1,1⟩) ∈ Subgroup.center G5 :=
      (xz _).mpr ((kd _).mpr ⟨rfl,rfl⟩)
    rw [kd] at hmem
    have hne : φ ⟨0,1,1⟩ ≠ 1 := fun h => by
      have := φ.injective (h.trans (map_one φ).symm)
      have hb := congrArg G5.b this
      revert hb;decide
    rcases db (φ ⟨0,1,1⟩).b with hb0 | hb1
    · exfalso;apply hne;exact G5.ext hmem.1 hb0 hmem.2
    · exact G5.ext hmem.1 hb1 hmem.2
  have x5 : ∀ x : G5,(φ x).w = 1 ↔ x.w = 1 := fun x => by
    rw [← ke,← ke]
    constructor
    · intro hx y
      rw [← xz]
      have := hx (φ y)
      rwa [← map_inv,← map_mul,← map_mul,← map_inv,← map_mul] at this
    · intro hx y
      have hc := (xz _).mpr (hx (φ⁻¹ y))
      have hφy : φ (φ⁻¹ y) = y := by
        change (φ * φ⁻¹) y = y;rw [mul_inv_cancel,MulAut.one_apply]
      rwa [map_mul,map_mul,map_mul,map_inv,map_inv,hφy] at hc
  let ψW_hom : W →* W :=
    { toFun := fun w => (φ ⟨0,0,w⟩).w
      map_one' := by
        have : (⟨0,0,(1 : W)⟩ : G5) = 1 := rfl
        rw [this,map_one];rfl
      map_mul' := fun w₁ w₂ => by
        have hm : (⟨0,0,w₁ * w₂⟩ : G5) = ⟨0,0,w₁⟩ * ⟨0,0,w₂⟩ := by
          apply G5.ext <;> simp [jo]
        rw [hm,map_mul];rfl }
  have hψW_inj : Function.Injective ψW_hom := by
    intro w₁ w₂ hw
    have h1 : (φ (⟨0,0,w₁⟩ * ⟨0,0,w₂⟩⁻¹)).w = 1 := by
      rw [map_mul,map_inv]
      change ψW_hom w₁ * (ψW_hom w₂)⁻¹ = 1
      rw [hw,mul_inv_cancel]
    have h2 := (x5 _).mp h1
    change w₁ * w₂⁻¹ = 1 at h2
    exact mul_inv_eq_one.mp h2
  let ψW : MulAut W := MulEquiv.ofBijective ψW_hom ((Finite.injective_iff_bijective).mp hψW_inj)
  obtain ⟨g,hg⟩ := autW_equiv_W.surjective ψW
  have x6 : ∀ w : W,(φ ⟨0,0,w⟩).w = g * w * g⁻¹ := fun w => by
    have := congrArg (fun α : MulAut W => α w) hg
    exact this.symm
  have x7 : (φ ⟨1,0,1⟩).w = 1 := (x5 _).mpr rfl
  have x8 : (φ ⟨1,0,1⟩).a = 1 := by
    have x9 : φ ⟨1,0,1⟩ ∉ Subgroup.center G5 := by
      rw [xz,kd]
      intro h;exact absurd h.1 (by decide)
    rw [kd] at x9
    rcases db (φ ⟨1,0,1⟩).a with ha0 | ha1
    · exfalso;exact x9 ⟨ha0,x7⟩
    · exact ha1
  let c : ZMod 2 := (φ ⟨1,0,1⟩).b
  have hxa : φ ⟨1,0,1⟩ = ⟨1,c,1⟩ := G5.ext x8 rfl x7
  let ψA : W →* Multiplicative (ZMod 2) :=
    { toFun := fun w => Multiplicative.ofAdd (φ ⟨0,0,w⟩).a
      map_one' := by
        have : (⟨0,0,(1 : W)⟩ : G5) = 1 := rfl
        rw [this,map_one];rfl
      map_mul' := fun w₁ w₂ => by
        have hm : (⟨0,0,w₁ * w₂⟩ : G5) = ⟨0,0,w₁⟩ * ⟨0,0,w₂⟩ := by
          apply G5.ext <;> simp [jo]
        rw [hm,map_mul,jo,ofAdd_add] }
  obtain ⟨pt,ps,hpts⟩ := i9 ψA
  have hpt : pt = 0 := by
    have vv : (⟨0,0,w_t⟩ : G5) * ⟨0,0,w_t⟩ = 1 := by
      apply G5.ext <;> simp [jo,jp,ji]
    have hsq2 := congrArg φ vv
    rw [map_mul,map_one] at hsq2
    have hb := congrArg G5.b hsq2
    rw [jo] at hb
    dsimp only at hb
    rw [x6 w_t,j4,pi_t_wt,one_mul,b4,zero_add] at hb
    have ya : (φ ⟨0,0,w_t⟩).a = pt := by
      have := hpts w_t
      simp only [ψA,MonoidHom.coe_mk,OneHom.coe_mk,toAdd_ofAdd,pi_t_wt,pi_s_wt,mul_one,
        mul_zero,add_zero] at this
      exact this
    rw [ya] at hb
    exact hb
  have yb : ∀ w : W,(φ ⟨0,0,w⟩).a = ps * (gx w).toAdd := fun w => by
    have := hpts w
    simp only [ψA,MonoidHom.coe_mk,OneHom.coe_mk,toAdd_ofAdd,hpt,zero_mul,zero_add] at this
    exact this
  let ψB : W →* Multiplicative (ZMod 2) :=
    { toFun := fun w => Multiplicative.ofAdd ((φ ⟨0,0,w⟩).b + ps * gy w)
      map_one' := by
        have : (⟨0,0,(1 : W)⟩ : G5) = 1 := rfl
        rw [this,map_one,jp,gz];simp
      map_mul' := fun w₁ w₂ => by
        have hm : (⟨0,0,w₁ * w₂⟩ : G5) = ⟨0,0,w₁⟩ * ⟨0,0,w₂⟩ := by
          apply G5.ext <;> simp [jo]
        rw [hm,map_mul,jo]
        dsimp only
        rw [x6 w₁,j4,yb w₂,g0,← ofAdd_add]
        congr 1
        have v8 : ∀ x y z : ZMod 2,x + y + z + z = x + y := fun x y z => by
          calc x + y + z + z = x + y + (z + z) := by ring
            _ = x + y := by rw [b4,add_zero]
        calc (φ ⟨0,0,w₁⟩).b + (φ ⟨0,0,w₂⟩).b + (gw w₁).toAdd * (ps * (gx w₂).toAdd) +
              ps * (gy w₁ + gy w₂ + (gw w₁).toAdd * (gx w₂).toAdd)
            = ((φ ⟨0,0,w₁⟩).b + ps * gy w₁) + ((φ ⟨0,0,w₂⟩).b + ps * gy w₂) +
                (ps * (gw w₁).toAdd * (gx w₂).toAdd) +
                (ps * (gw w₁).toAdd * (gx w₂).toAdd) := by ring
          _ = ((φ ⟨0,0,w₁⟩).b + ps * gy w₁) + ((φ ⟨0,0,w₂⟩).b + ps * gy w₂) :=
                v8 _ _ _ }
  obtain ⟨r1,r2,hr⟩ := i9 ψB
  have yc : ∀ w : W,
      (φ ⟨0,0,w⟩).b = ps * gy w + r1 * (gw w).toAdd + r2 * (gx w).toAdd := fun w => by
    have := hr w
    simp only [ψB,MonoidHom.coe_mk,OneHom.coe_mk,toAdd_ofAdd] at this
    calc (φ ⟨0,0,w⟩).b = ((φ ⟨0,0,w⟩).b + ps * gy w) + ps * gy w := by
          rw [add_assoc,b4,add_zero]
      _ = ps * gy w + r1 * (gw w).toAdd + r2 * (gx w).toAdd := by rw [this];ring
  refine ⟨⟨c,ps,r1,r2,g⟩,?_⟩
  apply MulEquiv.ext;intro ⟨a,b,w⟩
  have hxb : ∀ u : ZMod 2,φ ⟨0,u,1⟩ = ⟨0,u,1⟩ := fun u => by
    rcases db u with rfl | rfl
    · exact map_one φ
    · exact hZ1
  have hxa' : ∀ u : ZMod 2,φ ⟨u,0,1⟩ = ⟨u,c * u,1⟩ := fun u => by
    rcases db u with rfl | rfl
    · have : (⟨0,0,(1 : W)⟩ : G5) = 1 := rfl
      rw [this,map_one];simp [jp]
    · simp [hxa]
  have hd : (⟨a,b,w⟩ : G5) = ⟨0,b,1⟩ * ⟨a,0,1⟩ * ⟨0,0,w⟩ := by
    apply G5.ext <;> simp [jo]
  have xx : φ ⟨a,b,w⟩ = ⟨0,b,1⟩ * ⟨a,c * a,1⟩ * φ ⟨0,0,w⟩ := by
    rw [hd,map_mul,map_mul,hxb b,hxa' a]
  rw [xx,kb]
  apply G5.ext
  · dsimp only [j6,jo]
    simp only [map_one,toAdd_one,mul_zero,add_zero,zero_add,yb]
  · dsimp only [j6,jo]
    simp [yc];ring
  · simp [j6,jo,x6]
noncomputable def e6 : G6 ≃* MulAut G5 :=
 MulEquiv.ofBijective ka ⟨kc,kf⟩
abbrev V4 := Fin 4 → ZMod 2
structure P7 where
 u : V4
 v : V4
 s : ZMod 2
 deriving DecidableEq,Fintype
theorem P7.ext {x y : P7} (h1 : x.u = y.u) (h2 : x.v = y.v) (h3 : x.s = y.s) : x = y := by
 cases x;cases y;cases h1;cases h2;cases h3;rfl
private def kg (x y : P7) : P7 :=
 ⟨x.u + y.u,x.v + y.v + x.s • y.u,x.s + y.s⟩
private def kh : P7 := ⟨0,0,0⟩
private def ki (x : P7) : P7 :=
 ⟨x.u,x.v + x.s • x.u,x.s⟩
instance : Group P7 where
  mul := kg
  one := kh
  inv := ki
  mul_assoc x y z := by
    apply P7.ext
    · exact add_assoc _ _ _
    · funext i
      change (x.v i + y.v i + x.s * y.u i) + z.v i + (x.s + y.s) * z.u i =
        x.v i + (y.v i + z.v i + y.s * z.u i) + x.s * (y.u i + z.u i)
      ring
    · exact add_assoc _ _ _
  one_mul x := P7.ext (zero_add x.u) (by funext i;change 0 + x.v i + 0 * x.u i = x.v i;simp)
    (zero_add x.s)
  mul_one x := P7.ext (add_zero x.u) (by funext i;change x.v i + 0 + x.s * 0 = x.v i;simp)
    (add_zero x.s)
  inv_mul_cancel x := by
    apply P7.ext
    · funext i;exact b4 _
    · funext i
      change x.v i + x.s * x.u i + x.v i + x.s * x.u i = 0
      calc _ = (x.v i + x.v i) + (x.s * x.u i + x.s * x.u i) := by ring
        _ = 0 := by rw [b4,b4,add_zero]
    · exact b4 _
private lemma kj (x y : P7) :
  x * y = ⟨x.u + y.u,x.v + y.v + x.s • y.u,x.s + y.s⟩ := rfl
private lemma kk : (1 : P7) = ⟨0,0,0⟩ := rfl
private lemma kl (x : P7) : x⁻¹ = ⟨x.u,x.v + x.s • x.u,x.s⟩ := rfl
private def km (q : P7 × W) (x : G6) : G6 :=
  let u := q.1.u;let v := q.1.v;let s := q.1.s;let h := q.2
  let d1 := u 0;let d2 := v 0
  let e1 := u 1;let e2 := v 1
  let k1 := u 2;let k2 := u 3 + v 0 + u 0 * s
  let l1 := v 2;let l2 := v 3 + v 0 + v 0 * s
  ⟨x.c + s * (gx x.g).toAdd,
   x.p,
   x.r1 + d1 * x.c + e1 * x.p + k1 * (gw x.g).toAdd + k2 * (gx x.g).toAdd,
   x.r2 + s * x.r1 + d2 * x.c + e2 * x.p + l1 * (gw x.g).toAdd + l2 * (gx x.g).toAdd +
     s * x.p * (gx x.g).toAdd,
   h * x.g * h⁻¹⟩
private lemma kn (q₁ q₂ : P7 × W) (x : G6) :
  km (q₁ * q₂) x = km q₁ (km q₂ x) := by
 rcases q₁ with ⟨⟨u1,v1,s1⟩,h1⟩
 rcases q₂ with ⟨⟨u2,v2,s2⟩,h2⟩
 apply G6.ext
 ·
  change x.c + (s1 + s2) * (gx x.g).toAdd =
    x.c + s2 * (gx x.g).toAdd + s1 * (gx (h2 * x.g * h2⁻¹)).toAdd
  rw [j5];ring
 ·
  rfl
 ·
  change _ = _
  dsimp only [km,Prod.fst_mul,Prod.snd_mul,kj,Pi.add_apply,Pi.smul_apply,
   smul_eq_mul]
  rw [j4,j5]
  ring_nf
  try simp only [c8]
  try norm_num
  try (ring_nf;try norm_num;try ring)
 ·
  change _ = _
  dsimp only [km,Prod.fst_mul,Prod.snd_mul,kj,Pi.add_apply,Pi.smul_apply,
   smul_eq_mul]
  rw [j4,j5]
  ring_nf
  try simp only [c8]
  try norm_num
  try (ring_nf;try norm_num;try ring)
 ·
  dsimp only [km,Prod.snd_mul];group
private lemma ko (x : G6) : km 1 x = x := by
 apply G6.ext <;> simp [km,kk]
private def kp (q : P7 × W) : MulAut G6 where
 toFun := km q
 invFun := km q⁻¹
 left_inv x := by rw [← kn,inv_mul_cancel,ko]
 right_inv x := by rw [← kn,mul_inv_cancel,ko]
 map_mul' x y := by
  apply G6.ext
  ·
   dsimp only [km,j1];simp only [map_mul,toAdd_mul];ring
  ·
   rfl
  ·
   dsimp only [km,j1];rw [j5];simp only [map_mul,toAdd_mul]
   ring_nf
   try norm_num
   try ring
  ·
   dsimp only [km,j1];rw [j4];simp only [map_mul,toAdd_mul]
   ring_nf
   try norm_num
   try ring
  ·
   dsimp only [km,j1];group
private def kq : P7 × W →* MulAut G6 where
 toFun := kp
 map_one' := MulEquiv.ext ko
 map_mul' q₁ q₂ := MulEquiv.ext (kn q₁ q₂)
private lemma kr (q : P7 × W) (x : G6) : kq q x = km q x := rfl
private lemma ks : Function.Injective kq := by
 rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
 intro ⟨⟨u,v,s⟩,h⟩ hx
 rw [MonoidHom.mem_ker] at hx
 have hh : h = 1 := by
  rw [← Subgroup.mem_bot,← ig,Subgroup.mem_center_iff]
  intro w
  have hw := congrArg (fun f : MulAut G6 => (f ⟨0,0,0,0,w⟩).g) hx
  rw [kr,MulAut.one_apply] at hw
  change h * w * h⁻¹ = w at hw
  exact (mul_inv_eq_iff_eq_mul.mp hw).symm
 have hs : s = 0 := by
  have hz1 := congrArg (fun f : MulAut G6 => (f ⟨0,0,1,0,1⟩).r2) hx
  rw [kr,MulAut.one_apply] at hz1
  simpa [km] using hz1
 have h0 : u 0 = 0 ∧ v 0 = 0 := by
  have ha := congrArg (fun f : MulAut G6 => (f ⟨1,0,0,0,1⟩).r1) hx
  have hb := congrArg (fun f : MulAut G6 => (f ⟨1,0,0,0,1⟩).r2) hx
  rw [kr,MulAut.one_apply] at ha hb
  simp only [km,map_one,toAdd_one,mul_zero,mul_one,add_zero,zero_add] at ha hb
  exact ⟨ha,hb⟩
 have h1 : u 1 = 0 ∧ v 1 = 0 := by
  have ha := congrArg (fun f : MulAut G6 => (f ⟨0,1,0,0,1⟩).r1) hx
  have hb := congrArg (fun f : MulAut G6 => (f ⟨0,1,0,0,1⟩).r2) hx
  rw [kr,MulAut.one_apply] at ha hb
  simp only [km,map_one,toAdd_one,mul_zero,mul_one,add_zero,zero_add] at ha hb
  exact ⟨ha,hb⟩
 have h2 : u 2 = 0 ∧ v 2 = 0 := by
  have ha := congrArg (fun f : MulAut G6 => (f ⟨0,0,0,0,w_t⟩).r1) hx
  have hb := congrArg (fun f : MulAut G6 => (f ⟨0,0,0,0,w_t⟩).r2) hx
  rw [kr,MulAut.one_apply] at ha hb
  simp only [km,pi_t_wt,pi_s_wt,mul_zero,mul_one,add_zero,zero_add] at ha hb
  exact ⟨ha,hb⟩
 have h3 : u 3 = 0 ∧ v 3 = 0 := by
  have ha := congrArg (fun f : MulAut G6 => (f ⟨0,0,0,0,w_s⟩).r1) hx
  have hb := congrArg (fun f : MulAut G6 => (f ⟨0,0,0,0,w_s⟩).r2) hx
  rw [kr,MulAut.one_apply] at ha hb
  simp only [km,pi_t_ws,pi_s_ws,hs,h0.1,h0.2,mul_zero,mul_one,add_zero,
   zero_add] at ha hb
  exact ⟨ha,hb⟩
 apply Prod.ext
 ·
  apply P7.ext
  ·
   funext i;fin_cases i <;> simp [kk,h0.1,h1.1,h2.1,h3.1]
  ·
   funext i;fin_cases i <;> simp [kk,h0.2,h1.2,h2.2,h3.2]
  ·
   exact hs
 ·
  exact hh
private lemma kt (x : G6) :
  x ∈ Subgroup.center G6 ↔ x.c = 0 ∧ x.p = 0 ∧ x.g = 1 := by
 rw [Subgroup.mem_center_iff]
 constructor
 ·
  intro hx
  have hg : x.g = 1 := by
   rw [← Subgroup.mem_bot,← ig,Subgroup.mem_center_iff]
   intro w
   exact congrArg G6.g (hx ⟨0,0,0,0,w⟩)
  have hp : x.p = 0 := by
   have h' := congrArg G6.r2 (hx ⟨1,0,0,0,1⟩)
   simp only [j1,hg,map_one,toAdd_one,mul_zero,add_zero,zero_add,
    one_mul] at h'
   exact jj h'
  have hc : x.c = 0 := by
   have h' := congrArg G6.r2 (hx ⟨0,1,0,0,1⟩)
   simp only [j1,hg,hp,map_one,toAdd_one,mul_zero,add_zero,zero_add,
    mul_one] at h'
   exact jk h'
  exact ⟨hc,hp,hg⟩
 ·
  rintro ⟨hc,hp,hg⟩ y
  apply G6.ext <;> simp [j1,hc,hp,hg] <;> ring
private lemma ku (x : G6) :
    (∀ y : G6,x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center G6) ↔ x.g = 1 := by
  constructor
  · intro hx
    rw [← Subgroup.mem_bot,← ig,Subgroup.mem_center_iff]
    intro w
    have hmem := (kt _).mp (hx ⟨0,0,0,0,w⟩)
    have hw2 : x.g * w * x.g⁻¹ = w := mul_inv_eq_one.mp hmem.2.2
    calc w * x.g = (x.g * w * x.g⁻¹) * x.g := by rw [hw2]
      _ = x.g * w := by group
  · intro hg y
    rw [kt]
    refine ⟨?_,?_,?_⟩
    · simp [j1,j3];calc x.c + y.c + x.c + y.c = (x.c + x.c) + (y.c + y.c) := by ring
        _ = 0 := by rw [b4,b4,add_zero]
    · simp [j1,j3];calc x.p + y.p + x.p + y.p = (x.p + x.p) + (y.p + y.p) := by ring
        _ = 0 := by rw [b4,b4,add_zero]
    · simp [j1,j3,hg]
private lemma kv :
  (⟨1,0,0,0,1⟩ : G6) * ⟨0,1,0,0,1⟩ * (⟨1,0,0,0,1⟩ : G6)⁻¹ * (⟨0,1,0,0,1⟩ : G6)⁻¹ =
   ⟨0,0,0,1,1⟩ := by
 apply G6.ext <;> simp [j1,j3,da]
private lemma kw (w : W) :
  (⟨1,0,0,0,1⟩ : G6) * ⟨0,0,0,0,w⟩ = ⟨0,0,0,0,w⟩ * ⟨1,0,0,0,1⟩ := by
 apply G6.ext <;> simp [j1]
private lemma kz : Function.Surjective kq := by
  intro φ
  have xz : ∀ x : G6,φ x ∈ Subgroup.center G6 ↔ x ∈ Subgroup.center G6 := fun x => by
    constructor
    · intro h;rw [Subgroup.mem_center_iff];intro y
      apply φ.injective;rw [map_mul,map_mul]
      exact Subgroup.mem_center_iff.mp h (φ y)
    · intro h;rw [Subgroup.mem_center_iff];intro y
      have hφy : φ (φ⁻¹ y) = y := by
        change (φ * φ⁻¹) y = y;rw [mul_inv_cancel,MulAut.one_apply]
      have hc := congrArg φ (Subgroup.mem_center_iff.mp h (φ⁻¹ y))
      rwa [map_mul,map_mul,hφy] at hc
  have x5 : ∀ x : G6,(φ x).g = 1 ↔ x.g = 1 := fun x => by
    rw [← ku,← ku]
    constructor
    · intro hx y
      rw [← xz]
      have := hx (φ y)
      rwa [← map_inv,← map_mul,← map_mul,← map_inv,← map_mul] at this
    · intro hx y
      have hc := (xz _).mpr (hx (φ⁻¹ y))
      have hφy : φ (φ⁻¹ y) = y := by
        change (φ * φ⁻¹) y = y;rw [mul_inv_cancel,MulAut.one_apply]
      rwa [map_mul,map_mul,map_mul,map_inv,map_inv,hφy] at hc
  let ψW_hom : W →* W :=
    { toFun := fun w => (φ ⟨0,0,0,0,w⟩).g
      map_one' := by
        have : (⟨0,0,0,0,(1 : W)⟩ : G6) = 1 := rfl
        rw [this,map_one];rfl
      map_mul' := fun w₁ w₂ => by
        have hm : (⟨0,0,0,0,w₁ * w₂⟩ : G6) = ⟨0,0,0,0,w₁⟩ * ⟨0,0,0,0,w₂⟩ := by
          apply G6.ext <;> simp [j1]
        rw [hm,map_mul];rfl }
  have hψW_inj : Function.Injective ψW_hom := by
    intro w₁ w₂ hw
    have h1 : (φ (⟨0,0,0,0,w₁⟩ * ⟨0,0,0,0,w₂⟩⁻¹)).g = 1 := by
      rw [map_mul,map_inv]
      change ψW_hom w₁ * (ψW_hom w₂)⁻¹ = 1
      rw [hw,mul_inv_cancel]
    have h2 := (x5 _).mp h1
    change w₁ * w₂⁻¹ = 1 at h2
    exact mul_inv_eq_one.mp h2
  let ψW : MulAut W := MulEquiv.ofBijective ψW_hom ((Finite.injective_iff_bijective).mp hψW_inj)
  obtain ⟨h,hh⟩ := autW_equiv_W.surjective ψW
  have yd : ∀ w : W,(φ ⟨0,0,0,0,w⟩).g = h * w * h⁻¹ := fun w => by
    have := congrArg (fun α : MulAut W => α w) hh
    exact this.symm
  let x_c : G6 := ⟨1,0,0,0,1⟩
  let x_p : G6 := ⟨0,1,0,0,1⟩
  let z1 : G6 := ⟨0,0,1,0,1⟩
  let z2 : G6 := ⟨0,0,0,1,1⟩
  have ye : (φ x_c).g = 1 := (x5 x_c).mpr rfl
  have yf : (φ x_p).g = 1 := (x5 x_p).mpr rfl
  have yg : (φ x_c).p = 0 := by
    have hm := congrArg G6.r1 (congrArg φ (kw w_s))
    rw [map_mul,map_mul,j1,j1] at hm
    dsimp only at hm
    rw [ye,yd w_s,j5,pi_s_ws,mul_one,map_one,toAdd_one,mul_zero,
      add_zero] at hm
    have hm' : (φ x_c).r1 + (φ ⟨0,0,0,0,w_s⟩).r1 + (φ x_c).p =
        (φ ⟨0,0,0,0,w_s⟩).r1 + (φ x_c).r1 := hm
    rw [add_comm (φ ⟨0,0,0,0,w_s⟩).r1 (φ x_c).r1] at hm'
    exact jj hm'
  have yh : (φ x_c).c = 1 := by
    have x9 : φ x_c ∉ Subgroup.center G6 := by
      rw [xz,kt]
      intro h;exact absurd h.1 (by decide)
    rw [kt] at x9
    rcases db (φ x_c).c with hc0 | hc1
    · exfalso;exact x9 ⟨hc0,yg,ye⟩
    · exact hc1
  let d1 : ZMod 2 := (φ x_c).r1
  let d2 : ZMod 2 := (φ x_c).r2
  have yi : φ x_c = ⟨1,0,d1,d2,1⟩ := G6.ext yh yg rfl rfl ye
  have yj : (φ x_p).p = 1 := by
    rcases db (φ x_p).p with hp0 | hp1
    · exfalso
      have yk : (φ x_p).c = 1 := by
        have x9 : φ x_p ∉ Subgroup.center G6 := by
          rw [xz,kt]
          intro h;exact absurd h.2.1 (by decide)
        rw [kt] at x9
        rcases db (φ x_p).c with hc0 | hc1
        · exfalso;exact x9 ⟨hc0,hp0,yf⟩
        · exact hc1
      have hmem : φ (x_c * x_p) ∈ Subgroup.center G6 := by
        rw [map_mul,kt,j1]
        dsimp only
        rw [yh,yk,yg,hp0,ye,yf]
        exact ⟨rfl,rfl,mul_one 1⟩
      rw [xz,kt] at hmem
      have h10 : (x_c * x_p).c = 0 := hmem.1
      revert h10;decide
    · exact hp1
  have yk : (φ x_p).c = 0 := by
    have hsq : x_p * x_p = 1 := by apply G6.ext <;> simp [j1,x_p,j2,b4]
    have hsq' := congrArg G6.r2 (congrArg φ hsq)
    rw [map_mul,map_one,j1] at hsq'
    dsimp only at hsq'
    rw [yj,yf,map_one,toAdd_one,mul_zero,add_zero,mul_one] at hsq'
    have h0 : (φ x_p).r2 + (φ x_p).r2 + (φ x_p).c = 0 := hsq'
    rwa [b4,zero_add] at h0
  let e1 : ZMod 2 := (φ x_p).r1
  let e2 : ZMod 2 := (φ x_p).r2
  have ym : φ x_p = ⟨0,1,e1,e2,1⟩ := G6.ext yk yj rfl rfl yf
  have yn : φ z2 = z2 := by
    have hz2 := congrArg φ kv
    change φ (x_c * x_p * x_c⁻¹ * x_p⁻¹) = φ z2 at hz2
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,yi,ym] at hz2
    rw [← hz2]
    apply G6.ext
    · simp [j1,j3,z2]
    · simp [j1,j3,z2]
    · simp [j1,j3,z2]
      ring_nf
      simp only [c8,c7,jb,jc,jd,je,jf,
        jg,jh,mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add]
      try ring
    · simp [j1,j3,z2]
      ring_nf
      simp only [c8,c7,jb,jc,jd,je,jf,
        jg,jh,mul_zero,zero_mul,mul_one,one_mul,add_zero,zero_add]
      try ring
    · simp [j1,j3,z2]
  have hz1_cent : (φ z1).c = 0 ∧ (φ z1).p = 0 ∧ (φ z1).g = 1 := by
    rw [← kt,xz,kt]
    exact ⟨rfl,rfl,rfl⟩
  have yo : (φ z1).r1 = 1 := by
    rcases db (φ z1).r1 with hr0 | hr1
    · exfalso
      rcases db (φ z1).r2 with h0 | h1
      · have : φ z1 = 1 := G6.ext hz1_cent.1 hz1_cent.2.1 hr0 h0 hz1_cent.2.2
        have := φ.injective (this.trans (map_one φ).symm)
        have hc := congrArg G6.r1 this;revert hc;decide
      · have : φ z1 = φ z2 := by
          rw [yn];exact G6.ext hz1_cent.1 hz1_cent.2.1 hr0 h1 hz1_cent.2.2
        have hc := congrArg G6.r1 (φ.injective this);revert hc;decide
    · exact hr1
  let s : ZMod 2 := (φ z1).r2
  have yp : φ z1 = ⟨0,0,1,s,1⟩ :=
    G6.ext hz1_cent.1 hz1_cent.2.1 yo rfl hz1_cent.2.2
  have yq : ∀ a b : ZMod 2,φ ⟨0,0,a,b,1⟩ = ⟨0,0,a,b + s * a,1⟩ := by
    intro a b
    rcases db a with rfl | rfl <;> rcases db b with rfl | rfl
    · have : (⟨0,0,0,0,(1 : W)⟩ : G6) = 1 := rfl
      rw [this,map_one];rfl
    · exact yn
    · simpa using yp
    · have hm : (⟨0,0,1,1,1⟩ : G6) = z1 * z2 := by
        change (⟨0,0,1,1,1⟩ : G6) = ⟨0,0,1,0,1⟩ * ⟨0,0,0,1,1⟩
        apply G6.ext <;> simp [j1]
      rw [hm,map_mul,yp,yn,show z2 = ⟨0,0,0,1,1⟩ from rfl]
      apply G6.ext <;> simp [j1] <;> ring
  have ys : ∀ w : W,(φ ⟨0,0,0,0,w⟩).p = 0 := by
    intro w
    have hm := congrArg G6.r2 (congrArg φ (kw w))
    rw [map_mul,map_mul,yi,j1,j1] at hm
    dsimp only at hm
    simp only [mul_zero,add_zero,zero_mul,map_one,toAdd_one,one_mul] at hm
    have hm' : d2 + (φ ⟨0,0,0,0,w⟩).r2 + (φ ⟨0,0,0,0,w⟩).p =
        (φ ⟨0,0,0,0,w⟩).r2 + d2 := hm
    rw [add_comm (φ ⟨0,0,0,0,w⟩).r2 d2] at hm'
    exact jj hm'
  have yu : ∀ w : W,(φ ⟨0,0,0,0,w⟩).c = s * (gx w).toAdd := by
    intro w
    have yv : x_p * ⟨0,0,0,0,w⟩ =
        ⟨0,0,(gx w).toAdd,(gw w).toAdd,1⟩ * ⟨0,0,0,0,w⟩ * x_p := by
      apply G6.ext <;> simp [j1,x_p]
    have hm := congrArg G6.r2 (congrArg φ yv)
    rw [map_mul,map_mul,map_mul,ym,yq,j1,j1,j1] at hm
    dsimp only at hm
    simp only [ys w,yd w,j4,zero_add,add_zero,mul_zero,zero_mul,
      one_mul,map_one,toAdd_one,mul_one] at hm
    have hm' : (e2 + (φ ⟨0,0,0,0,w⟩).r2) + (gw w).toAdd =
        (e2 + (φ ⟨0,0,0,0,w⟩).r2) + (gw w).toAdd +
          (s * (gx w).toAdd + (φ ⟨0,0,0,0,w⟩).c) := by
      calc (e2 + (φ ⟨0,0,0,0,w⟩).r2) + (gw w).toAdd
          = e2 + (φ ⟨0,0,0,0,w⟩).r2 + (gw w).toAdd := rfl
        _ = (gw w).toAdd + s * (gx w).toAdd + (φ ⟨0,0,0,0,w⟩).r2 + e2 +
              (φ ⟨0,0,0,0,w⟩).c := hm
        _ = _ := by ring
    have hc0 := jk hm'
    have := congrArg (· + (φ ⟨0,0,0,0,w⟩).c) hc0
    have hca : s * (gx w).toAdd + (φ ⟨0,0,0,0,w⟩).c + (φ ⟨0,0,0,0,w⟩).c =
        s * (gx w).toAdd := by rw [add_assoc,b4,add_zero]
    rw [hca,zero_add] at this
    exact this.symm
  let ψ1 : W →* Multiplicative (ZMod 2) :=
    { toFun := fun w => Multiplicative.ofAdd (φ ⟨0,0,0,0,w⟩).r1
      map_one' := by
        have : (⟨0,0,0,0,(1 : W)⟩ : G6) = 1 := rfl
        rw [this,map_one];rfl
      map_mul' := fun w₁ w₂ => by
        have hm : (⟨0,0,0,0,w₁ * w₂⟩ : G6) = ⟨0,0,0,0,w₁⟩ * ⟨0,0,0,0,w₂⟩ := by
          apply G6.ext <;> simp [j1]
        rw [hm,map_mul,j1,ys w₁,zero_mul,add_zero,ofAdd_add] }
  let ψ2 : W →* Multiplicative (ZMod 2) :=
    { toFun := fun w => Multiplicative.ofAdd (φ ⟨0,0,0,0,w⟩).r2
      map_one' := by
        have : (⟨0,0,0,0,(1 : W)⟩ : G6) = 1 := rfl
        rw [this,map_one];rfl
      map_mul' := fun w₁ w₂ => by
        have hm : (⟨0,0,0,0,w₁ * w₂⟩ : G6) = ⟨0,0,0,0,w₁⟩ * ⟨0,0,0,0,w₂⟩ := by
          apply G6.ext <;> simp [j1]
        rw [hm,map_mul,j1];dsimp only
        rw [ys w₁,ys w₂,mul_zero,zero_mul,add_zero,add_zero,ofAdd_add] }
  obtain ⟨k1,k2,hk⟩ := i9 ψ1
  obtain ⟨l1,l2,hl⟩ := i9 ψ2
  let u : V4 := ![d1,e1,k1,k2 + d2 + d1 * s]
  let v : V4 := ![d2,e2,l1,l2 + d2 + d2 * s]
  refine ⟨(⟨u,v,s⟩,h),?_⟩
  apply MulEquiv.ext;intro x
  have yw : x = ⟨0,0,x.r1,x.r2,1⟩ * ⟨0,0,0,0,x.g⟩ * ⟨0,x.p,0,0,1⟩ *
      ⟨x.c,0,0,0,1⟩ := by
    apply G6.ext <;> simp only [j1,map_one,toAdd_one,mul_zero,zero_mul,add_zero,
      zero_add,mul_one,one_mul]
  have yx : ∀ a : ZMod 2,φ ⟨a,0,0,0,1⟩ = ⟨a,0,d1 * a,d2 * a,1⟩ := fun a => by
    rcases db a with rfl | rfl
    · have : (⟨0,0,0,0,(1 : W)⟩ : G6) = 1 := rfl
      rw [this,map_one];simp [j2]
    · simpa using yi
  have yy : ∀ b : ZMod 2,φ ⟨0,b,0,0,1⟩ = ⟨0,b,e1 * b,e2 * b,1⟩ := fun b => by
    rcases db b with rfl | rfl
    · have : (⟨0,0,0,0,(1 : W)⟩ : G6) = 1 := rfl
      rw [this,map_one];simp [j2]
    · simpa using ym
  have xx : φ x = ⟨0,0,x.r1,x.r2 + s * x.r1,1⟩ * φ ⟨0,0,0,0,x.g⟩ *
      ⟨0,x.p,e1 * x.p,e2 * x.p,1⟩ * ⟨x.c,0,d1 * x.c,d2 * x.c,1⟩ := by
    conv_lhs => rw [yw]
    rw [map_mul,map_mul,map_mul,yq,yy,yx]
  rw [xx,kr]
  have yz : (φ ⟨0,0,0,0,x.g⟩).r1 = k1 * (gw x.g).toAdd + k2 * (gx x.g).toAdd := hk x.g
  have y3 : (φ ⟨0,0,0,0,x.g⟩).r2 = l1 * (gw x.g).toAdd + l2 * (gx x.g).toAdd := hl x.g
  have hu0 : u 0 = d1 := rfl
  have hu1 : u 1 = e1 := rfl
  have hu2 : u 2 = k1 := rfl
  have hu3 : u 3 = k2 + d2 + d1 * s := rfl
  have hv0 : v 0 = d2 := rfl
  have hv1 : v 1 = e2 := rfl
  have hv2 : v 2 = l1 := rfl
  have hv3 : v 3 = l2 + d2 + d2 * s := rfl
  apply G6.ext
  · simp [km,j1,yu];ring
  · simp [km,j1,ys]
  · dsimp only [km,j1]
    simp only [map_one,toAdd_one,mul_zero,add_zero,zero_mul,zero_add,yz,
      hu0,hu1,hu2,hu3,hv0,hv1,hv2,hv3]
    ring_nf
    try simp only [c8]
    try norm_num
    try ring
  · dsimp only [km,j1]
    simp only [map_one,toAdd_one,mul_zero,add_zero,zero_mul,zero_add,y3,yu,
      hu0,hu1,hu2,hu3,hv0,hv1,hv2,hv3]
    ring_nf
    try simp only [c8]
    try norm_num
    try ring
  · simp [km,j1,yd]
noncomputable def e7 : P7 × W ≃* MulAut G6 :=
 MulEquiv.ofBijective kq ⟨ks,kz⟩
end Steps5To7
section Steps8To10
open scoped commutatorElement Matrix
abbrev M4 := Matrix (Fin 4) (Fin 4) (ZMod 2)
abbrev GL4 := M4ˣ
abbrev SL4 := Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)
instance : Finite GL4 :=
 Finite.of_injective (fun u : GL4 => u.val) (fun _ _ h => Units.ext h)
private lemma k0 (A : M4) : A + A = 0 := by
 ext i j;exact b4 (A i j)
private lemma k3 (v : V4) : v + v = 0 := by
 ext i;exact b4 (v i)
private lemma k4 (A : M4) : -A = A := by
 ext i j;exact b5 (A i j)
private noncomputable def k5 (c0 c1 c2 c3 : V4)
  (hind : ∀ a b c d : ZMod 2,a • c0 + b • c1 + c • c2 + d • c3 = 0 →
   a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) : GL4 :=
 let P : M4 := Matrix.of (fun i j => ![c0,c1,c2,c3] j i)
 have y4 : ∀ v : V4,P *ᵥ v = v 0 • c0 + v 1 • c1 + v 2 • c2 + v 3 • c3 := fun v => by
  ext i
  simp [P,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  ring
 have hinj : Function.Injective (fun v : V4 => P *ᵥ v) := fun u v huv => by
  dsimp only at huv
  have h0 : P *ᵥ (u + v) = 0 := by rw [Matrix.mulVec_add,huv,k3]
  rw [y4] at h0
  have hxyz := hind (u 0 + v 0) (u 1 + v 1) (u 2 + v 2) (u 3 + v 3) h0
  have hsub : ∀ x y : ZMod 2,x + y = 0 → x = y := fun x y h => by revert x y h;decide
  ext i;fin_cases i
  ·
   exact hsub _ _ hxyz.1
  ·
   exact hsub _ _ hxyz.2.1
  ·
   exact hsub _ _ hxyz.2.2.1
  ·
   exact hsub _ _ hxyz.2.2.2
 have hsurj : Function.Surjective (fun v : V4 => P *ᵥ v) :=
  (Finite.injective_iff_bijective.mp hinj).2
 let col : Fin 4 → V4 := fun j => Classical.choose (hsurj (Pi.single j 1))
 have y5 : ∀ j : Fin 4,P *ᵥ col j = Pi.single j 1 :=
  fun j => Classical.choose_spec (hsurj (Pi.single j 1))
 let Q : M4 := Matrix.of (fun i j => col j i)
 have hPQ : P * Q = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.one_mulVec,← Matrix.mulVec_mulVec]
  have hQj : Q *ᵥ Pi.single j (1 : ZMod 2) = col j := by
   ext i;simp [Q,Matrix.mulVec_single]
  rw [hQj,y5 j]
 ⟨P,Q,hPQ,mul_eq_one_comm.mp hPQ⟩
private lemma k6 (c0 c1 c2 c3 : V4)
  (hind : ∀ a b c d : ZMod 2,a • c0 + b • c1 + c • c2 + d • c3 = 0 →
   a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) :
  (k5 c0 c1 c2 c3 hind).val = Matrix.of (fun i j => ![c0,c1,c2,c3] j i) := rfl
private lemma k7 {P h D : GL4}
  (heq : ∀ j : Fin 4,h.val *ᵥ (P.val *ᵥ Pi.single j 1) = P.val *ᵥ (D.val *ᵥ Pi.single j 1)) :
  P⁻¹ * h * P = D := by
 rw [mul_assoc,inv_mul_eq_iff_eq_mul]
 apply Units.ext
 rw [Units.val_mul,Units.val_mul]
 apply Matrix.ext_of_mulVec_single
 intro j
 rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
 exact heq j
private def k8 (i j : Fin 4) (hij : i ≠ j) : GL4 :=
 ⟨1 + Matrix.single i j 1,1 + Matrix.single i j 1,
  by
   simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,add_zero]
   rw [add_assoc,k0,add_zero],
  by
   simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,add_zero]
   rw [add_assoc,k0,add_zero]⟩
private lemma k9 (i j : Fin 4) (hij : i ≠ j) :
  (k8 i j hij).val = 1 + Matrix.single i j 1 := rfl
private lemma la (i j : Fin 4) (hij : i ≠ j) :
  (k8 i j hij)⁻¹ = k8 i j hij := rfl
private lemma lb (i j : Fin 4) (hij : i ≠ j) :
  k8 i j hij * k8 i j hij = 1 :=
 Units.ext (k8 i j hij).val_inv
structure K8 where
 vecs : Fin 3 → V4
 mat : M4
 lin : GL4
 deriving DecidableEq
instance : Finite K8 :=
 Finite.of_injective (fun k : K8 => (k.vecs,k.mat,k.lin))
  (fun a b h => by
   cases a;cases b
   have h1 := congrArg Prod.fst h
   have h2 := congrArg (fun p => p.2.1) h
   have h3 := congrArg (fun p => p.2.2) h
   subst h1;subst h2;subst h3;rfl)
theorem K8.ext {x y : K8} (h1 : x.vecs = y.vecs) (h2 : x.mat = y.mat) (h3 : x.lin = y.lin) :
  x = y := by
 cases x;cases y;cases h1;cases h2;cases h3;rfl
private def lc (x y : K8) : K8 :=
  ⟨fun i => x.vecs i + x.lin.val *ᵥ y.vecs i,
   x.mat + x.lin.val * y.mat * x.lin⁻¹.val,
   x.lin * y.lin⟩
private def ld : K8 := ⟨0,0,1⟩
private def lf (x : K8) : K8 :=
  ⟨fun i => x.lin⁻¹.val *ᵥ x.vecs i,
   x.lin⁻¹.val * x.mat * x.lin.val,
   x.lin⁻¹⟩
instance : Group K8 where
 mul := lc
 one := ld
 inv := lf
 mul_assoc a b c := by
  apply K8.ext
  ·
   funext i
   change (a.vecs i + a.lin.val *ᵥ b.vecs i) + (a.lin * b.lin).val *ᵥ c.vecs i =
    a.vecs i + a.lin.val *ᵥ (b.vecs i + b.lin.val *ᵥ c.vecs i)
   rw [Units.val_mul,Matrix.mulVec_add,Matrix.mulVec_mulVec,add_assoc]
  ·
   change (a.mat + a.lin.val * b.mat * a.lin⁻¹.val) +
     (a.lin * b.lin).val * c.mat * (a.lin * b.lin)⁻¹.val =
    a.mat + a.lin.val * (b.mat + b.lin.val * c.mat * b.lin⁻¹.val) * a.lin⁻¹.val
   rw [Units.val_mul,mul_inv_rev,Units.val_mul,Matrix.mul_add,Matrix.add_mul,add_assoc]
   simp only [Matrix.mul_assoc]
  ·
   exact mul_assoc a.lin b.lin c.lin
 one_mul a := by
  apply K8.ext
  ·
   funext i;change (0 : Fin 3 → V4) i + (1 : GL4).val *ᵥ a.vecs i = a.vecs i
   simp
  ·
   change 0 + (1 : GL4).val * a.mat * (1 : GL4)⁻¹.val = a.mat
   simp
  ·
   exact one_mul a.lin
 mul_one a := by
  apply K8.ext
  ·
   funext i;change a.vecs i + a.lin.val *ᵥ (0 : Fin 3 → V4) i = a.vecs i
   simp
  ·
   change a.mat + a.lin.val * 0 * a.lin⁻¹.val = a.mat
   simp
  ·
   exact mul_one a.lin
 inv_mul_cancel a := by
  apply K8.ext
  ·
   funext i
   change a.lin⁻¹.val *ᵥ a.vecs i + a.lin⁻¹.val *ᵥ a.vecs i = 0
   exact k3 _
  ·
   change a.lin⁻¹.val * a.mat * a.lin.val + a.lin⁻¹.val * a.mat * a.lin⁻¹⁻¹.val = 0
   rw [inv_inv,k0]
  ·
   exact inv_mul_cancel a.lin
private lemma lg (x y : K8) :
  x * y = ⟨fun i => x.vecs i + x.lin.val *ᵥ y.vecs i,
   x.mat + x.lin.val * y.mat * x.lin⁻¹.val,x.lin * y.lin⟩ := rfl
private lemma lh : (1 : K8) = ⟨0,0,1⟩ := rfl
private lemma li (x : K8) :
  x⁻¹ = ⟨fun i => x.lin⁻¹.val *ᵥ x.vecs i,x.lin⁻¹.val * x.mat * x.lin.val,x.lin⁻¹⟩ := rfl
private def lj : M4 := !![0,0,0,1;1,0,0,1;0,1,0,1;0,0,1,1]
private lemma lk : lj ^ 5 = 1 := by decide
private def C5 : GL4 :=
 ⟨lj,lj ^ 4,by rw [← pow_succ'];exact lk,
  by rw [← pow_succ];exact lk⟩
private def T01_GL4 : GL4 := k8 0 1 (by decide)
private def C5'_mat : M4 := !![1,1,0,0;1,1,0,1;0,1,0,1;0,0,1,1]
private def C5' : GL4 := T01_GL4 * C5 * T01_GL4⁻¹
private lemma ll : C5.val = lj := rfl
private lemma C5'_val : C5'.val = C5'_mat := by
 rw [C5',Units.val_mul,Units.val_mul]
 change T01_GL4.val * lj * T01_GL4.val = C5'_mat
 rw [T01_GL4,k9]
 decide
private lemma lm : C5 ^ 5 = 1 := by
 apply Units.ext;change lj ^ 5 = 1;exact lk
private lemma C5'_pow5 : C5' ^ 5 = 1 := by
 rw [C5',conj_pow,lm,mul_one,mul_inv_cancel]
private lemma ln (v : V4) (hv : C5.val *ᵥ v = v) : v = 0 := by
 rw [ll] at hv;revert v hv;decide
private lemma lo (M : M4) (hM : M * C5.val = C5.val * M) :
    ∃ a b c d : ZMod 2,
      M = a • 1 + b • C5.val + c • (C5.val * C5.val) + d • (C5.val * C5.val * C5.val) := by
  let v := M *ᵥ Pi.single 0 1
  refine ⟨v 0,v 1,v 2,v 3,?_⟩
  have y6 : ∀ j : Fin 4,Pi.single j (1 : ZMod 2) = (C5.val ^ j.1) *ᵥ Pi.single 0 1 := by
    rw [ll];intro j;fin_cases j <;> decide
  have y7 : v = (v 0 • 1 + v 1 • C5.val + v 2 • (C5.val * C5.val) +
      v 3 • (C5.val * C5.val * C5.val)) *ᵥ Pi.single 0 1 := by
    have he1 : C5.val *ᵥ Pi.single 0 (1 : ZMod 2) = Pi.single 1 1 := by simpa using (y6 1).symm
    have he2 : (C5.val * C5.val) *ᵥ Pi.single 0 (1 : ZMod 2) = Pi.single 2 1 := by
      simpa [sq] using (y6 2).symm
    have he3 : (C5.val * C5.val * C5.val) *ᵥ Pi.single 0 (1 : ZMod 2) = Pi.single 3 1 := by
      simpa [pow_succ] using (y6 3).symm
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,he1,he2,he3]
    ext i;fin_cases i <;> simp [v]
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [y6 j]
  have y8 : ∀ k : ℕ,M * C5.val ^ k = C5.val ^ k * M := fun k => by
    induction k with
    | zero => rw [pow_zero,Matrix.mul_one,Matrix.one_mul]
    | succ k ih => rw [pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,hM,← Matrix.mul_assoc]
  have y9 : ∀ k : ℕ,(v 0 • 1 + v 1 • C5.val + v 2 • (C5.val * C5.val) +
      v 3 • (C5.val * C5.val * C5.val)) * C5.val ^ k =
      C5.val ^ k * (v 0 • 1 + v 1 • C5.val + v 2 • (C5.val * C5.val) +
        v 3 • (C5.val * C5.val * C5.val)) := fun k => by
    induction k with
    | zero => rw [pow_zero,Matrix.mul_one,Matrix.one_mul]
    | succ k ih =>
      rw [pow_succ]
      calc (v 0 • 1 + v 1 • C5.val + v 2 • (C5.val * C5.val) +
              v 3 • (C5.val * C5.val * C5.val)) * (C5.val ^ k * C5.val)
          = ((v 0 • 1 + v 1 • C5.val + v 2 • (C5.val * C5.val) +
              v 3 • (C5.val * C5.val * C5.val)) * C5.val ^ k) * C5.val := by rw [← Matrix.mul_assoc]
        _ = (C5.val ^ k * (v 0 • 1 + v 1 • C5.val + v 2 • (C5.val * C5.val) +
              v 3 • (C5.val * C5.val * C5.val))) * C5.val := by rw [ih]
        _ = C5.val ^ k * ((v 0 • 1 + v 1 • C5.val + v 2 • (C5.val * C5.val) +
              v 3 • (C5.val * C5.val * C5.val)) * C5.val) := Matrix.mul_assoc _ _ _
        _ = C5.val ^ k * (C5.val * (v 0 • 1 + v 1 • C5.val + v 2 • (C5.val * C5.val) +
              v 3 • (C5.val * C5.val * C5.val))) := by
            congr 1
            simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
              Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
        _ = (C5.val ^ k * C5.val) * (v 0 • 1 + v 1 • C5.val + v 2 • (C5.val * C5.val) +
              v 3 • (C5.val * C5.val * C5.val)) := (Matrix.mul_assoc _ _ _).symm
  rw [Matrix.mulVec_mulVec,y8 j.1,← Matrix.mulVec_mulVec]
  change (C5.val ^ j.1) *ᵥ v = _
  conv_lhs => rw [y7]
  rw [Matrix.mulVec_mulVec,← y9 j.1,← Matrix.mulVec_mulVec]
private lemma lp'_comm_scalar_aux (a b c d : ZMod 2)
  (h : (a • 1 + b • lj + c • (lj * lj) + d • (lj * lj * lj)) * C5'_mat =
   C5'_mat * (a • 1 + b • lj + c • (lj * lj) + d • (lj * lj * lj))) :
  b = 0 ∧ c = 0 ∧ d = 0 := by
 revert a b c d h;decide
private lemma lp'_comm_scalar (M : M4) (h1 : M * C5.val = C5.val * M)
  (h2 : M * C5'.val = C5'.val * M) : M = 0 ∨ M = 1 := by
 obtain ⟨a,b,c,d,rfl⟩ := lo M h1
 rw [C5'_val,ll] at h2
 obtain ⟨rfl,rfl,rfl⟩ := lp'_comm_scalar_aux a b c d h2
 rcases db a with rfl | rfl
 ·
  left;simp
 ·
  right;simp
private def lq : K8 := ⟨0,1,1⟩
private lemma lr (k : K8) :
    k ∈ Subgroup.center K8 ↔ k = 1 ∨ k = lq := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hk
    have hL : k.lin = 1 := by
      have hc1 := congrArg (fun x : K8 => x.lin.val) (hk ⟨0,0,C5⟩)
      have hc2 := congrArg (fun x : K8 => x.lin.val) (hk ⟨0,0,C5'⟩)
      simp only [lg,Units.val_mul] at hc1 hc2
      rcases lp'_comm_scalar k.lin.val hc1.symm hc2.symm with h0 | h1'
      · exfalso
        have hmul := congrArg (· * k.lin.inv) h0
        have h1 : k.lin.val * k.lin.inv = 1 := k.lin.val_inv
        rw [h1,Matrix.zero_mul] at hmul
        exact absurd hmul.symm (by decide)
      · exact Units.ext h1'
    have za : k.vecs = 0 := by
      have hc := congrArg K8.vecs (hk ⟨0,0,C5⟩)
      simp only [lg,hL,Units.val_one,Matrix.one_mulVec,Pi.zero_apply,zero_add] at hc
      funext i
      exact ln (k.vecs i) (by simpa using congrFun hc i)
    have wa : k.mat = 0 ∨ k.mat = 1 := by
      have hc1 := congrArg K8.mat (hk ⟨0,0,C5⟩)
      have hc2 := congrArg K8.mat (hk ⟨0,0,C5'⟩)
      simp only [lg,hL,Units.val_one,Matrix.one_mul,Matrix.mul_one,inv_one,
        add_zero,zero_add] at hc1 hc2
      have hc1' : k.mat * C5.val = C5.val * k.mat := by
        calc k.mat * C5.val = (C5.val * k.mat * C5⁻¹.val) * C5.val := by rw [hc1]
          _ = C5.val * k.mat := by
            rw [Matrix.mul_assoc,Matrix.mul_assoc,← Units.val_mul,inv_mul_cancel,
              Units.val_one,Matrix.mul_one]
      have hc2' : k.mat * C5'.val = C5'.val * k.mat := by
        calc k.mat * C5'.val = (C5'.val * k.mat * C5'⁻¹.val) * C5'.val := by rw [hc2]
          _ = C5'.val * k.mat := by
            rw [Matrix.mul_assoc,Matrix.mul_assoc,← Units.val_mul,inv_mul_cancel,
              Units.val_one,Matrix.mul_one]
      exact lp'_comm_scalar k.mat hc1' hc2'
    rcases wa with hm | hm
    · left;exact K8.ext za hm hL
    · right;exact K8.ext za hm hL
  · rintro (rfl | rfl) y
    · simp
    · apply K8.ext
      · funext i;simp [lg,lq]
      · simp only [lg,lq,Matrix.mul_one,inv_one,Units.val_one,Matrix.one_mul]
        rw [← Units.val_mul,mul_inv_cancel,Units.val_one,add_comm]
      · simp [lg,lq]
private lemma ls (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    ⁅k8 i k hik,k8 k j hkj⁆ = k8 i j hij := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hkj
    | (apply Units.ext
       rw [commutatorElement_def,la,la,Units.val_mul,Units.val_mul,
         Units.val_mul,k9,k9,k9]
       decide)
private lemma lu : commutator GL4 = ⊤ := by
 rw [eq_top_iff]
 intro u _
 have hdet : u.val.det = 1 := by
  have hmul : u.val.det * u.inv.det = 1 := by rw [← Matrix.det_mul,u.val_inv,Matrix.det_one]
  rcases db u.val.det with h0 | h1
  ·
   exfalso;rw [h0,zero_mul] at hmul;exact absurd hmul (by decide)
  ·
   exact h1
 let s : SL4 := ⟨u.val,hdet⟩
 have hind : ∃ g ∈ commutator GL4,g.val = s.1 := by
  refine Matrix.SpecialLinearGroup.diagonal_transvection_induction'
   (fun X : SL4 => ∃ g ∈ commutator GL4,g.val = X.1) s ?_ ?_ ?_
  ·
   intro i j hij c hc
   have hc1 : c = 1 := by rcases db c with rfl | rfl;exact absurd rfl hc;rfl
   subst hc1
   refine ⟨1,one_mem _,?_⟩
   rw [Units.val_one,Matrix.SpecialLinearGroup.diag2n_coe]
   ext a b;simp [Matrix.diagonal_apply,Matrix.one_apply]
  ·
   intro i j hij a
   rcases db a with rfl | rfl
   ·
    refine ⟨1,one_mem _,?_⟩
    rw [Matrix.SpecialLinearGroup.transvection_coeff_zero];rfl
   ·
    have hk : ∃ k : Fin 4,i ≠ k ∧ k ≠ j := by
     fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
    obtain ⟨k,hik,hkj⟩ := hk
    refine ⟨k8 i j hij,?_,?_⟩
    ·
     rw [← ls i j k hij hik hkj]
     exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    ·
     rw [k9,Matrix.SpecialLinearGroup.transvection_coe]
  ·
   rintro A B ⟨gA,hgA,hAv⟩ ⟨gB,hgB,hBv⟩
   exact ⟨gA * gB,mul_mem hgA hgB,by rw [Units.val_mul,hAv,hBv];rfl⟩
 obtain ⟨g,hg,hgv⟩ := hind
 have hgu : g = u := Units.ext hgv
 rwa [← hgu]
private def lv : K8 →* Multiplicative (ZMod 2) where
 toFun k := Multiplicative.ofAdd (Matrix.trace k.mat)
 map_one' := by simp [lh]
 map_mul' x y := by
  simp only [lg,Matrix.trace_add,ofAdd_add]
  congr 2
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,
   ← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.mul_one]
private lemma lw (vecs : Fin 3 → V4) :
  (⟨vecs,0,1⟩ : K8) ∈ commutator K8 := by
 have zb : ∀ (p : Fin 3) (i : Fin 4),
   (⟨Pi.single p (Pi.single i (1 : ZMod 2)),0,1⟩ : K8) ∈ commutator K8 := by
  intro p i
  have hj : ∃ j : Fin 4,i ≠ j := by fin_cases i <;> decide
  obtain ⟨j,hij⟩ := hj
  let T := k8 i j hij
  have hcomm : ⁅(⟨0,0,T⟩ : K8),(⟨Pi.single p (Pi.single j (1 : ZMod 2)),0,1⟩ : K8)⁆ =
    (⟨Pi.single p (Pi.single i (1 : ZMod 2)),0,1⟩ : K8) := by
   rw [commutatorElement_def]
   have zc : (⟨0,0,T⟩ : K8)⁻¹ = ⟨0,0,T⟩ := by
    apply K8.ext
    ·
     funext q;simp [li]
    ·
     simp [li]
    ·
     dsimp only [li];rw [la]
   have zd : (⟨Pi.single p (Pi.single j (1 : ZMod 2)),0,1⟩ : K8)⁻¹ =
     ⟨Pi.single p (Pi.single j (1 : ZMod 2)),0,1⟩ := by
    apply K8.ext
    ·
     funext q;simp [li]
    ·
     simp [li]
    ·
     simp [li]
   rw [zc,zd]
   apply K8.ext
   ·
    funext q
    simp only [lg,mul_one,Pi.zero_apply,zero_add]
    by_cases hqp : q = p
    ·
     subst hqp
     simp only [Pi.single_eq_same]
     have ze : T * T = 1 := lb i j hij
     rw [ze,Units.val_one,Matrix.one_mulVec,Matrix.mulVec_zero,add_zero]
     have hTj : T.val *ᵥ Pi.single j (1 : ZMod 2) = Pi.single j 1 + Pi.single i 1 := by
      dsimp only [T]
      rw [k9,Matrix.add_mulVec,Matrix.one_mulVec]
      congr 1
      ext r
      rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single j]
      ·
       simp [Matrix.single_apply,Pi.single_apply,eq_comm]
      ·
       intro x _ hxj;simp [hxj]
      ·
       intro hj;exact absurd (Finset.mem_univ j) hj
     rw [hTj,add_comm (Pi.single j 1) (Pi.single i 1),add_assoc,k3,
      add_zero]
    ·
     simp [Pi.single_eq_of_ne hqp]
   ·
    simp [lg]
   ·
    simp [lg,T,la,lb]
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
 have zf : ∀ (p : Fin 3) (v : V4),
   (⟨Pi.single p v,0,1⟩ : K8) ∈ commutator K8 := by
  intro p v
  have zg : ∀ u w : Fin 3 → V4,
    (⟨u + w,0,1⟩ : K8) = ⟨u,0,1⟩ * ⟨w,0,1⟩ := fun u w => by
   apply K8.ext
   ·
    funext q;simp [lg]
   ·
    simp [lg]
   ·
    simp [lg]
  have hv : v = ∑ i : Fin 4,if v i = 1 then Pi.single i (1 : ZMod 2) else 0 := by
   ext a
   rw [Finset.sum_apply,Finset.sum_eq_single a]
   ·
    rcases db (v a) with ha0 | ha1
    ·
     simp [ha0]
    ·
     simp [ha1]
   ·
    intro b _ hba
    rcases db (v b) with hb0 | hb1
    ·
     simp [hb0]
    ·
     simp [hb1,Pi.single_eq_of_ne hba.symm]
   ·
    intro ha;exact absurd (Finset.mem_univ a) ha
  have hps : (⟨Pi.single p v,0,1⟩ : K8) =
    (⟨Pi.single p (if v 0 = 1 then Pi.single 0 1 else 0),0,1⟩ : K8) *
    (⟨Pi.single p (if v 1 = 1 then Pi.single 1 1 else 0),0,1⟩ : K8) *
    (⟨Pi.single p (if v 2 = 1 then Pi.single 2 1 else 0),0,1⟩ : K8) *
    (⟨Pi.single p (if v 3 = 1 then Pi.single 3 1 else 0),0,1⟩ : K8) := by
   rw [← zg,← zg,← zg]
   congr 1;funext q
   by_cases hqp : q = p
   ·
    subst hqp;simp only [Pi.add_apply,Pi.single_eq_same]
    conv_lhs => rw [hv,Fin.sum_univ_four]
   ·
    simp [Pi.single_eq_of_ne hqp]
  rw [hps]
  have zh : ∀ i : Fin 4,
    (⟨Pi.single p (if v i = 1 then Pi.single i (1 : ZMod 2) else 0),0,1⟩ : K8) ∈
     commutator K8 := fun i => by
   split_ifs
   ·
    exact zb p i
   ·
    simp [Pi.single_zero,← lh]
  exact mul_mem (mul_mem (mul_mem (zh 0) (zh 1)) (zh 2)) (zh 3)
 have zi : (⟨vecs,0,1⟩ : K8) =
   ⟨Pi.single 0 (vecs 0),0,1⟩ * ⟨Pi.single 1 (vecs 1),0,1⟩ *
    ⟨Pi.single 2 (vecs 2),0,1⟩ := by
  apply K8.ext
  ·
   funext p;fin_cases p <;> simp [lg]
  ·
   simp [lg]
  ·
   simp [lg]
 rw [zi]
 exact mul_mem (mul_mem (zf 0 _) (zf 1 _)) (zf 2 _)
private lemma lx (T : GL4) (v6 : T⁻¹ = T) (A : M4) :
    ⁅(⟨0,0,T⟩ : K8),(⟨0,A,1⟩ : K8)⁆ = ⟨0,T.val * A * T.val + A,1⟩ := by
  rw [commutatorElement_def]
  have h1 : (⟨0,0,T⟩ : K8)⁻¹ = ⟨0,0,T⟩ := by
    apply K8.ext
    · funext q;simp [li]
    · simp [li]
    · dsimp only [li];exact v6
  have h2 : (⟨0,A,1⟩ : K8)⁻¹ = ⟨0,A,1⟩ := by
    apply K8.ext
    · funext q;simp [li]
    · simp [li]
    · simp [li]
  have zj : T * T = 1 := by
    calc T * T = T * T⁻¹ := by rw [v6]
      _ = 1 := mul_inv_cancel T
  have hxy : (⟨0,0,T⟩ : K8) * ⟨0,A,1⟩ = ⟨0,T.val * A * T.val,T⟩ := by
    apply K8.ext
    · funext q;simp [lg]
    · simp [lg,v6]
    · simp [lg]
  have zk : (⟨0,T.val * A * T.val,T⟩ : K8) * ⟨0,0,T⟩ = ⟨0,T.val * A * T.val,1⟩ := by
    apply K8.ext
    · funext q;simp [lg]
    · simp [lg]
    · simp [lg,zj]
  rw [h1,h2,hxy,zk]
  apply K8.ext
  · funext q;simp [lg]
  · simp [lg]
  · simp [lg]
private lemma ly (i j : Fin 4) (hij : i ≠ j) :
  (⟨0,Matrix.single i j (1 : ZMod 2),1⟩ : K8) ∈ commutator K8 := by
 have hk : ∃ m : Fin 4,i ≠ m ∧ m ≠ j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
 obtain ⟨m,him,hmj⟩ := hk
 let T := k8 i m him
 have hcomm : ⁅(⟨0,0,T⟩ : K8),(⟨0,Matrix.single m j (1 : ZMod 2),1⟩ : K8)⁆ =
   (⟨0,Matrix.single i j (1 : ZMod 2),1⟩ : K8) := by
  rw [lx T (la i m him)]
  congr 1
  dsimp only [T]
  rw [k9]
  have h1 : (1 + Matrix.single i m (1 : ZMod 2)) * Matrix.single m j 1 =
    Matrix.single m j 1 + Matrix.single i j 1 := by
   simp only [Matrix.add_mul,Matrix.single_mul_single_same,one_mul]
  have h2 : (Matrix.single m j (1 : ZMod 2) + Matrix.single i j 1) * (1 + Matrix.single i m 1) =
    Matrix.single m j 1 + Matrix.single i j 1 := by
   simp only [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,add_zero]
  rw [h1,h2,add_comm (Matrix.single m j 1) (Matrix.single i j 1),add_assoc,
   k0,add_zero]
 rw [← hcomm]
 exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
private lemma lz (i : Fin 4) (hi0 : i ≠ 0) :
    (⟨0,Matrix.single 0 0 (1 : ZMod 2) + Matrix.single i i 1,1⟩ : K8) ∈ commutator K8 := by
  let T := k8 i 0 hi0
  have hcomm : ⁅(⟨0,0,T⟩ : K8),(⟨0,Matrix.single 0 i (1 : ZMod 2),1⟩ : K8)⁆ =
      (⟨0,Matrix.single 0 0 (1 : ZMod 2) + Matrix.single i i 1 + Matrix.single i 0 1,1⟩ : K8) := by
    rw [lx T (la i 0 hi0)]
    congr 1
    dsimp only [T]
    rw [k9]
    have h1 : (1 + Matrix.single i 0 (1 : ZMod 2)) * Matrix.single 0 i 1 =
        Matrix.single 0 i 1 + Matrix.single i i 1 := by
      simp only [Matrix.add_mul,Matrix.single_mul_single_same,one_mul]
    have h2 : (Matrix.single 0 i (1 : ZMod 2) + Matrix.single i i 1) * (1 + Matrix.single i 0 1) =
        Matrix.single 0 i 1 + Matrix.single i i 1 + (Matrix.single 0 0 1 + Matrix.single i 0 1) := by
      simp only [Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.single_mul_single_same,
        one_mul]
    rw [h1,h2]
    calc (Matrix.single 0 i (1 : ZMod 2) + Matrix.single i i 1 +
            (Matrix.single 0 0 1 + Matrix.single i 0 1)) + Matrix.single 0 i 1
        = (Matrix.single 0 i 1 + Matrix.single 0 i 1) +
            (Matrix.single 0 0 1 + Matrix.single i i 1 + Matrix.single i 0 1) := by abel
      _ = Matrix.single 0 0 1 + Matrix.single i i 1 + Matrix.single i 0 1 := by
          rw [k0,zero_add]
  have h3 : (⟨0,Matrix.single 0 0 (1 : ZMod 2) + Matrix.single i i 1 + Matrix.single i 0 1,1⟩ : K8) *
      ⟨0,Matrix.single i 0 1,1⟩ =
      ⟨0,Matrix.single 0 0 1 + Matrix.single i i 1,1⟩ := by
    apply K8.ext
    · funext q;simp [lg]
    · simp only [lg,Units.val_one,inv_one,Matrix.one_mul,Matrix.mul_one]
      rw [add_assoc,k0,add_zero]
    · simp [lg]
  rw [← h3]
  refine mul_mem ?_ (ly i 0 hi0)
  rw [← hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
private lemma l0 (M : M4) (htr : Matrix.trace M = 0) :
  M = (∑ p : Fin 4 × Fin 4,if p.1 ≠ p.2 ∧ M p.1 p.2 = 1 then Matrix.single p.1 p.2 1 else 0) +
   (∑ i : Fin 4,if i ≠ 0 ∧ M i i = 1 then Matrix.single 0 0 1 + Matrix.single i i 1 else 0) := by
 ext a b
 simp only [Matrix.add_apply,Matrix.sum_apply]
 by_cases hab : a = b
 ·
  subst hab
  have h1 : (∑ x : Fin 4 × Fin 4,
    (if x.1 ≠ x.2 ∧ M x.1 x.2 = 1 then Matrix.single x.1 x.2 (1 : ZMod 2) else 0) a a) = 0 := by
   apply Finset.sum_eq_zero
   intro x _
   split_ifs with h
   ·
    simp [Matrix.single_apply];intro hxa hxb;exact h.1 (hxa.trans hxb.symm)
   ·
    rfl
  rw [h1,zero_add]
  by_cases ha0 : a = 0
  ·
   subst ha0
   have htr' : M 0 0 = M 1 1 + M 2 2 + M 3 3 := by
    have zl : M 0 0 + M 1 1 + M 2 2 + M 3 3 = 0 := by
     simpa [Matrix.trace,Matrix.diag,Fin.sum_univ_four,add_assoc] using htr
    have := congrArg (· + (M 1 1 + M 2 2 + M 3 3)) zl
    ring_nf at this
    simp only [c7,mul_zero,add_zero] at this
    exact this
   have zm : ∀ x y z : ZMod 2,
     (x + y) + z = ((if x = 1 then (1 : ZMod 2) else 0) +
      (if y = 1 then 1 else 0)) + (if z = 1 then 1 else 0) := by decide
   have zn : ∀ (i : Fin 4) (hi0 : i ≠ 0) (c : ZMod 2),
     (if c = 1 then Matrix.single 0 0 (1 : ZMod 2) + Matrix.single i i 1 else (0 : M4)) 0 0 =
      if c = 1 then 1 else 0 := fun i hi0 c => by
    split_ifs <;> simp [hi0]
   rw [htr',Fin.sum_univ_four]
   simp only [ne_eq,not_true_eq_false,false_and,↓reduceIte,Fin.reduceEq,
    not_false_eq_true,true_and,Matrix.zero_apply,zero_add]
   rw [zn 1 (by decide),zn 2 (by decide),zn 3 (by decide)]
   exact zm (M 1 1) (M 2 2) (M 3 3)
  ·
   rw [Finset.sum_eq_single a]
   ·
    rcases db (M a a) with haa0 | haa1
    ·
     simp [ha0,haa0]
    ·
     simp [ha0,haa1,Ne.symm ha0]
   ·
    intro i _ hia
    split_ifs with hi
    ·
     simp [Ne.symm ha0,hia]
    ·
     rfl
   ·
    intro ha;exact absurd (Finset.mem_univ a) ha
 ·
  have h2 : (∑ i : Fin 4,
    (if i ≠ 0 ∧ M i i = 1 then Matrix.single 0 0 (1 : ZMod 2) + Matrix.single i i 1
     else (0 : M4)) a b) = 0 := by
   apply Finset.sum_eq_zero
   intro i _
   split_ifs with hi
   ·
    have hne : ∀ k : Fin 4,¬(k = a ∧ k = b) := fun k ⟨h1,h2⟩ => hab (h1.symm.trans h2)
    simp [hne 0,hne i]
   ·
    rfl
  rw [h2,add_zero,Finset.sum_eq_single (a,b)]
  ·
   rcases db (M a b) with hab0 | hab1
   ·
    simp [hab,hab0]
   ·
    simp [hab,hab1]
  ·
   intro x _ hx
   split_ifs with h
   ·
    simp [Matrix.single_apply];intro h1 h2;exact hx (Prod.ext h1 h2)
   ·
    rfl
  ·
   intro hx;exact absurd (Finset.mem_univ (a,b)) hx
private lemma l3 (A B : M4) : (⟨0,A + B,1⟩ : K8) = ⟨0,A,1⟩ * ⟨0,B,1⟩ := by
 apply K8.ext
 ·
  funext q;simp [lg]
 ·
  simp [lg]
 ·
  simp [lg]
private lemma l4 (f : Fin 4 → M4)
  (hf : ∀ i : Fin 4,(⟨0,f i,1⟩ : K8) ∈ commutator K8) :
  (⟨0,∑ i : Fin 4,f i,1⟩ : K8) ∈ commutator K8 := by
 rw [Fin.sum_univ_four,l3,l3,l3]
 exact mul_mem (mul_mem (mul_mem (hf 0) (hf 1)) (hf 2)) (hf 3)
private lemma l5 (M : M4) (htr : Matrix.trace M = 0) :
  (⟨0,M,1⟩ : K8) ∈ commutator K8 := by
 rw [l0 M htr,l3,Fintype.sum_prod_type]
 refine mul_mem (l4 _ fun i => l4 _ fun j => ?_) (l4 _ fun i => ?_)
 ·
  split_ifs with hp
  ·
   exact ly i j hp.1
  ·
   simp [← lh]
 ·
  split_ifs with hi
  ·
   exact lz i hi.1
  ·
   simp [← lh]
private lemma l6 :
    (commutator K8 : Set K8) = { k : K8 | Matrix.trace k.mat = 0 } := by
  ext k
  constructor
  · intro hk
    have hle : commutator K8 ≤ MonoidHom.ker lv := by
      rw [commutator,Subgroup.commutator_le]
      intro a _ b _
      simp only [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_inv]
      rw [mul_comm (lv a) (lv b)]
      group
    exact hle hk
  · intro htr
    change k ∈ commutator K8
    have u4 : k = ⟨k.vecs,0,1⟩ * ⟨0,k.mat,1⟩ * ⟨0,0,k.lin⟩ := by
      apply K8.ext
      · funext i;simp [lg]
      · simp [lg]
      · simp [lg]
    rw [u4]
    refine mul_mem (mul_mem (lw k.vecs) (l5 k.mat htr)) ?_
    have hL : k.lin ∈ commutator GL4 := by rw [lu];exact Subgroup.mem_top _
    let emb : GL4 →* K8 :=
      { toFun := fun L => ⟨0,0,L⟩
        map_one' := rfl
        map_mul' := fun A B => by
          apply K8.ext
          · funext i;simp [lg]
          · simp [lg]
          · simp [lg] }
    have hle : (commutator GL4).map emb ≤ commutator K8 := by
      rw [commutator,Subgroup.map_commutator,commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact hle ⟨k.lin,hL,rfl⟩
private lemma l7 : Matrix.trace (1 : M4) = 0 := by
 rw [Matrix.trace_one];decide
private def l8 (k : K8) : K8 :=
 ⟨k.vecs,k.mat + Matrix.trace k.mat • (1 : M4),k.lin⟩
private lemma l9 (k : K8) : l8 (l8 k) = k := by
 apply K8.ext
 ·
  rfl
 ·
  dsimp only [l8]
  rw [Matrix.trace_add,Matrix.trace_smul,l7,smul_zero,add_zero,add_assoc,
   k0,add_zero]
 ·
  rfl
private lemma ma (x y : K8) : l8 (x * y) = l8 x * l8 y := by
 apply K8.ext
 ·
  rfl
 ·
  dsimp only [l8,lg]
  have htr : Matrix.trace (x.mat + x.lin.val * y.mat * x.lin⁻¹.val) =
    Matrix.trace x.mat + Matrix.trace y.mat := by
   rw [Matrix.trace_add,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,
    ← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.mul_one]
  rw [htr,add_smul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
   Matrix.mul_one,← Units.val_mul,mul_inv_cancel,Units.val_one]
  abel
 ·
  rfl
private def mb : MulAut K8 where
 toFun := l8
 invFun := l8
 left_inv := l9
 right_inv := l9
 map_mul' := ma
private lemma mc : mb * mb = 1 := by
 ext k;exact l9 k
private lemma md : mb ≠ 1 := by
 intro h
 have h1 := congrArg (fun φ : MulAut K8 => (φ ⟨0,Matrix.single 0 0 1,1⟩).mat 1 1) h
 rw [MulAut.one_apply] at h1
 change (0 + Matrix.trace (Matrix.single (0 : Fin 4) 0 (1 : ZMod 2)) • (1 : M4)) 1 1 =
  Matrix.single 0 0 1 1 1 at h1
 have htr : Matrix.trace (Matrix.single (0 : Fin 4) 0 (1 : ZMod 2)) = 1 := by decide
 rw [htr] at h1
 revert h1;decide
private lemma me (k : K8) :
  mb k = if Matrix.trace k.mat = 0 then k else k * lq := by
 rcases db (Matrix.trace k.mat) with h0 | h1
 ·
  rw [if_pos h0]
  apply K8.ext <;> simp [mb,l8,h0]
 ·
  rw [if_neg (by rw [h1];decide)]
  apply K8.ext
  ·
   funext i;simp [mb,l8,lg,lq]
  ·
   simp [mb,l8,lg,lq,h1]
  ·
   simp [mb,l8,lg,lq]
private lemma mf (α : MulAut K8) : α lq = lq := by
 have hmem : α lq ∈ Subgroup.center K8 := by
  rw [Subgroup.mem_center_iff];intro y
  have h1 := congrArg α (Subgroup.mem_center_iff.mp ((lr lq).mpr (Or.inr rfl)) (α⁻¹ y))
  rw [map_mul,map_mul] at h1
  have hy : α (α⁻¹ y) = y := α.apply_symm_apply y
  rwa [hy] at h1
 rcases (lr (α lq)).mp hmem with h1 | hz
 ·
  exfalso
  have := α.injective (h1.trans (map_one α).symm)
  have c := congrArg (fun k : K8 => k.mat 0 0) this
  simp [lq,lh] at c
 ·
  exact hz
private lemma mg (α : MulAut K8) (k : K8) :
  Matrix.trace (α k).mat = Matrix.trace k.mat := by
 have zo : ∀ x : K8,x ∈ commutator K8 ↔ α x ∈ commutator K8 := fun x => by
  have zp : (commutator K8).map α.toMonoidHom ≤ commutator K8 := by
   rw [commutator,Subgroup.map_commutator]
   exact Subgroup.commutator_mono le_top le_top
  have zq : (commutator K8).map α⁻¹.toMonoidHom ≤ commutator K8 := by
   rw [commutator,Subgroup.map_commutator]
   exact Subgroup.commutator_mono le_top le_top
  constructor
  ·
   intro hx;exact zp ⟨x,hx,rfl⟩
  ·
   intro hx;exact zq ⟨α x,hx,by simpa using α.symm_apply_apply x⟩
 have heq : Matrix.trace (α k).mat = 0 ↔ Matrix.trace k.mat = 0 := by
  change α k ∈ { x : K8 | Matrix.trace x.mat = 0 } ↔ k ∈ { x : K8 | Matrix.trace x.mat = 0 }
  rw [← l6,SetLike.mem_coe,SetLike.mem_coe]
  exact (zo k).symm
 rcases db (Matrix.trace k.mat) with h0 | h1
 ·
  rw [h0,heq.mpr h0]
 ·
  rcases db (Matrix.trace (α k).mat) with ha0 | ha1
  ·
   exfalso;have := heq.mp ha0;rw [h1] at this;exact absurd this (by decide)
  ·
   rw [h1,ha1]
private lemma mh : mb ∈ Subgroup.center (MulAut K8) := by
 rw [Subgroup.mem_center_iff];intro α
 ext k
 simp only [MulAut.mul_apply]
 rw [me,me,mg]
 split_ifs
 ·
  rfl
 ·
  rw [map_mul,mf]
private lemma mi (β : MulAut K8) (hβ : β ∈ Subgroup.center (MulAut K8)) :
    β = 1 ∨ β = mb := by
  have hc : ∀ k : K8,k⁻¹ * β k ∈ Subgroup.center K8 := by
    intro k
    have hconj : β * MulAut.conj k * β⁻¹ = MulAut.conj k := by
      rw [← Subgroup.mem_center_iff.mp hβ (MulAut.conj k),mul_assoc,mul_inv_cancel,mul_one]
    have h1 : MulAut.conj (β k) = MulAut.conj k := by
      have xx : MulAut.conj (β k) = β * MulAut.conj k * β⁻¹ := by
        ext x;simp [MulAut.conj_apply]
      rw [xx,hconj]
    rw [Subgroup.mem_center_iff];intro y
    have hy := DFunLike.congr_fun h1 y
    simp only [MulAut.conj_apply] at hy
    calc y * (k⁻¹ * β k) = k⁻¹ * (k * y * k⁻¹) * β k := by group
      _ = k⁻¹ * (β k * y * (β k)⁻¹) * β k := by rw [← hy]
      _ = (k⁻¹ * β k) * y := by group
  let f : K8 →* Multiplicative (ZMod 2) :=
    { toFun := fun k => if k⁻¹ * β k = 1 then 1 else Multiplicative.ofAdd 1
      map_one' := by simp
      map_mul' := fun x y => by
        have hmul : (x * y)⁻¹ * β (x * y) = (x⁻¹ * β x) * (y⁻¹ * β y) := by
          have hcx := Subgroup.mem_center_iff.mp (hc x) y⁻¹
          calc (x * y)⁻¹ * β (x * y)
              = y⁻¹ * (x⁻¹ * β x) * β y := by rw [mul_inv_rev,map_mul];group
            _ = (x⁻¹ * β x) * y⁻¹ * β y := by rw [← hcx]
            _ = (x⁻¹ * β x) * (y⁻¹ * β y) := by group
        have hz2 : lq * lq = 1 := by
          apply K8.ext
          · funext i;simp [lg,lq,lh]
          · simp [lg,lq,lh,k0]
          · simp [lg,lq,lh]
        have hz1 : lq ≠ 1 := by
          intro h;have := congrArg (fun k : K8 => k.mat 0 0) h;simp [lq,lh] at this
        rw [hmul]
        rcases (lr _).mp (hc x) with hx | hx <;>
          rcases (lr _).mp (hc y) with hy | hy <;>
          simp [hx,hy,hz1,hz2,← ofAdd_add] }
  have q5 : commutator K8 ≤ MonoidHom.ker f := by
    rw [commutator,Subgroup.commutator_le];intro a _ b _
    simp only [MonoidHom.mem_ker,commutatorElement_def,map_mul,map_inv]
    rw [mul_comm (f a) (f b)]
    group
  let e00 : K8 := ⟨0,Matrix.single 0 0 1,1⟩
  have zr : Matrix.trace e00.mat = 1 := by decide
  let c0 := (f e00).toAdd
  have zs : ∀ k : K8,f k = Multiplicative.ofAdd (c0 * Matrix.trace k.mat) := by
    intro k
    rcases db (Matrix.trace k.mat) with h0 | h1
    · have zt : k ∈ commutator K8 := by
        rw [← SetLike.mem_coe,l6];exact h0
      have hfk := MonoidHom.mem_ker.mp (q5 zt)
      simp [h0,hfk]
    · have zu : Matrix.trace (k * e00⁻¹).mat = 0 := by
        have zv : e00⁻¹ = e00 := by
          apply K8.ext
          · funext q;simp [li,e00]
          · simp [li,e00]
          · simp [li,e00]
        rw [zv,lg]
        dsimp only [e00]
        rw [Matrix.trace_add,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,
          ← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.mul_one,zr,h1]
        rfl
      have zt : k * e00⁻¹ ∈ commutator K8 := by
        rw [← SetLike.mem_coe,l6];exact zu
      have zw : f (k * e00⁻¹) = 1 := MonoidHom.mem_ker.mp (q5 zt)
      rw [map_mul,map_inv,mul_inv_eq_one] at zw
      rw [zw,h1,mul_one,ofAdd_toAdd]
  rcases db c0 with hc0 | hc1
  · left;ext k
    have hfk : f k = 1 := by rw [zs k,hc0,zero_mul,ofAdd_zero]
    have zx : k⁻¹ * β k = 1 := by
      by_contra hne
      simp [f,hne] at hfk
    exact (inv_mul_eq_one.mp zx).symm
  · right;ext k
    rw [me]
    rcases db (Matrix.trace k.mat) with h0 | h1
    · rw [if_pos h0]
      have hfk : f k = 1 := by rw [zs k,h0,mul_zero,ofAdd_zero]
      have zx : k⁻¹ * β k = 1 := by
        by_contra hne
        simp [f,hne] at hfk
      exact (inv_mul_eq_one.mp zx).symm
    · rw [if_neg (by rw [h1];decide)]
      have hfk : f k = Multiplicative.ofAdd 1 := by rw [zs k,hc1,h1,mul_one]
      have hne : k⁻¹ * β k ≠ 1 := by
        intro heq
        simp [f,heq] at hfk
        exact absurd (congrArg Multiplicative.toAdd hfk) (by decide)
      have hkz : k⁻¹ * β k = lq := ((lr _).mp (hc k)).resolve_left hne
      calc β k = k * (k⁻¹ * β k) := by group
        _ = k * lq := by rw [hkz]
private lemma mj : Op GL4 2 = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  by_contra hg1
  obtain ⟨k,hk⟩ := a9 2 ⟨g,hg⟩
  have hgk : g ^ (2 ^ k) = 1 := congrArg Subtype.val hk
  have rq : ∃ m : ℕ,1 ≤ m ∧ g ^ (2 ^ m) = 1 ∧ g ^ (2 ^ (m - 1)) ≠ 1 := by
    have zy : k ≠ 0 := by rintro rfl;simp at hgk;exact hg1 hgk
    have hex : ∃ m : ℕ,m ≤ k ∧ 1 ≤ m ∧ g ^ (2 ^ m) = 1 := ⟨k,le_rfl,Nat.pos_of_ne_zero zy,hgk⟩
    classical
    let m := Nat.find hex
    have hm := Nat.find_spec hex
    refine ⟨m,hm.2.1,hm.2.2,?_⟩
    intro hprev
    rcases Nat.eq_or_lt_of_le hm.2.1 with h1 | hgt
    · dsimp only [m] at hprev
      rw [← h1,Nat.sub_self,pow_zero,pow_one] at hprev;exact hg1 hprev
    · have hm1 : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) (by omega)
      have hmin := Nat.find_min hex hm1
      exact hmin ⟨le_trans (Nat.sub_le _ _) hm.1,by omega,hprev⟩
  obtain ⟨m,hm1,xm,hm_prev⟩ := rq
  let h : GL4 := g ^ (2 ^ (m - 1))
  have zz : h ∈ Op GL4 2 := (Op GL4 2).pow_mem hg _
  have z3 : h * h = 1 := by
    rw [← sq,← pow_mul,← pow_succ,show m - 1 + 1 = m from Nat.sub_add_cancel hm1]
    exact xm
  let A : M4 := h.val + 1
  have hAA : A * A = 0 := by
    simp only [A,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
    have hh1 : h.val * h.val = 1 := by rw [← Units.val_mul,z3,Units.val_one]
    rw [hh1,add_assoc 1 h.val,← add_assoc h.val h.val 1,k0,zero_add,
      k0]
  have hv0 : ∃ v0 : V4,A *ᵥ v0 ≠ 0 := by
    by_contra qbg
    push Not at qbg
    apply hm_prev
    apply Units.ext
    rw [Units.val_one]
    apply Matrix.ext_of_mulVec_single
    intro j
    have hj := qbg (Pi.single j 1)
    simp only [A,Matrix.add_mulVec,Matrix.one_mulVec] at hj
    have hsub : ∀ x y : V4,x + y = 0 → x = y := fun x y e => by
      have := congrArg (· + y) e
      rwa [add_assoc,k3,add_zero,zero_add] at this
    rw [Matrix.one_mulVec]
    exact hsub _ _ hj
  obtain ⟨v0,hv0_ne⟩ := hv0
  let w0 : V4 := A *ᵥ v0
  have z4 : A *ᵥ w0 = 0 := by
    dsimp only [w0];rw [Matrix.mulVec_mulVec,hAA,Matrix.zero_mulVec]
  by_cases qes : ∃ v1 : V4,A *ᵥ v1 ≠ 0 ∧ A *ᵥ v1 ≠ w0
  · obtain ⟨v1,hv1_ne,hv1_w0⟩ := qes
    let w1 : V4 := A *ᵥ v1
    have z5 : A *ᵥ w1 = 0 := by
      dsimp only [w1];rw [Matrix.mulVec_mulVec,hAA,Matrix.zero_mulVec]
    have hind : ∀ a b c d : ZMod 2,a • w0 + b • v0 + c • w1 + d • v1 = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
      intro a b c d habcd
      have hA_app := congrArg (fun v => A *ᵥ v) habcd
      simp only [Matrix.mulVec_add,Matrix.mulVec_smul,z4,z5,smul_zero,zero_add,
        add_zero,Matrix.mulVec_zero] at hA_app
      have hbd : b = 0 ∧ d = 0 := by
        rcases db b with hb0 | hb1 <;> rcases db d with hd0 | hd1
        · exact ⟨hb0,hd0⟩
        · exfalso;simp [hb0,hd1] at hA_app;exact hv1_ne hA_app
        · exfalso;simp [hb1,hd0] at hA_app;exact hv0_ne hA_app
        · exfalso;simp [hb1,hd1] at hA_app
          have hsub : ∀ x y : V4,x + y = 0 → x = y := fun x y e => by
            have := congrArg (· + y) e
            rwa [add_assoc,k3,add_zero,zero_add] at this
          exact hv1_w0 (hsub w0 w1 hA_app).symm
      rw [hbd.1,hbd.2,zero_smul,zero_smul,add_zero,add_zero] at habcd
      have hac : a = 0 ∧ c = 0 := by
        rcases db a with ha0 | ha1 <;> rcases db c with hc0 | hc1
        · exact ⟨ha0,hc0⟩
        · exfalso;simp [ha0,hc1] at habcd;exact hv1_ne habcd
        · exfalso;simp [ha1,hc0] at habcd;exact hv0_ne habcd
        · exfalso;simp [ha1,hc1] at habcd
          have hsub : ∀ x y : V4,x + y = 0 → x = y := fun x y e => by
            have := congrArg (· + y) e
            rwa [add_assoc,k3,add_zero,zero_add] at this
          exact hv1_w0 (hsub w0 w1 habcd).symm
      exact ⟨hac.1,hbd.1,hac.2,hbd.2⟩
    let P : GL4 := k5 w0 v0 w1 v1 hind
    let D_mat : M4 := !![1,1,0,0;0,1,0,0;0,0,1,1;0,0,0,1]
    have z6 : D_mat * D_mat = 1 := by decide
    let D : GL4 := ⟨D_mat,D_mat,z6,z6⟩
    have z7 : P⁻¹ * h * P = D := by
      refine k7 fun j => ?_
      have hPj : ∀ j' : Fin 4,P.val *ᵥ Pi.single j' (1 : ZMod 2) = ![w0,v0,w1,v1] j' := fun j' => by
        ext i;simp [P,k6,Matrix.mulVec_single]
      have z8 : ∀ v : V4,h.val *ᵥ v = A *ᵥ v + v := fun v => by
        simp only [A,Matrix.add_mulVec,Matrix.one_mulVec,add_assoc,k3,add_zero]
      have hP0 : P.val *ᵥ Pi.single (0 : Fin 4) 1 = w0 := by simpa using hPj 0
      have hP1 : P.val *ᵥ Pi.single (1 : Fin 4) 1 = v0 := by simpa using hPj 1
      have hP2 : P.val *ᵥ Pi.single (2 : Fin 4) 1 = w1 := by simpa using hPj 2
      have hP3 : P.val *ᵥ Pi.single (3 : Fin 4) 1 = v1 := by simpa using hPj 3
      fin_cases j <;> dsimp only
      · have hD0 : D.val *ᵥ Pi.single (0 : Fin 4) (1 : ZMod 2) = Pi.single 0 1 := by
          change D_mat *ᵥ Pi.single 0 1 = Pi.single 0 1;decide
        change h.val *ᵥ (P.val *ᵥ Pi.single 0 1) = P.val *ᵥ (D.val *ᵥ Pi.single 0 1)
        rw [hD0,hP0,z8 w0,z4,zero_add]
      · have hD1 : D.val *ᵥ Pi.single (1 : Fin 4) (1 : ZMod 2) = Pi.single 0 1 + Pi.single 1 1 := by
          change D_mat *ᵥ Pi.single 1 1 = Pi.single 0 1 + Pi.single 1 1;decide
        change h.val *ᵥ (P.val *ᵥ Pi.single 1 1) = P.val *ᵥ (D.val *ᵥ Pi.single 1 1)
        rw [hD1,Matrix.mulVec_add,hP0,hP1,z8 v0]
      · have hD2 : D.val *ᵥ Pi.single (2 : Fin 4) (1 : ZMod 2) = Pi.single 2 1 := by
          change D_mat *ᵥ Pi.single 2 1 = Pi.single 2 1;decide
        change h.val *ᵥ (P.val *ᵥ Pi.single 2 1) = P.val *ᵥ (D.val *ᵥ Pi.single 2 1)
        rw [hD2,hP2,z8 w1,z5,zero_add]
      · have hD3 : D.val *ᵥ Pi.single (3 : Fin 4) (1 : ZMod 2) = Pi.single 2 1 + Pi.single 3 1 := by
          change D_mat *ᵥ Pi.single 3 1 = Pi.single 2 1 + Pi.single 3 1;decide
        change h.val *ᵥ (P.val *ᵥ Pi.single 3 1) = P.val *ᵥ (D.val *ᵥ Pi.single 3 1)
        rw [hD3,Matrix.mulVec_add,hP2,hP3,z8 v1]
    have z9 : D ∈ Op GL4 2 := by
      rw [← z7]
      exact (a8 2).conj_mem _ zz P⁻¹
    let qaa : M4 := !![0,1,0,0;1,0,0,0;0,0,0,1;0,0,1,0]
    have qab : qaa * qaa = 1 := by decide
    let qac : GL4 := ⟨qaa,qaa,qab,qab⟩
    let D' : GL4 := qac * D * qac⁻¹
    have hD'_mem : D' ∈ Op GL4 2 := (a8 2).conj_mem _ z9 qac
    have hDD'_mem : D * D' ∈ Op GL4 2 := (Op GL4 2).mul_mem z9 hD'_mem
    have hDD'_val : (D * D').val = D_mat * (qaa * D_mat * qaa) := rfl
    have hDD'_cubed : (D * D') ^ 3 = 1 := by
      apply Units.ext;change (D * D').val ^ 3 = 1;rw [hDD'_val];decide
    have hDD'_ne1 : D * D' ≠ 1 := by
      intro h1;have hc := congrArg Units.val h1;rw [hDD'_val,Units.val_one] at hc
      revert hc;decide
    exact hDD'_ne1 (fl (a9 2) hDD'_mem hDD'_cubed)
  · push Not at qes
    let K_ker : AddSubgroup V4 :=
      { carrier := { v : V4 | A *ᵥ v = 0 }
        zero_mem' := Matrix.mulVec_zero A
        add_mem' := fun hx hy => by
          change A *ᵥ (_ + _) = 0
          rw [Matrix.mulVec_add,show A *ᵥ _ = 0 from hx,show A *ᵥ _ = 0 from hy,add_zero]
        neg_mem' := fun {x} hx => by
          change A *ᵥ (-x) = 0
          have qad : -x = x := by ext i;exact b5 (x i)
          rw [qad];exact hx }
    have qae : ∀ v : V4,v ∈ K_ker ∨ v + v0 ∈ K_ker := by
      intro v
      by_cases hv : A *ᵥ v = 0
      · left;exact hv
      · right
        have hvw := qes v hv
        show A *ᵥ (v + v0) = 0
        rw [Matrix.mulVec_add,hvw];exact k3 w0
    have hK_card : Nat.card K_ker ≥ 8 := by
      have hcard_V4 : Nat.card V4 = 16 := by simp [Nat.card_eq_fintype_card]
      have h16 : Nat.card V4 ≤ 2 * Nat.card K_ker := by
        let g : K_ker × Bool → V4 := fun ⟨y,b⟩ => if b then y.1 else y.1 + v0
        have qaf : Function.Surjective g := by
          intro v
          rcases qae v with hv | hv
          · exact ⟨(⟨v,hv⟩,true),rfl⟩
          · refine ⟨(⟨v + v0,hv⟩,false),?_⟩
            dsimp only [g];simp [add_assoc,k3]
        have hle := Nat.card_le_card_of_surjective g qaf
        rw [Nat.card_prod,show Nat.card Bool = 2 from by simp [Nat.card_eq_fintype_card],
          mul_comm] at hle
        exact hle
      omega
    have qag : ∃ e2 ∈ K_ker,e2 ≠ 0 ∧ e2 ≠ w0 := by
      by_contra hnone
      push Not at hnone
      have hsub : (K_ker : Set V4) ⊆ ({0,w0} : Set V4) := by
        intro v hv
        by_cases h0 : v = 0
        · left;exact h0
        · right;exact hnone v hv h0
      have hle : Nat.card K_ker ≤ Nat.card ({0,w0} : Finset V4) := by
        classical
        have hsub' : ∀ x : K_ker,x.1 ∈ ({0,w0} : Finset V4) := fun x => by
          rcases hsub x.2 with h0 | hw
          · simp [h0]
          · simp [show x.1 = w0 from hw]
        exact Nat.card_le_card_of_injective (fun x : K_ker => (⟨x.1,hsub' x⟩ : ({0,w0} : Finset V4)))
          (fun a b h => Subtype.ext (congrArg (Subtype.val : ({0,w0} : Finset V4) → V4) h))
      have h2 : Nat.card ({0,w0} : Finset V4) ≤ 2 := by
        classical
        rw [Nat.card_eq_fintype_card,Fintype.card_coe]
        exact Finset.card_le_two
      omega
    obtain ⟨e2,he2_mem,he2_0,he2_w0⟩ := qag
    have qah : ∃ e3 ∈ K_ker,e3 ∉ ({0,w0,e2,w0 + e2} : Finset V4) := by
      by_contra hnone
      push Not at hnone
      have hle : Nat.card K_ker ≤ Nat.card ({0,w0,e2,w0 + e2} : Finset V4) := by
        classical
        exact Nat.card_le_card_of_injective (fun x : K_ker => (⟨x.1,hnone x.1 x.2⟩ : _))
          (fun a b h => Subtype.ext (congrArg (Subtype.val : ({0,w0,e2,w0 + e2} : Finset V4) → V4) h))
      have h4 : Nat.card ({0,w0,e2,w0 + e2} : Finset V4) ≤ 4 := by
        classical
        rw [Nat.card_eq_fintype_card,Fintype.card_coe]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ Finset.card_le_two)))
      omega
    obtain ⟨e3,he3_mem,he3_not⟩ := qah
    have hind : ∀ a b c d : ZMod 2,a • w0 + b • v0 + c • e2 + d • e3 = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
      intro a b c d habcd
      have hA_app := congrArg (fun v => A *ᵥ v) habcd
      have qai : A *ᵥ e2 = 0 := he2_mem
      have qaj : A *ᵥ e3 = 0 := he3_mem
      simp only [Matrix.mulVec_add,Matrix.mulVec_smul,z4,qai,qaj,
        smul_zero,zero_add,add_zero,Matrix.mulVec_zero] at hA_app
      have hb0 : b = 0 := by
        rcases db b with hb0 | hb1
        · exact hb0
        · exfalso;simp [hb1] at hA_app;exact hv0_ne hA_app
      rw [hb0,zero_smul,add_zero] at habcd
      have hacd : a = 0 ∧ c = 0 ∧ d = 0 := by
        have hsub : ∀ x y : V4,x + y = 0 → x = y := fun x y e => by
          have := congrArg (· + y) e
          rwa [add_assoc,k3,add_zero,zero_add] at this
        rcases db a with ha0 | ha1 <;> rcases db c with hc0 | hc1 <;>
          rcases db d with hd0 | hd1
        · exact ⟨ha0,hc0,hd0⟩
        · exfalso;simp [ha0,hc0,hd1] at habcd;exact he3_not (by simp [habcd])
        · exfalso;simp [ha0,hc1,hd0] at habcd;exact he2_0 habcd
        · exfalso;simp [ha0,hc1,hd1] at habcd
          exact he3_not (by simp [hsub e2 e3 habcd])
        · exfalso;simp [ha1,hc0,hd0] at habcd;exact hv0_ne habcd
        · exfalso;simp [ha1,hc0,hd1] at habcd
          exact he3_not (by simp [hsub w0 e3 habcd])
        · exfalso;simp [ha1,hc1,hd0] at habcd
          exact he2_w0 (hsub w0 e2 habcd).symm
        · exfalso;simp [ha1,hc1,hd1] at habcd
          have h1 : (w0 + e2) + e3 = 0 := habcd
          exact he3_not (by simp [hsub (w0 + e2) e3 h1])
      exact ⟨hacd.1,hb0,hacd.2.1,hacd.2.2⟩
    let P : GL4 := k5 w0 v0 e2 e3 hind
    have z7 : P⁻¹ * h * P = T01_GL4 := by
      refine k7 fun j => ?_
      have hPj : ∀ j' : Fin 4,P.val *ᵥ Pi.single j' (1 : ZMod 2) = ![w0,v0,e2,e3] j' := fun j' => by
        ext i;simp [P,k6,Matrix.mulVec_single]
      have z8 : ∀ v : V4,h.val *ᵥ v = A *ᵥ v + v := fun v => by
        simp only [A,Matrix.add_mulVec,Matrix.one_mulVec,add_assoc,k3,add_zero]
      have qai : A *ᵥ e2 = 0 := he2_mem
      have qaj : A *ᵥ e3 = 0 := he3_mem
      have hP0 : P.val *ᵥ Pi.single (0 : Fin 4) 1 = w0 := by simpa using hPj 0
      have hP1 : P.val *ᵥ Pi.single (1 : Fin 4) 1 = v0 := by simpa using hPj 1
      have hP2 : P.val *ᵥ Pi.single (2 : Fin 4) 1 = e2 := by simpa using hPj 2
      have hP3 : P.val *ᵥ Pi.single (3 : Fin 4) 1 = e3 := by simpa using hPj 3
      fin_cases j <;> dsimp only
      · have hT0 : T01_GL4.val *ᵥ Pi.single (0 : Fin 4) (1 : ZMod 2) = Pi.single 0 1 := by
          rw [T01_GL4,k9];decide
        change h.val *ᵥ (P.val *ᵥ Pi.single 0 1) = P.val *ᵥ (T01_GL4.val *ᵥ Pi.single 0 1)
        rw [hT0,hP0,z8 w0,z4,zero_add]
      · have hT1 : T01_GL4.val *ᵥ Pi.single (1 : Fin 4) (1 : ZMod 2) =
            Pi.single 0 1 + Pi.single 1 1 := by
          rw [T01_GL4,k9];decide
        change h.val *ᵥ (P.val *ᵥ Pi.single 1 1) = P.val *ᵥ (T01_GL4.val *ᵥ Pi.single 1 1)
        rw [hT1,Matrix.mulVec_add,hP0,hP1,z8 v0]
      · have hT2 : T01_GL4.val *ᵥ Pi.single (2 : Fin 4) (1 : ZMod 2) = Pi.single 2 1 := by
          rw [T01_GL4,k9];decide
        change h.val *ᵥ (P.val *ᵥ Pi.single 2 1) = P.val *ᵥ (T01_GL4.val *ᵥ Pi.single 2 1)
        rw [hT2,hP2,z8 e2,qai,zero_add]
      · have hT3 : T01_GL4.val *ᵥ Pi.single (3 : Fin 4) (1 : ZMod 2) = Pi.single 3 1 := by
          rw [T01_GL4,k9];decide
        change h.val *ᵥ (P.val *ᵥ Pi.single 3 1) = P.val *ᵥ (T01_GL4.val *ᵥ Pi.single 3 1)
        rw [hT3,hP3,z8 e3,qaj,zero_add]
    have qak : T01_GL4 ∈ Op GL4 2 := by
      rw [← z7]
      exact (a8 2).conj_mem _ zz P⁻¹
    let qal : M4 := !![0,1,0,0;1,0,0,0;0,0,1,0;0,0,0,1]
    have qam : qal * qal = 1 := by decide
    let S01 : GL4 := ⟨qal,qal,qam,qam⟩
    let qan : GL4 := S01 * T01_GL4 * S01⁻¹
    have qao : qan ∈ Op GL4 2 := (a8 2).conj_mem _ qak S01
    have qap : T01_GL4 * qan ∈ Op GL4 2 := (Op GL4 2).mul_mem qak qao
    have qaq : (T01_GL4 * qan).val =
        (1 + Matrix.single 0 1 1) * (qal * (1 + Matrix.single 0 1 1) * qal) := rfl
    have qar : (T01_GL4 * qan) ^ 3 = 1 := by
      apply Units.ext;change (T01_GL4 * qan).val ^ 3 = 1;rw [qaq];decide
    have qas : T01_GL4 * qan ≠ 1 := by
      intro h1;have hc := congrArg Units.val h1;rw [qaq,Units.val_one] at hc;revert hc;decide
    exact qas (fl (a9 2) qap qar)
private lemma ml : Op K8 2 = { k : K8 | k.lin = 1 } := by
  let V_sub : Subgroup K8 :=
    { carrier := { k : K8 | k.lin = 1 }
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by
        have haL : a.lin = 1 := ha
        have hbL : b.lin = 1 := hb
        change (a * b).lin = 1
        simp [lg,haL,hbL]
      inv_mem' := fun {a} ha => by
        have haL : a.lin = 1 := ha
        change a⁻¹.lin = 1
        simp [li,haL] }
  have qat : V_sub.Normal := by
    constructor;intro n hn g
    have hnL : n.lin = 1 := hn
    change (g * n * g⁻¹).lin = 1
    simp [lg,li,hnL]
  have qau : IsPGroup 2 V_sub := by
    intro ⟨x,hx⟩
    have hxL : x.lin = 1 := hx
    have hx2 : (x * x).vecs = 0 ∧ (x * x).lin = 1 := by
      refine ⟨?_,?_⟩
      · funext i
        rw [lg];dsimp only
        rw [hxL,Units.val_one,Matrix.one_mulVec,k3];rfl
      · rw [lg];dsimp only;rw [hxL,mul_one]
    have hx4' : (x * x) * (x * x) = 1 := by
      apply K8.ext
      · funext i
        rw [lg];dsimp only
        rw [hx2.1,hx2.2,Units.val_one,Matrix.one_mulVec,k3];rfl
      · rw [lg];dsimp only
        rw [hx2.2,Units.val_one,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one,
          k0];rfl
      · rw [lg];dsimp only;rw [hx2.2,mul_one];rfl
    have hx4 : x ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl,pow_add,sq,hx4']
    exact ⟨2,Subtype.ext hx4⟩
  apply le_antisymm
  · intro k hk
    let proj : K8 →* GL4 :=
      { toFun := K8.lin
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hsurj : Function.Surjective proj := fun L => ⟨⟨0,0,L⟩,rfl⟩
    have hmap : Subgroup.map proj (Op K8 2) ≤ Op GL4 2 := by
      apply ba 2
      · exact Subgroup.Normal.map (a8 2) proj hsurj
      · exact (a9 2).map proj
    have qav : k.lin ∈ Op GL4 2 := hmap ⟨k,hk,rfl⟩
    rw [mj,Subgroup.mem_bot] at qav
    exact qav
  · exact ba 2 qat qau
private def E00 : M4 := Matrix.single 0 0 1
private lemma mm {n : ℕ} (u v : Fin n → ZMod 2) :
  u = v ↔ u + v = 0 := by
 constructor
 ·
  intro h;subst h;ext i;exact b4 (u i)
 ·
  intro h;ext i
  have hi := congrArg (· + v i) (congrFun h i)
  rwa [Pi.add_apply,Pi.zero_apply,zero_add,add_assoc,b4,add_zero] at hi
private lemma mn {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 :=
 (mm v v).mp rfl
private lemma mo {n : ℕ} (v : Fin n → ZMod 2) : -v = v := by
 ext i;exact b5 (v i)
private lemma mq {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin n) (i : Fin m) :
  (M *ᵥ Pi.single j (1 : ZMod 2)) i = M i j := by
 simp [Matrix.mulVec,dotProduct,Pi.single_apply]
private lemma mr (P : GL4) (M : M4) :
  Matrix.trace (P⁻¹.val * M * P.val) = Matrix.trace M := by
 rw [Matrix.mul_assoc P⁻¹.val M P.val,Matrix.trace_mul_comm,Matrix.mul_assoc M,
  ← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one]
private lemma mr' (P : GL4) (M : M4) :
  Matrix.trace (P.val * M * P⁻¹.val) = Matrix.trace M := by
 rw [Matrix.mul_assoc P.val M P⁻¹.val,Matrix.trace_mul_comm,Matrix.mul_assoc M,
  ← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.mul_one]
private def ms {n : ℕ} (c0 : Fin n → ZMod 2) : Finset (Fin n → ZMod 2) :=
 Finset.univ.image (fun a : ZMod 2 => a • c0)
private def mt {n : ℕ} (c0 c1 : Fin n → ZMod 2) : Finset (Fin n → ZMod 2) :=
 Finset.univ.image (fun t : ZMod 2 × ZMod 2 => t.1 • c0 + t.2 • c1)
private def mu {n : ℕ} (c0 c1 c2 : Fin n → ZMod 2) : Finset (Fin n → ZMod 2) :=
 Finset.univ.image (fun t : ZMod 2 × ZMod 2 × ZMod 2 => t.1 • c0 + t.2.1 • c1 + t.2.2 • c2)
private lemma mv {n : ℕ} (c0 : Fin n → ZMod 2) (hc0 : c0 ≠ 0) :
    (ms c0).card = 2 := by
  have hinj : Function.Injective (fun a : ZMod 2 => a • c0) := by
    intro a b hab
    rw [mm] at hab
    have h1 : (a + b) • c0 = 0 := by
      calc (a + b) • c0 = a • c0 + b • c0 := add_smul a b c0
        _ = 0 := hab
    rcases db (a + b) with h0 | h1'
    · by_contra hne
      rcases db a with rfl | rfl <;> rcases db b with rfl | rfl <;>
        first | exact hne rfl | exact absurd h0 (by decide)
    · exfalso;rw [h1',one_smul] at h1;exact hc0 h1
  rw [ms,Finset.card_image_of_injective _ hinj,Finset.card_univ,ZMod.card]
private lemma mw {n : ℕ} (c0 c1 : Fin n → ZMod 2)
    (hind : ∀ a b : ZMod 2,a • c0 + b • c1 = 0 → a = 0 ∧ b = 0) :
    (mt c0 c1).card = 4 := by
  have hinj : Function.Injective (fun t : ZMod 2 × ZMod 2 => t.1 • c0 + t.2 • c1) := by
    intro ⟨a1,b1⟩ ⟨a2,b2⟩ hab
    rw [mm] at hab
    have h0 : (a1 + a2) • c0 + (b1 + b2) • c1 = 0 := by
      calc (a1 + a2) • c0 + (b1 + b2) • c1
          = (a1 • c0 + b1 • c1) + (a2 • c0 + b2 • c1) := by
            rw [add_smul,add_smul];abel
        _ = 0 := hab
    obtain ⟨ha,hb⟩ := hind (a1 + a2) (b1 + b2) h0
    have hsub : ∀ x y : ZMod 2,x + y = 0 → x = y := fun x y h => by revert x y h;decide
    exact Prod.ext (hsub _ _ ha) (hsub _ _ hb)
  rw [mt,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_prod,ZMod.card]
private lemma mx {n : ℕ} (c0 c1 c2 : Fin n → ZMod 2)
    (hind : ∀ a b c : ZMod 2,a • c0 + b • c1 + c • c2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    (mu c0 c1 c2).card = 8 := by
  have hinj : Function.Injective
      (fun t : ZMod 2 × ZMod 2 × ZMod 2 => t.1 • c0 + t.2.1 • c1 + t.2.2 • c2) := by
    intro ⟨a1,b1,c1'⟩ ⟨a2,b2,c2'⟩ hab
    rw [mm] at hab
    have h0 : (a1 + a2) • c0 + (b1 + b2) • c1 + (c1' + c2') • c2 = 0 := by
      calc (a1 + a2) • c0 + (b1 + b2) • c1 + (c1' + c2') • c2
          = (a1 • c0 + b1 • c1 + c1' • c2) + (a2 • c0 + b2 • c1 + c2' • c2) := by
            rw [add_smul,add_smul,add_smul];abel
        _ = 0 := hab
    obtain ⟨ha,hb,hc⟩ := hind (a1 + a2) (b1 + b2) (c1' + c2') h0
    have hsub : ∀ x y : ZMod 2,x + y = 0 → x = y := fun x y h => by revert x y h;decide
    exact Prod.ext (hsub _ _ ha) (Prod.ext (hsub _ _ hb) (hsub _ _ hc))
  rw [mu,Finset.card_image_of_injective _ hinj,Finset.card_univ,
    Fintype.card_prod,Fintype.card_prod,ZMod.card]
private lemma my {n : ℕ} {c0 c1 : Fin n → ZMod 2} (hc0 : c0 ≠ 0)
  (hc1 : c1 ∉ ms c0) :
  ∀ a b : ZMod 2,a • c0 + b • c1 = 0 → a = 0 ∧ b = 0 := by
 intro a b hab
 rcases db b with rfl | rfl
 ·
  simp only [zero_smul,add_zero] at hab
  rcases db a with rfl | rfl
  ·
   exact ⟨rfl,rfl⟩
  ·
   simp only [one_smul] at hab;exact absurd hab hc0
 ·
  exfalso
  rw [one_smul,← mm] at hab
  exact hc1 (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,hab⟩)
private lemma mz {n : ℕ} {c0 c1 c2 : Fin n → ZMod 2}
  (hind2 : ∀ a b : ZMod 2,a • c0 + b • c1 = 0 → a = 0 ∧ b = 0)
  (hc2 : c2 ∉ mt c0 c1) :
  ∀ a b c : ZMod 2,a • c0 + b • c1 + c • c2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
 intro a b c habc
 rcases db c with rfl | rfl
 ·
  simp only [zero_smul,add_zero] at habc
  obtain ⟨ha,hb⟩ := hind2 a b habc
  exact ⟨ha,hb,rfl⟩
 ·
  exfalso
  rw [one_smul,← mm] at habc
  exact hc2 (Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,habc⟩)
private lemma m3 {n : ℕ} {c0 c1 c2 c3 : Fin n → ZMod 2}
  (hind3 : ∀ a b c : ZMod 2,a • c0 + b • c1 + c • c2 = 0 → a = 0 ∧ b = 0 ∧ c = 0)
  (hc3 : c3 ∉ mu c0 c1 c2) :
  ∀ a b c d : ZMod 2,a • c0 + b • c1 + c • c2 + d • c3 = 0 →
   a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
 intro a b c d habcd
 rcases db d with rfl | rfl
 ·
  simp only [zero_smul,add_zero] at habcd
  obtain ⟨ha,hb,hc⟩ := hind3 a b c habcd
  exact ⟨ha,hb,hc,rfl⟩
 ·
  exfalso
  rw [one_smul,← mm] at habcd
  exact hc3 (Finset.mem_image.mpr ⟨(a,b,c),Finset.mem_univ _,habcd⟩)
private lemma m4 (L : GL4) :
  ∀ a b c d : ZMod 2,
   a • (L.val *ᵥ Pi.single 0 1) + b • (L.val *ᵥ Pi.single 1 1) +
    c • (L.val *ᵥ Pi.single 2 1) + d • (L.val *ᵥ Pi.single 3 1) = 0 →
   a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
 intro a b c d habcd
 have h1 : L.val *ᵥ (a • Pi.single 0 (1 : ZMod 2) + b • Pi.single 1 1 +
   c • Pi.single 2 1 + d • Pi.single 3 1) = 0 := by
  simpa only [Matrix.mulVec_add,Matrix.mulVec_smul] using habcd
 have h2 := congrArg (L⁻¹.val *ᵥ ·) h1
 rw [Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,
  Matrix.one_mulVec,Matrix.mulVec_zero] at h2
 have ha : a = 0 := by
  have h := congrFun h2 0
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,Fin.reduceEq,
   ↓reduceIte,mul_one,mul_zero,add_zero,Pi.zero_apply] at h
  exact h
 have hb : b = 0 := by
  have h := congrFun h2 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,Fin.reduceEq,
   ↓reduceIte,mul_one,mul_zero,zero_add,add_zero,Pi.zero_apply] at h
  exact h
 have hc : c = 0 := by
  have h := congrFun h2 2
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,Fin.reduceEq,
   ↓reduceIte,mul_one,mul_zero,zero_add,add_zero,Pi.zero_apply] at h
  exact h
 have hd : d = 0 := by
  have h := congrFun h2 3
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,Fin.reduceEq,
   ↓reduceIte,mul_one,mul_zero,zero_add,Pi.zero_apply] at h
  exact h
 exact ⟨ha,hb,hc,hd⟩
private lemma m5 : Nat.card GL4 = 20160 := by
 let S := Σ (c0 : {x : V4 // x ≠ 0}),
  Σ (c1 : {x : V4 // x ∉ ms c0.1}),
  Σ (c2 : {x : V4 // x ∉ mt c0.1 c1.1}),
  {x : V4 // x ∉ mu c0.1 c1.1 c2.1}
 have qaw : ∀ {x y : S},x.1.1 = y.1.1 → x.2.1.1 = y.2.1.1 →
   x.2.2.1.1 = y.2.2.1.1 → x.2.2.2.1 = y.2.2.2.1 → x = y := by
  rintro ⟨⟨a1,_⟩,⟨b1,_⟩,⟨c1,_⟩,⟨d1,_⟩⟩ ⟨⟨a2,_⟩,⟨b2,_⟩,⟨c2,_⟩,⟨d2,_⟩⟩ rfl rfl rfl rfl
  rfl
 have qax : Fintype.card S = 20160 := by
  rw [Fintype.card_sigma]
  have hs1 : ∀ (c0 : {x : V4 // x ≠ 0}) (c1 : {x : V4 // x ∉ ms c0.1})
    (c2 : {x : V4 // x ∉ mt c0.1 c1.1}),
    Fintype.card {x : V4 // x ∉ mu c0.1 c1.1 c2.1} = 8 := fun c0 c1 c2 => by
   have hind2 := my c0.2 c1.2
   have hind3 := mz hind2 c2.2
   rw [Fintype.card_subtype_compl,show Fintype.card V4 = 16 from by simp,
    Fintype.card_coe,mx _ _ _ hind3]
  have hs2 : ∀ (c0 : {x : V4 // x ≠ 0}) (c1 : {x : V4 // x ∉ ms c0.1}),
    Fintype.card (Σ (c2 : {x : V4 // x ∉ mt c0.1 c1.1}),
     {x : V4 // x ∉ mu c0.1 c1.1 c2.1}) = 12 * 8 := fun c0 c1 => by
   rw [Fintype.card_sigma]
   simp_rw [hs1,Finset.sum_const,Finset.card_univ,smul_eq_mul]
   have hind2 := my c0.2 c1.2
   rw [Fintype.card_subtype_compl,show Fintype.card V4 = 16 from by simp,
    Fintype.card_coe,mw _ _ hind2]
  have hs3 : ∀ (c0 : {x : V4 // x ≠ 0}),
    Fintype.card (Σ (c1 : {x : V4 // x ∉ ms c0.1}),
     Σ (c2 : {x : V4 // x ∉ mt c0.1 c1.1}),
     {x : V4 // x ∉ mu c0.1 c1.1 c2.1}) = 14 * (12 * 8) := fun c0 => by
   rw [Fintype.card_sigma]
   simp_rw [hs2,Finset.sum_const,Finset.card_univ,smul_eq_mul]
   rw [Fintype.card_subtype_compl,show Fintype.card V4 = 16 from by simp,
    Fintype.card_coe,mv _ c0.2]
  simp_rw [hs3,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [Fintype.card_subtype_compl,show Fintype.card V4 = 16 from by simp,Fintype.card_unique]
 let f : GL4 → S := fun L =>
  have hind := m4 L
  have hc0 : L.val *ᵥ Pi.single 0 (1 : ZMod 2) ≠ 0 := fun h => by
   have := (hind 1 0 0 0 (by simpa using h)).1;exact absurd this (by decide)
  have hc1 : L.val *ᵥ Pi.single 1 (1 : ZMod 2) ∉ ms (L.val *ᵥ Pi.single 0 1) := by
   intro h;obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
   have h0 : a • (L.val *ᵥ Pi.single 0 1) + (1 : ZMod 2) • (L.val *ᵥ Pi.single 1 1) +
     (0 : ZMod 2) • (L.val *ᵥ Pi.single 2 1) + (0 : ZMod 2) • (L.val *ᵥ Pi.single 3 1) = 0 := by
    rw [ha,one_smul,zero_smul,zero_smul,add_zero,add_zero,mn]
   exact absurd (hind a 1 0 0 h0).2.1 (by decide)
  have hc2 : L.val *ᵥ Pi.single 2 (1 : ZMod 2) ∉
    mt (L.val *ᵥ Pi.single 0 1) (L.val *ᵥ Pi.single 1 1) := by
   intro h;obtain ⟨⟨a,b⟩,_,hab⟩ := Finset.mem_image.mp h
   have h0 : a • (L.val *ᵥ Pi.single 0 1) + b • (L.val *ᵥ Pi.single 1 1) +
     (1 : ZMod 2) • (L.val *ᵥ Pi.single 2 1) + (0 : ZMod 2) • (L.val *ᵥ Pi.single 3 1) = 0 := by
    rw [hab,one_smul,zero_smul,add_zero,mn]
   exact absurd (hind a b 1 0 h0).2.2.1 (by decide)
  have hc3 : L.val *ᵥ Pi.single 3 (1 : ZMod 2) ∉
    mu (L.val *ᵥ Pi.single 0 1) (L.val *ᵥ Pi.single 1 1) (L.val *ᵥ Pi.single 2 1) := by
   intro h;obtain ⟨⟨a,b,c⟩,_,habc⟩ := Finset.mem_image.mp h
   have h0 : a • (L.val *ᵥ Pi.single 0 1) + b • (L.val *ᵥ Pi.single 1 1) +
     c • (L.val *ᵥ Pi.single 2 1) + (1 : ZMod 2) • (L.val *ᵥ Pi.single 3 1) = 0 := by
    rw [habc,one_smul,mn]
   exact absurd (hind a b c 1 h0).2.2.2 (by decide)
  ⟨⟨_,hc0⟩,⟨_,hc1⟩,⟨_,hc2⟩,⟨_,hc3⟩⟩
 have ub : Function.Bijective f := by
  constructor
  ·
   intro L1 L2 hL
   have y5 : ∀ j : Fin 4,L1.val *ᵥ Pi.single j 1 = L2.val *ᵥ Pi.single j 1 := fun j => by
    fin_cases j
    ·
     exact congrArg (fun s : S => s.1.1) hL
    ·
     exact congrArg (fun s : S => s.2.1.1) hL
    ·
     exact congrArg (fun s : S => s.2.2.1.1) hL
    ·
     exact congrArg (fun s : S => s.2.2.2.1) hL
   exact Units.ext (Matrix.ext_of_mulVec_single y5)
  ·
   intro ⟨c0,c1,c2,c3⟩
   have hind := m3 (mz (my c0.2 c1.2) c2.2) c3.2
   let L := k5 c0.1 c1.1 c2.1 c3.1 hind
   refine ⟨L,?_⟩
   have y5 : ∀ j : Fin 4,L.val *ᵥ Pi.single j 1 = ![c0.1,c1.1,c2.1,c3.1] j := fun j => by
    ext i;rw [mq];simp [L,k6]
   exact qaw (y5 0) (y5 1) (y5 2) (y5 3)
 rw [Nat.card_congr (Equiv.ofBijective f ub),Nat.card_eq_fintype_card,qax]
private lemma m6 (L : GL4) :
  L.val * E00 = E00 * L.val ↔
   L.val 0 0 = 1 ∧ (∀ i : Fin 3,L.val i.succ 0 = 0 ∧ L.val 0 i.succ = 0) := by
 have hl : ∀ i j : Fin 4,(L.val * E00) i j = if j = 0 then L.val i 0 else 0 := fun i j => by
  rw [Matrix.mul_apply,Finset.sum_eq_single 0]
  ·
   simp [E00,Matrix.single_apply,eq_comm]
  ·
   intro k _ hk0;simp [E00,Matrix.single_apply,hk0.symm]
  ·
   intro h0;exact absurd (Finset.mem_univ (0 : Fin 4)) h0
 have hr : ∀ i j : Fin 4,(E00 * L.val) i j = if i = 0 then L.val 0 j else 0 := fun i j => by
  rw [Matrix.mul_apply,Finset.sum_eq_single 0]
  ·
   simp [E00,Matrix.single_apply,eq_comm]
  ·
   intro k _ hk0;simp [E00,Matrix.single_apply,hk0.symm]
  ·
   intro h0;exact absurd (Finset.mem_univ (0 : Fin 4)) h0
 constructor
 ·
  intro h
  have qay : ∀ j : Fin 3,L.val 0 j.succ = 0 := fun j => by
   have h0j := congrFun (congrFun h 0) j.succ
   rw [hl,hr] at h0j
   simp [Fin.succ_ne_zero] at h0j
   exact h0j.symm
  have y5 : ∀ i : Fin 3,L.val i.succ 0 = 0 := fun i => by
   have hi0 := congrFun (congrFun h i.succ) 0
   rw [hl,hr] at hi0
   simp [Fin.succ_ne_zero] at hi0
   exact hi0
  have h00 : L.val 0 0 = 1 := by
   rcases db (L.val 0 0) with h0 | h1
   ·
    exfalso
    have qaz : L.val *ᵥ Pi.single 0 (1 : ZMod 2) = 0 := by
     ext i
     rw [mq]
     rcases i.eq_zero_or_eq_succ with rfl | ⟨i',rfl⟩
     ·
      exact h0
     ·
      exact y5 i'
    exact absurd (m4 L 1 0 0 0 (by simpa using qaz)).1 (by decide)
   ·
    exact h1
  exact ⟨h00,fun i => ⟨y5 i,qay i⟩⟩
 ·
  rintro ⟨h00,hrc⟩
  ext i j
  rw [hl,hr]
  rcases i.eq_zero_or_eq_succ with rfl | ⟨i',rfl⟩ <;>
   rcases j.eq_zero_or_eq_succ with rfl | ⟨j',rfl⟩
  ·
   rfl
  ·
   simp [Fin.succ_ne_zero,(hrc j').2]
  ·
   simp [Fin.succ_ne_zero,(hrc i').1]
  ·
   simp [Fin.succ_ne_zero]
private lemma m7 :
  Nat.card { L : GL4 // L.val * E00 = E00 * L.val } = 168 := by
 let V3 := Fin 3 → ZMod 2
 let S3 := Σ (c0 : {x : V3 // x ≠ 0}),
  Σ (c1 : {x : V3 // x ∉ ms c0.1}),
  {x : V3 // x ∉ mt c0.1 c1.1}
 have qa0 : ∀ {x y : S3},x.1.1 = y.1.1 → x.2.1.1 = y.2.1.1 → x.2.2.1 = y.2.2.1 → x = y := by
  rintro ⟨⟨a1,_⟩,⟨b1,_⟩,⟨c1,_⟩⟩ ⟨⟨a2,_⟩,⟨b2,_⟩,⟨c2,_⟩⟩ rfl rfl rfl;rfl
 have qa1 : Fintype.card S3 = 168 := by
  have hV3 : Fintype.card V3 = 8 := by dsimp [V3];simp
  rw [Fintype.card_sigma]
  have hs1 : ∀ (c0 : {x : V3 // x ≠ 0}) (c1 : {x : V3 // x ∉ ms c0.1}),
    Fintype.card {x : V3 // x ∉ mt c0.1 c1.1} = 4 := fun c0 c1 => by
   have hind2 := my c0.2 c1.2
   rw [Fintype.card_subtype_compl,hV3,Fintype.card_coe,mw _ _ hind2]
  have hs2 : ∀ (c0 : {x : V3 // x ≠ 0}),
    Fintype.card (Σ (c1 : {x : V3 // x ∉ ms c0.1}),
     {x : V3 // x ∉ mt c0.1 c1.1}) = 6 * 4 := fun c0 => by
   rw [Fintype.card_sigma]
   simp_rw [hs1,Finset.sum_const,Finset.card_univ,smul_eq_mul]
   rw [Fintype.card_subtype_compl,hV3,Fintype.card_coe,mv _ c0.2]
  simp_rw [hs2,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rw [Fintype.card_subtype_compl,hV3,Fintype.card_unique]
 let qa2 : V4 → V3 := fun v i => v i.succ
 let qa3 : V3 → V4 := fun v => Fin.cases 0 v
 let f : { L : GL4 // L.val * E00 = E00 * L.val } → S3 := fun ⟨L,hL⟩ =>
  have hL' := (m6 L).mp hL
  have hind4 := m4 L
  have hind3 : ∀ a b c : ZMod 2,
    a • qa2 (L.val *ᵥ Pi.single 1 1) + b • qa2 (L.val *ᵥ Pi.single 2 1) +
     c • qa2 (L.val *ᵥ Pi.single 3 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 := fun a b c h => by
   have h0 : (0 : ZMod 2) • (L.val *ᵥ Pi.single 0 1) + a • (L.val *ᵥ Pi.single 1 1) +
     b • (L.val *ᵥ Pi.single 2 1) + c • (L.val *ᵥ Pi.single 3 1) = 0 := by
    ext i
    rcases i.eq_zero_or_eq_succ with rfl | ⟨i',rfl⟩
    ·
     simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mq,Pi.zero_apply]
     have h01 : L.val 0 1 = 0 := (hL'.2 0).2
     have h02 : L.val 0 2 = 0 := (hL'.2 1).2
     have h03 : L.val 0 3 = 0 := (hL'.2 2).2
     rw [h01,h02,h03];ring
    ·
     have hi := congrFun h i'
     dsimp only [qa2] at hi
     simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mq,Pi.zero_apply] at hi ⊢
     rw [zero_mul,zero_add];exact hi
   have h4 := hind4 0 a b c h0
   exact ⟨h4.2.1,h4.2.2.1,h4.2.2.2⟩
  have hc0 : qa2 (L.val *ᵥ Pi.single 1 1) ≠ 0 := fun h => by
   exact absurd (hind3 1 0 0 (by simpa using h)).1 (by decide)
  have hc1 : qa2 (L.val *ᵥ Pi.single 2 1) ∉ ms (qa2 (L.val *ᵥ Pi.single 1 1)) := by
   intro h;obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
   have h0 : a • qa2 (L.val *ᵥ Pi.single 1 1) + (1 : ZMod 2) • qa2 (L.val *ᵥ Pi.single 2 1) +
     (0 : ZMod 2) • qa2 (L.val *ᵥ Pi.single 3 1) = 0 := by
    rw [ha,one_smul,zero_smul,add_zero,mn]
   exact absurd (hind3 a 1 0 h0).2.1 (by decide)
  have hc2 : qa2 (L.val *ᵥ Pi.single 3 1) ∉
    mt (qa2 (L.val *ᵥ Pi.single 1 1)) (qa2 (L.val *ᵥ Pi.single 2 1)) := by
   intro h;obtain ⟨⟨a,b⟩,_,hab⟩ := Finset.mem_image.mp h
   have h0 : a • qa2 (L.val *ᵥ Pi.single 1 1) + b • qa2 (L.val *ᵥ Pi.single 2 1) +
     (1 : ZMod 2) • qa2 (L.val *ᵥ Pi.single 3 1) = 0 := by
    rw [hab,one_smul,mn]
   exact absurd (hind3 a b 1 h0).2.2 (by decide)
  ⟨⟨_,hc0⟩,⟨_,hc1⟩,⟨_,hc2⟩⟩
 have ub : Function.Bijective f := by
  constructor
  ·
   intro ⟨L1,hL1⟩ ⟨L2,hL2⟩ hL
   have h1 := (m6 L1).mp hL1
   have h2 := (m6 L2).mp hL2
   have hc0' : L1.val *ᵥ Pi.single 0 1 = L2.val *ᵥ Pi.single 0 1 := by
    ext i;rw [mq,mq]
    rcases i.eq_zero_or_eq_succ with rfl | ⟨i',rfl⟩
    ·
     rw [h1.1,h2.1]
    ·
     rw [(h1.2 i').1,(h2.2 i').1]
   have qa4 : ∀ j : Fin 3,L1.val *ᵥ Pi.single j.succ 1 = L2.val *ᵥ Pi.single j.succ 1 := by
    intro j
    have hd : qa2 (L1.val *ᵥ Pi.single j.succ 1) = qa2 (L2.val *ᵥ Pi.single j.succ 1) := by
     fin_cases j
     ·
      exact congrArg (fun s : S3 => s.1.1) hL
     ·
      exact congrArg (fun s : S3 => s.2.1.1) hL
     ·
      exact congrArg (fun s : S3 => s.2.2.1) hL
    ext i;rw [mq,mq]
    rcases i.eq_zero_or_eq_succ with rfl | ⟨i',rfl⟩
    ·
     rw [(h1.2 j).2,(h2.2 j).2]
    ·
     have hi := congrFun hd i'
     simpa [qa2,mq] using hi
   have y5 : ∀ j : Fin 4,L1.val *ᵥ Pi.single j 1 = L2.val *ᵥ Pi.single j 1 := fun j => by
    rcases j.eq_zero_or_eq_succ with rfl | ⟨j',rfl⟩
    ·
     exact hc0'
    ·
     exact qa4 j'
   exact Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single y5))
  ·
   intro ⟨c0,c1,c2⟩
   have hind3 := mz (my c0.2 c1.2) c2.2
   have hind4 : ∀ a b c d : ZMod 2,a • Pi.single (0 : Fin 4) (1 : ZMod 2) +
     b • qa3 c0.1 + c • qa3 c1.1 + d • qa3 c2.1 = 0 →
     a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := fun a b c d h => by
    have ha : a = 0 := by
     have h0 := congrFun h 0
     simpa [qa3,Pi.single_apply] using h0
    have qa5 : b • c0.1 + c • c1.1 + d • c2.1 = 0 := by
     ext i
     have hi := congrFun h i.succ
     simp only [qa3,ha,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,
      Fin.succ_ne_zero,↓reduceIte,mul_zero,zero_add,Fin.cases_succ,Pi.zero_apply] at hi ⊢
     exact hi
    obtain ⟨hb,hc,hd⟩ := hind3 b c d qa5
    exact ⟨ha,hb,hc,hd⟩
   let L := k5 (Pi.single 0 1) (qa3 c0.1) (qa3 c1.1) (qa3 c2.1) hind4
   have hL : L.val * E00 = E00 * L.val := by
    rw [m6]
    refine ⟨by simp [L,k6],fun i => ?_⟩
    constructor <;> simp [L,k6,qa3,Pi.single_apply,Fin.succ_ne_zero]
    fin_cases i <;> rfl
   refine ⟨⟨L,hL⟩,?_⟩
   have qa6 : ∀ j : Fin 3,qa2 (L.val *ᵥ Pi.single j.succ 1) = ![c0.1,c1.1,c2.1] j := by
    intro j;ext i
    dsimp only [qa2];rw [mq]
    simp only [L,k6,Matrix.of_apply,Fin.cases_succ,qa3]
    fin_cases j <;> rfl
   exact qa0 (qa6 0) (qa6 1) (qa6 2)
 rw [Nat.card_congr (Equiv.ofBijective f ub),Nat.card_eq_fintype_card,qa1]
private lemma m8 (v : V4)
  (hv : ∀ L : GL4,L.val * E00 = E00 * L.val → L.val *ᵥ v = v) :
  v = 0 ∨ v = Pi.single 0 1 := by
 let qa7 : M4 := !![1,0,0,0;0,0,1,0;0,1,0,0;0,0,0,1]
 let qa8 : M4 := !![1,0,0,0;0,1,0,0;0,0,0,1;0,0,1,0]
 let S12 : GL4 := ⟨qa7,qa7,by decide,by decide⟩
 let S23 : GL4 := ⟨qa8,qa8,by decide,by decide⟩
 let T12 : GL4 := k8 1 2 (by decide)
 have qa9 : S12.val * E00 = E00 * S12.val := by
  change qa7 * E00 = E00 * qa7;rw [E00];decide
 have qba : S23.val * E00 = E00 * S23.val := by
  change qa8 * E00 = E00 * qa8;rw [E00];decide
 have qbb : T12.val * E00 = E00 * T12.val := by
  dsimp only [T12];rw [k9,E00];decide
 have h1 := hv T12 qbb
 have h2 := hv S12 qa9
 have h3 := hv S23 qba
 have hv2 : v 2 = 0 := by
  have h11 := congrFun h1 1
  have ht : (T12.val *ᵥ v) 1 = v 1 + v 2 := by
   dsimp only [T12];rw [k9]
   simp [Matrix.mulVec,dotProduct,Fin.sum_univ_four,Matrix.single_apply]
  rw [ht] at h11
  have := congrArg (· + v 1) h11
  ring_nf at this
  simpa [c7,mul_zero] using this
 have hv1 : v 1 = 0 := by
  have h21 := congrFun h2 1
  have hs : (S12.val *ᵥ v) 1 = v 2 := by
   change (qa7 *ᵥ v) 1 = v 2
   simp [qa7,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  rw [hs,hv2] at h21
  exact h21.symm
 have hv3 : v 3 = 0 := by
  have h32 := congrFun h3 2
  have hs : (S23.val *ᵥ v) 2 = v 3 := by
   change (qa8 *ᵥ v) 2 = v 3
   simp [qa8,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  rw [hs,hv2] at h32
  exact h32
 rcases db (v 0) with hv0 | hv0
 ·
  left;ext i;fin_cases i <;> assumption
 ·
  right;ext i;fin_cases i <;> simp [hv0,hv1,hv2,hv3]
private lemma m9 (M : M4) :
  Matrix.trace (M * M) = Matrix.trace M := by
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_four]
 ring_nf
 simp only [c7,mul_zero,add_zero,zero_add]
 have hp : ∀ x : ZMod 2,x ^ 2 = x := by decide
 simp only [hp]
private lemma na (K : AddSubgroup V4) (hK5 : 5 ≤ Nat.card K) :
    Nat.card K = 16 ∨ (Nat.card K = 8 ∧ ∀ w : V4,w ∉ K → ∀ v : V4,v ∈ K ∨ v + w ∈ K) := by
  have qbc : Nat.card K ∣ 16 := by
    have hmul : Nat.card K * K.index = Nat.card V4 := AddSubgroup.card_mul_index K
    rw [show Nat.card V4 = 16 from by simp [Nat.card_eq_fintype_card]] at hmul
    exact ⟨K.index,hmul.symm⟩
  have hle16 : Nat.card K ≤ 16 := Nat.le_of_dvd (by decide) qbc
  have qbd : Nat.card K = 8 ∨ Nat.card K = 16 := by
    rcases qbc with ⟨q,hq⟩
    have hq_le : q ≤ 16 := by nlinarith [Nat.card_pos (α := K)]
    interval_cases q <;> omega
  rcases qbd with h8 | h16
  · right;refine ⟨h8,fun w hw v => ?_⟩
    let g : K × Bool → V4 := fun ⟨k,b⟩ => if b then k.1 else k.1 + w
    have hinj : Function.Injective g := by
      rintro ⟨⟨k1,hk1⟩,b1⟩ ⟨⟨k2,hk2⟩,b2⟩ h
      cases b1 <;> cases b2 <;> simp only [g,Bool.false_eq_true,↓reduceIte] at h
      · have hkk : k1 = k2 := by
          have := congrArg (· + w) h
          simpa only [add_assoc,k3,add_zero] using this
        subst hkk;rfl
      · exfalso
        have hw' : w = k1 + k2 := by
          have := congrArg (· + k1) h
          calc w = 0 + w := (zero_add w).symm
            _ = (k1 + k1) + w := by rw [k3]
            _ = k1 + (k1 + w) := by rw [add_assoc]
            _ = k1 + k2 := by rw [h]
        exact hw (hw' ▸ K.add_mem hk1 hk2)
      · exfalso
        have hw' : w = k1 + k2 := by
          have := congrArg (· + k2) h.symm
          calc w = 0 + w := (zero_add w).symm
            _ = (k2 + k2) + w := by rw [k3]
            _ = k2 + (k2 + w) := by rw [add_assoc]
            _ = k2 + k1 := by rw [← h]
            _ = k1 + k2 := add_comm _ _
        exact hw (hw' ▸ K.add_mem hk1 hk2)
      · subst h;rfl
    have qbe : Nat.card (K × Bool) = Nat.card V4 := by
      rw [Nat.card_prod,h8,show Nat.card Bool = 2 from by simp [Nat.card_eq_fintype_card],
        show Nat.card V4 = 16 from by simp [Nat.card_eq_fintype_card]]
    classical
    have qbe' : Fintype.card (↥K × Bool) = Fintype.card V4 := by
      simpa [Nat.card_eq_fintype_card] using qbe
    have hsurj := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj,qbe'⟩).2
    obtain ⟨⟨⟨k,hk⟩,b⟩,hkb⟩ := hsurj v
    cases b <;> simp only [g,Bool.false_eq_true,↓reduceIte] at hkb
    · right;rw [← hkb,add_assoc,k3,add_zero];exact hk
    · left;rw [← hkb];exact hk
  · left;exact h16
private def nb (A : M4) : AddSubgroup V4 :=
  { carrier := { v : V4 | A *ᵥ v = 0 }
    zero_mem' := Matrix.mulVec_zero A
    add_mem' := fun {x y} hx hy => by
      change A *ᵥ (x + y) = 0
      rw [Matrix.mulVec_add,show A *ᵥ x = 0 from hx,show A *ᵥ y = 0 from hy,add_zero]
    neg_mem' := fun {x} hx => by
      change A *ᵥ (-x) = 0
      rw [mo];exact hx }
private lemma nc (K : AddSubgroup V4) [DecidablePred (· ∈ K)] :
  ((Finset.univ : Finset V4).filter (· ∈ K)).card = Nat.card K := by
 classical
 rw [Nat.card_eq_fintype_card,← Fintype.card_coe]
 exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
private def nd (A : M4) : AddSubgroup V4 :=
  { carrier := Set.range (fun x : V4 => A *ᵥ x)
    zero_mem' := ⟨0,Matrix.mulVec_zero A⟩
    add_mem' := fun {u v} ⟨a,ha⟩ ⟨b,hb⟩ => ⟨a + b,by
      change A *ᵥ a = u at ha;change A *ᵥ b = v at hb
      change A *ᵥ (a + b) = u + v
      rw [Matrix.mulVec_add,ha,hb]⟩
    neg_mem' := fun {u} ⟨a,ha⟩ => ⟨a,by
      change A *ᵥ a = u at ha
      change A *ᵥ a = -u
      rw [mo,ha]⟩ }
private lemma nf (M : M4) (htr : Matrix.trace M = 1)
    (hne : M * M ≠ M)
    (hK0 : 5 ≤ Nat.card (nb (M * M))) :
    ∃ v : V4,∀ a b c : ZMod 2,a • v + b • (M *ᵥ v) + c • ((M * M) *ᵥ v) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  let K0 := nb (M * M)
  have qbf : Nat.card K0 ≠ 16 := by
    intro h16
    have qbg : ∀ v : V4,(M * M) *ᵥ v = 0 := by
      have qbh : K0 = ⊤ := AddSubgroup.eq_top_of_card_eq K0 (by
        simpa [Nat.card_eq_fintype_card] using h16)
      intro v;change v ∈ K0;rw [qbh];trivial
    have hMM : M * M = 0 := Matrix.ext_of_mulVec_single fun j => by
      have hm := qbg (Pi.single j 1)
      rw [hm,Matrix.zero_mulVec]
    have zl : Matrix.trace M = 0 := by
      rw [← m9 M,hMM,Matrix.trace_zero]
    rw [htr] at zl;exact absurd zl (by decide)
  rcases na K0 hK0 with h16 | ⟨_,hcov⟩
  · exact absurd h16 qbf
  have qbi : ∃ w : V4,w ∉ K0 := by
    by_contra hnone;push Not at hnone
    have qbh : K0 = ⊤ := eq_top_iff.mpr fun v _ => hnone v
    have h16 : Nat.card K0 = 16 := by rw [qbh];simp [Nat.card_eq_fintype_card]
    exact qbf h16
  obtain ⟨w,hw⟩ := qbi
  have qbj : (M * M) *ᵥ w ≠ 0 := hw
  by_cases hMw : M *ᵥ w ∈ K0
  · refine ⟨w,fun a b c habc => ?_⟩
    have qbk : (M * M) *ᵥ (M *ᵥ w) = 0 := hMw
    have qbl : (M * M) *ᵥ ((M * M) *ᵥ w) = 0 := by
      calc (M * M) *ᵥ ((M * M) *ᵥ w)
          = ((M * M) * (M * M)) *ᵥ w := Matrix.mulVec_mulVec _ _ _
        _ = (M * ((M * M) * M)) *ᵥ w := by simp only [Matrix.mul_assoc]
        _ = M *ᵥ (((M * M) * M) *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = M *ᵥ ((M * M) *ᵥ (M *ᵥ w)) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [qbk,Matrix.mulVec_zero]
    have ha0 : a = 0 := by
      have h1 := congrArg ((M * M) *ᵥ ·) habc
      simp only [Matrix.mulVec_add,Matrix.mulVec_smul,qbk,qbl,smul_zero,add_zero,
        Matrix.mulVec_zero] at h1
      rcases db a with rfl | rfl
      · rfl
      · simp only [one_smul] at h1;exact absurd h1 qbj
    rw [ha0,zero_smul,zero_add] at habc
    have hb0 : b = 0 := by
      have h1 := congrArg (M *ᵥ ·) habc
      have hM3 : M *ᵥ ((M * M) *ᵥ w) = 0 := by
        calc M *ᵥ ((M * M) *ᵥ w)
            = (M * (M * M)) *ᵥ w := Matrix.mulVec_mulVec _ _ _
          _ = ((M * M) * M) *ᵥ w := by rw [Matrix.mul_assoc]
          _ = (M * M) *ᵥ (M *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := qbk
      simp only [Matrix.mulVec_add,Matrix.mulVec_smul,hM3,smul_zero,add_zero,
        Matrix.mulVec_zero,Matrix.mulVec_mulVec] at h1
      rcases db b with rfl | rfl
      · rfl
      · simp only [one_smul] at h1;exact absurd h1 qbj
    rw [hb0,zero_smul,zero_add] at habc
    have hc0 : c = 0 := by
      rcases db c with rfl | rfl
      · rfl
      · simp only [one_smul] at habc;exact absurd habc qbj
    exact ⟨ha0,hb0,hc0⟩
  · have qbm : M *ᵥ w + w ∈ K0 := by
      rcases hcov w hw (M *ᵥ w) with h | h
      · exact absurd h hMw
      · exact h
    let u1 := M *ᵥ w + w
    have qbn : (M * M) *ᵥ u1 = 0 := qbm
    have qbo : M *ᵥ u1 ∈ K0 := by
      change (M * M) *ᵥ (M *ᵥ u1) = 0
      calc (M * M) *ᵥ (M *ᵥ u1)
          = ((M * M) * M) *ᵥ u1 := Matrix.mulVec_mulVec _ _ _
        _ = (M * (M * M)) *ᵥ u1 := by rw [Matrix.mul_assoc]
        _ = M *ᵥ ((M * M) *ᵥ u1) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [qbn,Matrix.mulVec_zero]
    let w' := w + u1 + M *ᵥ u1
    have hw'_not : w' ∉ K0 := by
      intro hmem
      have hsum : (w + u1 + M *ᵥ u1) + u1 + M *ᵥ u1 ∈ K0 :=
        K0.add_mem (K0.add_mem hmem qbm) qbo
      have heq : (w + u1 + M *ᵥ u1) + u1 + M *ᵥ u1 = w := by
        calc (w + u1 + M *ᵥ u1) + u1 + M *ᵥ u1
            = w + (u1 + u1) + (M *ᵥ u1 + M *ᵥ u1) := by abel
          _ = w := by rw [k3,k3,add_zero,add_zero]
      rw [heq] at hsum;exact hw hsum
    have hw'_fix : M *ᵥ w' = w' := by
      dsimp only [w']
      rw [Matrix.mulVec_add,Matrix.mulVec_add,show M *ᵥ w = w + u1 from by
        calc M *ᵥ w = (M *ᵥ w + w) + w := by
              rw [add_assoc,k3,add_zero]
          _ = w + u1 := add_comm _ _,
        Matrix.mulVec_mulVec,qbn]
      abel
    have hw'_ne0 : w' ≠ 0 := fun h => hw'_not (h ▸ K0.zero_mem)
    have qbp : ∃ u0 ∈ K0,M *ᵥ u0 ≠ 0 := by
      have hex : ∃ x : V4,(M * M + M) *ᵥ x ≠ 0 := by
        by_contra hnone;push Not at hnone
        apply hne
        exact Matrix.ext_of_mulVec_single fun j => by
          have hj := hnone (Pi.single j 1)
          rwa [Matrix.add_mulVec,← mm] at hj
      obtain ⟨x,hx⟩ := hex
      rcases hcov w' hw'_not x with hxK | hxwK
      · refine ⟨x,hxK,fun hMx => hx ?_⟩
        rw [Matrix.add_mulVec,hMx,show (M * M) *ᵥ x = 0 from hxK,add_zero]
      · refine ⟨x + w',hxwK,fun hMx => False.elim <| ?_⟩
        have hx' : (M * M + M) *ᵥ (x + w') ≠ 0 := by
          rw [Matrix.mulVec_add,show (M * M + M) *ᵥ w' = 0 from by
            rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,hw'_fix,hw'_fix,k3],
            add_zero]
          exact hx
        apply hx'
        rw [Matrix.add_mulVec,hMx,show (M * M) *ᵥ (x + w') = 0 from hxwK,add_zero]
    obtain ⟨u0,qb7,hu0_ne⟩ := qbp
    have qbq : (M * M) *ᵥ u0 = 0 := qb7
    refine ⟨u0 + w',fun a b c habc => ?_⟩
    have hv1 : M *ᵥ (u0 + w') = M *ᵥ u0 + w' := by
      rw [Matrix.mulVec_add,hw'_fix]
    have hv2 : (M * M) *ᵥ (u0 + w') = w' := by
      rw [Matrix.mulVec_add,qbq,← Matrix.mulVec_mulVec,hw'_fix,hw'_fix,zero_add]
    rw [hv1,hv2] at habc
    have hM2_app := congrArg ((M * M) *ᵥ ·) habc
    have hMw'2 : (M * M) *ᵥ w' = w' := by rw [← Matrix.mulVec_mulVec,hw'_fix,hw'_fix]
    have qbr : (M * M) *ᵥ (M *ᵥ u0) = 0 := by
      calc (M * M) *ᵥ (M *ᵥ u0)
          = ((M * M) * M) *ᵥ u0 := Matrix.mulVec_mulVec _ _ _
        _ = (M * (M * M)) *ᵥ u0 := by rw [Matrix.mul_assoc]
        _ = M *ᵥ ((M * M) *ᵥ u0) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [qbq,Matrix.mulVec_zero]
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,qbq,qbr,hMw'2,smul_zero,zero_add,
      Matrix.mulVec_zero] at hM2_app
    have qbs : a + b + c = 0 := by
      have u9 : (a + b + c) • w' = 0 := by
        calc (a + b + c) • w' = a • w' + b • w' + c • w' := by rw [add_smul,add_smul]
          _ = 0 := hM2_app
      rcases db (a + b + c) with h0 | h1
      · exact h0
      · exfalso;rw [h1,one_smul] at u9;exact hw'_ne0 u9
    have ha0 : a = 0 := by
      have hM1_app := congrArg (fun v => M *ᵥ v + v) habc
      have hMw'1 : M *ᵥ w' + w' = 0 := by rw [hw'_fix,k3]
      have hMMu0_1 : M *ᵥ (M *ᵥ u0) + M *ᵥ u0 = M *ᵥ u0 := by
        rw [Matrix.mulVec_mulVec,qbq,zero_add]
      have ht1 : M *ᵥ (u0 + w') + (u0 + w') = M *ᵥ u0 + u0 := by
        rw [Matrix.mulVec_add,hw'_fix]
        calc M *ᵥ u0 + w' + (u0 + w') = (M *ᵥ u0 + u0) + (w' + w') := by abel
          _ = M *ᵥ u0 + u0 := by rw [k3,add_zero]
      have ht2 : M *ᵥ (M *ᵥ u0 + w') + (M *ᵥ u0 + w') = M *ᵥ u0 := by
        rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,qbq,zero_add,hw'_fix,
          add_comm (M *ᵥ u0) w',← add_assoc,k3,zero_add]
      have qbt : a • (M *ᵥ (u0 + w') + (u0 + w')) +
          b • (M *ᵥ (M *ᵥ u0 + w') + (M *ᵥ u0 + w')) +
          c • (M *ᵥ w' + w') = 0 := by
        have vw : M *ᵥ (a • (u0 + w') + b • (M *ᵥ u0 + w') + c • w') =
            a • (M *ᵥ (u0 + w')) + b • (M *ᵥ (M *ᵥ u0 + w')) + c • (M *ᵥ w') := by
          rw [Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_smul,
            Matrix.mulVec_smul,Matrix.mulVec_smul]
        rw [vw,Matrix.mulVec_zero,add_zero] at hM1_app
        rw [← hM1_app]
        ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
      rw [ht1,ht2,hMw'1,smul_zero,add_zero] at qbt
      have hre : a • u0 + (a + b) • (M *ᵥ u0) = 0 := by
        rw [← qbt]
        ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
      rcases db a with rfl | rfl
      · rfl
      · rcases db b with rfl | rfl
        · simp only [one_smul,add_zero] at hre
          have hMre := congrArg (M *ᵥ ·) hre
          rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,qbq,add_zero,Matrix.mulVec_zero] at hMre
          exact absurd hMre hu0_ne
        · simp only [one_smul,b4,zero_smul,add_zero] at hre
          have hMre := congrArg (M *ᵥ ·) hre
          rw [hMre,Matrix.mulVec_zero] at hu0_ne
          exact absurd rfl hu0_ne
    rw [ha0,zero_smul,zero_add] at habc
    rw [ha0,zero_add] at qbs
    have hb0 : b = 0 := by
      have hw'_comb : b • (M *ᵥ u0) + (b + c) • w' = 0 := by
        calc b • (M *ᵥ u0) + (b + c) • w'
            = b • (M *ᵥ u0 + w') + c • w' := by
              ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
          _ = 0 := habc
      rw [qbs,zero_smul,add_zero] at hw'_comb
      rcases db b with rfl | rfl
      · rfl
      · simp only [one_smul] at hw'_comb;exact absurd hw'_comb hu0_ne
    rw [hb0,zero_add] at qbs
    exact ⟨ha0,hb0,qbs⟩
private lemma ng (M : M4) (htr : Matrix.trace M = 1)
    (hne : M * M ≠ M)
    (hK2 : 5 ≤ Nat.card (nb (M * M + M))) :
    ∃ v : V4,∀ a b c : ZMod 2,a • v + b • (M *ᵥ v) + c • ((M * M) *ᵥ v) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  suffices hmain : ∀ N : M4,Matrix.trace N = 1 → N * N ≠ N →
      5 ≤ Nat.card (nb (N * N + N)) →
      (∃ w : V4,w ∉ nb (N * N + N) ∧ N *ᵥ w ∈ nb (N * N + N)) →
      ∃ v : V4,∀ a b c : ZMod 2,a • v + b • (N *ᵥ v) + c • ((N * N) *ᵥ v) = 0 →
        a = 0 ∧ b = 0 ∧ c = 0 by
    let K2 := nb (M * M + M)
    have qbu : Nat.card K2 ≠ 16 := by
      intro h16
      have qbh : K2 = ⊤ := AddSubgroup.eq_top_of_card_eq K2 (by
        simpa [Nat.card_eq_fintype_card] using h16)
      apply hne
      apply Matrix.ext_of_mulVec_single
      intro j
      have hj : Pi.single j (1 : ZMod 2) ∈ K2 := by rw [qbh];trivial
      change (M * M + M) *ᵥ Pi.single j 1 = 0 at hj
      rwa [Matrix.add_mulVec,← mm] at hj
    rcases na K2 hK2 with h16 | ⟨_,hcov⟩
    · exact absurd h16 qbu
    have qbi : ∃ w : V4,w ∉ K2 := by
      by_contra hnone;push Not at hnone
      have qbh : K2 = ⊤ := eq_top_iff.mpr fun v _ => hnone v
      exact qbu (by rw [qbh];simp [Nat.card_eq_fintype_card])
    obtain ⟨w,hw⟩ := qbi
    by_cases hMw : M *ᵥ w ∈ K2
    · exact hmain M htr hne hK2 ⟨w,hw,hMw⟩
    · let M1 := M + 1
      have qbv : Matrix.trace M1 = 1 := by
        rw [Matrix.trace_add,show Matrix.trace (1 : M4) = 0 from by decide,add_zero,htr]
      have ue : M1 * M1 = M * M + 1 := by
        calc (M + 1) * (M + 1) = M * M + (M + M) + 1 := by
              simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one];abel
          _ = M * M + 1 := by rw [k0,add_zero]
      have qbw : M1 * M1 ≠ M1 := by
        intro heq;apply hne
        rw [ue] at heq
        calc M * M = (M * M + 1) + 1 := by rw [add_assoc,k0,add_zero]
          _ = (M + 1) + 1 := by rw [heq]
          _ = M := by rw [add_assoc,k0,add_zero]
      have vv : M1 * M1 + M1 = M * M + M := by
        rw [ue]
        calc M * M + 1 + (M + 1) = M * M + M + (1 + 1) := by abel
          _ = M * M + M := by rw [k0,add_zero]
      have hw1 : w ∉ nb (M1 * M1 + M1) := by rw [vv];exact hw
      have qbx : M1 *ᵥ w ∈ nb (M1 * M1 + M1) := by
        rw [vv]
        change (M1 *ᵥ w) ∈ K2
        rw [Matrix.add_mulVec,Matrix.one_mulVec]
        rcases hcov w hw (M *ᵥ w) with h | h
        · exact absurd h hMw
        · exact h
      have qby : 5 ≤ Nat.card (nb (M1 * M1 + M1)) := by rw [vv];exact hK2
      obtain ⟨v,hv⟩ := hmain M1 qbv qbw qby ⟨w,hw1,qbx⟩
      refine ⟨v,fun a b c habc => ?_⟩
      have qbz : M1 *ᵥ v = M *ᵥ v + v := by simp [M1,Matrix.add_mulVec,Matrix.one_mulVec]
      have qb0 : (M1 * M1) *ᵥ v = (M * M) *ᵥ v + v := by
        simp [ue,Matrix.add_mulVec,Matrix.one_mulVec]
      have heq : (a + b + c) • v + b • (M1 *ᵥ v) + c • ((M1 * M1) *ᵥ v) = 0 := by
        rw [qbz,qb0]
        calc (a + b + c) • v + b • (M *ᵥ v + v) + c • ((M * M) *ᵥ v + v)
            = a • v + b • (M *ᵥ v) + c • ((M * M) *ᵥ v) + ((b • v + b • v) + (c • v + c • v)) := by
              rw [add_smul,add_smul,smul_add,smul_add];abel
          _ = 0 := by rw [habc,k3,k3,add_zero,add_zero]
      obtain ⟨habc0,hb,hc⟩ := hv (a + b + c) b c heq
      rw [hb,hc,add_zero,add_zero] at habc0
      exact ⟨habc0,hb,hc⟩
  intro N qdt hneN hKN ⟨w,hw,hNw⟩
  let K2 := nb (N * N + N)
  have qb1 : Nat.card K2 ≠ 16 := by
    intro h16;exact hw (by
      have qbh : K2 = ⊤ := AddSubgroup.eq_top_of_card_eq K2 (by
        simpa [Nat.card_eq_fintype_card] using h16)
      change w ∈ K2;rw [qbh];trivial)
  have hK8 : Nat.card K2 = 8 := by
    rcases na K2 hKN with h16 | ⟨h8,_⟩
    · exact absurd h16 qb1
    · exact h8
  let u := N *ᵥ w
  have qb2 : u ∈ K2 := hNw
  have qb3 : N *ᵥ u ∈ K2 := by
    change (N * N + N) *ᵥ (N *ᵥ u) = 0
    have h1 : (N * N + N) *ᵥ u = 0 := qb2
    rw [Matrix.mulVec_mulVec,show (N * N + N) * N = N * (N * N + N) from by
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc],
      ← Matrix.mulVec_mulVec,h1,Matrix.mulVec_zero]
  let w' := w + N *ᵥ u
  have hw'_not : w' ∉ K2 := fun hmem => hw (by
    have hsum := K2.add_mem hmem qb3
    rwa [add_assoc,k3,add_zero] at hsum)
  let u0 := N *ᵥ w'
  have qb4 : (N * N) *ᵥ u = N *ᵥ u := by
    have h1 : (N * N + N) *ᵥ u = 0 := qb2
    rwa [Matrix.add_mulVec,← mm] at h1
  have qb5 : u0 = u + N *ᵥ u := by
    dsimp only [u0,w']
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,qb4]
  have qb6 : N *ᵥ u0 = 0 := by
    rw [qb5,Matrix.mulVec_add,Matrix.mulVec_mulVec u N N,qb4,k3]
  have qb7 : u0 ∈ K2 := by
    change (N * N + N) *ᵥ u0 = 0
    rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,qb6,Matrix.mulVec_zero,add_zero]
  have qb8 : u0 ≠ 0 := by
    intro h0
    apply hw'_not
    change (N * N + N) *ᵥ w' = 0
    rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec]
    change N *ᵥ u0 + u0 = 0
    rw [h0,Matrix.mulVec_zero,add_zero]
  by_cases hex_z : ∃ z0 ∈ K2,N *ᵥ z0 ≠ 0
  · obtain ⟨z0,hz0_mem,hz0_ne⟩ := hex_z
    let z := N *ᵥ z0
    have qb9 : z ∈ K2 := by
      change (N * N + N) *ᵥ (N *ᵥ z0) = 0
      have h1 : (N * N + N) *ᵥ z0 = 0 := hz0_mem
      rw [Matrix.mulVec_mulVec,show (N * N + N) * N = N * (N * N + N) from by
        simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc],
        ← Matrix.mulVec_mulVec,h1,Matrix.mulVec_zero]
    have hNz : N *ᵥ z = z := by
      have h1 : (N * N + N) *ᵥ z0 = 0 := hz0_mem
      rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec] at h1
      exact (mm (N *ᵥ z) z).mpr h1
    have hzw : N *ᵥ w' = u0 := rfl
    have qca : z ≠ 0 := hz0_ne
    refine ⟨w' + z,fun a b c habc => ?_⟩
    have hv1 : N *ᵥ (w' + z) = u0 + z := by rw [Matrix.mulVec_add,hzw,hNz]
    have hv2 : (N * N) *ᵥ (w' + z) = z := by
      rw [← Matrix.mulVec_mulVec,hv1,Matrix.mulVec_add,qb6,hNz,zero_add]
    rw [hv1,hv2] at habc
    have ha0 : a = 0 := by
      rcases db a with rfl | rfl
      · rfl
      · exfalso;apply hw'_not
        have hw'_eq : w' = b • u0 + (1 + b + c) • z := by
          rw [one_smul] at habc
          have hre : w' + (b • u0 + (1 + b + c) • z) = 0 := by
            rw [← habc]
            ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
          exact (mm _ _).mpr hre
        have hs : ∀ (r : ZMod 2) (x : V4),x ∈ K2 → r • x ∈ K2 := fun r x hx => by
          rcases db r with rfl | rfl
          · simp [K2.zero_mem]
          · simpa using hx
        rw [hw'_eq]
        exact K2.add_mem (hs b u0 qb7) (hs (1 + b + c) z qb9)
    rw [ha0,zero_smul,zero_add] at habc
    have qcb : b + c = 0 := by
      have hN := congrArg (N *ᵥ ·) habc
      simp only [Matrix.mulVec_add,Matrix.mulVec_smul,qb6,hNz,smul_zero,zero_add,
        Matrix.mulVec_zero] at hN
      have hsum : (b + c) • z = 0 := by rw [add_smul];exact hN
      rcases db (b + c) with h0 | h1
      · exact h0
      · exfalso;rw [h1,one_smul] at hsum;exact qca hsum
    have qcc : b • u0 + (b + c) • z = 0 := by
      calc b • u0 + (b + c) • z = b • (u0 + z) + c • z := by
            ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
        _ = 0 := habc
    rw [qcb,zero_smul,add_zero] at qcc
    have hb0 : b = 0 := by
      rcases db b with rfl | rfl
      · rfl
      · exfalso;rw [one_smul] at qcc;exact qb8 qcc
    rw [hb0,zero_add] at qcb
    exact ⟨ha0,hb0,qcb⟩
  · exfalso
    push Not at hex_z
    classical
    have hK_fin : ∀ x : V4,x ∈ K2 → x ∈ (Finset.univ : Finset V4).filter (· ∈ K2) := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    have qcd : ((Finset.univ : Finset V4).filter (· ∈ K2)).card = 8 := by
      rw [nc,hK8]
    have qce : ∃ e1 ∈ K2,e1 ≠ 0 := by
      by_contra hnone;push Not at hnone
      have hsub : (Finset.univ : Finset V4).filter (· ∈ K2) ⊆ {0} := fun x hx =>
        Finset.mem_singleton.mpr (hnone x (Finset.mem_filter.mp hx).2)
      have := Finset.card_le_card hsub
      rw [qcd,Finset.card_singleton] at this;omega
    obtain ⟨e1,he1_mem,he1_ne⟩ := qce
    have qag : ∃ e2 ∈ K2,e2 ∉ ms e1 := by
      by_contra hnone;push Not at hnone
      have hsub : (Finset.univ : Finset V4).filter (· ∈ K2) ⊆ ms e1 := fun x hx =>
        hnone x (Finset.mem_filter.mp hx).2
      have := Finset.card_le_card hsub
      rw [qcd,mv e1 he1_ne] at this;omega
    obtain ⟨e2,he2_mem,he2_not⟩ := qag
    have hind2 := my he1_ne he2_not
    have qah : ∃ e3 ∈ K2,e3 ∉ mt e1 e2 := by
      by_contra hnone;push Not at hnone
      have hsub : (Finset.univ : Finset V4).filter (· ∈ K2) ⊆ mt e1 e2 := fun x hx =>
        hnone x (Finset.mem_filter.mp hx).2
      have := Finset.card_le_card hsub
      rw [qcd,mw e1 e2 hind2] at this;omega
    obtain ⟨e3,he3_mem,he3_not⟩ := qah
    have hind3 := mz hind2 he3_not
    have qcf : mu e1 e2 e3 ⊆ (Finset.univ : Finset V4).filter (· ∈ K2) := by
      intro x hx
      obtain ⟨⟨a,b,c⟩,_,rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      have hs : ∀ (r : ZMod 2) (v : V4),v ∈ K2 → r • v ∈ K2 := fun r v hv => by
        rcases db r with rfl | rfl
        · simp [K2.zero_mem]
        · simpa using hv
      exact K2.add_mem (K2.add_mem (hs a e1 he1_mem) (hs b e2 he2_mem)) (hs c e3 he3_mem)
    have qcg : mu e1 e2 e3 = (Finset.univ : Finset V4).filter (· ∈ K2) :=
      Finset.eq_of_subset_of_card_le qcf (by rw [qcd,mx e1 e2 e3 hind3])
    have qch : w ∉ mu e1 e2 e3 := by
      rw [qcg];simp;exact hw
    have hind4 := m3 hind3 qch
    let P := k5 e1 e2 e3 w hind4
    have qci : u ∈ mu e1 e2 e3 := by rw [qcg];simp [qb2]
    obtain ⟨⟨a,b,c⟩,_,habc⟩ := Finset.mem_image.mp qci
    have qcj : P⁻¹.val * N * P.val = Matrix.of (fun i j =>
        ![(0 : V4),(0 : V4),(0 : V4),![a,b,c,0]] j i) := by
      apply Matrix.ext_of_mulVec_single
      intro j
      have hPj : ∀ j' : Fin 4,P.val *ᵥ Pi.single j' (1 : ZMod 2) = ![e1,e2,e3,w] j' := fun j' => by
        ext i;rw [mq,k6];rfl
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      have qck : (Matrix.of (fun i j => ![(0 : V4),0,0,![a,b,c,0]] j i)) *ᵥ
          Pi.single j (1 : ZMod 2) = ![(0 : V4),0,0,![a,b,c,0]] j := by
        ext i;rw [mq];rfl
      rw [qck,hPj j]
      have qcl : ∀ j' : Fin 4,P⁻¹.val *ᵥ (![e1,e2,e3,w] j') = Pi.single j' 1 := fun j' => by
        rw [← hPj j',Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel,
          Units.val_one,Matrix.one_mulVec]
      have qcm : P⁻¹.val *ᵥ e1 = Pi.single 0 1 := qcl 0
      have qcn : P⁻¹.val *ᵥ e2 = Pi.single 1 1 := qcl 1
      have qco : P⁻¹.val *ᵥ e3 = Pi.single 2 1 := qcl 2
      fin_cases j
      · change P⁻¹.val *ᵥ (N *ᵥ e1) = 0;rw [hex_z e1 he1_mem,Matrix.mulVec_zero]
      · change P⁻¹.val *ᵥ (N *ᵥ e2) = 0;rw [hex_z e2 he2_mem,Matrix.mulVec_zero]
      · change P⁻¹.val *ᵥ (N *ᵥ e3) = 0;rw [hex_z e3 he3_mem,Matrix.mulVec_zero]
      · change P⁻¹.val *ᵥ u = ![a,b,c,0]
        rw [← habc,Matrix.mulVec_add,Matrix.mulVec_add,
          Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,
          qcm,qcn,qco]
        ext i;fin_cases i <;> simp [Pi.single_apply]
    have zl : Matrix.trace N = 0 := by
      rw [← mr P N,qcj]
      simp [Matrix.trace,Matrix.diag,Fin.sum_univ_four]
    rw [qdt] at zl;exact absurd zl (by decide)
private lemma nh (M : M4) (htr : Matrix.trace M = 1)
    (hK3 : 5 ≤ Nat.card (nb (M * M + M + 1))) : False := by
  let K3 := nb (M * M + M + 1)
  have qcp : 8 ≤ Nat.card K3 := by
    rcases na K3 hK3 with h16 | ⟨h8,_⟩ <;> omega
  have hM_K3 : ∀ u ∈ K3,M *ᵥ u ∈ K3 := fun u hu => by
    change (M * M + M + 1) *ᵥ (M *ᵥ u) = 0
    have h1 : (M * M + M + 1) *ᵥ u = 0 := hu
    rw [Matrix.mulVec_mulVec,show (M * M + M + 1) * M = M * (M * M + M + 1) from by
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc],
      ← Matrix.mulVec_mulVec,h1,Matrix.mulVec_zero]
  have qcq : ∀ u ∈ K3,u ≠ 0 → M *ᵥ u ≠ 0 ∧ M *ᵥ u ≠ u := fun u hu hu0 => by
    have h1 : (M * M) *ᵥ u + M *ᵥ u + u = 0 := by
      have h0 : (M * M + M + 1) *ᵥ u = 0 := hu
      simpa only [Matrix.add_mulVec,Matrix.one_mulVec] using h0
    constructor
    · intro hMu
      rw [← Matrix.mulVec_mulVec,hMu,Matrix.mulVec_zero,zero_add,zero_add] at h1
      exact hu0 h1
    · intro hMu
      rw [← Matrix.mulVec_mulVec,hMu,hMu,add_assoc,k3,add_zero] at h1
      exact hu0 h1
  classical
  have qcd : ((Finset.univ : Finset V4).filter (· ∈ K3)).card ≥ 8 := by
    rw [nc];exact qcp
  have qcr : ∃ u1 ∈ K3,u1 ≠ 0 := by
    by_contra hnone;push Not at hnone
    have hsub : (Finset.univ : Finset V4).filter (· ∈ K3) ⊆ {0} := fun x hx =>
      Finset.mem_singleton.mpr (hnone x (Finset.mem_filter.mp hx).2)
    have := (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
    omega
  obtain ⟨u1,qbm,hu1_ne⟩ := qcr
  have hMu1_ne := (qcq u1 qbm hu1_ne)
  have hind2 : ∀ a b : ZMod 2,a • u1 + b • (M *ᵥ u1) = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    rcases db b with rfl | rfl
    · simp only [zero_smul,add_zero] at hab
      rcases db a with rfl | rfl
      · exact ⟨rfl,rfl⟩
      · simp only [one_smul] at hab;exact absurd hab hu1_ne
    · rcases db a with rfl | rfl
      · simp only [zero_smul,one_smul,zero_add] at hab;exact absurd hab hMu1_ne.1
      · simp only [one_smul] at hab
        have := congrArg (· + u1) hab
        rw [add_comm (u1 + _) u1,← add_assoc,k3,zero_add,zero_add] at this
        exact absurd this hMu1_ne.2
  have qcs : ∃ u2 ∈ K3,u2 ∉ mt u1 (M *ᵥ u1) := by
    by_contra hnone;push Not at hnone
    have hsub : (Finset.univ : Finset V4).filter (· ∈ K3) ⊆ mt u1 (M *ᵥ u1) := fun x hx =>
      hnone x (Finset.mem_filter.mp hx).2
    have := Finset.card_le_card hsub
    rw [mw _ _ hind2] at this
    omega
  obtain ⟨u2,hu2_mem,hu2_not⟩ := qcs
  have qct : M *ᵥ (M *ᵥ u1) = u1 + M *ᵥ u1 := by
    have h1 : M *ᵥ (M *ᵥ u1) + M *ᵥ u1 + u1 = 0 := by
      have h0 : (M * M + M + 1) *ᵥ u1 = 0 := qbm
      simpa only [Matrix.add_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec] using h0
    have h2 := congrArg (· + (u1 + M *ᵥ u1)) h1
    rw [zero_add] at h2
    calc M *ᵥ (M *ᵥ u1) = M *ᵥ (M *ᵥ u1) + ((M *ᵥ u1 + u1) + (u1 + M *ᵥ u1)) := by
          rw [add_comm u1 (M *ᵥ u1),k3,add_zero]
      _ = (M *ᵥ (M *ᵥ u1) + M *ᵥ u1 + u1) + (u1 + M *ᵥ u1) := by simp only [add_assoc]
      _ = u1 + M *ᵥ u1 := h2
  have qcu : M *ᵥ (M *ᵥ u2) = u2 + M *ᵥ u2 := by
    have h1 : M *ᵥ (M *ᵥ u2) + M *ᵥ u2 + u2 = 0 := by
      have h0 : (M * M + M + 1) *ᵥ u2 = 0 := hu2_mem
      simpa only [Matrix.add_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec] using h0
    have h2 := congrArg (· + (u2 + M *ᵥ u2)) h1
    rw [zero_add] at h2
    calc M *ᵥ (M *ᵥ u2) = M *ᵥ (M *ᵥ u2) + ((M *ᵥ u2 + u2) + (u2 + M *ᵥ u2)) := by
          rw [add_comm u2 (M *ᵥ u2),k3,add_zero]
      _ = (M *ᵥ (M *ᵥ u2) + M *ᵥ u2 + u2) + (u2 + M *ᵥ u2) := by simp only [add_assoc]
      _ = u2 + M *ᵥ u2 := h2
  have hind4 : ∀ a b c d : ZMod 2,
      a • u1 + b • (M *ᵥ u1) + c • u2 + d • (M *ᵥ u2) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro a b c d habcd
    have hcd : c = 0 ∧ d = 0 := by
      rcases db c with rfl | rfl <;> rcases db d with rfl | rfl
      · exact ⟨rfl,rfl⟩
      · exfalso
        have hre : M *ᵥ u2 = a • u1 + b • (M *ᵥ u1) := by
          rw [zero_smul,add_zero,one_smul] at habcd
          exact (mm _ _).mpr (by rw [add_comm,habcd])
        have hMre := congrArg (M *ᵥ ·) hre
        rw [qcu,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,qct] at hMre
        have hu2_eq : u2 = (a + b) • u1 + a • (M *ᵥ u1) := by
          calc u2 = (u2 + M *ᵥ u2) + M *ᵥ u2 := by
                rw [add_assoc,k3,add_zero]
            _ = (a • (M *ᵥ u1) + b • (u1 + M *ᵥ u1)) + (a • u1 + b • (M *ᵥ u1)) := by
                rw [hMre,hre]
            _ = (a + b) • u1 + a • (M *ᵥ u1) := by
                rw [add_smul,smul_add]
                calc a • M *ᵥ u1 + (b • u1 + b • M *ᵥ u1) + (a • u1 + b • M *ᵥ u1)
                    = (b • M *ᵥ u1 + b • M *ᵥ u1) + (a • u1 + b • u1 + a • M *ᵥ u1) := by abel
                  _ = a • u1 + b • u1 + a • M *ᵥ u1 := by rw [k3,zero_add]
        exact hu2_not (Finset.mem_image.mpr ⟨(a + b,a),Finset.mem_univ _,hu2_eq.symm⟩)
      · exfalso
        rw [zero_smul,add_zero,one_smul] at habcd
        have hu2_eq : u2 = a • u1 + b • (M *ᵥ u1) := (mm _ _).mpr (by
          rw [add_comm,habcd])
        exact hu2_not (Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,hu2_eq.symm⟩)
      · exfalso
        rw [one_smul,one_smul] at habcd
        have hre : u2 + M *ᵥ u2 = a • u1 + b • (M *ᵥ u1) :=
          (mm _ _).mpr (by
            calc (u2 + M *ᵥ u2) + (a • u1 + b • M *ᵥ u1)
                = a • u1 + b • M *ᵥ u1 + u2 + M *ᵥ u2 := by abel
              _ = 0 := habcd)
        have hMre := congrArg (M *ᵥ ·) hre
        rw [Matrix.mulVec_add,qcu,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
          qct] at hMre
        have hu2_eq : u2 = b • u1 + (a + b) • (M *ᵥ u1) := by
          calc u2 = (M *ᵥ u2 + M *ᵥ u2) + u2 := by rw [k3,zero_add]
            _ = M *ᵥ u2 + (u2 + M *ᵥ u2) := by abel
            _ = a • (M *ᵥ u1) + b • (u1 + M *ᵥ u1) := hMre
            _ = b • u1 + (a + b) • (M *ᵥ u1) := by rw [add_smul,smul_add];abel
        exact hu2_not (Finset.mem_image.mpr ⟨(b,a + b),Finset.mem_univ _,hu2_eq.symm⟩)
    rw [hcd.1,hcd.2,zero_smul,zero_smul,add_zero,add_zero] at habcd
    obtain ⟨ha,hb⟩ := hind2 a b habcd
    exact ⟨ha,hb,hcd.1,hcd.2⟩
  let P := k5 u1 (M *ᵥ u1) u2 (M *ᵥ u2) hind4
  let B_mat : M4 := !![0,1,0,0;1,1,0,0;0,0,0,1;0,0,1,1]
  have hconj : P⁻¹.val * M * P.val = B_mat := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have hPj : ∀ j' : Fin 4,P.val *ᵥ Pi.single j' (1 : ZMod 2) =
        ![u1,M *ᵥ u1,u2,M *ᵥ u2] j' := fun j' => by
      ext i;rw [mq];simp [P,k6]
    have qcl : ∀ j' : Fin 4,P⁻¹.val *ᵥ (![u1,M *ᵥ u1,u2,M *ᵥ u2] j') =
        Pi.single j' 1 := fun j' => by
      rw [← hPj j',Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel,
        Units.val_one,Matrix.one_mulVec]
    have qcm : P⁻¹.val *ᵥ u1 = Pi.single 0 1 := qcl 0
    have qcn : P⁻¹.val *ᵥ (M *ᵥ u1) = Pi.single 1 1 := qcl 1
    have qco : P⁻¹.val *ᵥ u2 = Pi.single 2 1 := qcl 2
    have qcv : P⁻¹.val *ᵥ (M *ᵥ u2) = Pi.single 3 1 := qcl 3
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hPj j]
    fin_cases j
    · have hB0 : B_mat *ᵥ Pi.single (0 : Fin 4) (1 : ZMod 2) = Pi.single 1 1 := by decide
      change P⁻¹.val *ᵥ (M *ᵥ u1) = B_mat *ᵥ Pi.single (0 : Fin 4) 1
      rw [hB0];exact qcn
    · have hB1 : B_mat *ᵥ Pi.single (1 : Fin 4) (1 : ZMod 2) = Pi.single 0 1 + Pi.single 1 1 := by
        decide
      change P⁻¹.val *ᵥ (M *ᵥ (M *ᵥ u1)) = B_mat *ᵥ Pi.single (1 : Fin 4) 1
      rw [hB1,qct,Matrix.mulVec_add,qcm,qcn]
    · have hB2 : B_mat *ᵥ Pi.single (2 : Fin 4) (1 : ZMod 2) = Pi.single 3 1 := by decide
      change P⁻¹.val *ᵥ (M *ᵥ u2) = B_mat *ᵥ Pi.single (2 : Fin 4) 1
      rw [hB2];exact qcv
    · have hB3 : B_mat *ᵥ Pi.single (3 : Fin 4) (1 : ZMod 2) = Pi.single 2 1 + Pi.single 3 1 := by
        decide
      change P⁻¹.val *ᵥ (M *ᵥ (M *ᵥ u2)) = B_mat *ᵥ Pi.single (3 : Fin 4) 1
      rw [hB3,qcu,Matrix.mulVec_add,qco,qcv]
  have zl : Matrix.trace M = 0 := by
    rw [← mr P M,hconj]
    decide
  rw [htr] at zl;exact absurd zl (by decide)
private lemma ni (M : M4) (htr : Matrix.trace M = 1)
    (hne : M * M ≠ M) :
    ∃ v : V4,∀ a b c : ZMod 2,a • v + b • (M *ᵥ v) + c • ((M * M) *ᵥ v) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  by_contra hnone
  push Not at hnone
  let K0 := nb (M * M)
  let K1 := nb ((M + 1) * (M + 1))
  let K2 := nb (M * M + M)
  let K3 := nb (M * M + M + 1)
  classical
  have qcw : ∀ v : V4,v ∈ K0 ∨ v ∈ K1 ∨ v ∈ K2 ∨ v ∈ K3 := by
    intro v
    obtain ⟨a,b,c,habc,hne0⟩ := hnone v
    have hM1 : (M + 1) * (M + 1) = M * M + 1 := by
      calc (M + 1) * (M + 1) = M * M + (M + M) + 1 := by
            simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one];abel
        _ = M * M + 1 := by rw [k0,add_zero]
    rcases db a with rfl | rfl <;> rcases db b with rfl | rfl <;>
      rcases db c with rfl | rfl
    · exact absurd rfl (hne0 rfl rfl)
    · left;change (M * M) *ᵥ v = 0;simpa using habc
    · left;change (M * M) *ᵥ v = 0
      simp only [zero_smul,one_smul,zero_add,add_zero] at habc
      rw [← Matrix.mulVec_mulVec,habc,Matrix.mulVec_zero]
    · right;right;left;change (M * M + M) *ᵥ v = 0
      simpa [Matrix.add_mulVec,add_comm] using habc
    · simp only [one_smul,zero_smul,add_zero] at habc
      left;change (M * M) *ᵥ v = 0;rw [habc,Matrix.mulVec_zero]
    · right;left;change ((M + 1) * (M + 1)) *ᵥ v = 0
      rw [hM1,Matrix.add_mulVec,Matrix.one_mulVec,add_comm]
      simpa using habc
    · right;right;left
      change (M * M + M) *ᵥ v = 0
      simp only [one_smul,zero_smul,add_zero] at habc
      have hMv : M *ᵥ v = v := ((mm v (M *ᵥ v)).mpr habc).symm
      rw [Matrix.add_mulVec,← Matrix.mulVec_mulVec,hMv,hMv,k3]
    · right;right;right
      change (M * M + M + 1) *ᵥ v = 0
      simp only [one_smul] at habc
      rw [Matrix.add_mulVec,Matrix.add_mulVec,Matrix.one_mulVec]
      calc (M * M) *ᵥ v + M *ᵥ v + v = v + M *ᵥ v + (M * M) *ᵥ v := by abel
        _ = 0 := habc
  have qcx : ((Finset.univ : Finset V4).filter (· ∈ K0)).card +
      ((Finset.univ : Finset V4).filter (· ∈ K1)).card +
      ((Finset.univ : Finset V4).filter (· ∈ K2)).card +
      ((Finset.univ : Finset V4).filter (· ∈ K3)).card ≥ 16 + 3 := by
    have hu : (Finset.univ : Finset V4) =
        (Finset.univ.filter (· ∈ K0)) ∪ (Finset.univ.filter (· ∈ K1)) ∪
        (Finset.univ.filter (· ∈ K2)) ∪ (Finset.univ.filter (· ∈ K3)) := by
      ext v
      simp only [Finset.mem_univ,Finset.mem_union,Finset.mem_filter,true_and,true_iff]
      rcases qcw v with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have qcy : ∀ K : AddSubgroup V4,(0 : V4) ∈ Finset.univ.filter (· ∈ K) := fun K =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,K.zero_mem⟩
    have qcz : ∀ A B : Finset V4,(0 : V4) ∈ A → (0 : V4) ∈ B →
        (A ∪ B).card + 1 ≤ A.card + B.card := fun A B hA hB => by
      have h0 : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨0,Finset.mem_inter.mpr ⟨hA,hB⟩⟩
      have hu' := Finset.card_union_add_card_inter A B
      omega
    have hc1 := qcz ((Finset.univ.filter (· ∈ K0)) ∪ (Finset.univ.filter (· ∈ K1)) ∪
        (Finset.univ.filter (· ∈ K2))) (Finset.univ.filter (· ∈ K3))
      (Finset.mem_union_left _ (Finset.mem_union_left _ (qcy K0))) (qcy K3)
    have hc2 := qcz ((Finset.univ.filter (· ∈ K0)) ∪ (Finset.univ.filter (· ∈ K1)))
        (Finset.univ.filter (· ∈ K2))
      (Finset.mem_union_left _ (qcy K0)) (qcy K2)
    have hc3 := qcz (Finset.univ.filter (· ∈ K0)) (Finset.univ.filter (· ∈ K1))
      (qcy K0) (qcy K1)
    rw [← hu,show (Finset.univ : Finset V4).card = 16 from by decide] at hc1
    omega
  rw [nc,nc,nc,
    nc] at qcx
  have qc0 : 5 ≤ Nat.card K0 ∨ 5 ≤ Nat.card K1 ∨ 5 ≤ Nat.card K2 ∨ 5 ≤ Nat.card K3 := by omega
  rcases qc0 with h0 | h1 | h2 | h3
  · obtain ⟨v,hv⟩ := nf M htr hne h0
    obtain ⟨a,b,c,habc,hne0⟩ := hnone v
    obtain ⟨rfl,rfl,rfl⟩ := hv a b c habc
    exact hne0 rfl rfl rfl
  · let M1 := M + 1
    have qbv : Matrix.trace M1 = 1 := by
      rw [Matrix.trace_add,show Matrix.trace (1 : M4) = 0 from by decide,add_zero,htr]
    have ue : M1 * M1 = M * M + 1 := by
      calc (M + 1) * (M + 1) = M * M + (M + M) + 1 := by
            simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one];abel
        _ = M * M + 1 := by rw [k0,add_zero]
    have qbw : M1 * M1 ≠ M1 := by
      intro heq;apply hne
      rw [ue] at heq
      calc M * M = (M * M + 1) + 1 := by rw [add_assoc,k0,add_zero]
        _ = (M + 1) + 1 := by rw [heq]
        _ = M := by rw [add_assoc,k0,add_zero]
    obtain ⟨v,hv⟩ := nf M1 qbv qbw h1
    obtain ⟨a,b,c,habc,hne0⟩ := hnone v
    have qbz : M1 *ᵥ v = M *ᵥ v + v := by simp [M1,Matrix.add_mulVec,Matrix.one_mulVec]
    have qb0 : (M1 * M1) *ᵥ v = (M * M) *ᵥ v + v := by
      simp [ue,Matrix.add_mulVec,Matrix.one_mulVec]
    have heq : (a + b + c) • v + b • (M1 *ᵥ v) + c • ((M1 * M1) *ᵥ v) = 0 := by
      rw [qbz,qb0]
      calc (a + b + c) • v + b • (M *ᵥ v + v) + c • ((M * M) *ᵥ v + v)
          = a • v + b • (M *ᵥ v) + c • ((M * M) *ᵥ v) + ((b • v + b • v) + (c • v + c • v)) := by
            rw [add_smul,add_smul,smul_add,smul_add];abel
        _ = 0 := by rw [habc,k3,k3,add_zero,add_zero]
    obtain ⟨habc0,rfl,rfl⟩ := hv (a + b + c) b c heq
    rw [add_zero,add_zero] at habc0;subst habc0;exact hne0 rfl rfl rfl
  · obtain ⟨v,hv⟩ := ng M htr hne h2
    obtain ⟨a,b,c,habc,hne0⟩ := hnone v
    obtain ⟨rfl,rfl,rfl⟩ := hv a b c habc
    exact hne0 rfl rfl rfl
  · exact nh M htr h3
private lemma nj (c0 c1 c2 c3 : V4)
  (hind : ∀ a b c d : ZMod 2,a • c0 + b • c1 + c • c2 + d • c3 = 0 →
   a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) (j : Fin 4) :
  (k5 c0 c1 c2 c3 hind).val *ᵥ Pi.single j (1 : ZMod 2) =
   ![c0,c1,c2,c3] j := by
 ext i;rw [mq,k6];rfl
private lemma nk (M : M4) (v : V4)
  (hv : ∀ a b c : ZMod 2,a • v + b • (M *ᵥ v) + c • ((M * M) *ᵥ v) = 0 → a = 0 ∧ b = 0 ∧ c = 0)
  (hv3 : M *ᵥ ((M * M) *ᵥ v) ∉ mu v (M *ᵥ v) ((M * M) *ᵥ v)) :
  Nat.card { L : GL4 // L.val * M = M * L.val } < 168 := by
 let v1 := M *ᵥ v
 let v2 := (M * M) *ᵥ v
 have hind4 := m3 hv hv3
 let P := k5 v v1 v2 (M *ᵥ v2) hind4
 have qc1 : ∀ (L : GL4) (hL : L.val * M = M * L.val),
   L.val *ᵥ v1 = M *ᵥ (L.val *ᵥ v) ∧ L.val *ᵥ v2 = (M * M) *ᵥ (L.val *ᵥ v) := fun L hL => by
  constructor
  ·
   dsimp only [v1];rw [Matrix.mulVec_mulVec,hL,← Matrix.mulVec_mulVec]
  ·
   dsimp only [v2];rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,hL,Matrix.mul_assoc,hL,
    ← Matrix.mul_assoc,← Matrix.mulVec_mulVec]
 have hinj : Function.Injective (fun L : { L : GL4 // L.val * M = M * L.val } => L.1.val *ᵥ v) := by
  rintro ⟨L1,hL1⟩ ⟨L2,hL2⟩ hveq
  have h12 : ∀ u : V4,L1.val *ᵥ u = L2.val *ᵥ u := fun u => by
   dsimp only at hveq
   have qc2 : L1.val *ᵥ v1 = L2.val *ᵥ v1 := by
    rw [(qc1 L1 hL1).1,(qc1 L2 hL2).1,hveq]
   have qc3 : L1.val *ᵥ v2 = L2.val *ᵥ v2 := by
    rw [(qc1 L1 hL1).2,(qc1 L2 hL2).2,hveq]
   have qc4 : L1.val *ᵥ (M *ᵥ v2) = L2.val *ᵥ (M *ᵥ v2) := by
    rw [Matrix.mulVec_mulVec,hL1,← Matrix.mulVec_mulVec,qc3,
     Matrix.mulVec_mulVec,← hL2,← Matrix.mulVec_mulVec]
   have y5 : ∀ j : Fin 4,L1.val *ᵥ (P.val *ᵥ Pi.single j 1) =
     L2.val *ᵥ (P.val *ᵥ Pi.single j 1) := fun j => by
    have hPj : P.val *ᵥ Pi.single j (1 : ZMod 2) = ![v,v1,v2,M *ᵥ v2] j :=
     nj v v1 v2 (M *ᵥ v2) hind4 j
    rw [hPj]
    fin_cases j
    ·
     exact hveq
    ·
     exact qc2
    ·
     exact qc3
    ·
     exact qc4
   have qc5 : L1.val * P.val = L2.val * P.val := Matrix.ext_of_mulVec_single fun j => by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec];exact y5 j
   have qc6 : L1.val = L2.val := by
    have := congrArg (· * P⁻¹.val) qc5
    rw [Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one,
     Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one] at this
    exact this
   rw [qc6]
  exact Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun j => h12 _))
 have hle := Nat.card_le_card_of_injective _ hinj
 rw [show Nat.card V4 = 16 from by simp [Nat.card_eq_fintype_card]] at hle
 omega
private lemma nl (M : M4) (v : V4)
    (hv : ∀ a b c : ZMod 2,a • v + b • (M *ᵥ v) + c • ((M * M) *ᵥ v) = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    ∃ (w : V4) (lam : ZMod 2),w ∉ mu v (M *ᵥ v) ((M * M) *ᵥ v) ∧
      (M + lam • 1) *ᵥ w ∈ mu v (M *ᵥ v) ((M * M) *ᵥ v) ∧
      Nat.card (nb (M + lam • 1)) ≤ 4 := by
  let v1 := M *ᵥ v
  let v2 := (M * M) *ᵥ v
  let U := mu v v1 v2
  have qc7 : U.card = 8 := mx v v1 v2 hv
  have qbi : ∃ w : V4,w ∉ U := by
    by_contra hnone;push Not at hnone
    have qbh : U = Finset.univ := Finset.eq_univ_iff_forall.mpr hnone
    have := congrArg Finset.card qbh
    rw [qc7,show (Finset.univ : Finset V4).card = 16 from by decide] at this
    omega
  obtain ⟨w,hw⟩ := qbi
  let qc8 : AddSubgroup V4 :=
    { carrier := (U : Set V4)
      zero_mem' := Finset.mem_image.mpr ⟨(0,0,0),Finset.mem_univ _,by simp⟩
      add_mem' := fun {x y} hx hy => by
        obtain ⟨⟨a1,b1,c1⟩,_,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨⟨a2,b2,c2⟩,_,rfl⟩ := Finset.mem_image.mp hy
        refine Finset.mem_image.mpr ⟨(a1 + a2,b1 + b2,c1 + c2),Finset.mem_univ _,?_⟩
        ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
      neg_mem' := fun {x} hx => by rw [mo];exact hx }
  have hU_sub_card : Nat.card qc8 = 8 := by
    classical
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_finset' U (p := (· ∈ qc8)) (fun _ => Iff.rfl)).trans qc7
  rcases na qc8 (by omega) with h16 | ⟨_,hcov⟩
  · omega
  have qc9 : ∃ lam : ZMod 2,(M + lam • 1) *ᵥ w ∈ U := by
    rcases hcov w hw (M *ᵥ w) with h | h
    · exact ⟨0,by simpa using (show M *ᵥ w ∈ U from h)⟩
    · exact ⟨1,by simpa [Matrix.add_mulVec,Matrix.one_mulVec] using (show M *ᵥ w + w ∈ U from h)⟩
  obtain ⟨lam,qc9⟩ := qc9
  let N := M + lam • 1
  let K_ker := nb N
  have qda : Nat.card K_ker ≤ 4 := by
    let imN := nd N
    have him_ge4 : 4 ≤ Nat.card imN := by
      let f2 : ZMod 2 × ZMod 2 → imN := fun (a,b) =>
        ⟨a • (N *ᵥ v) + b • (N *ᵥ v1),
          ⟨a • v + b • v1,by dsimp only;rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]⟩⟩
      have qdb : Function.Injective f2 := by
        intro ⟨a1,b1⟩ ⟨a2,b2⟩ h
        have hv_eq := congrArg Subtype.val h
        rw [mm] at hv_eq
        have h0 : (a1 + a2) • (N *ᵥ v) + (b1 + b2) • (N *ᵥ v1) = 0 := by
          calc (a1 + a2) • (N *ᵥ v) + (b1 + b2) • (N *ᵥ v1)
              = (a1 • (N *ᵥ v) + b1 • (N *ᵥ v1)) + (a2 • (N *ᵥ v) + b2 • (N *ᵥ v1)) := by
                ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
            _ = 0 := hv_eq
        have qdc : (a1 + a2) • (M *ᵥ v + lam • v) + (b1 + b2) • ((M * M) *ᵥ v + lam • (M *ᵥ v)) = 0 := by
          simpa only [N,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,v1,
            ← Matrix.mulVec_mulVec] using h0
        have qcc : ((a1 + a2) * lam) • v + ((a1 + a2) + (b1 + b2) * lam) • v1 +
            (b1 + b2) • v2 = 0 := by
          calc ((a1 + a2) * lam) • v + ((a1 + a2) + (b1 + b2) * lam) • v1 + (b1 + b2) • v2
              = (a1 + a2) • (v1 + lam • v) + (b1 + b2) • (v2 + lam • v1) := by
                ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
            _ = 0 := qdc
        obtain ⟨h_l,h_m,h_r⟩ := hv _ _ _ qcc
        rw [h_r,zero_mul,add_zero] at h_m
        have hsub : ∀ x y : ZMod 2,x + y = 0 → x = y := fun x y e => by revert x y e;decide
        exact Prod.ext (hsub _ _ h_m) (hsub _ _ h_r)
      have hle := Nat.card_le_card_of_injective f2 qdb
      rwa [Nat.card_prod,show Nat.card (ZMod 2) = 2 from by simp [Nat.card_eq_fintype_card]] at hle
    classical
    let sec : imN → V4 := fun y => Classical.choose y.2
    have qdd : ∀ y : imN,N *ᵥ sec y = y.1 := fun y => Classical.choose_spec y.2
    let phi : imN × K_ker → V4 := fun ⟨y,k⟩ => sec y + k.1
    have qde : Function.Injective phi := by
      rintro ⟨y1,k1⟩ ⟨y2,k2⟩ h
      have hNy := congrArg (N *ᵥ ·) h
      have hk1 : N *ᵥ k1.1 = 0 := k1.2
      have hk2 : N *ᵥ k2.1 = 0 := k2.2
      simp only [phi,Matrix.mulVec_add,qdd,hk1,hk2,add_zero] at hNy
      have hy : y1 = y2 := Subtype.ext hNy
      subst hy
      have hk : k1.1 = k2.1 := by
        dsimp only [phi] at h
        have hsub := congrArg (· + sec y1) h
        rwa [add_comm (sec y1) k1.1,add_assoc,k3,add_zero,
          add_comm (sec y1) k2.1,add_assoc,k3,add_zero] at hsub
      exact Prod.ext rfl (Subtype.ext hk)
    have hle16 := Nat.card_le_card_of_injective phi qde
    rw [Nat.card_prod,show Nat.card V4 = 16 from by simp [Nat.card_eq_fintype_card]] at hle16
    nlinarith
  exact ⟨w,lam,hw,qc9,qda⟩
private lemma nm (M : M4) (v w : V4)
  (hv : ∀ a b c : ZMod 2,a • v + b • (M *ᵥ v) + c • ((M * M) *ᵥ v) = 0 → a = 0 ∧ b = 0 ∧ c = 0)
  (hw : w ∉ mu v (M *ᵥ v) ((M * M) *ᵥ v))
  (L1 L2 : { L : GL4 // L.val * M = M * L.val })
  (hveq : L1.1.val *ᵥ v = L2.1.val *ᵥ v)
  (hweq : L1.1.val *ᵥ w = L2.1.val *ᵥ w) : L1 = L2 := by
 have hind4 := m3 hv hw
 let P := k5 v (M *ᵥ v) ((M * M) *ᵥ v) w hind4
 have qc2 : L1.1.val *ᵥ (M *ᵥ v) = L2.1.val *ᵥ (M *ᵥ v) := by
  rw [Matrix.mulVec_mulVec,L1.2,← Matrix.mulVec_mulVec,hveq,
   Matrix.mulVec_mulVec,← L2.2,← Matrix.mulVec_mulVec]
 have qc3 : L1.1.val *ᵥ ((M * M) *ᵥ v) = L2.1.val *ᵥ ((M * M) *ᵥ v) := by
  rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,L1.2,Matrix.mul_assoc,L1.2,
   ← Matrix.mul_assoc,← Matrix.mulVec_mulVec,hveq,
   ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
   Matrix.mulVec_mulVec v M L2.1.val,← L2.2,← Matrix.mulVec_mulVec,
   Matrix.mulVec_mulVec (M *ᵥ v) M L2.1.val,← L2.2,← Matrix.mulVec_mulVec]
 have y5 : ∀ j : Fin 4,L1.1.val *ᵥ (P.val *ᵥ Pi.single j 1) =
   L2.1.val *ᵥ (P.val *ᵥ Pi.single j 1) := fun j => by
  have hPj : P.val *ᵥ Pi.single j (1 : ZMod 2) = ![v,M *ᵥ v,(M * M) *ᵥ v,w] j :=
   nj v (M *ᵥ v) ((M * M) *ᵥ v) w hind4 j
  rw [hPj]
  fin_cases j
  ·
   exact hveq
  ·
   exact qc2
  ·
   exact qc3
  ·
   exact hweq
 have qc5 : L1.1.val * P.val = L2.1.val * P.val := Matrix.ext_of_mulVec_single fun j => by
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec];exact y5 j
 exact Subtype.ext (Units.ext (by
  have := congrArg (· * P⁻¹.val) qc5
  rw [Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one,
   Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one] at this
  exact this))
private lemma nn (M : M4) (v w : V4) (lam : ZMod 2)
    (qc9 : (M + lam • 1) *ᵥ w ∈ mu v (M *ᵥ v) ((M * M) *ᵥ v))
    (L1 L2 : { L : GL4 // L.val * M = M * L.val })
    (hveq : L1.1.val *ᵥ v = L2.1.val *ᵥ v) :
    L1.1.val *ᵥ w + L2.1.val *ᵥ w ∈ nb (M + lam • 1) := by
  change (M + lam • 1) *ᵥ (L1.1.val *ᵥ w + L2.1.val *ᵥ w) = 0
  have hNL : ∀ L' : { L : GL4 // L.val * M = M * L.val },
      L'.1.val * (M + lam • 1) = (M + lam • 1) * L'.1.val := fun ⟨L',hL'⟩ => by
    simp only [Matrix.mul_add,Matrix.add_mul,hL',Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul]
  have qdf : L1.1.val *ᵥ ((M + lam • 1) *ᵥ w) = L2.1.val *ᵥ ((M + lam • 1) *ᵥ w) := by
    obtain ⟨⟨a,b,c⟩,_,habc⟩ := Finset.mem_image.mp qc9
    have qc2 : L1.1.val *ᵥ (M *ᵥ v) = L2.1.val *ᵥ (M *ᵥ v) := by
      rw [Matrix.mulVec_mulVec,L1.2,← Matrix.mulVec_mulVec,hveq,
        Matrix.mulVec_mulVec,← L2.2,← Matrix.mulVec_mulVec]
    have qc3 : L1.1.val *ᵥ ((M * M) *ᵥ v) = L2.1.val *ᵥ ((M * M) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,L1.2,Matrix.mul_assoc,L1.2,
        ← Matrix.mul_assoc,← Matrix.mulVec_mulVec,hveq,
        ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec v M L2.1.val,← L2.2,← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (M *ᵥ v) M L2.1.val,← L2.2,← Matrix.mulVec_mulVec]
    rw [← habc]
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,hveq,qc2,qc3]
  calc (M + lam • 1) *ᵥ (L1.1.val *ᵥ w + L2.1.val *ᵥ w)
      = ((M + lam • 1) * L1.1.val) *ᵥ w + ((M + lam • 1) * L2.1.val) *ᵥ w := by
        rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    _ = (L1.1.val * (M + lam • 1)) *ᵥ w + (L2.1.val * (M + lam • 1)) *ᵥ w := by
        rw [← hNL L1,← hNL L2]
    _ = L1.1.val *ᵥ ((M + lam • 1) *ᵥ w) + L2.1.val *ᵥ ((M + lam • 1) *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    _ = 0 := by rw [qdf,k3]
private lemma np (M : M4) (v w : V4) (lam : ZMod 2)
    (hv : ∀ a b c : ZMod 2,a • v + b • (M *ᵥ v) + c • ((M * M) *ᵥ v) = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hw : w ∉ mu v (M *ᵥ v) ((M * M) *ᵥ v))
    (qc9 : (M + lam • 1) *ᵥ w ∈ mu v (M *ᵥ v) ((M * M) *ᵥ v)) :
    Nat.card { L : GL4 // L.val * M = M * L.val } ≤ 16 * Nat.card (nb (M + lam • 1)) := by
  classical
  let C_M := { L : GL4 // L.val * M = M * L.val }
  let K := nb (M + lam • 1)
  let _instCM : Fintype C_M := Fintype.ofFinite C_M
  let _instK : Fintype K := Fintype.ofFinite K
  let _instFib : ∀ u : V4,Fintype { L : C_M // L.1.val *ᵥ v = u } := fun _ => Fintype.ofFinite _
  have qdg : ∀ u : V4,Fintype.card { L : C_M // L.1.val *ᵥ v = u } ≤ Fintype.card K := fun u => by
    rcases isEmpty_or_nonempty { L : C_M // L.1.val *ᵥ v = u } with hempty | ⟨⟨L0,hL0⟩⟩
    · rw [Fintype.card_eq_zero];exact Nat.zero_le _
    · let f : { L : C_M // L.1.val *ᵥ v = u } → K := fun ⟨L,hL⟩ =>
        ⟨L.1.val *ᵥ w + L0.1.val *ᵥ w,
          nn M v w lam qc9 L L0 (hL.trans hL0.symm)⟩
      have qdh : Function.Injective f := fun ⟨L1,hL1⟩ ⟨L2,hL2⟩ heq => by
        have qdi : L1.1.val *ᵥ w + L0.1.val *ᵥ w = L2.1.val *ᵥ w + L0.1.val *ᵥ w :=
          congrArg Subtype.val heq
        exact Subtype.ext (nm M v w hv hw L1 L2
          (hL1.trans hL2.symm) (add_right_cancel qdi))
      exact Fintype.card_le_of_injective f qdh
  have qdj : Fintype.card C_M = ∑ u : V4,Fintype.card { L : C_M // L.1.val *ᵥ v = u } := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (fun L : C_M => L.1.val *ᵥ v)).symm
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,qdj]
  calc ∑ u : V4,Fintype.card { L : C_M // L.1.val *ᵥ v = u }
      ≤ ∑ _ : V4,Fintype.card K := Finset.sum_le_sum fun u _ => qdg u
    _ = 16 * Fintype.card K := by
        rw [Finset.sum_const,Finset.card_univ,show Fintype.card V4 = 16 from by decide,smul_eq_mul]
private lemma nq (M : M4) (htr : Matrix.trace M = 1)
  (qei : 168 ≤ Nat.card { L : GL4 // L.val * M = M * L.val }) : M * M = M := by
 by_contra hne
 obtain ⟨v,hv⟩ := ni M htr hne
 by_cases hv3 : M *ᵥ ((M * M) *ᵥ v) ∉ mu v (M *ᵥ v) ((M * M) *ᵥ v)
 ·
  have hlt := nk M v hv hv3
  omega
 ·
  obtain ⟨w,lam,hw,qc9,qda⟩ := nl M v hv
  have hle := np M v w lam hv hw qc9
  omega
private lemma nr (M : M4) (htr : Matrix.trace M = 1)
    (hidem : M * M = M) :
    ∃ P : GL4,P.val * E00 * P⁻¹.val = M ∨ P.val * (E00 + 1) * P⁻¹.val = M := by
  suffices hrank1 : ∀ N : M4,N * N = N → Matrix.trace N = 1 →
      Nat.card (nd N) ≤ 2 →
      ∃ P : GL4,P.val * E00 * P⁻¹.val = N by
    let imM := nd M
    have qbc : Nat.card imM ∣ 16 := by
      have hmul := AddSubgroup.card_mul_index imM
      rw [show Nat.card V4 = 16 from by simp [Nat.card_eq_fintype_card]] at hmul
      exact ⟨imM.index,hmul.symm⟩
    have hle16 : Nat.card imM ≤ 16 := Nat.le_of_dvd (by decide) qbc
    have h0 : 0 < Nat.card imM := Nat.card_pos
    have qdk : Nat.card imM = 1 ∨ Nat.card imM = 2 ∨ Nat.card imM = 4 ∨
        Nat.card imM = 8 ∨ Nat.card imM = 16 := by
      interval_cases h : Nat.card imM <;> simp_all
    rcases qdk with h1 | h2 | h4 | h8 | h16
    · exfalso
      have vq : imM = ⊥ := AddSubgroup.eq_bot_of_card_eq imM (by simpa [Nat.card_eq_fintype_card] using h1)
      have hM0 : M = 0 := Matrix.ext_of_mulVec_single fun j => by
        have hm : M *ᵥ Pi.single j (1 : ZMod 2) ∈ imM := ⟨Pi.single j 1,rfl⟩
        rw [vq,AddSubgroup.mem_bot] at hm;rw [hm,Matrix.zero_mulVec]
      rw [hM0,Matrix.trace_zero] at htr;exact absurd htr (by decide)
    · obtain ⟨P,hP⟩ := hrank1 M hidem htr (le_of_eq h2)
      exact ⟨P,Or.inl hP⟩
    · exfalso
      classical
      have qcd : ((Finset.univ : Finset V4).filter (· ∈ imM)).card = 4 := by
        rw [nc,h4]
      have qdl : ∃ e0 ∈ imM,e0 ≠ 0 := by
        by_contra hnone;push Not at hnone
        have hsub : (Finset.univ : Finset V4).filter (· ∈ imM) ⊆ {0} := fun x hx =>
          Finset.mem_singleton.mpr (hnone x (Finset.mem_filter.mp hx).2)
        have := (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
        omega
      obtain ⟨e0,he0_mem,he0_ne⟩ := qdl
      have qce : ∃ e1 ∈ imM,e1 ∉ ms e0 := by
        by_contra hnone;push Not at hnone
        have hsub : (Finset.univ : Finset V4).filter (· ∈ imM) ⊆ ms e0 := fun x hx =>
          hnone x (Finset.mem_filter.mp hx).2
        have := (Finset.card_le_card hsub).trans (by rw [mv e0 he0_ne])
        omega
      obtain ⟨e1,he1_mem,he1_not⟩ := qce
      have hind2 := my he0_ne he1_not
      let kerM := nb M
      have qdm : 4 ≤ Nat.card kerM := by
        let f : V4 → kerM := fun x => ⟨x + M *ᵥ x,by
          change M *ᵥ (x + M *ᵥ x) = 0
          rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,hidem,k3]⟩
        let phi : imM × kerM → V4 := fun ⟨y,k⟩ => y.1 + k.1
        have qde : Function.Injective phi := by
          rintro ⟨⟨y1,hy1⟩,⟨k1,hk1⟩⟩ ⟨⟨y2,hy2⟩,⟨k2,hk2⟩⟩ h
          have hM1 : M *ᵥ y1 = y1 := by obtain ⟨x,rfl⟩ := hy1;rw [Matrix.mulVec_mulVec,hidem]
          have hM2 : M *ᵥ y2 = y2 := by obtain ⟨x,rfl⟩ := hy2;rw [Matrix.mulVec_mulVec,hidem]
          have hMy := congrArg (M *ᵥ ·) h
          simp only [phi,Matrix.mulVec_add,hM1,hM2,show M *ᵥ k1 = 0 from hk1,
            show M *ᵥ k2 = 0 from hk2,add_zero] at hMy
          subst hMy
          have hk : k1 = k2 := by
            have := congrArg (y1 + ·) h
            simpa only [phi,← add_assoc,k3,zero_add] using this
          exact Prod.ext rfl (Subtype.ext hk)
        have qdn : Function.Surjective phi := fun x =>
          ⟨(⟨M *ᵥ x,⟨x,rfl⟩⟩,f x),by
            dsimp only [phi,f]
            rw [add_comm (M *ᵥ x) _,add_assoc,k3,add_zero]⟩
        have h16 : Nat.card imM * Nat.card kerM = 16 := by
          rw [← Nat.card_prod,Nat.card_congr (Equiv.ofBijective phi ⟨qde,qdn⟩),
            show Nat.card V4 = 16 from by simp [Nat.card_eq_fintype_card]]
        rw [h4] at h16;omega
      have qdo : 4 ≤ ((Finset.univ : Finset V4).filter (· ∈ kerM)).card := by
        rw [nc];exact qdm
      have qag : ∃ e2 ∈ kerM,e2 ≠ 0 := by
        by_contra hnone;push Not at hnone
        have hsub : (Finset.univ : Finset V4).filter (· ∈ kerM) ⊆ {0} := fun x hx =>
          Finset.mem_singleton.mpr (hnone x (Finset.mem_filter.mp hx).2)
        have := (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
        omega
      obtain ⟨e2,he2_mem,he2_ne⟩ := qag
      have qah : ∃ e3 ∈ kerM,e3 ∉ ms e2 := by
        by_contra hnone;push Not at hnone
        have hsub : (Finset.univ : Finset V4).filter (· ∈ kerM) ⊆ ms e2 := fun x hx =>
          hnone x (Finset.mem_filter.mp hx).2
        have := (Finset.card_le_card hsub).trans (by rw [mv e2 he2_ne])
        omega
      obtain ⟨e3,he3_mem,he3_not⟩ := qah
      have hind2k := my he2_ne he3_not
      have qdp : M *ᵥ e0 = e0 := by obtain ⟨x,rfl⟩ := he0_mem;rw [Matrix.mulVec_mulVec,hidem]
      have qdq : M *ᵥ e1 = e1 := by obtain ⟨x,rfl⟩ := he1_mem;rw [Matrix.mulVec_mulVec,hidem]
      have qdr : M *ᵥ e2 = 0 := he2_mem
      have qds : M *ᵥ e3 = 0 := he3_mem
      have hind4 : ∀ a b c d : ZMod 2,a • e0 + b • e1 + c • e2 + d • e3 = 0 →
          a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := fun a b c d habcd => by
        have hM_app := congrArg (M *ᵥ ·) habcd
        simp only [Matrix.mulVec_add,Matrix.mulVec_smul,qdp,qdq,qdr,qds,
          smul_zero,add_zero,Matrix.mulVec_zero] at hM_app
        obtain ⟨ha,hb⟩ := hind2 a b hM_app
        rw [ha,hb,zero_smul,zero_smul,zero_add,zero_add] at habcd
        obtain ⟨hc,hd⟩ := hind2k c d habcd
        exact ⟨ha,hb,hc,hd⟩
      let P := k5 e0 e1 e2 e3 hind4
      let D_mat : M4 := !![1,0,0,0;0,1,0,0;0,0,0,0;0,0,0,0]
      have hconj : P⁻¹.val * M * P.val = D_mat := by
        apply Matrix.ext_of_mulVec_single;intro j
        have hPj : ∀ j' : Fin 4,P.val *ᵥ Pi.single j' (1 : ZMod 2) = ![e0,e1,e2,e3] j' := fun j' => by
          ext i;rw [mq];simp [P,k6]
        have qcl : ∀ j' : Fin 4,P⁻¹.val *ᵥ (![e0,e1,e2,e3] j') = Pi.single j' 1 := fun j' => by
          rw [← hPj j',Matrix.mulVec_mulVec,← Units.val_mul,inv_mul_cancel,
            Units.val_one,Matrix.one_mulVec]
        have qcm : P⁻¹.val *ᵥ e0 = Pi.single 0 1 := qcl 0
        have qcn : P⁻¹.val *ᵥ e1 = Pi.single 1 1 := qcl 1
        rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hPj j]
        fin_cases j
        · have hD : D_mat *ᵥ Pi.single (0 : Fin 4) (1 : ZMod 2) = Pi.single 0 1 := by decide
          change P⁻¹.val *ᵥ (M *ᵥ e0) = D_mat *ᵥ Pi.single (0 : Fin 4) 1
          rw [hD,qdp,qcm]
        · have hD : D_mat *ᵥ Pi.single (1 : Fin 4) (1 : ZMod 2) = Pi.single 1 1 := by decide
          change P⁻¹.val *ᵥ (M *ᵥ e1) = D_mat *ᵥ Pi.single (1 : Fin 4) 1
          rw [hD,qdq,qcn]
        · have hD : D_mat *ᵥ Pi.single (2 : Fin 4) (1 : ZMod 2) = 0 := by decide
          change P⁻¹.val *ᵥ (M *ᵥ e2) = D_mat *ᵥ Pi.single (2 : Fin 4) 1
          rw [hD,qdr,Matrix.mulVec_zero]
        · have hD : D_mat *ᵥ Pi.single (3 : Fin 4) (1 : ZMod 2) = 0 := by decide
          change P⁻¹.val *ᵥ (M *ᵥ e3) = D_mat *ᵥ Pi.single (3 : Fin 4) 1
          rw [hD,qds,Matrix.mulVec_zero]
      have zl : Matrix.trace M = 0 := by
        rw [← mr P M,hconj];decide
      rw [htr] at zl;exact absurd zl (by decide)
    · let N := M + 1
      have hNN : N * N = N := by
        calc (M + 1) * (M + 1) = (M * M + M) + (M + 1) := by
              simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
          _ = M + 1 := by
              rw [hidem,k0,zero_add]
      have qdt : Matrix.trace N = 1 := by
        rw [Matrix.trace_add,show Matrix.trace (1 : M4) = 0 from by decide,add_zero,htr]
      let imN_sub := nd N
      have qdu : Nat.card imN_sub ≤ 2 := by
        let kerN := nb N
        have qdv : ∀ y : V4,y ∈ imN_sub →
            y ∈ nb M := fun y ⟨x,hx⟩ => by
          rw [← hx]
          change M *ᵥ ((M + 1) *ᵥ x) = 0
          rw [Matrix.mulVec_mulVec,Matrix.mul_add,hidem,Matrix.mul_one,k0,
            Matrix.zero_mulVec]
        let kerM := nb M
        have hkerM_card : Nat.card kerM = 2 := by
          let phi : imM × kerM → V4 := fun ⟨y,k⟩ => y.1 + k.1
          have qde : Function.Injective phi := by
            rintro ⟨⟨y1,hy1⟩,⟨k1,hk1⟩⟩ ⟨⟨y2,hy2⟩,⟨k2,hk2⟩⟩ h
            have hM1 : M *ᵥ y1 = y1 := by obtain ⟨x,rfl⟩ := hy1;rw [Matrix.mulVec_mulVec,hidem]
            have hM2 : M *ᵥ y2 = y2 := by obtain ⟨x,rfl⟩ := hy2;rw [Matrix.mulVec_mulVec,hidem]
            have hMy := congrArg (M *ᵥ ·) h
            simp only [phi,Matrix.mulVec_add,hM1,hM2,show M *ᵥ k1 = 0 from hk1,
              show M *ᵥ k2 = 0 from hk2,add_zero] at hMy
            subst hMy
            have hk : k1 = k2 := by
              have := congrArg (y1 + ·) h
              simpa only [phi,← add_assoc,k3,zero_add] using this
            exact Prod.ext rfl (Subtype.ext hk)
          have qdn : Function.Surjective phi := fun x =>
            ⟨(⟨M *ᵥ x,⟨x,rfl⟩⟩,⟨x + M *ᵥ x,by
              change M *ᵥ (x + M *ᵥ x) = 0
              rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,hidem,k3]⟩),
              by dsimp only [phi];rw [add_comm (M *ᵥ x) _,add_assoc,k3,add_zero]⟩
          have h16 : Nat.card imM * Nat.card kerM = 16 := by
            rw [← Nat.card_prod,Nat.card_congr (Equiv.ofBijective phi ⟨qde,qdn⟩),
              show Nat.card V4 = 16 from by simp [Nat.card_eq_fintype_card]]
          rw [h8] at h16;omega
        have hinj : Function.Injective (fun y : imN_sub =>
            (⟨y.1,qdv y.1 y.2⟩ : kerM)) := fun a b h =>
          Subtype.ext (congrArg (Subtype.val : kerM → V4) h)
        exact (Nat.card_le_card_of_injective _ hinj).trans hkerM_card.le
      obtain ⟨P,hP⟩ := hrank1 N hNN qdt qdu
      refine ⟨P,Or.inr ?_⟩
      calc P.val * (E00 + 1) * P⁻¹.val
          = P.val * E00 * P⁻¹.val + P.val * P⁻¹.val := by
            simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one]
        _ = (M + 1) + 1 := by
            rw [hP,← Units.val_mul,mul_inv_cancel,Units.val_one]
        _ = M := by rw [add_assoc,k0,add_zero]
    · exfalso
      have qbh : imM = ⊤ := AddSubgroup.eq_top_of_card_eq imM (by
        simpa [Nat.card_eq_fintype_card] using h16)
      have hM1 : M = 1 := Matrix.ext_of_mulVec_single fun j => by
        have hm : Pi.single j (1 : ZMod 2) ∈ imM := by rw [qbh];trivial
        obtain ⟨x,hx⟩ := hm
        dsimp only [imM,nd] at hx
        rw [← hx,Matrix.mulVec_mulVec,hidem,hx,Matrix.one_mulVec]
      rw [hM1,show Matrix.trace (1 : M4) = 0 from by decide] at htr;exact absurd htr (by decide)
  intro N hNN qdt himN
  let kerN := nb N
  let imN_sub := nd N
  have qdw : Function.Bijective (fun p : imN_sub × kerN => p.1.1 + p.2.1) := by
    constructor
    · rintro ⟨⟨y1,hy1⟩,⟨k1,hk1⟩⟩ ⟨⟨y2,hy2⟩,⟨k2,hk2⟩⟩ h
      have hN1 : N *ᵥ y1 = y1 := by obtain ⟨x,rfl⟩ := hy1;rw [Matrix.mulVec_mulVec,hNN]
      have hN2 : N *ᵥ y2 = y2 := by obtain ⟨x,rfl⟩ := hy2;rw [Matrix.mulVec_mulVec,hNN]
      have hNy := congrArg (N *ᵥ ·) h
      simp only [Matrix.mulVec_add,hN1,hN2,show N *ᵥ k1 = 0 from hk1,
        show N *ᵥ k2 = 0 from hk2,add_zero] at hNy
      subst hNy
      have hk : k1 = k2 := by
        have := congrArg (y1 + ·) h
        simpa only [← add_assoc,k3,zero_add] using this
      exact Prod.ext rfl (Subtype.ext hk)
    · intro x
      exact ⟨(⟨N *ᵥ x,⟨x,rfl⟩⟩,⟨x + N *ᵥ x,by
        change N *ᵥ (x + N *ᵥ x) = 0
        rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,hNN,k3]⟩),
        by dsimp only;rw [add_comm (N *ᵥ x) _,add_assoc,k3,add_zero]⟩
  have h16 : Nat.card imN_sub * Nat.card kerN = 16 := by
    rw [← Nat.card_prod,Nat.card_congr (Equiv.ofBijective _ qdw),
      show Nat.card V4 = 16 from by simp [Nat.card_eq_fintype_card]]
  have qdl : ∃ e0 ∈ imN_sub,e0 ≠ 0 := by
    by_contra hnone;push Not at hnone
    have hN0 : N = 0 := Matrix.ext_of_mulVec_single fun j => by
      have hm := hnone (N *ᵥ Pi.single j 1) ⟨Pi.single j 1,rfl⟩
      rw [hm,Matrix.zero_mulVec]
    rw [hN0,Matrix.trace_zero] at qdt;exact absurd qdt (by decide)
  obtain ⟨e0,he0_mem,he0_ne⟩ := qdl
  have qdx : Nat.card imN_sub = 2 := by
    have hge2 : 2 ≤ Nat.card imN_sub := by
      let f : Bool → imN_sub := fun b => if b then ⟨e0,he0_mem⟩ else 0
      have hinj : Function.Injective f := fun b1 b2 h => by
        cases b1 <;> cases b2
        · rfl
        · exact absurd (congrArg Subtype.val h).symm he0_ne
        · exact absurd (congrArg Subtype.val h) he0_ne
        · rfl
      have hle := Nat.card_le_card_of_injective f hinj
      simpa [Nat.card_eq_fintype_card] using hle
    have zq : Nat.card imN_sub ≤ 2 := himN
    omega
  have qdy : Nat.card kerN = 8 := by rw [qdx] at h16;omega
  classical
  have qdo : ((Finset.univ : Finset V4).filter (· ∈ kerN)).card = 8 := by
    rw [nc];exact qdy
  have qce : ∃ e1 ∈ kerN,e1 ≠ 0 := by
    by_contra hnone;push Not at hnone
    have hsub : (Finset.univ : Finset V4).filter (· ∈ kerN) ⊆ {0} := fun x hx =>
      Finset.mem_singleton.mpr (hnone x (Finset.mem_filter.mp hx).2)
    have := (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
    omega
  obtain ⟨e1,he1_mem,he1_ne⟩ := qce
  have qag : ∃ e2 ∈ kerN,e2 ∉ ms e1 := by
    by_contra hnone;push Not at hnone
    have hsub : (Finset.univ : Finset V4).filter (· ∈ kerN) ⊆ ms e1 := fun x hx =>
      hnone x (Finset.mem_filter.mp hx).2
    have := (Finset.card_le_card hsub).trans (by rw [mv e1 he1_ne])
    omega
  obtain ⟨e2,he2_mem,he2_not⟩ := qag
  have hind2 := my he1_ne he2_not
  have qah : ∃ e3 ∈ kerN,e3 ∉ mt e1 e2 := by
    by_contra hnone;push Not at hnone
    have hsub : (Finset.univ : Finset V4).filter (· ∈ kerN) ⊆ mt e1 e2 := fun x hx =>
      hnone x (Finset.mem_filter.mp hx).2
    have := (Finset.card_le_card hsub).trans (by rw [mw e1 e2 hind2])
    omega
  obtain ⟨e3,he3_mem,he3_not⟩ := qah
  have hind3 := mz hind2 he3_not
  have qdz : N *ᵥ e0 = e0 := by obtain ⟨x,rfl⟩ := he0_mem;rw [Matrix.mulVec_mulVec,hNN]
  have qd0 : N *ᵥ e1 = 0 := he1_mem
  have qd1 : N *ᵥ e2 = 0 := he2_mem
  have qd2 : N *ᵥ e3 = 0 := he3_mem
  have hind4 : ∀ a b c d : ZMod 2,a • e0 + b • e1 + c • e2 + d • e3 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := fun a b c d habcd => by
    have hN_app := congrArg (N *ᵥ ·) habcd
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul,qdz,qd0,qd1,qd2,
      smul_zero,add_zero,Matrix.mulVec_zero] at hN_app
    have ha : a = 0 := by
      rcases db a with rfl | rfl
      · rfl
      · simp only [one_smul] at hN_app;exact absurd hN_app he0_ne
    rw [ha,zero_smul,zero_add] at habcd
    obtain ⟨hb,hc,hd⟩ := hind3 b c d habcd
    exact ⟨ha,hb,hc,hd⟩
  let P := k5 e0 e1 e2 e3 hind4
  have hPE : P.val * E00 = N * P.val := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have hPj : ∀ j' : Fin 4,P.val *ᵥ Pi.single j' (1 : ZMod 2) = ![e0,e1,e2,e3] j' := fun j' =>
      nj e0 e1 e2 e3 hind4 j'
    have hP0 : P.val *ᵥ Pi.single (0 : Fin 4) 1 = e0 := hPj 0
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hPj j]
    fin_cases j
    · have hE0 : E00 *ᵥ Pi.single (0 : Fin 4) (1 : ZMod 2) = Pi.single 0 1 := by rw [E00];decide
      change P.val *ᵥ (E00 *ᵥ Pi.single (0 : Fin 4) 1) = N *ᵥ e0
      rw [hE0,hP0,qdz]
    · have hE1 : E00 *ᵥ Pi.single (1 : Fin 4) (1 : ZMod 2) = 0 := by rw [E00];decide
      change P.val *ᵥ (E00 *ᵥ Pi.single (1 : Fin 4) 1) = N *ᵥ e1
      rw [hE1,Matrix.mulVec_zero,qd0]
    · have hE2 : E00 *ᵥ Pi.single (2 : Fin 4) (1 : ZMod 2) = 0 := by rw [E00];decide
      change P.val *ᵥ (E00 *ᵥ Pi.single (2 : Fin 4) 1) = N *ᵥ e2
      rw [hE2,Matrix.mulVec_zero,qd1]
    · have hE3 : E00 *ᵥ Pi.single (3 : Fin 4) (1 : ZMod 2) = 0 := by rw [E00];decide
      change P.val *ᵥ (E00 *ᵥ Pi.single (3 : Fin 4) 1) = N *ᵥ e3
      rw [hE3,Matrix.mulVec_zero,qd2]
  refine ⟨P,?_⟩
  calc P.val * E00 * P⁻¹.val = (N * P.val) * P⁻¹.val := by rw [hPE]
    _ = N * (P.val * P⁻¹.val) := Matrix.mul_assoc _ _ _
    _ = N := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one]
private def ns : K8 := ⟨0,E00,1⟩
private def nt : K8 := ⟨0,E00 + 1,1⟩
private def nu : Set K8 := { y : K8 | ∃ g : K8,y = g * ns * g⁻¹ }
private def nv : Set K8 := { y : K8 | ∃ g : K8,y = g * nt * g⁻¹ }
private def nw (O : Set K8) : Prop :=
 (∃ x : K8,x ∈ Op K8 2 ∧ x ∉ commutator K8 ∧ O = { y : K8 | ∃ g : K8,y = g * x * g⁻¹ }) ∧
 Nat.card O = 120 ∧
 (∃ x1 ∈ O,∃ x2 ∈ O,∃ x3 ∈ O,∃ x4 ∈ O,x1 * x2 * x3 * x4 = lq)
private lemma nx (g : K8) (v : Fin 3 → V4) (M : M4) :
    g * ⟨v,M,1⟩ * g⁻¹ = ⟨fun i => g.lin.val *ᵥ v i,g.lin.val * M * g.lin⁻¹.val,1⟩ := by
  apply K8.ext
  · funext i
    rw [lg,lg,li]
    dsimp only
    rw [mul_one,Matrix.mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,
      Matrix.one_mulVec,add_assoc,add_comm (g.lin.val *ᵥ v i),← add_assoc,
      k3,zero_add]
  · rw [lg,lg,li]
    dsimp only
    rw [mul_one]
    have qd3 : g.lin.val * (g.lin⁻¹.val * g.mat * g.lin.val) * g.lin⁻¹.val = g.mat := by
      calc g.lin.val * (g.lin⁻¹.val * g.mat * g.lin.val) * g.lin⁻¹.val
          = (g.lin.val * g.lin⁻¹.val) * g.mat * (g.lin.val * g.lin⁻¹.val) := by
            simp only [Matrix.mul_assoc]
        _ = g.mat := by
            rw [← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.one_mul,Matrix.mul_one]
    rw [qd3,add_assoc,add_comm (g.lin.val * M * g.lin⁻¹.val),← add_assoc,
      k0,zero_add]
  · rw [lg,lg,li]
    dsimp only
    rw [mul_one,mul_inv_cancel]
private def ny (L : GL4) (p : (Fin 3 → V4) × M4) : (Fin 3 → V4) × M4 :=
 (fun i => L.val *ᵥ p.1 i,L.val * p.2 * L⁻¹.val)
private lemma nz (p : (Fin 3 → V4) × M4) : ny 1 p = p := by
 ext <;> simp [ny]
private lemma n1 (L1 L2 : GL4) (p : (Fin 3 → V4) × M4) :
  ny (L1 * L2) p = ny L1 (ny L2 p) := by
 refine Prod.ext (funext fun i => ?_) ?_
 ·
  simp [ny,Units.val_mul,Matrix.mulVec_mulVec]
 ·
  simp only [ny,Units.val_mul,mul_inv_rev,Matrix.mul_assoc]
private lemma n2 (L1 L2 : GL4) (p : (Fin 3 → V4) × M4)
  (h1 : ny L1 p = ny L2 p) : ny (L1⁻¹ * L2) p = p := by
 rw [n1,← h1,← n1,inv_mul_cancel,nz]
private lemma n3 (v : Fin 3 → V4) (M : M4) :
    Nat.card { y : K8 | ∃ g : K8,y = g * ⟨v,M,1⟩ * g⁻¹ } *
      Nat.card { L : GL4 // ny L (v,M) = (v,M) } = 20160 := by
  classical
  let O := { y : K8 | ∃ g : K8,y = g * ⟨v,M,1⟩ * g⁻¹ }
  let f : GL4 → (Fin 3 → V4) × M4 := fun L => ny L (v,M)
  let Stab := { L : GL4 // f L = (v,M) }
  let Orb := { p : (Fin 3 → V4) × M4 // ∃ L : GL4,p = f L }
  have qd4 : O ≃ Orb :=
    { toFun := fun ⟨y,hy⟩ => ⟨(y.vecs,y.mat),by
        obtain ⟨g,rfl⟩ := hy
        refine ⟨g.lin,?_⟩
        rw [nx]
        rfl⟩
      invFun := fun ⟨p,hp⟩ => ⟨⟨p.1,p.2,1⟩,by
        obtain ⟨L,rfl⟩ := hp
        exact ⟨⟨0,0,L⟩,by rw [nx];rfl⟩⟩
      left_inv := fun ⟨y,hy⟩ => by
        obtain ⟨g,rfl⟩ := hy
        apply Subtype.ext;apply K8.ext <;> simp [nx]
      right_inv := fun ⟨p,_⟩ => by apply Subtype.ext;ext <;> rfl }
  let sec : Orb → GL4 := fun p => Classical.choose p.2
  have qdd : ∀ p : Orb,p.1 = f (sec p) := fun p => Classical.choose_spec p.2
  have qd5 : GL4 ≃ Orb × Stab :=
    { toFun := fun L =>
        let p : Orb := ⟨f L,⟨L,rfl⟩⟩
        ⟨p,⟨(sec p)⁻¹ * L,n2 (sec p) L (v,M) ((qdd p).symm)⟩⟩
      invFun := fun ⟨p,S⟩ => sec p * S.1
      left_inv := fun L => by
        dsimp only
        rw [mul_inv_cancel_left]
      right_inv := fun ⟨p,⟨S,hS⟩⟩ => by
        dsimp only
        have hp' : (⟨f (sec p * S),⟨sec p * S,rfl⟩⟩ : Orb) = p := by
          apply Subtype.ext
          calc f (sec p * S) = ny (sec p) (ny S (v,M)) := n1 (sec p) S (v,M)
            _ = ny (sec p) (v,M) := congrArg (ny (sec p)) hS
            _ = p.1 := (qdd p).symm
        refine Prod.ext hp' ?_
        apply Subtype.ext
        change (sec ⟨f (sec p * S),⟨sec p * S,rfl⟩⟩)⁻¹ * (sec p * S) = S
        have qd6 : sec ⟨f (sec p * S),⟨sec p * S,rfl⟩⟩ = sec p := congrArg sec hp'
        rw [qd6,inv_mul_cancel_left] }
  have qd7 : Nat.card GL4 = Nat.card Orb * Nat.card Stab := by
    rw [Nat.card_congr qd5,Nat.card_prod]
  have qd8 : Nat.card O = Nat.card Orb := Nat.card_congr qd4
  rw [qd8,← qd7]
  exact m5
private def n4 (r i : Fin 4) : Fin 4 :=
 if i = 0 then r else if i = r then 0 else i
private def n5 (r : Fin 4) : GL4 :=
 let A : M4 := Matrix.of fun i j => if i = n4 r j then 1 else 0
 ⟨A,A,by fin_cases r <;> decide,by fin_cases r <;> decide⟩
private lemma n6 (r : Fin 4) :
  (n5 r).val * E00 * (n5 r)⁻¹.val = Matrix.single r r (1 : ZMod 2) := by
 fin_cases r <;> simp only [n5,Inv.inv,E00] <;> decide
private lemma n7 : Matrix.trace E00 = 1 := by
 rw [E00];decide
private lemma n8 (L : GL4) (y : V4) :
  (L.val * E00 * L⁻¹.val) *ᵥ y = ((L⁻¹.val *ᵥ y) 0) • (L.val *ᵥ Pi.single (0 : Fin 4) 1) := by
 rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
 have qd9 : ∀ w : V4,E00 *ᵥ w = (w 0) • Pi.single (0 : Fin 4) 1 := fun w => by
  ext i;fin_cases i <;> simp [E00,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Pi.single_apply]
 rw [qd9,Matrix.mulVec_smul]
private lemma n9 (y : V4) : E00 *ᵥ y = (y 0) • Pi.single (0 : Fin 4) 1 := by
 ext i;fin_cases i <;> simp [E00,Matrix.mulVec,dotProduct,Fin.sum_univ_four,Pi.single_apply]
private lemma oa : nw nu := by
  refine ⟨⟨ns,?_,?_,rfl⟩,?_,?_⟩
  · change ns ∈ (Op K8 2 : Set K8)
    rw [ml];rfl
  · change ¬ (ns ∈ (commutator K8 : Set K8))
    rw [l6,Set.mem_setOf_eq]
    change Matrix.trace E00 ≠ 0
    rw [n7];decide
  · have horb := n3 0 E00
    change Nat.card nu * Nat.card { L : GL4 // ny L (0,E00) = (0,E00) } = 20160 at horb
    have qea : { L : GL4 // ny L (0,E00) = (0,E00) } ≃
        { L : GL4 // L.val * E00 = E00 * L.val } :=
      { toFun := fun ⟨L,hL⟩ => ⟨L,by
          have hM : L.val * E00 * L⁻¹.val = E00 := congrArg Prod.snd hL
          have h := congrArg (· * L.val) hM
          rwa [Matrix.mul_assoc (L.val * E00) L⁻¹.val L.val,← Units.val_mul,
            inv_mul_cancel,Units.val_one,Matrix.mul_one] at h⟩
        invFun := fun ⟨L,hL⟩ => ⟨L,by
          refine Prod.ext (funext fun i => by simp [ny]) ?_
          change L.val * E00 * L⁻¹.val = E00
          rw [hL,Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one]⟩
        left_inv := fun ⟨L,_⟩ => rfl
        right_inv := fun ⟨L,_⟩ => rfl }
    have qeb : Nat.card { L : GL4 // ny L (0,E00) = (0,E00) } = 168 := by
      rw [Nat.card_congr qea];exact m7
    rw [qeb] at horb
    omega
  · refine ⟨⟨0,Matrix.single 0 0 1,1⟩,?_,⟨0,Matrix.single 1 1 1,1⟩,?_,
        ⟨0,Matrix.single 2 2 1,1⟩,?_,⟨0,Matrix.single 3 3 1,1⟩,?_,?_⟩
    · refine ⟨⟨0,0,n5 0⟩,?_⟩
      rw [ns,nx,n6 0];exact K8.ext (funext fun i => by simp) rfl rfl
    · refine ⟨⟨0,0,n5 1⟩,?_⟩
      rw [ns,nx,n6 1];exact K8.ext (funext fun i => by simp) rfl rfl
    · refine ⟨⟨0,0,n5 2⟩,?_⟩
      rw [ns,nx,n6 2];exact K8.ext (funext fun i => by simp) rfl rfl
    · refine ⟨⟨0,0,n5 3⟩,?_⟩
      rw [ns,nx,n6 3];exact K8.ext (funext fun i => by simp) rfl rfl
    · apply K8.ext
      · funext i;simp [lg,lq]
      · simp only [lg,Units.val_one,Matrix.one_mul,Matrix.mul_one,lq]
        decide
      · simp [lg,lq]
private lemma ob (φ : MulAut K8) (O : Set K8)
  (hO : nw O) : nw (φ '' O) := by
 obtain ⟨⟨x,hx_op,hx_ncomm,rfl⟩,qei,⟨x1,hx1,x2,hx2,x3,hx3,x4,hx4,hprod⟩⟩ := hO
 refine ⟨⟨φ x,?_,?_,?_⟩,?_,⟨φ x1,⟨x1,hx1,rfl⟩,φ x2,⟨x2,hx2,rfl⟩,
   φ x3,⟨x3,hx3,rfl⟩,φ x4,⟨x4,hx4,rfl⟩,?_⟩⟩
 ·
  have hmap := fk 2 φ
  rw [← hmap];exact ⟨x,hx_op,rfl⟩
 ·
  intro hmem
  have qec : ∀ c ∈ commutator K8,φ⁻¹ c ∈ commutator K8 := fun c hc => by
   rw [commutator_eq_closure] at hc ⊢
   refine Subgroup.closure_induction (fun y hy => ?_) (by rw [map_one];exact Subgroup.one_mem _)
    (fun _ _ _ _ ha hb => by rw [map_mul];exact Subgroup.mul_mem _ ha hb)
    (fun _ _ ha => by rw [map_inv];exact Subgroup.inv_mem _ ha) hc
   obtain ⟨a,b,rfl⟩ := hy
   exact Subgroup.subset_closure ⟨φ⁻¹ a,φ⁻¹ b,by simp [commutatorElement_def]⟩
  exact hx_ncomm (by simpa using qec (φ x) hmem)
 ·
  ext y
  constructor
  ·
   rintro ⟨z,⟨g,rfl⟩,rfl⟩
   exact ⟨φ g,by simp only [map_mul,map_inv]⟩
  ·
   rintro ⟨g,rfl⟩
   exact ⟨φ⁻¹ g * x * (φ⁻¹ g)⁻¹,⟨φ⁻¹ g,rfl⟩,by simp only [map_mul,map_inv,MulAut.apply_inv_self]⟩
 ·
  rw [Nat.card_image_of_injective φ.injective];exact qei
 ·
  rw [← map_mul,← map_mul,← map_mul,hprod,mf]
private lemma oc : (mb : K8 → K8) '' nu = nv := by
 have qed : mb ns = nt := by
  change l8 ns = nt
  apply K8.ext
  ·
   rfl
  ·
   change E00 + Matrix.trace E00 • 1 = E00 + 1
   rw [n7,one_smul]
  ·
   rfl
 ext y
 constructor
 ·
  rintro ⟨z,⟨g,rfl⟩,rfl⟩
  refine ⟨mb g,?_⟩
  simp only [map_mul,map_inv,qed]
 ·
  rintro ⟨g,rfl⟩
  refine ⟨mb g * ns * (mb g)⁻¹,⟨mb g,rfl⟩,?_⟩
  simp only [map_mul,map_inv,qed]
  have h2 : mb (mb g) = g := by
   have := congrArg (fun α : MulAut K8 => α g) mc
   simpa using this
  rw [h2]
private lemma od : nw nv := by
 rw [← oc]
 exact ob mb nu oa
private lemma O_S1_ne_O_S3 : nu ≠ nv := by
  intro heq
  have hx3 : nt ∈ nu := by rw [heq];exact ⟨1,by simp⟩
  obtain ⟨g,hg⟩ := hx3
  rw [ns,nx] at hg
  have hM : g.lin.val * E00 * g.lin⁻¹.val = E00 + 1 :=
    (congrArg K8.mat hg).symm
  have qee : ∀ y : V4,(E00 + 1) *ᵥ y = y →
      E00 *ᵥ (g.lin⁻¹.val *ᵥ y) = g.lin⁻¹.val *ᵥ y := fun y hy => by
    calc E00 *ᵥ (g.lin⁻¹.val *ᵥ y)
        = (g.lin⁻¹.val * g.lin.val) *ᵥ (E00 *ᵥ (g.lin⁻¹.val *ᵥ y)) := by
          rw [← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mulVec]
      _ = g.lin⁻¹.val *ᵥ ((g.lin.val * E00 * g.lin⁻¹.val) *ᵥ y) := by
          simp only [← Matrix.mulVec_mulVec,Matrix.mul_assoc]
      _ = g.lin⁻¹.val *ᵥ y := by rw [hM,hy]
  let e1 : V4 := Pi.single 1 1
  let e2 : V4 := Pi.single 2 1
  have qef : (E00 + 1) *ᵥ e1 = e1 := by
    rw [E00];ext i;fin_cases i <;> decide
  have qeg : (E00 + 1) *ᵥ e2 = e2 := by
    rw [E00];ext i;fin_cases i <;> decide
  have hy1 := qee e1 qef
  have hy2 := qee e2 qeg
  rw [n9] at hy1 hy2
  have hc1 : (g.lin⁻¹.val *ᵥ e1) 0 = 1 := by
    rcases db ((g.lin⁻¹.val *ᵥ e1) 0) with h0 | h1
    · exfalso
      rw [h0,zero_smul] at hy1
      have h10 : e1 = 0 := by
        calc e1 = g.lin.val *ᵥ (g.lin⁻¹.val *ᵥ e1) := by
              rw [Matrix.mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,
                Matrix.one_mulVec]
          _ = 0 := by rw [← hy1,Matrix.mulVec_zero]
      exact absurd h10 (by decide)
    · exact h1
  have hc2 : (g.lin⁻¹.val *ᵥ e2) 0 = 1 := by
    rcases db ((g.lin⁻¹.val *ᵥ e2) 0) with h0 | h1
    · exfalso
      rw [h0,zero_smul] at hy2
      have h20 : e2 = 0 := by
        calc e2 = g.lin.val *ᵥ (g.lin⁻¹.val *ᵥ e2) := by
              rw [Matrix.mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,
                Matrix.one_mulVec]
          _ = 0 := by rw [← hy2,Matrix.mulVec_zero]
      exact absurd h20 (by decide)
    · exact h1
  rw [hc1,one_smul] at hy1
  rw [hc2,one_smul] at hy2
  have qeh : e1 = e2 := by
    calc e1 = g.lin.val *ᵥ (g.lin⁻¹.val *ᵥ e1) := by
          rw [Matrix.mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.one_mulVec]
      _ = g.lin.val *ᵥ (g.lin⁻¹.val *ᵥ e2) := by rw [← hy1,hy2]
      _ = e2 := by
          rw [Matrix.mulVec_mulVec,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.one_mulVec]
  exact absurd qeh (by decide)
private lemma oe (u : Fin 4 → V4)
    (hsurj : Function.Surjective (fun c : V4 =>
      c 0 • u 0 + c 1 • u 1 + c 2 • u 2 + c 3 • u 3)) :
    u 0 + u 1 + u 2 + u 3 ≠ 0 := by
  intro h0
  have hu3 : u 3 = u 0 + u 1 + u 2 := by
    rw [← zero_add (u 3),← k3 (u 0 + u 1 + u 2)]
    calc (u 0 + u 1 + u 2) + (u 0 + u 1 + u 2) + u 3
        = u 0 + u 1 + u 2 + (u 0 + u 1 + u 2 + u 3) := by
          ext i;simp only [Pi.add_apply];ring
      _ = u 0 + u 1 + u 2 := by rw [h0,add_zero]
  have hsub : (Finset.univ : Finset V4) ⊆ mu (u 0) (u 1) (u 2) := fun y _ => by
    obtain ⟨c,rfl⟩ := hsurj y
    refine Finset.mem_image.mpr ⟨(c 0 + c 3,c 1 + c 3,c 2 + c 3),Finset.mem_univ _,?_⟩
    rw [hu3]
    ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  have qei : (Finset.univ : Finset V4).card ≤ (mu (u 0) (u 1) (u 2)).card :=
    Finset.card_le_card hsub
  have hcard_le8 : (mu (u 0) (u 1) (u 2)).card ≤ 8 :=
    Finset.card_image_le.trans (by decide)
  have h16 : (Finset.univ : Finset V4).card = 16 := by decide
  omega
private lemma og (x : K8) (v' : Fin 3 → V4) (lam : ZMod 2)
    (qd4' : { y : K8 | ∃ g : K8,y = g * x * g⁻¹ } =
      { y : K8 | ∃ g : K8,y = g * ⟨v',E00 + lam • 1,1⟩ * g⁻¹ })
    (qd8 : Nat.card { y : K8 | ∃ g : K8,y = g * x * g⁻¹ } = 120)
    (hx_prod : ∃ x1 ∈ { y : K8 | ∃ g : K8,y = g * x * g⁻¹ },
      ∃ x2 ∈ { y : K8 | ∃ g : K8,y = g * x * g⁻¹ },
      ∃ x3 ∈ { y : K8 | ∃ g : K8,y = g * x * g⁻¹ },
      ∃ x4 ∈ { y : K8 | ∃ g : K8,y = g * x * g⁻¹ },x1 * x2 * x3 * x4 = lq) :
    v' = 0 := by
  classical
  obtain ⟨x1,hx1,x2,hx2,x3,hx3,x4,hx4,hprod⟩ := hx_prod
  have horb' := n3 v' (E00 + lam • 1)
  rw [← qd4',qd8] at horb'
  have qej'_168 : Nat.card { L : GL4 // ny L (v',E00 + lam • 1) = (v',E00 + lam • 1) } = 168 := by
    omega
  have qek' : ∀ i : Fin 3,∃ a : ZMod 2,v' i = a • Pi.single 0 1 := by
    have hsub : ∀ L : GL4,L.val * E00 = E00 * L.val →
        ny L (v',E00 + lam • 1) = (v',E00 + lam • 1) := by
      let incl : { L : GL4 // ny L (v',E00 + lam • 1) = (v',E00 + lam • 1) } →
          { L : GL4 // L.val * E00 = E00 * L.val } := fun ⟨L,hL⟩ =>
        ⟨L,by
          have hM : L.val * (E00 + lam • 1) * L⁻¹.val = E00 + lam • 1 := congrArg Prod.snd hL
          have hM' : L.val * (E00 + lam • 1) = (E00 + lam • 1) * L.val := by
            have h := congrArg (· * L.val) hM
            rwa [Matrix.mul_assoc (L.val * (E00 + lam • 1)) L⁻¹.val L.val,← Units.val_mul,
              inv_mul_cancel,Units.val_one,Matrix.mul_one] at h
          simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
            Matrix.mul_one,Matrix.one_mul] at hM'
          exact add_right_cancel hM'⟩
      have hinj : Function.Injective incl := fun _ _ h =>
        Subtype.ext (congrArg (fun z : { L : GL4 // L.val * E00 = E00 * L.val } => z.1) h)
      let _iA : Fintype { L : GL4 // ny L (v',E00 + lam • 1) = (v',E00 + lam • 1) } :=
        Fintype.ofFinite _
      let _iB : Fintype { L : GL4 // L.val * E00 = E00 * L.val } := Fintype.ofFinite _
      have ua : Fintype.card { L : GL4 // ny L (v',E00 + lam • 1) = (v',E00 + lam • 1) } =
          Fintype.card { L : GL4 // L.val * E00 = E00 * L.val } := by
        rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,qej'_168,m7]
      have hsurj := ((Fintype.bijective_iff_injective_and_card incl).mpr ⟨hinj,ua⟩).2
      intro L hL
      obtain ⟨⟨L',hL'⟩,hEq⟩ := hsurj ⟨L,hL⟩
      have hLL' : L' = L := congrArg Subtype.val hEq
      subst hLL';exact hL'
    intro i
    rcases m8 (v' i) (fun L hL =>
      congrFun (congrArg Prod.fst (hsub L hL)) i) with h0 | h1
    · exact ⟨0,by simp [h0]⟩
    · exact ⟨1,by simp [h1]⟩
  choose a ha using qek'
  have qel : ∀ y ∈ { y : K8 | ∃ g : K8,y = g * x * g⁻¹ },
      ∃ L : GL4,y = ⟨fun i => (a i) • (L.val *ᵥ Pi.single 0 1),
        L.val * (E00 + lam • 1) * L⁻¹.val,1⟩ := by
    intro y hy
    rw [qd4'] at hy
    obtain ⟨g,rfl⟩ := hy
    refine ⟨g.lin,?_⟩
    rw [nx]
    apply K8.ext
    · funext i;dsimp only;rw [ha i,Matrix.mulVec_smul]
    · rfl
    · rfl
  obtain ⟨L1,rfl⟩ := qel x1 hx1
  obtain ⟨L2,rfl⟩ := qel x2 hx2
  obtain ⟨L3,rfl⟩ := qel x3 hx3
  obtain ⟨L4,rfl⟩ := qel x4 hx4
  have qem : ∀ L : GL4,L.val * (E00 + lam • 1) * L⁻¹.val =
      L.val * E00 * L⁻¹.val + lam • 1 := fun L => by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      ← Units.val_mul,mul_inv_cancel,Units.val_one]
  have qen : L1.val * E00 * L1⁻¹.val + L2.val * E00 * L2⁻¹.val +
      L3.val * E00 * L3⁻¹.val + L4.val * E00 * L4⁻¹.val = 1 := by
    have hm := congrArg K8.mat hprod
    simp only [lg,mul_one,inv_one,Units.val_one,Matrix.one_mul,Matrix.mul_one,lq] at hm
    rw [qem L1,qem L2,qem L3,qem L4] at hm
    have h4lam : lam • (1 : M4) + lam • 1 + lam • 1 + lam • 1 = 0 := by
      rcases db lam with rfl | rfl
      · simp
      · simp only [one_smul]
        rw [add_assoc (1 : M4) 1,k0,add_zero,k0]
    rw [← hm]
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    calc (L1.val * E00 * L1⁻¹.val) i j + (L2.val * E00 * L2⁻¹.val) i j +
          (L3.val * E00 * L3⁻¹.val) i j + (L4.val * E00 * L4⁻¹.val) i j
        = (L1.val * E00 * L1⁻¹.val) i j + (L2.val * E00 * L2⁻¹.val) i j +
          (L3.val * E00 * L3⁻¹.val) i j + (L4.val * E00 * L4⁻¹.val) i j +
          (lam * (1 : M4) i j + lam * (1 : M4) i j) +
          (lam * (1 : M4) i j + lam * (1 : M4) i j) := by
            rw [b4,add_zero,add_zero]
      _ = ((L1.val * E00 * L1⁻¹.val) i j + lam * (1 : M4) i j) +
          ((L2.val * E00 * L2⁻¹.val) i j + lam * (1 : M4) i j) +
          ((L3.val * E00 * L3⁻¹.val) i j + lam * (1 : M4) i j) +
          ((L4.val * E00 * L4⁻¹.val) i j + lam * (1 : M4) i j) := by ring
  have hsurj : Function.Surjective (fun c : V4 =>
      c 0 • (L1.val *ᵥ Pi.single 0 1) + c 1 • (L2.val *ᵥ Pi.single 0 1) +
      c 2 • (L3.val *ᵥ Pi.single 0 1) + c 3 • (L4.val *ᵥ Pi.single 0 1)) := fun y => by
    refine ⟨![(L1⁻¹.val *ᵥ y) 0,(L2⁻¹.val *ᵥ y) 0,(L3⁻¹.val *ᵥ y) 0,(L4⁻¹.val *ᵥ y) 0],?_⟩
    change (L1⁻¹.val *ᵥ y) 0 • (L1.val *ᵥ Pi.single 0 1) +
      (L2⁻¹.val *ᵥ y) 0 • (L2.val *ᵥ Pi.single 0 1) +
      (L3⁻¹.val *ᵥ y) 0 • (L3.val *ᵥ Pi.single 0 1) +
      (L4⁻¹.val *ᵥ y) 0 • (L4.val *ᵥ Pi.single 0 1) = y
    rw [← n8 L1 y,← n8 L2 y,
      ← n8 L3 y,← n8 L4 y,
      ← Matrix.add_mulVec,← Matrix.add_mulVec,← Matrix.add_mulVec,qen,Matrix.one_mulVec]
  have hsum_ne := oe
    ![L1.val *ᵥ Pi.single 0 1,L2.val *ᵥ Pi.single 0 1,
      L3.val *ᵥ Pi.single 0 1,L4.val *ᵥ Pi.single 0 1] (by simpa using hsurj)
  have ha0 : ∀ i : Fin 3,a i = 0 := fun i => by
    have hvi : (a i) • (L1.val *ᵥ Pi.single 0 1 + L2.val *ᵥ Pi.single 0 1 +
        L3.val *ᵥ Pi.single 0 1 + L4.val *ᵥ Pi.single 0 1) = 0 := by
      have hv := congrFun (congrArg K8.vecs hprod) i
      simp only [lg,mul_one,Units.val_one,Matrix.one_mulVec,lq,Pi.zero_apply] at hv
      rw [smul_add,smul_add,smul_add];exact hv
    rcases db (a i) with hz | ho
    · exact hz
    · exfalso;rw [ho,one_smul] at hvi;exact hsum_ne hvi
  exact funext fun i => by rw [ha i,ha0 i,zero_smul];rfl
private lemma oh (O : Set K8) :
    nw O ↔ O = nu ∨ O = nv := by
  constructor
  · rintro ⟨⟨x,hx_op,hx_ncomm,rfl⟩,qei,hx_prod⟩
    have qeo : x.lin = 1 := by
      change x ∈ (Op K8 2 : Set K8) at hx_op
      rwa [ml] at hx_op
    have qep : Matrix.trace x.mat = 1 := by
      change ¬ (x ∈ (commutator K8 : Set K8)) at hx_ncomm
      rw [l6,Set.mem_setOf_eq] at hx_ncomm
      rcases db (Matrix.trace x.mat) with h0 | h1
      · exact absurd h0 hx_ncomm
      · exact h1
    have qeq : x = ⟨x.vecs,x.mat,1⟩ := K8.ext rfl rfl qeo
    have horb := n3 x.vecs x.mat
    rw [← qeq] at horb
    have qd8 : Nat.card { y : K8 | ∃ g : K8,y = g * x * g⁻¹ } = 120 := qei
    rw [qd8] at horb
    have hstab_168 : Nat.card { L : GL4 // ny L (x.vecs,x.mat) = (x.vecs,x.mat) } = 168 := by
      omega
    have qer : 168 ≤ Nat.card { L : GL4 // L.val * x.mat = x.mat * L.val } := by
      let incl : { L : GL4 // ny L (x.vecs,x.mat) = (x.vecs,x.mat) } →
          { L : GL4 // L.val * x.mat = x.mat * L.val } := fun ⟨L,hL⟩ =>
        ⟨L,by
          have hM : L.val * x.mat * L⁻¹.val = x.mat := congrArg Prod.snd hL
          have h := congrArg (· * L.val) hM
          rwa [Matrix.mul_assoc (L.val * x.mat) L⁻¹.val L.val,← Units.val_mul,
            inv_mul_cancel,Units.val_one,Matrix.mul_one] at h⟩
      have hinj : Function.Injective incl := fun _ _ h =>
        Subtype.ext (congrArg (fun z : { L : GL4 // L.val * x.mat = x.mat * L.val } => z.1) h)
      have hle := Nat.card_le_card_of_injective incl hinj
      omega
    have hidem := nq x.mat qep qer
    have qes : ∀ (P : GL4) (lam : ZMod 2),P.val * (E00 + lam • 1) * P⁻¹.val = x.mat →
        { y : K8 | ∃ g : K8,y = g * x * g⁻¹ } = nu ∨
        { y : K8 | ∃ g : K8,y = g * x * g⁻¹ } = nv := fun P lam hP_eq => by
      let x_P : K8 := ⟨0,0,P⁻¹⟩
      let v' : Fin 3 → V4 := fun i => P⁻¹.val *ᵥ x.vecs i
      have hx'_eq : x_P * x * x_P⁻¹ = ⟨v',E00 + lam • 1,1⟩ := by
        rw [qeq,nx]
        apply K8.ext
        · rfl
        · calc P⁻¹.val * x.mat * (P⁻¹)⁻¹.val
              = P⁻¹.val * (P.val * (E00 + lam • 1) * P⁻¹.val) * P.val := by rw [hP_eq,inv_inv]
            _ = (P⁻¹.val * P.val) * (E00 + lam • 1) * (P⁻¹.val * P.val) := by
                simp only [Matrix.mul_assoc]
            _ = E00 + lam • 1 := by
                rw [← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.one_mul,Matrix.mul_one]
        · rfl
      have qd4' : { y : K8 | ∃ g : K8,y = g * x * g⁻¹ } =
          { y : K8 | ∃ g : K8,y = g * ⟨v',E00 + lam • 1,1⟩ * g⁻¹ } := by
        ext y
        constructor
        · rintro ⟨g,rfl⟩
          refine ⟨g * x_P⁻¹,?_⟩
          rw [← hx'_eq]
          group
        · rintro ⟨g,rfl⟩
          refine ⟨g * x_P,?_⟩
          rw [← hx'_eq]
          group
      have hv'0 := og x v' lam qd4' qd8 hx_prod
      rcases db lam with rfl | rfl
      · left;rw [qd4',hv'0];simp [nu,ns]
      · right;rw [qd4',hv'0];simp [nv,nt]
    obtain ⟨P,hPE | hPE⟩ := nr x.mat qep hidem
    · exact qes P 0 (by simpa using hPE)
    · exact qes P 1 (by simpa using hPE)
  · rintro (rfl | rfl)
    · exact oa
    · exact od
private noncomputable def oi : MulAut K8 →* Multiplicative (ZMod 2) := by
  classical
  refine
    { toFun := fun φ => if (φ : K8 → K8) '' nu = nu then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
      map_one' := by simp
      map_mul' := fun φ ψ => ?_ }
  have him : ∀ α : MulAut K8,(α : K8 → K8) '' nu = nu ∨ (α : K8 → K8) '' nu = nv := fun α =>
    (oh _).mp (ob α nu oa)
  have qet : ∀ α : MulAut K8,(α : K8 → K8) '' nu = nu → (α : K8 → K8) '' nv = nv := fun α hα => by
    rcases (oh _).mp (ob α nv od) with h1 | h3
    · exfalso
      have heq : (α : K8 → K8) '' nu = (α : K8 → K8) '' nv := hα.trans h1.symm
      exact O_S1_ne_O_S3 ((Set.image_injective.mpr α.injective) heq)
    · exact h3
  have qeu : ∀ α : MulAut K8,(α : K8 → K8) '' nu = nv → (α : K8 → K8) '' nv = nu := fun α hα => by
    rcases (oh _).mp (ob α nv od) with h1 | h3
    · exact h1
    · exfalso
      have heq : (α : K8 → K8) '' nu = (α : K8 → K8) '' nv := hα.trans h3.symm
      exact O_S1_ne_O_S3 ((Set.image_injective.mpr α.injective) heq)
  have qev : ((φ * ψ : MulAut K8) : K8 → K8) '' nu = (φ : K8 → K8) '' ((ψ : K8 → K8) '' nu) := by
    ext y;simp [MulAut.mul_apply]
  rw [qev]
  rcases him ψ with hψ1 | hψ3 <;> rcases him φ with hφ1 | hφ3
  · simp [hψ1,hφ1]
  · simp [hψ1,hφ3,O_S1_ne_O_S3.symm]
  · rw [hψ3,qet φ hφ1]
    simp [hψ3,hφ1,O_S1_ne_O_S3.symm]
  · rw [hψ3,qeu φ hφ3]
    simp [hψ3,hφ3,O_S1_ne_O_S3.symm,← ofAdd_add,b4]
private lemma oj : oi mb = Multiplicative.ofAdd 1 := by
 classical
 change (if (mb : K8 → K8) '' nu = nu then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1) =
  Multiplicative.ofAdd 1
 rw [oc,if_neg O_S1_ne_O_S3.symm]
abbrev M9 := ↥(MonoidHom.ker oi)
private noncomputable def ok (x : M9 × Multiplicative (ZMod 2)) : MulAut K8 :=
 if x.2.toAdd = 0 then x.1.1 else x.1.1 * mb
private noncomputable def e_K8 : M9 × Multiplicative (ZMod 2) ≃* MulAut K8 := by
  have qew : ∀ x y : M9 × Multiplicative (ZMod 2),
      ok (x * y) = ok x * ok y := by
    rintro ⟨m1,t1⟩ ⟨m2,t2⟩
    have qex : m2.1 * mb = mb * m2.1 :=
      (Subgroup.mem_center_iff.mp mh m2.1)
    dsimp only [ok,Prod.fst_mul,Prod.snd_mul,Subgroup.coe_mul]
    simp only [toAdd_mul]
    rcases db t1.toAdd with ht1 | ht1 <;> rcases db t2.toAdd with ht2 | ht2
    · simp only [ht1,ht2,add_zero,↓reduceIte]
    · simp only [ht1,ht2,zero_add,↓reduceIte,da,mul_assoc]
    · simp only [ht1,ht2,add_zero,↓reduceIte,da]
      rw [mul_assoc m1.1 mb m2.1,← qex,← mul_assoc]
    · simp only [ht1,ht2,b4,↓reduceIte,da]
      rw [show (m1.1 * mb) * (m2.1 * mb) = m1.1 * m2.1 by
        calc (m1.1 * mb) * (m2.1 * mb)
            = m1.1 * (mb * m2.1) * mb := by simp only [mul_assoc]
          _ = m1.1 * (m2.1 * mb) * mb := by rw [← qex]
          _ = m1.1 * m2.1 * (mb * mb) := by simp only [mul_assoc]
          _ = m1.1 * m2.1 := by rw [mc,mul_one]]
  have qey : ok 1 = 1 := by
    simp [ok]
  have ub : Function.Bijective ok := by
    refine ⟨?_,?_⟩
    · rintro ⟨m1,t1⟩ ⟨m2,t2⟩ heq
      have hchi := congrArg oi heq
      have hct : ∀ (m : M9) (t : Multiplicative (ZMod 2)),oi (ok (m,t)) = t := fun m t => by
        rcases db t.toAdd with ht | ht
        · have ht1 : t = 1 := Multiplicative.toAdd.injective (by simp [ht])
          simp [ok,ht,ht1,MonoidHom.mem_ker.mp m.2]
        · have ht1 : t = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective (by simp [ht])
          have hm : oi m.1 = 1 := MonoidHom.mem_ker.mp m.2
          simp [ok,ht,ht1,hm,oj]
      have qez : t1 = t2 := by rw [← hct m1 t1,← hct m2 t2,hchi]
      subst qez
      have xm : m1 = m2 := by
        rcases db t1.toAdd with ht | ht
        · simp only [ok,ht,↓reduceIte] at heq
          exact Subtype.ext heq
        · simp only [ok,ht,da,↓reduceIte] at heq
          exact Subtype.ext (mul_right_cancel heq)
      exact Prod.ext xm rfl
    · intro φ
      rcases db (oi φ).toAdd with h0 | h1
      · have q5 : φ ∈ MonoidHom.ker oi := by
          rw [MonoidHom.mem_ker];exact Multiplicative.toAdd.injective (by simp [h0])
        exact ⟨(⟨φ,q5⟩,1),by simp [ok]⟩
      · have q5 : φ * mb ∈ MonoidHom.ker oi := by
          rw [MonoidHom.mem_ker,map_mul,oj]
          have hφ : oi φ = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective (by simp [h1])
          rw [hφ,← ofAdd_add,b4,ofAdd_zero]
        refine ⟨(⟨φ * mb,q5⟩,Multiplicative.ofAdd 1),?_⟩
        simp only [ok,toAdd_ofAdd,da,↓reduceIte,mul_assoc,mc,mul_one]
  exact MulEquiv.ofBijective ({ toFun := ok,map_one' := qey,map_mul' := qew } :
    M9 × Multiplicative (ZMod 2) →* MulAut K8) ub
private lemma om : Subgroup.center M9 = ⊥ := by
 rw [Subgroup.eq_bot_iff_forall]
 intro m hm
 have qe0 : m.1 ∈ Subgroup.center (MulAut K8) := by
  rw [Subgroup.mem_center_iff]
  intro φ
  obtain ⟨⟨n,t⟩,rfl⟩ := e_K8.surjective φ
  have hmn : n * m = m * n := Subgroup.mem_center_iff.mp hm n
  have qe1 : n.1 * m.1 = m.1 * n.1 := congrArg Subtype.val hmn
  have hmt : m.1 * mb = mb * m.1 := Subgroup.mem_center_iff.mp mh m.1
  rw [show e_K8 (n,t) = ok (n,t) from rfl]
  dsimp only [ok]
  rcases db t.toAdd with ht | ht
  ·
   simp only [ht,↓reduceIte,qe1]
  ·
   simp only [ht,da,↓reduceIte]
   rw [mul_assoc,← hmt,← mul_assoc,qe1,mul_assoc]
 rcases mi m.1 qe0 with h1 | htau
 ·
  exact Subtype.ext h1
 ·
  exfalso
  have h1 : oi m.1 = 1 := MonoidHom.mem_ker.mp m.2
  rw [htau,oj] at h1
  have h2 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h1
  exact absurd h2 (by decide)
private def on {Q : Type*} [Group Q] (i j : Fin 3) (_hij : i ≠ j) :
    MulAut (Q × Multiplicative (Fin 3 → ZMod 2)) :=
  { toFun := fun ⟨q,a⟩ =>
      ⟨q,Multiplicative.ofAdd (fun k => if k = i then a.toAdd i + a.toAdd j else a.toAdd k)⟩
    invFun := fun ⟨q,a⟩ =>
      ⟨q,Multiplicative.ofAdd (fun k => if k = i then a.toAdd i + a.toAdd j else a.toAdd k)⟩
    left_inv := fun ⟨q,a⟩ => by
      dsimp only
      refine Prod.ext rfl ?_
      apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd]
      funext k
      by_cases hk : k = i
      · subst hk
        have hji : j ≠ k := _hij.symm
        simp [hji,add_assoc,b4]
      · simp [hk]
    right_inv := fun ⟨q,a⟩ => by
      dsimp only
      refine Prod.ext rfl ?_
      apply Multiplicative.toAdd.injective
      simp only [toAdd_ofAdd]
      funext k
      by_cases hk : k = i
      · subst hk
        have hji : j ≠ k := _hij.symm
        simp [hji,add_assoc,b4]
      · simp [hk]
    map_mul' := fun ⟨q1,a1⟩ ⟨q2,a2⟩ => by
      dsimp only
      refine Prod.ext rfl ?_
      apply Multiplicative.toAdd.injective
      simp only [Prod.snd_mul,toAdd_mul,Pi.add_apply,toAdd_ofAdd]
      funext k
      by_cases hk : k = i <;> simp [hk];ring }
private lemma oo (Q : Type*) [Group Q]
  (hZQ : Subgroup.center Q = ⊥) :
  Subgroup.center (MulAut (Q × Multiplicative (Fin 3 → ZMod 2))) = ⊥ := by
 let A := Multiplicative (Fin 3 → ZMod 2)
 rw [Subgroup.eq_bot_iff_forall]
 intro φ hφ
 have hcent : ∀ p : Q × A,p ∈ Subgroup.center (Q × A) ↔ p.1 = 1 := fun ⟨q,a⟩ => by
  rw [Subgroup.mem_center_iff]
  constructor
  ·
   intro hp
   have hq : q ∈ Subgroup.center Q := Subgroup.mem_center_iff.mpr fun q0 =>
    congrArg Prod.fst (hp (q0,1))
   rw [hZQ,Subgroup.mem_bot] at hq
   exact hq
  ·
   rintro rfl ⟨q0,a0⟩
   apply Prod.ext
   ·
    simp
   ·
    simp only [Prod.snd_mul];exact mul_comm a0 a
 have hφ_center : ∀ a : A,(φ (1,a)).1 = 1 := fun a => by
  have hmem : (1,a) ∈ Subgroup.center (Q × A) := (hcent (1,a)).mpr rfl
  have hmem' : φ (1,a) ∈ Subgroup.center (Q × A) := by
   rw [Subgroup.mem_center_iff]
   intro y
   obtain ⟨x,rfl⟩ := φ.surjective y
   rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hmem x]
  exact (hcent _).mp hmem'
 have qe2 : ∀ (i j : Fin 3) (hij : i ≠ j) (x : Q × A),
   on i j hij (φ x) = φ (on i j hij x) := fun i j hij x => by
  have h := Subgroup.mem_center_iff.mp hφ (on i j hij)
  exact congrArg (fun α : MulAut (Q × A) => α x) h
 have qe3 : ∀ q : Q,(φ (q,1)).2 = 1 := fun q => by
  apply Multiplicative.toAdd.injective
  rw [toAdd_one]
  funext j
  have hij : ∃ i : Fin 3,i ≠ j := by
   fin_cases j
   ·
    exact ⟨1,by decide⟩
   ·
    exact ⟨0,by decide⟩
   ·
    exact ⟨0,by decide⟩
  obtain ⟨i,hij⟩ := hij
  have htr := congrFun (congrArg (fun p : Q × A => p.2.toAdd) (qe2 i j hij (q,1))) i
  have q7 : on (Q := Q) i j hij (q,1) = (q,1) := by
   refine Prod.ext rfl ?_
   apply Multiplicative.toAdd.injective
   funext k
   simp [on]
  rw [q7] at htr
  have htr' : (φ (q,1)).2.toAdd i + (φ (q,1)).2.toAdd j = (φ (q,1)).2.toAdd i := by
   have h1 : (on (Q := Q) i j hij (φ (q,1))).2.toAdd i =
     (φ (q,1)).2.toAdd i + (φ (q,1)).2.toAdd j := by
    change Multiplicative.toAdd (Multiplicative.ofAdd (fun k =>
     if k = i then (φ (q,1)).2.toAdd i + (φ (q,1)).2.toAdd j else (φ (q,1)).2.toAdd k)) i = _
    rw [toAdd_ofAdd];exact if_pos rfl
   rw [← h1];exact htr
  have h0 := congrArg (· + (φ (q,1)).2.toAdd i) htr'
  rw [add_right_comm,b4,zero_add] at h0
  exact h0
 have qe4 : ∀ r : Fin 3,φ (1,Multiplicative.ofAdd (Pi.single r 1)) =
   (1,Multiplicative.ofAdd (Pi.single r 1)) := fun r => by
  refine Prod.ext (hφ_center _) ?_
  have qe5 : ∀ j : Fin 3,j ≠ r →
    (φ (1,Multiplicative.ofAdd (Pi.single r 1))).2.toAdd j = 0 := fun j hjr => by
   have hij : ∃ i : Fin 3,i ≠ j := by
    fin_cases j
    ·
     exact ⟨1,by decide⟩
    ·
     exact ⟨0,by decide⟩
    ·
     exact ⟨0,by decide⟩
   obtain ⟨i,hij⟩ := hij
   have q7 : on (Q := Q) i j hij (1,Multiplicative.ofAdd (Pi.single r 1)) =
     (1,Multiplicative.ofAdd (Pi.single r 1)) := by
    refine Prod.ext rfl ?_
    apply Multiplicative.toAdd.injective
    simp only [on,toAdd_ofAdd]
    funext k
    by_cases hk : k = i
    ·
     subst hk;simp [Pi.single_apply,hjr.symm]
    ·
     simp [hk]
   have htr := congrFun (congrArg (fun p : Q × A => p.2.toAdd)
    (qe2 i j hij (1,Multiplicative.ofAdd (Pi.single r 1)))) i
   rw [q7] at htr
   have htr' : (φ (1,Multiplicative.ofAdd (Pi.single r 1))).2.toAdd i +
     (φ (1,Multiplicative.ofAdd (Pi.single r 1))).2.toAdd j =
     (φ (1,Multiplicative.ofAdd (Pi.single r 1))).2.toAdd i := by
    have h1 : (on (Q := Q) i j hij (φ (1,Multiplicative.ofAdd (Pi.single r 1)))).2.toAdd i =
      (φ (1,Multiplicative.ofAdd (Pi.single r 1))).2.toAdd i +
      (φ (1,Multiplicative.ofAdd (Pi.single r 1))).2.toAdd j := by
     change Multiplicative.toAdd (Multiplicative.ofAdd (fun k =>
      if k = i then (φ (1,Multiplicative.ofAdd (Pi.single r 1))).2.toAdd i +
       (φ (1,Multiplicative.ofAdd (Pi.single r 1))).2.toAdd j
      else (φ (1,Multiplicative.ofAdd (Pi.single r 1))).2.toAdd k)) i = _
     rw [toAdd_ofAdd];exact if_pos rfl
    rw [← h1];exact htr
   have h0 := congrArg (· + (φ (1,Multiplicative.ofAdd (Pi.single r 1))).2.toAdd i) htr'
   rw [add_right_comm,b4,zero_add] at h0
   exact h0
  have hr1 : (φ (1,Multiplicative.ofAdd (Pi.single r 1))).2.toAdd r = 1 := by
   rcases db ((φ (1,Multiplicative.ofAdd (Pi.single r 1))).2.toAdd r) with h0 | h1
   ·
    exfalso
    have qe6 : (φ (1,Multiplicative.ofAdd (Pi.single r 1))).2 = 1 := by
     apply Multiplicative.toAdd.injective;rw [toAdd_one];funext j
     by_cases hj : j = r
     ·
      subst hj;exact h0
     ·
      exact qe5 j hj
    have hp1 : φ (1,Multiplicative.ofAdd (Pi.single r 1)) = 1 :=
     Prod.ext (hφ_center _) qe6
    have hinj := φ.injective (hp1.trans (map_one φ).symm)
    have h10 := congrFun (congrArg (fun p : Q × A => p.2.toAdd) hinj) r
    simp at h10
   ·
    exact h1
  apply Multiplicative.toAdd.injective
  funext j
  simp only [toAdd_ofAdd]
  by_cases hj : j = r
  ·
   subst hj;rw [Pi.single_eq_same];exact hr1
  ·
   rw [Pi.single_eq_of_ne hj];exact qe5 j hj
 have qe7 : ∀ a : A,φ (1,a) = (1,a) := fun a => by
  have qe8 : a =
    Multiplicative.ofAdd (a.toAdd 0 • Pi.single 0 1) *
    Multiplicative.ofAdd (a.toAdd 1 • Pi.single 1 1) *
    Multiplicative.ofAdd (a.toAdd 2 • Pi.single 2 1) := by
   apply Multiplicative.toAdd.injective
   rw [toAdd_mul,toAdd_mul,toAdd_ofAdd,toAdd_ofAdd,toAdd_ofAdd]
   funext k;fin_cases k <;> simp [Pi.single_apply]
  have hsm : ∀ (c : ZMod 2) (r : Fin 3),
    φ (1,Multiplicative.ofAdd (c • Pi.single r 1)) =
    (1,Multiplicative.ofAdd (c • Pi.single r 1)) := fun c r => by
   rcases db c with rfl | rfl
   ·
    have hz : ((1 : Q),Multiplicative.ofAdd ((0 : ZMod 2) • Pi.single r 1)) = (1 : Q × A) := by
     rw [zero_smul,ofAdd_zero];rfl
    rw [hz,map_one]
   ·
    simpa using qe4 r
  rw [qe8]
  let e0 : A := Multiplicative.ofAdd (a.toAdd 0 • Pi.single 0 1)
  let e1 : A := Multiplicative.ofAdd (a.toAdd 1 • Pi.single 1 1)
  let e2 : A := Multiplicative.ofAdd (a.toAdd 2 • Pi.single 2 1)
  change φ (1,e0 * e1 * e2) = (1,e0 * e1 * e2)
  have hmul : ((1 : Q),e0 * e1 * e2) = (1,e0) * (1,e1) * (1,e2) := by
   apply Prod.ext <;> simp
  rw [hmul,map_mul,map_mul,hsm,hsm,hsm,← hmul]
 have hψ_surj : Function.Surjective (fun q : Q => (φ (q,1)).1) := fun y => by
  obtain ⟨⟨q0,a0⟩,hq0a0⟩ := φ.surjective (y,1)
  have hmul : (q0,a0) = (q0,1) * (1,a0) := by refine Prod.ext (by simp) (by simp)
  rw [hmul,map_mul,qe7 a0] at hq0a0
  have hy : (φ (q0,1)).1 * 1 = y := congrArg Prod.fst hq0a0
  exact ⟨q0,by simpa using hy⟩
 have qe9 : ∀ q : Q,φ (q,1) = (q,1) := fun q => by
  refine Prod.ext ?_ (qe3 q)
  have hcomm : (φ (q,1)).1⁻¹ * q ∈ Subgroup.center Q := by
   rw [Subgroup.mem_center_iff]
   intro y
   obtain ⟨x,rfl⟩ := hψ_surj y
   have hconj := Subgroup.mem_center_iff.mp hφ (MulAut.conj (q,1))
   have hx := congrArg (fun α : MulAut (Q × A) => (α (x,1)).1) hconj
   change q * (φ (x,1)).1 * q⁻¹ = (φ ((q,1) * (x,1) * (q,1)⁻¹)).1 at hx
   rw [map_mul,map_mul,map_inv] at hx
   simp only [Prod.fst_mul,Prod.fst_inv] at hx
   have hcomm' := congrArg (fun z : Q => (φ (q,1)).1⁻¹ * z * q) hx
   simp only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] at hcomm'
   simpa only [mul_assoc] using hcomm'.symm
  rw [hZQ,Subgroup.mem_bot] at hcomm
  exact inv_mul_eq_one.mp hcomm
 exact MulEquiv.ext fun ⟨q,a⟩ => by
  have hmul : (q,a) = (q,1) * (1,a) := by refine Prod.ext (by simp) (by simp)
  rw [hmul,map_mul,qe9 q,qe7 a]
  rfl
private lemma op (M : M2) : (⟨M,⟨R_SL2,1,0⟩⟩ : W) ^ 3 = 1 := by
  let x : W := ⟨M,⟨R_SL2,1,0⟩⟩
  have hx2 : x * x = ⟨M + R_SL2.1 * M,⟨R_SL2 * R_SL2,1,0⟩⟩ := by
    dsimp only [x]
    rw [gq]
    apply W.ext
    · dsimp only
      simp only [gh,↓reduceIte,ep,mul_one,inv_one,Matrix.mul_one]
    · simp only [ga,mul_one]
  have hx3 : x * x * x = 1 := by
    dsimp only [x]
    rw [hx2,gq]
    apply W.ext
    · dsimp only
      have va : gh ⟨R_SL2 * R_SL2,1,0⟩ M = R_SL2.1 * (R_SL2.1 * M) := by
        simp only [gh,mul_one,inv_one,ep,Matrix.mul_one,↓reduceIte]
        rw [en,Matrix.mul_assoc]
      rw [va,show M + R_SL2.1 * M + R_SL2.1 * (R_SL2.1 * M) = 0 by
        rw [add_assoc,add_comm (R_SL2.1 * M),fo M,h6],gr]
    · simp only [ga,mul_one]
      have hr3 : R_SL2 * R_SL2 * R_SL2 = 1 := by
        calc R_SL2 * R_SL2 * R_SL2 = R_SL2 ^ 3 := by simp only [pow_succ,pow_zero,one_mul]
          _ = 1 := et
      rw [hr3];rfl
  calc x ^ 3 = x * x * x := by simp only [pow_succ,pow_zero,one_mul]
    _ = 1 := hx3
private lemma oq : (⟨0,⟨1,R_SL2,0⟩⟩ : W) ^ 3 = 1 := by
  let x : W := ⟨0,⟨1,R_SL2,0⟩⟩
  have qfa : ∀ o : O4,gh o 0 = 0 := gi
  have hx2 : x * x = ⟨0,⟨1,R_SL2 * R_SL2,0⟩⟩ := by
    dsimp only [x]
    rw [gq]
    apply W.ext
    · dsimp only;rw [qfa,zero_add]
    · simp only [ga,one_mul]
  calc x ^ 3 = x * x * x := by simp only [pow_succ,pow_zero,one_mul]
    _ = 1 := by
        dsimp only [x]
        rw [hx2,gq]
        apply W.ext
        · dsimp only;rw [qfa,zero_add];rfl
        · simp only [ga,one_mul]
          have hr3 : R_SL2 * R_SL2 * R_SL2 = 1 := by
            calc R_SL2 * R_SL2 * R_SL2 = R_SL2 ^ 3 := by simp only [pow_succ,pow_zero,one_mul]
              _ = 1 := et
          rw [hr3];rfl
private lemma os (n : W) (h : ∀ w : W,w ^ 3 = 1 → n * w = w * n) : n = 1 := by
  let x0 : W := ⟨0,⟨R_SL2,1,0⟩⟩
  have h0R : n * x0 = x0 * n := h x0 (op 0)
  have qfb : n * x0⁻¹ = x0⁻¹ * n := by
    rw [mul_inv_eq_iff_eq_mul,mul_assoc,h0R,← mul_assoc,inv_mul_cancel,one_mul]
  have qfc : ∀ M : M2,n * ⟨M,1⟩ = ⟨M,1⟩ * n := fun M => by
    let xM : W := ⟨M,⟨R_SL2,1,0⟩⟩
    have hM : n * xM = xM * n := h xM (op M)
    have qfd : xM * x0⁻¹ = ⟨M,1⟩ := by
      dsimp only [xM,x0]
      rw [gs,gq]
      apply W.ext
      · simp [gi]
      · simp
    calc n * ⟨M,1⟩ = n * (xM * x0⁻¹) := by rw [← qfd]
      _ = (n * xM) * x0⁻¹ := (mul_assoc _ _ _).symm
      _ = (xM * n) * x0⁻¹ := by rw [hM]
      _ = xM * (n * x0⁻¹) := mul_assoc _ _ _
      _ = xM * (x0⁻¹ * n) := by rw [qfb]
      _ = (xM * x0⁻¹) * n := (mul_assoc _ _ _).symm
      _ = ⟨M,1⟩ * n := by rw [qfd]
  rcases n with ⟨Y,⟨L,R,t⟩⟩
  rcases db t with rfl | rfl
  · have wa : R_SL2.1 * Y = Y := by
      have hm := (congrArg W.mat h0R).symm
      dsimp only [x0] at hm
      simp only [gq] at hm
      rw [gi,add_zero,zero_add] at hm
      simpa [gh,ep] using hm
    have hY : Y = 0 := h7 Y wa
    have wb : L * R_SL2 = R_SL2 * L := by
      have h' := congrArg (fun x : W => x.o.left) h0R
      dsimp only [x0] at h'
      simpa [gq,ga] using h'
    have qfe : L = R := by
      have hm := congrArg W.mat (qfc 1)
      simp only [gq,hY,zero_add] at hm
      rw [gj] at hm
      dsimp only [gh] at hm
      simp only [↓reduceIte,Matrix.mul_one,add_zero] at hm
      have hL1 : L.1 = R.1 := by
        have h' := congrArg (· * R.1) hm
        rwa [Matrix.mul_assoc,← en,inv_mul_cancel,ep,Matrix.mul_one,
          Matrix.one_mul] at h'
      exact (er L R).mpr ⟨congrFun (congrFun hL1 0) 0,congrFun (congrFun hL1 0) 1,
        congrFun (congrFun hL1 1) 0,congrFun (congrFun hL1 1) 1⟩
    subst qfe
    have qff : L.1 * !![1,0;0,0] * L⁻¹.1 = !![1,0;0,0] := by
      have hm := congrArg W.mat (qfc !![1,0;0,0])
      simp only [gq,hY,zero_add,add_zero] at hm
      rw [gj] at hm
      simpa [gh] using hm
    have hL1 : L = 1 := by
      rcases ia L wb with rfl | rfl | rfl
      · rfl
      · exfalso;revert qff;simp [R_SL2,b9];decide
      · exfalso;revert qff;simp [R_SL2,en,b9];decide
    subst hL1
    apply W.ext
    · exact hY
    · rfl
  · exfalso
    have hr := congrArg (fun x : W => x.o.right) h0R
    dsimp only [x0] at hr
    simp only [gq] at hr
    rw [gb,ga,f5] at hr
    dsimp only at hr
    rw [one_mul] at hr
    have hr1 : R_SL2⁻¹ = 1 := by
      calc R_SL2⁻¹ = R⁻¹ * (R * R_SL2⁻¹) := by group
        _ = R⁻¹ * R := by rw [hr]
        _ = 1 := inv_mul_cancel R
    exact fd (inv_eq_one.mp hr1)
private def ou (q : W × K8) (x : P7 × W) : P7 × W :=
  (⟨q.2.lin.val *ᵥ x.1.u,
    q.2.lin.val *ᵥ x.1.v + q.2.mat *ᵥ (q.2.lin.val *ᵥ x.1.u) +
      x.1.s • q.2.vecs 0 + (gw x.2).toAdd • q.2.vecs 1 + (gx x.2).toAdd • q.2.vecs 2,
    x.1.s⟩,
   q.1 * x.2 * q.1⁻¹)
private lemma ov (x : P7 × W) : ou 1 x = x := by
 refine Prod.ext (P7.ext ?_ ?_ rfl) (by simp [ou])
 ·
  simp [ou,lh]
 ·
  simp [ou,lh]
private lemma ow (q1 q2 : W × K8) (x : P7 × W) :
  ou (q1 * q2) x = ou q1 (ou q2 x) := by
 rcases q1 with ⟨w1,⟨v1,M1,L1⟩⟩
 rcases q2 with ⟨w2,⟨v2,M2,L2⟩⟩
 rcases x with ⟨⟨u,v,s⟩,w⟩
 refine Prod.ext (P7.ext ?_ ?_ rfl) ?_
 ·
  simp [ou,lg,Units.val_mul,Matrix.mulVec_mulVec]
 ·
  simp only [ou,Prod.snd_mul,Prod.fst_mul,lg,j4,j5,
   Units.val_mul,Matrix.mulVec_add,Matrix.mulVec_smul]
  have qc6 : (L1.val * L2.val) *ᵥ u = L1.val *ᵥ (L2.val *ᵥ u) :=
   (Matrix.mulVec_mulVec _ _ _).symm
  have qfg : (L1.val * L2.val) *ᵥ v = L1.val *ᵥ (L2.val *ᵥ v) :=
   (Matrix.mulVec_mulVec _ _ _).symm
  have hM2 : (L1.val * M2 * L1⁻¹.val) *ᵥ (L1.val *ᵥ (L2.val *ᵥ u)) =
    L1.val *ᵥ (M2 *ᵥ (L2.val *ᵥ u)) := by
   rw [Matrix.mulVec_mulVec,Matrix.mul_assoc (L1.val * M2) L1⁻¹.val L1.val,
    ← Units.val_mul,inv_mul_cancel,Units.val_one,Matrix.mul_one,← Matrix.mulVec_mulVec]
  rw [Matrix.add_mulVec,qc6,qfg,hM2]
  ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
 ·
  dsimp only [ou,Prod.fst_mul];group
private lemma ox (q : W × K8) (x y : P7 × W) :
  ou q (x * y) = ou q x * ou q y := by
 rcases q with ⟨w0,⟨vecs,M,L⟩⟩
 rcases x with ⟨⟨ux,vx,sx⟩,wx⟩
 rcases y with ⟨⟨uy,vy,sy⟩,wy⟩
 refine Prod.ext (P7.ext ?_ ?_ rfl) ?_
 ·
  simp [ou,kj,Matrix.mulVec_add]
 ·
  simp only [ou,Prod.fst_mul,Prod.snd_mul,kj,map_mul,toAdd_mul,
   Matrix.mulVec_add,Matrix.mulVec_smul,add_smul]
  ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
 ·
  dsimp only [ou,Prod.snd_mul];group
private def oy (q : W × K8) : MulAut (P7 × W) where
 toFun := ou q
 invFun := ou q⁻¹
 left_inv x := by rw [← ow,inv_mul_cancel,ov]
 right_inv x := by rw [← ow,mul_inv_cancel,ov]
 map_mul' := ox q
private def oz : W × K8 →* MulAut (P7 × W) where
 toFun := oy
 map_one' := MulEquiv.ext ov
 map_mul' q1 q2 := MulEquiv.ext (ow q1 q2)
private lemma o1 : Function.Injective oz := by
  rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
  rintro ⟨w0,⟨vecs,M,L⟩⟩ hmem
  rw [MonoidHom.mem_ker] at hmem
  have hw0 : w0 = 1 := by
    have hcomm : w0 ∈ Subgroup.center W := by
      rw [Subgroup.mem_center_iff]
      intro w
      have h : w0 * w * w0⁻¹ = w :=
        congrArg (fun α : MulAut (P7 × W) => (α (1,w)).2) hmem
      calc w * w0 = (w0 * w * w0⁻¹) * w0 := by rw [h]
        _ = w0 * w := by group
    rw [ig,Subgroup.mem_bot] at hcomm
    exact hcomm
  have hL : L = 1 := by
    apply Units.ext
    apply Matrix.ext_of_mulVec_single
    intro j
    have h := congrArg (fun α : MulAut (P7 × W) => (α (⟨0,Pi.single j 1,0⟩,1)).1.v) hmem
    change (ou (w0,⟨vecs,M,L⟩) (⟨0,Pi.single j 1,0⟩,1)).1.v = Pi.single j 1 at h
    simp only [ou,Matrix.mulVec_zero,add_zero,zero_smul,map_one,toAdd_one] at h
    exact h.trans (Matrix.one_mulVec _).symm
  subst hw0;subst hL
  have hv0 : vecs 0 = 0 := by
    have h := congrArg (fun α : MulAut (P7 × W) => (α (⟨0,0,1⟩,1)).1.v) hmem
    change (ou (1,⟨vecs,M,1⟩) (⟨0,0,1⟩,1)).1.v = 0 at h
    simp only [ou,Units.val_one,Matrix.one_mulVec,Matrix.mulVec_zero,add_zero,zero_add,
      one_smul,map_one,toAdd_one,zero_smul] at h
    exact h
  have hM : M = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have h := congrArg (fun α : MulAut (P7 × W) => (α (⟨Pi.single j 1,0,0⟩,1)).1.v) hmem
    change (ou (1,⟨vecs,M,1⟩) (⟨Pi.single j 1,0,0⟩,1)).1.v = 0 at h
    simp only [ou,Units.val_one,Matrix.one_mulVec,Matrix.mulVec_zero,zero_add,zero_smul,
      add_zero,map_one,toAdd_one] at h
    exact h.trans (Matrix.zero_mulVec _).symm
  subst hM
  have hv1 : vecs 1 = 0 := by
    let w1 : W := ⟨0,⟨1,1,1⟩⟩
    have h := congrArg (fun α : MulAut (P7 × W) => (α (⟨0,0,0⟩,w1)).1.v) hmem
    change (ou (1,⟨vecs,0,1⟩) (⟨0,0,0⟩,w1)).1.v = 0 at h
    have hpt : (gw w1).toAdd = 1 := rfl
    have hps : (gx w1).toAdd = 0 := by simp [w1,df]
    simp only [ou,Units.val_one,Matrix.one_mulVec,Matrix.mulVec_zero,Matrix.zero_mulVec,
      add_zero,zero_add,zero_smul,one_smul,hpt,hps] at h
    exact h
  have hv2 : vecs 2 = 0 := by
    let w2 : W := ⟨0,⟨S_SL2,1,0⟩⟩
    have h := congrArg (fun α : MulAut (P7 × W) => (α (⟨0,0,0⟩,w2)).1.v) hmem
    change (ou (1,⟨vecs,0,1⟩) (⟨0,0,0⟩,w2)).1.v = 0 at h
    have hpt : (gw w2).toAdd = 0 := rfl
    have hps : (gx w2).toAdd = 1 := by simp [w2,de,S_SL2]
    simp only [ou,Units.val_one,Matrix.one_mulVec,Matrix.mulVec_zero,Matrix.zero_mulVec,
      add_zero,zero_add,zero_smul,one_smul,hpt,hps] at h
    exact h
  have za : vecs = 0 := funext fun i => by fin_cases i <;> assumption
  subst za
  rfl
private lemma o2 (p : P7) : p ^ 4 = 1 := by
  rcases p with ⟨u,v,s⟩
  have hp2 : (⟨u,v,s⟩ : P7) * ⟨u,v,s⟩ = ⟨0,s • u,0⟩ := by
    apply P7.ext
    · exact k3 u
    · simp only [kj]
      ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      calc v i + v i + s * u i = 0 + s * u i := by rw [b4]
        _ = s * u i := zero_add _
    · exact b4 s
  have hp4 : (⟨0,s • u,0⟩ : P7) * ⟨0,s • u,0⟩ = 1 := by
    apply P7.ext
    · simp [kj,kk]
    · simp [kj,kk,k3]
    · simp [kj,kk]
  calc (⟨u,v,s⟩ : P7) ^ 4
      = ((⟨u,v,s⟩ : P7) * ⟨u,v,s⟩) * (⟨u,v,s⟩ * ⟨u,v,s⟩) := by
          simp only [pow_succ,pow_zero,one_mul,mul_assoc]
    _ = 1 := by rw [hp2,hp4]
private lemma o3 (p : P7) : p ∈ Subgroup.center P7 ↔ p.u = 0 ∧ p.s = 0 := by
 rw [Subgroup.mem_center_iff]
 constructor
 ·
  intro hp
  have hu : p.u = 0 := by
   have h := congrArg P7.v (hp ⟨0,0,1⟩)
   simp only [kj,smul_zero,add_zero,one_smul,zero_add] at h
   exact add_left_cancel (h.trans (add_zero p.v).symm)
  have hs : p.s = 0 := by
   have h := congrArg P7.v (hp ⟨Pi.single 0 1,0,0⟩)
   simp only [kj,add_zero,zero_smul,zero_add] at h
   have h1 := congrFun (add_left_cancel (h.symm.trans (add_zero p.v).symm)) 0
   simpa using h1
  exact ⟨hu,hs⟩
 ·
  rintro ⟨hu,hs⟩ q
  apply P7.ext <;> simp [kj,hu,hs,add_comm]
private lemma o4 (α : MulAut P7) (p : P7) : (α p).s = p.s := by
  classical
  have qfh : ∀ x : P7,x.s = 0 → 256 ≤ Nat.card { q : P7 // x * q = q * x } := fun x hx => by
    let f : V4 × V4 → { q : P7 // x * q = q * x } := fun ⟨u,v⟩ =>
      ⟨⟨u,v,0⟩,by apply P7.ext <;> simp [kj,hx,add_comm]⟩
    have hinj : Function.Injective f := fun ⟨u1,v1⟩ ⟨u2,v2⟩ h => by
      have hv := congrArg Subtype.val h
      exact Prod.ext (congrArg P7.u hv) (congrArg P7.v hv)
    have hle := Nat.card_le_card_of_injective f hinj
    rwa [Nat.card_prod,show Nat.card V4 = 16 from by simp [Nat.card_eq_fintype_card]] at hle
  have qfi : ∀ x : P7,x.s = 1 → Nat.card { q : P7 // x * q = q * x } ≤ 32 := fun x hx => by
    let g : { q : P7 // x * q = q * x } → V4 × ZMod 2 := fun ⟨q,_⟩ => (q.v,q.s)
    have hinj : Function.Injective g := fun ⟨q1,hq1⟩ ⟨q2,hq2⟩ heq => by
      have hv : q1.v = q2.v := congrArg Prod.fst heq
      have hs : q1.s = q2.s := congrArg Prod.snd heq
      have qfj : ∀ q : P7,x * q = q * x → q.u = q.s • x.u := fun q hq => by
        have h' := congrArg P7.v hq
        simp only [kj,hx,one_smul] at h'
        have hsub := congrArg (· + (x.v + q.v)) h'
        have qfk : x.v + q.v + q.u + (x.v + q.v) = q.u := by
          ext i;simp only [Pi.add_apply]
          calc x.v i + q.v i + q.u i + (x.v i + q.v i)
              = (x.v i + x.v i) + (q.v i + q.v i) + q.u i := by ring
            _ = q.u i := by rw [b4,b4,zero_add,zero_add]
        have qfl : q.v + x.v + q.s • x.u + (x.v + q.v) = q.s • x.u := by
          ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
          calc q.v i + x.v i + q.s * x.u i + (x.v i + q.v i)
              = (x.v i + x.v i) + (q.v i + q.v i) + q.s * x.u i := by ring
            _ = q.s * x.u i := by rw [b4,b4,zero_add,zero_add]
        rw [qfk,qfl] at hsub
        exact hsub
      exact Subtype.ext (P7.ext (by rw [qfj q1 hq1,qfj q2 hq2,hs]) hv hs)
    have hle := Nat.card_le_card_of_injective g hinj
    rw [Nat.card_prod,show Nat.card V4 = 16 from by simp [Nat.card_eq_fintype_card],
      show Nat.card (ZMod 2) = 2 from by simp [Nat.card_eq_fintype_card]] at hle
    exact hle
  have ua : Nat.card { q : P7 // (α p) * q = q * (α p) } =
      Nat.card { q : P7 // p * q = q * p } := by
    let e : { q : P7 // p * q = q * p } ≃ { q : P7 // (α p) * q = q * (α p) } :=
      { toFun := fun ⟨q,hq⟩ => ⟨α q,by rw [← map_mul,← map_mul,hq]⟩
        invFun := fun ⟨q,hq⟩ => ⟨α.symm q,by
          have h := congrArg α.symm hq
          simpa only [map_mul,MulEquiv.symm_apply_apply] using h⟩
        left_inv := fun ⟨q,_⟩ => Subtype.ext (α.symm_apply_apply q)
        right_inv := fun ⟨q,_⟩ => Subtype.ext (α.apply_symm_apply q) }
    exact (Nat.card_congr e).symm
  rcases db p.s with hp0 | hp1 <;> rcases db (α p).s with ha0 | ha1
  · rw [hp0,ha0]
  · exfalso
    have h1 := qfh p hp0
    have h2 := qfi (α p) ha1
    omega
  · exfalso
    have h1 := qfh (α p) ha0
    have h2 := qfi p hp1
    omega
  · rw [hp1,ha1]
private lemma o5 : Function.Surjective oz := by
  intro φ
  have qfm : ∀ (p : P7),(φ (p,1)).2 = 1 := fun p => by
    apply os
    intro w hw3
    obtain ⟨⟨n0,m0⟩,hnm⟩ := φ.surjective (1,w)
    have qfn : n0 ^ 3 = 1 := by
      have h3 : (n0,m0) ^ 3 = 1 := by
        apply φ.injective
        rw [map_pow,hnm,map_one]
        exact Prod.ext rfl hw3
      exact congrArg Prod.fst h3
    have qfo : n0 = 1 := by
      have h4 := o2 n0
      calc n0 = n0 ^ 4 * (n0 ^ 3)⁻¹ := by group
        _ = 1 := by rw [h4,qfn,inv_one,mul_one]
    subst qfo
    have hcomm := congrArg (fun z : P7 × W => z.2)
      (by calc φ (p,1) * (1,w) = φ (p,1) * φ (1,m0) := by rw [hnm]
        _ = φ ((p,1) * (1,m0)) := (map_mul φ _ _).symm
        _ = φ ((1,m0) * (p,1)) := by
            congr 1;exact Prod.ext (by simp) (by simp)
        _ = φ (1,m0) * φ (p,1) := map_mul φ _ _
        _ = (1,w) * φ (p,1) := by rw [hnm])
    simpa using hcomm
  have hψP_inj : Function.Injective (fun p : P7 => (φ (p,1)).1) := fun p1 p2 heq => by
    have h : φ (p1,1) = φ (p2,1) := Prod.ext heq (by rw [qfm p1,qfm p2])
    exact congrArg Prod.fst (φ.injective h)
  have hψP_bij : Function.Bijective (fun p : P7 => (φ (p,1)).1) :=
    (Finite.injective_iff_bijective.mp hψP_inj)
  let α_hom : P7 →* P7 :=
    { toFun := fun p => (φ (p,1)).1
      map_one' := by rw [show ((1 : P7),(1 : W)) = 1 from rfl,map_one];rfl
      map_mul' := fun p1 p2 => by
        have h : ((p1 * p2 : P7),(1 : W)) = (p1,1) * (p2,1) := Prod.ext rfl (mul_one 1).symm
        rw [h,map_mul];rfl }
  let α : MulAut P7 := MulEquiv.ofBijective α_hom hψP_bij
  have qfp : ∀ w : W,(φ (1,w)).1 ∈ Subgroup.center P7 := fun w => by
    rw [Subgroup.mem_center_iff]
    intro p'
    obtain ⟨p,hp⟩ := α.surjective p'
    have hcomm := congrArg Prod.fst
      (by calc φ (p,1) * φ (1,w) = φ ((p,1) * (1,w)) := (map_mul φ _ _).symm
        _ = φ ((1,w) * (p,1)) := by congr 1;exact Prod.ext (by simp) (by simp)
        _ = φ (1,w) * φ (p,1) := map_mul φ _ _)
    change α p * (φ (1,w)).1 = (φ (1,w)).1 * α p at hcomm
    rw [hp] at hcomm
    exact hcomm
  have qfq : ∀ w : W,(φ (1,w)).1.u = 0 := fun w => ((o3 _).mp (qfp w)).1
  have qfr : ∀ w : W,(φ (1,w)).1.s = 0 := fun w => ((o3 _).mp (qfp w)).2
  have qfs : ∀ i : Fin 4,∃ a b : ZMod 2,
      ∀ w : W,(φ (1,w)).1.v i = a * (gw w).toAdd + b * (gx w).toAdd := fun i => by
    let f : W →* Multiplicative (ZMod 2) :=
      { toFun := fun w => Multiplicative.ofAdd ((φ (1,w)).1.v i)
        map_one' := by
          have h1 : (φ ((1 : P7),(1 : W))).1.v = 0 := by
            rw [show ((1 : P7),(1 : W)) = 1 from rfl,map_one];rfl
          rw [h1];rfl
        map_mul' := fun w1 w2 => by
          have hm : (1,w1 * w2) = ((1 : P7),w1) * (1,w2) := Prod.ext (mul_one 1).symm rfl
          have hmv : (φ (1,w1 * w2)).1.v i = (φ (1,w1)).1.v i + (φ (1,w2)).1.v i := by
            have hφ : φ (1,w1 * w2) = φ (1,w1) * φ (1,w2) := by rw [hm,map_mul]
            have h := congrFun (congrArg (fun z : P7 × W => z.1.v) hφ) i
            simp only [Prod.fst_mul,kj,qfr w1,zero_smul,add_zero] at h
            exact h
          change Multiplicative.ofAdd ((φ (1,w1 * w2)).1.v i) = _
          rw [hmv,ofAdd_add] }
    exact i9 f
  choose a12 ha12 using qfs
  let vec1 : V4 := fun i => a12 i
  have qft : ∀ i : Fin 4,∃ b : ZMod 2,
      ∀ w : W,(φ (1,w)).1.v i = vec1 i * (gw w).toAdd + b * (gx w).toAdd := ha12
  choose vec2 hvec12 using qft
  have qfu : ∀ w : W,(φ (1,w)).1.v = (gw w).toAdd • vec1 + (gx w).toAdd • vec2 := fun w => by
    ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm];exact hvec12 i w
  have hψW_surj : Function.Surjective (fun w : W => (φ (1,w)).2) := fun y => by
    obtain ⟨⟨p0,w0⟩,hpw⟩ := φ.surjective (1,y)
    have hmul : (p0,w0) = (p0,1) * (1,w0) := Prod.ext (mul_one p0).symm (one_mul w0).symm
    rw [hmul,map_mul] at hpw
    have hy : (φ (p0,1)).2 * (φ (1,w0)).2 = y := congrArg Prod.snd hpw
    rw [qfm p0,one_mul] at hy
    exact ⟨w0,hy⟩
  let ψW_hom : W →* W :=
    { toFun := fun w => (φ (1,w)).2
      map_one' := by rw [show ((1 : P7),(1 : W)) = 1 from rfl,map_one];rfl
      map_mul' := fun w1 w2 => by
        have hm : ((1 : P7),w1 * w2) = (1,w1) * (1,w2) := Prod.ext (mul_one 1).symm rfl
        rw [hm,map_mul];rfl }
  let ψW : MulAut W := MulEquiv.ofBijective ψW_hom (Finite.surjective_iff_bijective.mp hψW_surj)
  obtain ⟨w0,hw0⟩ := autW_equiv_W.surjective ψW
  have qfv : ∀ w : W,(φ (1,w)).2 = w0 * w * w0⁻¹ := fun w => by
    have := congrArg (fun β : MulAut W => β w) hw0
    exact this.symm
  have hα_cent : ∀ v : V4,(α ⟨0,v,0⟩).u = 0 ∧ (α ⟨0,v,0⟩).s = 0 := fun v => by
    rw [← o3]
    rw [Subgroup.mem_center_iff]
    intro p'
    obtain ⟨p,rfl⟩ := α.surjective p'
    rw [← map_mul,← map_mul]
    congr 1
    exact Subgroup.mem_center_iff.mp ((o3 ⟨0,v,0⟩).mpr ⟨rfl,rfl⟩) p
  let c : Fin 4 → V4 := fun j => (α ⟨0,Pi.single j 1,0⟩).v
  have hα_v_add : ∀ v1 v2 : V4,(α ⟨0,v1 + v2,0⟩).v = (α ⟨0,v1,0⟩).v + (α ⟨0,v2,0⟩).v := fun v1 v2 => by
    have hm : (⟨0,v1 + v2,0⟩ : P7) = ⟨0,v1,0⟩ * ⟨0,v2,0⟩ := by
      apply P7.ext <;> simp [kj]
    rw [hm,map_mul,kj]
    dsimp only
    rw [(hα_cent v1).2,zero_smul,add_zero]
  have hα_v_smul : ∀ (r : ZMod 2) (v : V4),(α ⟨0,r • v,0⟩).v = r • (α ⟨0,v,0⟩).v := fun r v => by
    rcases db r with rfl | rfl
    · rw [zero_smul,zero_smul,show (⟨0,0,0⟩ : P7) = 1 from rfl,map_one];rfl
    · simp
  have hα_v_lin : ∀ a0 a1 a2 a3 : ZMod 2,
      (α ⟨0,a0 • Pi.single 0 1 + a1 • Pi.single 1 1 + a2 • Pi.single 2 1 + a3 • Pi.single 3 1,0⟩).v =
        a0 • c 0 + a1 • c 1 + a2 • c 2 + a3 • c 3 := fun a0 a1 a2 a3 => by
    rw [hα_v_add,hα_v_add,hα_v_add,hα_v_smul,hα_v_smul,hα_v_smul,hα_v_smul]
  have hind : ∀ a0 a1 a2 a3 : ZMod 2,
      a0 • c 0 + a1 • c 1 + a2 • c 2 + a3 • c 3 = 0 →
      a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := fun a0 a1 a2 a3 hsum => by
    let v : V4 := a0 • Pi.single 0 1 + a1 • Pi.single 1 1 + a2 • Pi.single 2 1 + a3 • Pi.single 3 1
    have hv_α : α ⟨0,v,0⟩ = 1 := by
      apply P7.ext
      · exact (hα_cent v).1
      · change (α ⟨0,v,0⟩).v = 0
        rw [show (α ⟨0,v,0⟩).v = a0 • c 0 + a1 • c 1 + a2 • c 2 + a3 • c 3 from hα_v_lin a0 a1 a2 a3,hsum]
      · exact (hα_cent v).2
    have hv0 : v = 0 := congrArg P7.v (α.injective (hv_α.trans (map_one α).symm))
    have hi : ∀ j : Fin 4,v j = ![a0,a1,a2,a3] j := fun j => by
      dsimp only [v];fin_cases j <;> simp [Pi.single_apply]
    have h0 : a0 = 0 := by have := congrFun hv0 0;simpa [hi 0] using this
    have h1 : a1 = 0 := by have := congrFun hv0 1;simpa [hi 1] using this
    have h2 : a2 = 0 := by have := congrFun hv0 2;simpa [hi 2] using this
    have h3 : a3 = 0 := by have := congrFun hv0 3;simpa [hi 3] using this
    exact ⟨h0,h1,h2,h3⟩
  let L : GL4 := k5 (c 0) (c 1) (c 2) (c 3) hind
  have qfw : ∀ v : V4,(α ⟨0,v,0⟩).v = L.val *ᵥ v := fun v => by
    have qfx : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
        v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by
      ext j;fin_cases j <;> simp [Pi.single_apply]
    conv_lhs => rw [qfx,hα_v_lin]
    have hLj : ∀ j : Fin 4,L.val *ᵥ Pi.single j (1 : ZMod 2) = c j := fun j => by
      have := nj (c 0) (c 1) (c 2) (c 3) hind j
      fin_cases j <;> exact this
    conv_rhs => rw [qfx,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_add,
      Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,
      hLj 0,hLj 1,hLj 2,hLj 3]
  have hα_center_eq : ∀ v : V4,α ⟨0,v,0⟩ = ⟨0,L.val *ᵥ v,0⟩ := fun v =>
    P7.ext (hα_cent v).1 (qfw v) (hα_cent v).2
  let vec0 : V4 := (α ⟨0,0,1⟩).v
  have hα_s_sq : (α ⟨0,0,1⟩) * (α ⟨0,0,1⟩) = 1 := by
    rw [← map_mul];have hs2 : (⟨0,0,1⟩ : P7) * ⟨0,0,1⟩ = 1 := by
      apply P7.ext <;> simp [kj,kk,b4]
    rw [hs2,map_one]
  have hα_s_s : (α ⟨0,0,1⟩).s = 1 := o4 α ⟨0,0,1⟩
  have hα_s_u : (α ⟨0,0,1⟩).u = 0 := by
    have hv := congrArg P7.v hα_s_sq
    simp only [kj,kk,hα_s_s,one_smul] at hv
    rwa [k3,zero_add] at hv
  have hα_s_eq : α ⟨0,0,1⟩ = ⟨0,vec0,1⟩ := P7.ext hα_s_u rfl hα_s_s
  have hα_u_s : ∀ u : V4,(α ⟨u,0,0⟩).s = 0 := fun u => o4 α ⟨u,0,0⟩
  have hα_u_u : ∀ u : V4,(α ⟨u,0,0⟩).u = L.val *ᵥ u := fun u => by
    have yv : (⟨0,0,1⟩ : P7) * ⟨u,0,0⟩ = ⟨0,u,0⟩ * ⟨u,0,0⟩ * ⟨0,0,1⟩ := by
      apply P7.ext <;> simp [kj]
    have yv' := congrArg (fun p : P7 => p.v) (congrArg α yv)
    simp only [map_mul,hα_s_eq,hα_center_eq] at yv'
    simp only [kj,one_smul,zero_smul,add_zero,hα_u_s u] at yv'
    have h0 := congrArg (· + (vec0 + (α ⟨u,0,0⟩).v)) yv'
    have xx : vec0 + (α ⟨u,0,0⟩).v + (α ⟨u,0,0⟩).u + (vec0 + (α ⟨u,0,0⟩).v) =
        (α ⟨u,0,0⟩).u := by
      ext i;simp only [Pi.add_apply];calc vec0 i + (α ⟨u,0,0⟩).v i + (α ⟨u,0,0⟩).u i +
            (vec0 i + (α ⟨u,0,0⟩).v i)
          = (vec0 i + vec0 i) + ((α ⟨u,0,0⟩).v i + (α ⟨u,0,0⟩).v i) + (α ⟨u,0,0⟩).u i := by ring
        _ = (α ⟨u,0,0⟩).u i := by rw [b4,b4,zero_add,zero_add]
    have xy : L.val *ᵥ u + (α ⟨u,0,0⟩).v + vec0 + (vec0 + (α ⟨u,0,0⟩).v) =
        L.val *ᵥ u := by
      ext i;simp only [Pi.add_apply];calc (L.val *ᵥ u) i + (α ⟨u,0,0⟩).v i + vec0 i +
            (vec0 i + (α ⟨u,0,0⟩).v i)
          = (vec0 i + vec0 i) + ((α ⟨u,0,0⟩).v i + (α ⟨u,0,0⟩).v i) + (L.val *ᵥ u) i := by ring
        _ = (L.val *ᵥ u) i := by rw [b4,b4,zero_add,zero_add]
    rwa [xx,xy] at h0
  let qfy : M4 := Matrix.of (fun i j => (α ⟨Pi.single j 1,0,0⟩).v i)
  have hα_u_v_add : ∀ u1 u2 : V4,(α ⟨u1 + u2,0,0⟩).v = (α ⟨u1,0,0⟩).v + (α ⟨u2,0,0⟩).v := fun u1 u2 => by
    have hm : (⟨u1 + u2,0,0⟩ : P7) = ⟨u1,0,0⟩ * ⟨u2,0,0⟩ := by
      apply P7.ext <;> simp [kj]
    rw [hm,map_mul,kj]
    dsimp only
    rw [hα_u_s u1,zero_smul,add_zero]
  have hα_u_v_smul : ∀ (r : ZMod 2) (u : V4),(α ⟨r • u,0,0⟩).v = r • (α ⟨u,0,0⟩).v := fun r u => by
    rcases db r with rfl | rfl
    · rw [zero_smul,zero_smul,show (⟨0,0,0⟩ : P7) = 1 from rfl,map_one];rfl
    · simp
  have hα_u_v : ∀ u : V4,(α ⟨u,0,0⟩).v = qfy *ᵥ u := fun u => by
    have qfz : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 +
        u 2 • Pi.single 2 1 + u 3 • Pi.single 3 1 := by
      ext j;fin_cases j <;> simp [Pi.single_apply]
    have hNj : ∀ j : Fin 4,qfy *ᵥ Pi.single j (1 : ZMod 2) = (α ⟨Pi.single j 1,0,0⟩).v := fun j => by
      ext i;rw [mq];rfl
    conv_lhs => rw [qfz,hα_u_v_add,hα_u_v_add,hα_u_v_add,
      hα_u_v_smul,hα_u_v_smul,hα_u_v_smul,hα_u_v_smul]
    conv_rhs => rw [qfz,Matrix.mulVec_add,Matrix.mulVec_add,Matrix.mulVec_add,
      Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_smul,
      hNj 0,hNj 1,hNj 2,hNj 3]
  let M : M4 := qfy * L⁻¹.val
  have hα_u_eq : ∀ u : V4,α ⟨u,0,0⟩ = ⟨L.val *ᵥ u,M *ᵥ (L.val *ᵥ u),0⟩ := fun u => by
    apply P7.ext (hα_u_u u) _ (hα_u_s u)
    rw [hα_u_v u]
    change qfy *ᵥ u = (qfy * L⁻¹.val) *ᵥ (L.val *ᵥ u)
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,← Units.val_mul,inv_mul_cancel,
      Units.val_one,Matrix.mul_one]
  let k : K8 := ⟨![vec0,vec1,vec2],M,L⟩
  refine ⟨(w0,k),MulEquiv.ext fun ⟨⟨u,v,s⟩,w⟩ => ?_⟩
  have qf0 : ((⟨u,v,s⟩ : P7),w) = (⟨u,0,0⟩,1) * (⟨0,v,0⟩,1) *
      (⟨0,0,s⟩,1) * (1,w) := by
    apply Prod.ext
    · apply P7.ext <;> simp [kj,kk]
    · simp
  have hφ_p : ∀ p : P7,φ (p,1) = (α p,1) := fun p => Prod.ext rfl (qfm p)
  have hφ_s : φ (⟨0,0,s⟩,1) = (⟨0,s • vec0,s⟩,1) := by
    rcases db s with rfl | rfl
    · have hz : ((⟨0,0,(0 : ZMod 2)⟩ : P7),(1 : W)) = 1 := rfl
      have h0 : (0 : ZMod 2) • vec0 = 0 := zero_smul (ZMod 2) vec0
      rw [hz,map_one];exact Prod.ext (P7.ext rfl h0.symm rfl) rfl
    · rw [hφ_p ⟨0,0,1⟩,hα_s_eq];refine Prod.ext (P7.ext rfl (by simp) rfl) rfl
  have hφ_w : φ (1,w) = (⟨0,(gw w).toAdd • vec1 + (gx w).toAdd • vec2,0⟩,w0 * w * w0⁻¹) := by
    refine Prod.ext (P7.ext (qfq w) (qfu w) (qfr w)) (qfv w)
  have hv0 : k.vecs 0 = vec0 := rfl
  have hv1 : k.vecs 1 = vec1 := rfl
  have hv2 : k.vecs 2 = vec2 := rfl
  conv_rhs => rw [qf0,map_mul,map_mul,map_mul,hφ_p ⟨u,0,0⟩,hα_u_eq u,
    hφ_p ⟨0,v,0⟩,hα_center_eq v,hφ_s,hφ_w]
  change ou (w0,k) (⟨u,v,s⟩,w) = _
  refine Prod.ext (P7.ext ?_ ?_ ?_) ?_
  · simp [ou,k,Prod.fst_mul,kj]
  · simp only [ou,hv0,hv1,hv2,Prod.fst_mul,kj,zero_smul,smul_zero,add_zero,
      zero_add]
    ext i;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  · simp [ou,k,Prod.fst_mul,kj]
  · simp [ou,Prod.snd_mul]
private noncomputable def e8 : W × K8 ≃* MulAut (P7 × W) :=
 MulEquiv.ofBijective oz ⟨o1,o5⟩
private lemma o6 (X : SL2) : X ^ 6 = 1 := by
 rcases es X with rfl | rfl | rfl | rfl | rfl | rfl
 ·
  exact one_pow 6
 ·
  rw [show (6 : ℕ) = 2 * 3 from rfl,pow_mul,ev,one_pow]
 ·
  rw [ew,show (6 : ℕ) = 2 * 3 from rfl,pow_mul]
  have hsq : (R_SL2 * S_SL2) ^ 2 = 1 := by
   rw [er]
   simp only [eo,ep,en,R_SL2,S_SL2,
    Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.of_apply,
    Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
   decide
  rw [hsq,one_pow]
 ·
  rw [ex,show (6 : ℕ) = 2 * 3 from rfl,pow_mul]
  have hsq : (S_SL2 * R_SL2) ^ 2 = 1 := by
   rw [er]
   simp only [eo,ep,en,R_SL2,S_SL2,
    Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.of_apply,
    Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
   decide
  rw [hsq,one_pow]
 ·
  rw [show (6 : ℕ) = 3 * 2 from rfl,pow_mul,et,one_pow]
 ·
  rw [show (6 : ℕ) = 3 * 2 from rfl,pow_mul,eu,one_pow]
private lemma o7 (o : O4) : o ^ 12 = 1 := by
 rcases o with ⟨ol,or_,ot⟩
 have qf1 : ∀ (a b : SL2) (k : ℕ),(⟨a,b,(0 : ZMod 2)⟩ : O4) ^ k = ⟨a ^ k,b ^ k,0⟩ := by
  intro a b k
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,ih,ga,pow_succ,pow_succ]
 rcases db ot with rfl | rfl
 ·
  rw [qf1,show (12 : ℕ) = 6 * 2 from rfl]
  simp only [pow_mul,o6,one_pow]
  rfl
 ·
  have hsq : ∃ a b : SL2,(⟨ol,or_,(1 : ZMod 2)⟩ : O4) ^ 2 = ⟨a,b,0⟩ := by
   refine ⟨ol * (f4 or_)⁻¹,or_ * (f4 ol)⁻¹,?_⟩
   rw [sq,gb,du]
  obtain ⟨a,b,hab⟩ := hsq
  rw [show (12 : ℕ) = 2 * 6 from rfl,pow_mul,hab,qf1,o6,o6]
  rfl
private lemma o8 (w : W) : w ^ 24 = 1 := by
 have rq : ∀ k : ℕ,(w ^ k).o = w.o ^ k := fun k => by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,pow_succ,gq,ih]
 have qf2 : (w ^ 12).o = 1 := by
  rw [rq 12,o7]
 have qf3 : (w ^ 12) * (w ^ 12) = 1 := by
  apply W.ext
  ·
   rw [gq,qf2,gj,h6,gr]
  ·
   rw [gq,qf2,mul_one,gr]
 rw [show (24 : ℕ) = 12 * 2 from rfl,pow_mul,sq]
 exact qf3
private lemma o9 :
  (1 : M4) + lj + lj ^ 2 + lj ^ 3 + lj ^ 4 = 0 := by
 decide
private lemma pa (w : Fin 3 → V4) : (⟨w,0,C5⟩ : K8) ^ 5 = 1 := by
  let x : K8 := ⟨w,0,C5⟩
  have h12 : x ^ 2 = ⟨fun i => (1 + C5.val) *ᵥ w i,0,C5 ^ 2⟩ := by
    rw [sq];apply K8.ext
    · funext i;simp [x,lg,Matrix.add_mulVec,Matrix.one_mulVec]
    · simp [x,lg]
    · simp [x,lg,sq]
  have h13 : x ^ 3 = ⟨fun i => (1 + C5.val + C5.val ^ 2) *ᵥ w i,0,C5 ^ 3⟩ := by
    rw [pow_succ x 2,h12]
    apply K8.ext
    · funext i
      simp only [x,lg,Matrix.add_mulVec,Matrix.one_mulVec,Units.val_pow_eq_pow_val]
    · simp [x,lg]
    · simp [x,lg,pow_succ]
  have h14 : x ^ 4 = ⟨fun i => (1 + C5.val + C5.val ^ 2 + C5.val ^ 3) *ᵥ w i,0,C5 ^ 4⟩ := by
    rw [pow_succ x 3,h13]
    apply K8.ext
    · funext i
      simp only [x,lg,Matrix.add_mulVec,Matrix.one_mulVec,Units.val_pow_eq_pow_val]
    · simp [x,lg]
    · simp [x,lg,pow_succ]
  rw [pow_succ x 4,h14]
  apply K8.ext
  · funext i
    simp only [x,lg,lh,Pi.zero_apply]
    have h4 : (C5 ^ 4).val = C5.val ^ 4 := by simp [Units.val_pow_eq_pow_val]
    rw [h4,ll,← Matrix.add_mulVec]
    calc ((1 + lj + lj ^ 2 + lj ^ 3) + lj ^ 4) *ᵥ w i
        = (1 + lj + lj ^ 2 + lj ^ 3 + lj ^ 4) *ᵥ w i := rfl
      _ = 0 *ᵥ w i := by rw [o9]
      _ = 0 := Matrix.zero_mulVec _
  · simp [x,lg,lh]
  · simp only [x,lg,lh,← pow_succ]
    exact lm
private lemma pb (c : K8) (h : ∀ x : K8,x ^ 5 = 1 → c * x = x * c) :
    c ∈ Subgroup.center K8 := by
  let x0 : K8 := ⟨0,0,C5⟩
  have qf4 : c * x0 = x0 * c := h x0 (pa 0)
  have qf5 : c * x0⁻¹ = x0⁻¹ * c := by
    rw [mul_inv_eq_iff_eq_mul,mul_assoc,qf4,← mul_assoc,inv_mul_cancel,one_mul]
  have qf4' : c * ⟨0,0,C5'⟩ = ⟨0,0,C5'⟩ * c := by
    refine h ⟨0,0,C5'⟩ ?_
    have h5 : ∀ k : ℕ,(⟨0,0,C5'⟩ : K8) ^ k = ⟨0,0,C5' ^ k⟩ := fun k => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ,ih]
        apply K8.ext
        · funext i;simp [lg]
        · simp [lg]
        · simp [lg,pow_succ]
    rw [h5 5,C5'_pow5]
    apply K8.ext
    · funext i;rfl
    · rfl
    · rfl
  have qf6 : x0⁻¹ = ⟨0,0,C5⁻¹⟩ := by
    apply K8.ext
    · funext i;simp [x0,li]
    · simp [x0,li]
    · simp [x0,li]
  have qc1 : ∀ w : Fin 3 → V4,c * ⟨w,0,1⟩ = ⟨w,0,1⟩ * c := fun w => by
    let xw : K8 := ⟨w,0,C5⟩
    have qf7 : c * xw = xw * c := h xw (pa w)
    have hmul : xw * x0⁻¹ = ⟨w,0,1⟩ := by
      rw [qf6];apply K8.ext <;> simp [xw,lg]
    calc c * ⟨w,0,1⟩ = c * (xw * x0⁻¹) := by rw [← hmul]
      _ = (c * xw) * x0⁻¹ := (mul_assoc _ _ _).symm
      _ = (xw * c) * x0⁻¹ := by rw [qf7]
      _ = xw * (c * x0⁻¹) := mul_assoc _ _ _
      _ = xw * (x0⁻¹ * c) := by rw [qf5]
      _ = (xw * x0⁻¹) * c := (mul_assoc _ _ _).symm
      _ = ⟨w,0,1⟩ * c := by rw [hmul]
  have u9 : c.lin = 1 := by
    apply Units.ext
    apply Matrix.ext_of_mulVec_single
    intro j
    have hv := congrFun (congrArg K8.vecs (qc1 (fun _ => Pi.single j 1))) 0
    simp only [lg,Units.val_one,Matrix.one_mulVec] at hv
    have h0 := congrArg (· + c.vecs 0) hv
    rw [add_comm (c.vecs 0),add_assoc,k3,add_zero,
      add_assoc,k3,add_zero] at h0
    exact h0.trans (Matrix.one_mulVec _).symm
  have za : c.vecs = 0 := by
    funext i
    apply ln
    have hv := congrFun (congrArg K8.vecs qf4) i
    dsimp only [x0] at hv
    simp only [lg,u9,Units.val_one,Matrix.one_mulVec,Pi.zero_apply,add_zero,
      zero_add] at hv
    exact hv.symm
  have qf8 : c.mat * C5.val = C5.val * c.mat := by
    have hm := congrArg K8.mat qf4
    dsimp only [x0] at hm
    simp only [lg,u9,Units.val_one,Matrix.mul_zero,Matrix.zero_mul,add_zero,
      zero_add] at hm
    have := congrArg (· * C5.val) hm
    rwa [Matrix.mul_assoc (C5.val * c.mat) C5⁻¹.val C5.val,← Units.val_mul,inv_mul_cancel,
      Units.val_one,Matrix.mul_one] at this
  have hC5'_mat : c.mat * C5'.val = C5'.val * c.mat := by
    have hm := congrArg K8.mat qf4'
    simp only [lg,u9,Units.val_one,Matrix.mul_zero,Matrix.zero_mul,add_zero,
      zero_add] at hm
    have := congrArg (· * C5'.val) hm
    rwa [Matrix.mul_assoc (C5'.val * c.mat) C5'⁻¹.val C5'.val,← Units.val_mul,inv_mul_cancel,
      Units.val_one,Matrix.mul_one] at this
  have wa : c.mat = 0 ∨ c.mat = 1 := lp'_comm_scalar c.mat qf8 hC5'_mat
  rw [lr]
  rcases wa with hm0 | hm1
  · left;exact K8.ext za hm0 u9
  · right;exact K8.ext za hm1 u9
private def pc (t : ZMod 2) : K8 :=
 if t = 0 then 1 else lq
private lemma pd (a b : ZMod 2) : pc (a + b) = pc a * pc b := by
 rcases db a with rfl | rfl <;> rcases db b with rfl | rfl
 ·
  simp [pc]
 ·
  simp [pc,da]
 ·
  simp [pc,da]
 ·
  simp only [pc,b4,↓reduceIte,da]
  apply K8.ext
  ·
   funext i;simp [lq,lg,lh]
  ·
   simp [lq,lg,lh,k0]
  ·
   simp [lq,lg,lh]
private lemma pe (t : ZMod 2) (k : K8) : pc t * k = k * pc t := by
 rcases db t with rfl | rfl
 ·
  simp [pc]
 ·
  simp only [pc,da,↓reduceIte]
  exact (Subgroup.mem_center_iff.mp ((lr lq).mpr (Or.inr rfl)) k).symm
private lemma pf (α : MulAut K8) (t : ZMod 2) : α (pc t) = pc t := by
 rcases db t with rfl | rfl
 ·
  simp [pc]
 ·
  simp [pc,da,mf]
private noncomputable def pg (q : (W × M9) × Multiplicative (Fin 3 → ZMod 2))
    (x : W × K8) : W × K8 :=
  (q.1.1 * x.1 * q.1.1⁻¹,
   e_K8 (q.1.2,Multiplicative.ofAdd (q.2.toAdd 2)) x.2 *
     pc (q.2.toAdd 0 * (gw x.1).toAdd + q.2.toAdd 1 * (gx x.1).toAdd))
private lemma ph (x : W × K8) : pg 1 x = x := by
 rw [show (1 : (W × M9) × Multiplicative (Fin 3 → ZMod 2)) = ((1,1),1) from rfl]
 simp only [pg,toAdd_one,Pi.zero_apply,zero_mul,add_zero,one_mul,inv_one,mul_one]
 rw [show ((1 : M9),Multiplicative.ofAdd (0 : ZMod 2)) = 1 from rfl,map_one]
 simp [pc]
private lemma pi (q1 q2 : (W × M9) × Multiplicative (Fin 3 → ZMod 2)) (x : W × K8) :
  pg (q1 * q2) x = pg q1 (pg q2 x) := by
 rcases q1 with ⟨⟨w1,m1⟩,b1⟩
 rcases q2 with ⟨⟨w2,m2⟩,b2⟩
 rcases x with ⟨w,k⟩
 refine Prod.ext (by dsimp only [pg,Prod.fst_mul];group) ?_
 dsimp only [pg,Prod.fst_mul,Prod.snd_mul]
 rw [toAdd_mul,map_mul (e_K8 (m1,Multiplicative.ofAdd (b1.toAdd 2))),
  pf (e_K8 (m1,Multiplicative.ofAdd (b1.toAdd 2))),
  j4,j5]
 simp only [Pi.add_apply]
 have h2 : (e_K8 (m1 * m2,Multiplicative.ofAdd (b1.toAdd 2 + b2.toAdd 2))) k =
   (e_K8 (m1,Multiplicative.ofAdd (b1.toAdd 2)))
    ((e_K8 (m2,Multiplicative.ofAdd (b2.toAdd 2))) k) := by
  have hmul : (m1 * m2,Multiplicative.ofAdd (b1.toAdd 2 + b2.toAdd 2)) =
    (m1,Multiplicative.ofAdd (b1.toAdd 2)) * (m2,Multiplicative.ofAdd (b2.toAdd 2)) := by
   apply Prod.ext rfl;rw [ofAdd_add]
  rw [hmul,map_mul];rfl
 rw [h2,mul_assoc,← pd]
 congr 2
 ring
private lemma pj (q : (W × M9) × Multiplicative (Fin 3 → ZMod 2)) (x y : W × K8) :
    pg q (x * y) = pg q x * pg q y := by
  rcases q with ⟨⟨w0,m⟩,b⟩
  rcases x with ⟨wx,kx⟩
  rcases y with ⟨wy,ky⟩
  refine Prod.ext (by dsimp only [pg,Prod.fst_mul];group) ?_
  dsimp only [pg,Prod.fst_mul,Prod.snd_mul]
  simp only [map_mul,toAdd_mul]
  have xh : b.toAdd 0 * ((gw wx).toAdd + (gw wy).toAdd) +
      b.toAdd 1 * ((gx wx).toAdd + (gx wy).toAdd) =
      (b.toAdd 0 * (gw wx).toAdd + b.toAdd 1 * (gx wx).toAdd) +
      (b.toAdd 0 * (gw wy).toAdd + b.toAdd 1 * (gx wy).toAdd) := by ring
  rw [xh,pd]
  let a := e_K8 (m,Multiplicative.ofAdd (b.toAdd 2)) kx
  let c := e_K8 (m,Multiplicative.ofAdd (b.toAdd 2)) ky
  let z1 := pc (b.toAdd 0 * (gw wx).toAdd + b.toAdd 1 * (gx wx).toAdd)
  let z2 := pc (b.toAdd 0 * (gw wy).toAdd + b.toAdd 1 * (gx wy).toAdd)
  change (a * c) * (z1 * z2) = (a * z1) * (c * z2)
  calc (a * c) * (z1 * z2) = ((a * c) * z1) * z2 := (mul_assoc (a * c) z1 z2).symm
    _ = (a * (c * z1)) * z2 := by rw [mul_assoc a c z1]
    _ = (a * (z1 * c)) * z2 := by rw [pe _ c]
    _ = (a * z1) * (c * z2) := by rw [← mul_assoc a z1 c,mul_assoc (a * z1) c z2]
private noncomputable def pk (q : (W × M9) × Multiplicative (Fin 3 → ZMod 2)) :
  MulAut (W × K8) where
 toFun := pg q
 invFun := pg q⁻¹
 left_inv x := by rw [← pi,inv_mul_cancel,ph]
 right_inv x := by rw [← pi,mul_inv_cancel,ph]
 map_mul' := pj q
private noncomputable def pl :
  (W × M9) × Multiplicative (Fin 3 → ZMod 2) →* MulAut (W × K8) where
 toFun := pk
 map_one' := MulEquiv.ext ph
 map_mul' q1 q2 := MulEquiv.ext (pi q1 q2)
private lemma pm : Function.Injective pl := by
  rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
  rintro ⟨⟨w0,m⟩,b⟩ hmem
  rw [MonoidHom.mem_ker] at hmem
  have hw0 : w0 = 1 := by
    have hcomm : w0 ∈ Subgroup.center W := by
      rw [Subgroup.mem_center_iff]
      intro w
      have h : w0 * w * w0⁻¹ = w :=
        congrArg (fun α : MulAut (W × K8) => (α (w,1)).1) hmem
      calc w * w0 = (w0 * w * w0⁻¹) * w0 := by rw [h]
        _ = w0 * w := by group
    rw [ig,Subgroup.mem_bot] at hcomm
    exact hcomm
  have hm_b2 : m = 1 ∧ b.toAdd 2 = 0 := by
    have hα : e_K8 (m,Multiplicative.ofAdd (b.toAdd 2)) = 1 := by
      ext k
      have h : (e_K8 (m,Multiplicative.ofAdd (b.toAdd 2))) k *
          pc (b.toAdd 0 * (gw 1).toAdd + b.toAdd 1 * (gx 1).toAdd) = k :=
        congrArg (fun α : MulAut (W × K8) => (α (1,k)).2) hmem
      simpa [pc] using h
    have he := e_K8.injective (hα.trans (map_one e_K8).symm)
    refine ⟨congrArg Prod.fst he,?_⟩
    have := congrArg (fun z : M9 × Multiplicative (ZMod 2) => z.2.toAdd) he
    simpa using this
  have hb0 : b.toAdd 0 = 0 := by
    let w1 : W := ⟨0,⟨1,1,1⟩⟩
    have h : (e_K8 (m,Multiplicative.ofAdd (b.toAdd 2))) 1 *
        pc (b.toAdd 0 * (gw w1).toAdd + b.toAdd 1 * (gx w1).toAdd) = 1 :=
      congrArg (fun α : MulAut (W × K8) => (α (w1,1)).2) hmem
    have hpt : (gw w1).toAdd = 1 := rfl
    have hps : (gx w1).toAdd = 0 := by simp [w1,df]
    simp only [map_one,one_mul,hpt,hps,mul_one,mul_zero,add_zero] at h
    rcases db (b.toAdd 0) with h0 | h1
    · exact h0
    · exfalso
      simp only [pc,h1,da,↓reduceIte] at h
      have h10 := congrFun (congrFun (congrArg K8.mat h) 0) 0
      simp [lq,lh,da] at h10
  have hb1 : b.toAdd 1 = 0 := by
    let w2 : W := ⟨0,⟨S_SL2,1,0⟩⟩
    have h : (e_K8 (m,Multiplicative.ofAdd (b.toAdd 2))) 1 *
        pc (b.toAdd 0 * (gw w2).toAdd + b.toAdd 1 * (gx w2).toAdd) = 1 :=
      congrArg (fun α : MulAut (W × K8) => (α (w2,1)).2) hmem
    have hpt : (gw w2).toAdd = 0 := rfl
    have hps : (gx w2).toAdd = 1 := by simp [w2,de,S_SL2]
    simp only [map_one,one_mul,hpt,hps,mul_one,mul_zero,zero_add] at h
    rcases db (b.toAdd 1) with h0 | h1
    · exact h0
    · exfalso
      simp only [pc,h1,da,↓reduceIte] at h
      have h10 := congrFun (congrFun (congrArg K8.mat h) 0) 0
      simp [lq,lh,da] at h10
  have hb : b = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    funext i;fin_cases i
    · exact hb0
    · exact hb1
    · exact hm_b2.2
  rw [hw0,hm_b2.1,hb];rfl
private lemma pn : Function.Surjective pl := by
  intro φ
  have qfp : ∀ w : W,(φ (w,1)).2 ∈ Subgroup.center K8 := fun w => by
    apply pb
    intro x hx5
    obtain ⟨⟨a0,b0⟩,hab⟩ := φ.surjective (1,x)
    have ha5 : a0 ^ 5 = 1 := by
      have h5 : (a0,b0) ^ 5 = 1 := by
        apply φ.injective
        rw [map_pow,hab,map_one]
        exact Prod.ext (by simp) hx5
      exact congrArg Prod.fst h5
    have ha1 : a0 = 1 := by
      have h24 := o8 a0
      have h25 : a0 ^ 25 = 1 := by
        rw [show (25 : ℕ) = 5 * 5 from rfl,pow_mul,ha5,one_pow]
      calc a0 = a0 ^ 25 * (a0 ^ 24)⁻¹ := by group
        _ = 1 := by rw [h25,h24,inv_one,mul_one]
    subst ha1
    have hcomm := congrArg Prod.snd
      (by calc φ (w,1) * (1,x) = φ (w,1) * φ (1,b0) := by rw [hab]
        _ = φ ((w,1) * (1,b0)) := (map_mul φ _ _).symm
        _ = φ ((1,b0) * (w,1)) := by congr 1;exact Prod.ext (by simp) (by simp)
        _ = φ (1,b0) * φ (w,1) := map_mul φ _ _
        _ = (1,x) * φ (w,1) := by rw [hab])
    simpa using hcomm
  let ψW_hom : W →* W :=
    { toFun := fun w => (φ (w,1)).1
      map_one' := by rw [show ((1 : W),(1 : K8)) = 1 from rfl,map_one];rfl
      map_mul' := fun w1 w2 => by
        have hm : (w1 * w2,(1 : K8)) = (w1,1) * (w2,1) := Prod.ext rfl (mul_one 1).symm
        rw [hm,map_mul];rfl }
  have hψW_inj : Function.Injective ψW_hom := by
    rw [← MonoidHom.ker_eq_bot_iff,Subgroup.eq_bot_iff_forall]
    intro w hw_ker
    have qf9 : w ∈ Subgroup.center W := by
      rw [Subgroup.mem_center_iff]
      intro g
      have qga : g * w * g⁻¹ ∈ ψW_hom.ker := Subgroup.Normal.conj_mem (ψW_hom.normal_ker) w hw_ker g
      have qgb : (φ (w,1)).2 = 1 ∨ (φ (w,1)).2 = lq :=
        (lr _).mp (qfp w)
      have qgc : (φ (g * w * g⁻¹,1)).2 = 1 ∨ (φ (g * w * g⁻¹,1)).2 = lq :=
        (lr _).mp (qfp (g * w * g⁻¹))
      have hw1 : ψW_hom w = 1 := MonoidHom.mem_ker.mp hw_ker
      have hgw1 : ψW_hom (g * w * g⁻¹) = 1 := MonoidHom.mem_ker.mp qga
      rcases qgb with hw_eq1 | hw_eqz
      · have hprod : φ (w,1) = 1 := Prod.ext hw1 hw_eq1
        have qgd : w = 1 := congrArg Prod.fst (φ.injective (hprod.trans (map_one φ).symm))
        rw [qgd,mul_one,one_mul]
      · rcases qgc with hgw_eq1 | hgw_eqz
        · have hprod : φ (g * w * g⁻¹,1) = 1 := Prod.ext hgw1 hgw_eq1
          have hconj : g * w * g⁻¹ = 1 :=
            congrArg Prod.fst (φ.injective (hprod.trans (map_one φ).symm))
          have qgd : w = 1 := by
            calc w = g⁻¹ * (g * w * g⁻¹) * g := by group
              _ = 1 := by rw [hconj];group
          rw [qgd,mul_one,one_mul]
        · have heq : φ (w,1) = φ (g * w * g⁻¹,1) := Prod.ext (hw1.trans hgw1.symm) (hw_eqz.trans hgw_eqz.symm)
          have hconj : w = g * w * g⁻¹ := congrArg Prod.fst (φ.injective heq)
          calc g * w = (g * w * g⁻¹) * g := by group
            _ = w * g := by rw [← hconj]
    rw [ig,Subgroup.mem_bot] at qf9
    exact qf9
  let ψW : MulAut W := MulEquiv.ofBijective ψW_hom (Finite.injective_iff_bijective.mp hψW_inj)
  obtain ⟨w0,hw0⟩ := autW_equiv_W.surjective ψW
  have qfv : ∀ w : W,(φ (w,1)).1 = w0 * w * w0⁻¹ := fun w => by
    have := congrArg (fun β : MulAut W => β w) hw0
    exact this.symm
  have qge : ∀ k : K8,(φ (1,k)).1 = 1 := fun k => by
    have hcomm : (φ (1,k)).1 ∈ Subgroup.center W := by
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨w,hw⟩ := ψW.surjective y
      have hc := congrArg Prod.fst
        (by calc φ (w,1) * φ (1,k) = φ ((w,1) * (1,k)) := (map_mul φ _ _).symm
          _ = φ ((1,k) * (w,1)) := by congr 1;exact Prod.ext (by simp) (by simp)
          _ = φ (1,k) * φ (w,1) := map_mul φ _ _)
      change ψW w * (φ (1,k)).1 = (φ (1,k)).1 * ψW w at hc
      rw [hw] at hc
      exact hc
    rw [ig,Subgroup.mem_bot] at hcomm
    exact hcomm
  let ψK_hom : K8 →* K8 :=
    { toFun := fun k => (φ (1,k)).2
      map_one' := by rw [show ((1 : W),(1 : K8)) = 1 from rfl,map_one];rfl
      map_mul' := fun k1 k2 => by
        have hm : ((1 : W),k1 * k2) = (1,k1) * (1,k2) := Prod.ext (mul_one 1).symm rfl
        rw [hm,map_mul];rfl }
  have hψK_inj : Function.Injective ψK_hom := fun k1 k2 heq => by
    have h : φ (1,k1) = φ (1,k2) := Prod.ext (by rw [qge k1,qge k2]) heq
    exact congrArg Prod.snd (φ.injective h)
  let ψK : MulAut K8 := MulEquiv.ofBijective ψK_hom (Finite.injective_iff_bijective.mp hψK_inj)
  obtain ⟨⟨m,t⟩,hmt⟩ := e_K8.surjective ψK
  have qgf : lq ≠ 1 := by
    intro h
    have := congrFun (congrFun (congrArg K8.mat h) 0) 0
    simp [lq,lh,da] at this
  let qgg : W → Multiplicative (ZMod 2) := fun w =>
    if (φ (w,1)).2 = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
  let qgh : W →* Multiplicative (ZMod 2) :=
    { toFun := qgg
      map_one' := by
        dsimp only [qgg]
        rw [show ((1 : W),(1 : K8)) = 1 from rfl,map_one]
        simp
      map_mul' := fun w1 w2 => by
        have hm : (w1 * w2,(1 : K8)) = (w1,1) * (w2,1) := Prod.ext rfl (mul_one 1).symm
        have qgi : (φ (w1 * w2,1)).2 = (φ (w1,1)).2 * (φ (w2,1)).2 := by
          rw [hm,map_mul];rfl
        dsimp only [qgg]
        rw [qgi]
        rcases (lr _).mp (qfp w1) with h1 | h1 <;>
          rcases (lr _).mp (qfp w2) with h2 | h2
        · simp [h1,h2]
        · simp [h1,h2,qgf]
        · simp [h1,h2,qgf]
        · have hz2 : lq * lq = 1 := by
            apply K8.ext
            · funext i;simp [lg,lh,lq]
            · simp [lg,lh,lq,k0]
            · simp [lg,lh,lq]
          simp [h1,h2,hz2,qgf,← ofAdd_add,b4] }
  obtain ⟨b0,b1,hb01⟩ := i9 qgh
  let b : Multiplicative (Fin 3 → ZMod 2) := Multiplicative.ofAdd ![b0,b1,t.toAdd]
  refine ⟨((w0,m),b),MulEquiv.ext fun ⟨w,k⟩ => ?_⟩
  have hmul : (w,k) = (w,1) * (1,k) := Prod.ext (mul_one w).symm (one_mul k).symm
  have h1 : φ (w,1) = (w0 * w * w0⁻¹,pc (b0 * (gw w).toAdd + b1 * (gx w).toAdd)) := by
    refine Prod.ext (qfv w) ?_
    have hcw : (qgh w).toAdd = b0 * (gw w).toAdd + b1 * (gx w).toAdd := hb01 w
    rw [← hcw]
    change (φ (w,1)).2 = pc (qgg w).toAdd
    dsimp only [qgg,pc]
    rcases (lr _).mp (qfp w) with h1' | h1'
    · simp [h1']
    · simp [h1',qgf,da]
  have h2 : φ (1,k) = (1,e_K8 (m,t) k) := by
    refine Prod.ext (qge k) ?_
    have := congrArg (fun β : MulAut K8 => β k) hmt
    exact this.symm
  have qez : Multiplicative.ofAdd (b.toAdd 2) = t := by
    apply Multiplicative.toAdd.injective;simp [b]
  have qgj : b.toAdd 0 = b0 := rfl
  have qgk : b.toAdd 1 = b1 := rfl
  conv_rhs => rw [hmul,map_mul,h1,h2]
  change pg ((w0,m),b) (w,k) =
    (w0 * w * w0⁻¹,pc (b0 * (gw w).toAdd + b1 * (gx w).toAdd)) * (1,(e_K8 (m,t)) k)
  refine Prod.ext (by simp [pg]) ?_
  dsimp only [pg,Prod.snd_mul]
  rw [qez,qgj,qgk,pe]
private noncomputable def e9 : (W × M9) × Multiplicative (Fin 3 → ZMod 2) ≃* MulAut (W × K8) :=
 MulEquiv.ofBijective pl ⟨pm,pn⟩
private abbrev Q9 := W × M9
private abbrev G9 := Q9 × Multiplicative (Fin 3 → ZMod 2)
private abbrev G10 := MulAut G9
private lemma po : Subgroup.center Q9 = ⊥ := by
 rw [Subgroup.eq_bot_iff_forall]
 rintro ⟨w,m⟩ hwm
 have hw : w ∈ Subgroup.center W := Subgroup.mem_center_iff.mpr fun w' =>
  congrArg Prod.fst (Subgroup.mem_center_iff.mp hwm (w',1))
 have hm : m ∈ Subgroup.center M9 := Subgroup.mem_center_iff.mpr fun m' =>
  congrArg Prod.snd (Subgroup.mem_center_iff.mp hwm (1,m'))
 rw [ig,Subgroup.mem_bot] at hw
 rw [om,Subgroup.mem_bot] at hm
 exact Prod.ext hw hm
private lemma pp : Subgroup.center G10 = ⊥ :=
 oo Q9 po
private noncomputable def pq :
  letI := (tower (Multiplicative (ZMod 41)) 10).2
  (tower (Multiplicative (ZMod 41)) 10).1 ≃* G10 := by
 letI := (tower (Multiplicative (ZMod 41)) 1).2
 let t1 : (tower (Multiplicative (ZMod 41)) 1).1 ≃* Multiplicative (ZMod 40) := e1
 letI := (tower (Multiplicative (ZMod 41)) 2).2
 let t2 : (tower (Multiplicative (ZMod 41)) 2).1 ≃*
   Multiplicative (ZMod 4 × ZMod 2 × ZMod 2) := (MulAut.congr t1).trans e2
 letI := (tower (Multiplicative (ZMod 41)) 3).2
 let t3 : (tower (Multiplicative (ZMod 41)) 3).1 ≃* G3 := (MulAut.congr t2).trans e3.symm
 letI := (tower (Multiplicative (ZMod 41)) 4).2
 let t4 : (tower (Multiplicative (ZMod 41)) 4).1 ≃* H × Multiplicative (ZMod 2) :=
  (MulAut.congr t3).trans e4.symm
 letI := (tower (Multiplicative (ZMod 41)) 5).2
 let t5 : (tower (Multiplicative (ZMod 41)) 5).1 ≃* G5 := (MulAut.congr t4).trans e5.symm
 letI := (tower (Multiplicative (ZMod 41)) 6).2
 let t6 : (tower (Multiplicative (ZMod 41)) 6).1 ≃* G6 := (MulAut.congr t5).trans e6.symm
 letI := (tower (Multiplicative (ZMod 41)) 7).2
 let t7 : (tower (Multiplicative (ZMod 41)) 7).1 ≃* P7 × W := (MulAut.congr t6).trans e7.symm
 letI := (tower (Multiplicative (ZMod 41)) 8).2
 let t8 : (tower (Multiplicative (ZMod 41)) 8).1 ≃* W × K8 := (MulAut.congr t7).trans e8.symm
 letI := (tower (Multiplicative (ZMod 41)) 9).2
 let t9 : (tower (Multiplicative (ZMod 41)) 9).1 ≃* G9 := (MulAut.congr t8).trans e9.symm
 exact MulAut.congr t9
theorem mo_294229_disproof :
  ¬ (∀ i j : ℕ,i < j → ¬ IterIso (Multiplicative (ZMod 41)) i j) := by
 intro hmain
 obtain ⟨m,⟨hm⟩⟩ := bq G10 pp
 letI := (tower (Multiplicative (ZMod 41)) 10).2
 letI := (tower (tower (Multiplicative (ZMod 41)) 10).1 m).2
 letI := (tower (tower (Multiplicative (ZMod 41)) 10).1 (m + 1)).2
 letI := (tower (Multiplicative (ZMod 41)) (10 + m)).2
 letI := (tower (Multiplicative (ZMod 41)) (10 + (m + 1))).2
 letI := (tower G10 m).2
 letI := (tower G10 (m + 1)).2
 let e_left := (ab (Multiplicative (ZMod 41)) 10 m).symm.trans (aa pq m)
 let e_right := (aa pq (m + 1)).symm.trans
  (ab (Multiplicative (ZMod 41)) 10 (m + 1))
 exact hmain (10 + m) (10 + (m + 1)) (Nat.lt_succ_self (10 + m)) ⟨(e_left.trans hm).trans e_right⟩
end Steps8To10
end MO294229
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294229.main) :=
 MO294229.mo_294229_disproof
