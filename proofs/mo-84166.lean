import OMAStatements.S_mo_84166

open Set Submodule Module OMA.S_mo_84166

namespace OMA.X_mo_84166

abbrev K := ZMod 2
abbrev Color (V : Type) := V → K

noncomputable def row {V E : Type} (a b : E → V) (e : E) : Module.Dual K (Color V) :=
  LinearMap.proj (R := K) (φ := fun _ : V => K) (a e) - LinearMap.proj (R := K) (φ := fun _ : V => K) (b e)

lemma row_apply {V E : Type} (a b : E → V) (e : E) (x : Color V) :
    row a b e x = x (a e)-x (b e) := rfl

lemma mem_cut {V E : Type} [Fintype E] (a b : E → V) (x : Color V) (e : E) :
    e ∈ cut a b x ↔ row a b e x ≠ 0 := by simp [cut,row_apply,sub_ne_zero]

lemma span_card {V E : Type} [AddCommGroup V] [Module K V] (g : E → V) (S : Finset E)
    (hs : LinearIndepOn K g S) : finrank K (span K (g '' (S:Set E))) = S.card := by
  have h : Set.range (fun e : (S : Set E) => g e.1) = g '' (S:Set E) := by
    ext x
    exact ⟨fun ⟨e,he⟩ => ⟨e.1,e.2,he⟩, fun ⟨e,he,h⟩ => ⟨⟨e,he⟩,h⟩⟩
  have hh := finrank_span_eq_card hs
  change finrank K (span K (Set.range (fun e : (S:Set E) => g e.val))) = Fintype.card (S:Set E) at hh
  rw [h] at hh
  exact hh.trans (Fintype.card_coe _)

lemma flag {E V : Type} [Fintype E] [AddCommGroup V] [Module K V] (w : E → ℕ) (g : E → V)
    (m : ℕ) : ∃ B : Finset E, LinearIndepOn K g B ∧
      (∀ e ∈ B, w e ≤ m) ∧ ∀ j ≤ m, ∀ e, w e ≤ j →
        g e ∈ span K (g '' {b | b ∈ B ∧ w b ≤ j}) := by
  classical
  induction m with
  | zero =>
    obtain ⟨S,hS,_,hspan,hi⟩ := exists_linearIndepOn_extension (K := K) (v := g)
      (linearIndepOn_empty (R := K) (v := g)) (Set.empty_subset {e | w e ≤ 0})
    refine ⟨S.toFinset, by simpa using hi, ?_, ?_⟩
    · intro e he
      exact hS (Set.mem_toFinset.mp he)
    · intro j hj e he
      have hj' : j = 0 := by omega
      subst j
      have heq : {b | b ∈ S.toFinset ∧ w b ≤ 0} = S := by
        ext b
        simp only [Set.mem_setOf_eq, Set.mem_toFinset]
        exact ⟨And.left, fun h => ⟨h,hS h⟩⟩
      rw [heq]
      exact hspan ⟨e,he,rfl⟩
  | succ m ih =>
    obtain ⟨B,hi,hb,hflag⟩ := ih
    have hsub : (B:Set E) ⊆ {e | w e ≤ m+1} := fun e he => (hb e he).trans (by omega)
    obtain ⟨S,hS,hBS,hspan,hiS⟩ := exists_linearIndepOn_extension hi hsub
    refine ⟨S.toFinset, by simpa using hiS, ?_, ?_⟩
    · intro e he
      exact hS (Set.mem_toFinset.mp he)
    · intro j hj e he
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · apply span_mono _ (hflag j (by omega) e he)
        exact image_mono (fun b h => ⟨Set.mem_toFinset.mpr (hBS h.1),h.2⟩)
      · have heq : {b | b ∈ S.toFinset ∧ w b ≤ m+1} = S := by
          ext b
          simp only [Set.mem_setOf_eq, Set.mem_toFinset]
          exact ⟨And.left, fun h => ⟨h,hS h⟩⟩
        rw [heq]
        exact hspan ⟨e,he,rfl⟩

lemma full_rank {V E : Type} [Fintype V] [Nonempty V] (a b : E → V) (B : Finset E)
    (hi : LinearIndepOn K (row a b) B) : B.card < Fintype.card V := by
  classical
  let U := span K (row a b '' (B:Set E))
  have hh : (fun _ : V => (1:K)) ∈ U.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    intro f hf
    apply Submodule.span_induction (p := fun f _ => f (fun _ => 1) = 0) _ _ _ _ hf
    · rintro _ ⟨e,_,rfl⟩
      simp [row_apply]
    · rfl
    · intro p q _ _ hp hq
      simp [hp,hq]
    · intro c f _ hf
      simp [hf]
  haveI : Nontrivial U.dualCoannihilator := nontrivial_of_ne (⟨_,hh⟩ : U.dualCoannihilator) 0 (by
    intro h
    have he := congrFun (congrArg Subtype.val h) (Classical.arbitrary V)
    exact one_ne_zero he)
  have hp := Module.finrank_pos (R := K) (M := U.dualCoannihilator)
  have he := Subspace.finrank_add_finrank_dualCoannihilator_eq U
  have hr : finrank K U = B.card := span_card _ _ hi
  simp only [Module.finrank_pi] at he
  omega

set_option maxHeartbeats 1200000 in
lemma threshold {V E : Type} [Fintype V] [Fintype E] [Nonempty V] (a b : E → V) (c : ℕ)
    (hc : connectivity a b c) (w : E → ℕ) (B : Finset E) (hi : LinearIndepOn K (row a b) B)
    (j : ℕ) (hspan : ∀ e, w e ≤ j →
      row a b e ∈ span K (row a b '' {e | e ∈ B ∧ w e ≤ j})) :
    c*(B.filter fun e => j < w e).card ≤ 2*(Finset.univ.filter fun e => j < w e).card := by
  classical
  let L := B.filter fun e => w e ≤ j
  let U := span K (row a b '' (L:Set E))
  let P := U.dualCoannihilator
  let tag₀ (v : V) (x : P) := x.1 v
  let Z := Set.range tag₀
  letI : Fintype Z := Fintype.ofFinite Z
  let tag (v : V) : Z := ⟨tag₀ v,v,rfl⟩
  let rep (z : Z) := Classical.choose z.2
  have hrep (z : Z) : tag₀ (rep z) = z.1 := Classical.choose_spec z.2
  let Lmap : P →ₗ[K] (Z → K) :=
    { toFun := fun x z => x.1 (rep z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Lmap := by
    intro x y hh
    ext v
    change tag₀ v x = tag₀ v y
    have h := congrFun hh (tag v)
    change tag₀ (rep (tag v)) x = tag₀ (rep (tag v)) y at h
    simpa only [hrep] using h
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi] at hdim
  have hcheap {e : E} (he : w e ≤ j) : tag (a e) = tag (b e) := by
    apply Subtype.ext
    funext x
    have hh := (Submodule.mem_dualCoannihilator _).mp x.property (row a b e) (by simpa [U,L] using hspan e he)
    exact sub_eq_zero.mp hh
  have hlrank : finrank K U = L.card := span_card _ _ (hi.mono (Finset.filter_subset _ _))
  have hrank := Subspace.finrank_add_finrank_dualCoannihilator_eq U
  simp only [Module.finrank_pi] at hrank
  have hhcard : (B.filter fun e => j < w e).card + L.card = B.card := by
    simpa [L,not_lt] using B.card_filter_add_card_filter_not (fun e => j < w e)
  have hbound : (B.filter fun e => j < w e).card < Fintype.card Z := by
    change finrank K P ≤ Fintype.card Z at hdim
    change finrank K U + finrank K P = Fintype.card V at hrank
    have hfull := full_rank a b B hi
    omega
  by_cases hz : Fintype.card Z ≤ 1
  · have hzero : (B.filter fun e => j < w e).card = 0 := by omega
    simp [hzero]
  haveI : Nontrivial Z := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_not_ge hz)
  let x (z : Z) (v : V) : K := if tag v = z then 1 else 0
  have rep_tag (z : Z) : tag (rep z) = z := Subtype.ext (hrep z)
  have hcZ (z : Z) : c ≤ (cut a b (x z)).card := by
    obtain ⟨z',hz'⟩ := exists_ne z
    exact hc.1 _ ⟨rep z,rep z',by simp [x,rep_tag,hz']⟩
  have hcount (e : E) : (∑ z : Z, if e ∈ cut a b (x z) then 1 else 0 : ℕ) ≤
      2*(if j < w e then 1 else 0) := by
    by_cases he : tag (a e) = tag (b e)
    · simp [cut,x,he]
    · have hw : j < w e := lt_of_not_ge (fun h => he (hcheap h))
      have hmem (z : Z) : e ∈ cut a b (x z) ↔ z = tag (a e) ∨ z = tag (b e) := by
        simp only [cut,Finset.mem_filter,Finset.mem_univ,true_and,x]
        by_cases h : tag (a e) = z <;> by_cases h' : tag (b e) = z <;>
          simp [h,h',eq_comm (a := z),he] at *
      simp_rw [hmem]
      rw [if_pos hw,Nat.mul_one]
      calc
        _ ≤ ∑ z : Z, ((if z = tag (a e) then 1 else 0) + (if z = tag (b e) then 1 else 0)) :=
          Finset.sum_le_sum (fun z _ => by
            by_cases h : z = tag (a e) <;> by_cases h' : z = tag (b e) <;> simp [h,h'])
        _ = 2 := by simp [Finset.sum_add_distrib]
  calc
    _ ≤ c * Fintype.card Z := Nat.mul_le_mul_left _ hbound.le
    _ ≤ ∑ z : Z, (cut a b (x z)).card := by
      simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun z _ => hcZ z)
    _ = ∑ e : E, ∑ z : Z, if e ∈ cut a b (x z) then 1 else 0 := by
      rw [Finset.sum_comm]
      simp
    _ ≤ ∑ e : E, 2*(if j < w e then 1 else 0) := Finset.sum_le_sum (fun e _ => hcount e)
    _ = _ := by rw [← Finset.mul_sum, Finset.card_filter]

end OMA.X_mo_84166

namespace OMA.X_mo_84166

lemma double_count {E : Type} [DecidableEq E] (B : Finset E) (F : Finset (Finset E)) :
    ∑ e ∈ B, (F.filter fun s => e ∈ s).card = ∑ s ∈ F, (s ∩ B).card := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp [Finset.filter_mem_eq_inter, Finset.inter_comm]

lemma layer_sum {E : Type} [DecidableEq E] (B : Finset E) (w : E → ℕ) (m : ℕ)
    (hm : ∀ e ∈ B, w e ≤ m) :
    (∑ j ∈ Finset.range m, (B.filter fun e => j < w e).card) = ∑ e ∈ B, w e := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have hh : (Finset.range m).filter (fun j => j < w e) = Finset.range (w e) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun h => ⟨h.trans_le (hm e he),h⟩⟩
  simp [hh]

lemma sum_bound {E : Type} [Fintype E] [DecidableEq E] (B : Finset E) (w : E → ℕ)
    (m c : ℕ) (hm : ∀ e, w e ≤ m)
    (hh : ∀ j < m, c*(B.filter fun e => j < w e).card ≤ 2*(Finset.univ.filter fun e => j < w e).card) :
    c*(∑ e ∈ B, w e) ≤ 2*(∑ e, w e) := by
  rw [← layer_sum B w m (fun e _ => hm e), ← layer_sum Finset.univ w m (fun e _ => hm e),
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => hh i (Finset.mem_range.mp hi)

lemma bit_eq (u v : K) (h : (u ≠ 0) ↔ (v ≠ 0)) : u = v := by
  revert u v
  decide

lemma cut_inj {V E : Type} [Fintype E] [DecidableEq E] (a b : E → V) (B : Finset E)
    (hs : ∀ e, row a b e ∈ span K (row a b '' (B:Set E))) (x y : Color V)
    (h : cut a b x ∩ B = cut a b y ∩ B) : cut a b x = cut a b y := by
  classical
  have hB (e : E) (he : e ∈ B) : row a b e x = row a b e y := by
    apply bit_eq
    simpa [Finset.mem_inter, he, mem_cut] using Finset.ext_iff.mp h e
  have hh (e : E) : row a b e x = row a b e y := by
    apply Submodule.span_induction (p := fun f _ => f x = f y) _ _ _ _ (hs e)
    · rintro _ ⟨s,h,rfl⟩
      exact hB _ h
    · rfl
    · intro u v _ _ hu hv
      simp [hu,hv]
    · intro s u _ hu
      simp [hu]
  ext e
  rw [mem_cut,mem_cut,hh]

lemma few_patterns {E : Type} [DecidableEq E] (B : Finset E) (N k : ℕ) (hN : 1 ≤ N)
    (hB : B.card ≤ N) : ((Finset.range (k+1)).biUnion (fun i => B.powersetCard i)).card ≤
      (k+1)*N^k := by
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _i ∈ Finset.range (k+1), N^k := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hB i).trans
        (Nat.pow_le_pow_right hN (by simpa using Finset.mem_range.mp hi)))
    _ = _ := by simp [nsmul_eq_mul]

lemma upper (α : ℝ) (hα : 1 ≤ α) (k : ℕ) (hk : 2*α < (k:ℝ)+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (a b : E → V) (c : ℕ),
      0 < c → connectivity a b c →
      ((minimalCuts a b (α*c)).card:ℝ) ≤ C*(Fintype.card V:ℝ)^k := by
  classical
  refine ⟨((k:ℝ)+1)^2 / ((k:ℝ)+1-2*α), div_pos (by positivity) (by linarith), ?_⟩
  intro V E _ _ a b c hc hconn
  obtain ⟨x,u,hx⟩ := hconn.2
  obtain ⟨z,z',_⟩ := u
  letI : Nonempty V := ⟨z⟩
  let F := minimalCuts a b (α*c)
  let w (e : E) := (F.filter fun s => e ∈ s).card
  have hwm (e : E) : w e ≤ F.card := Finset.card_filter_le _ _
  obtain ⟨B,hi,_,hflag⟩ := flag w (row a b) F.card
  have hspan (e : E) : row a b e ∈ span K (row a b '' (B:Set E)) := by
    exact span_mono (image_mono fun i h => h.1) (hflag _ le_rfl _ (hwm e))
  have hB : B.card < Fintype.card V := full_rank a b B hi
  have hh := sum_bound B w F.card c hwm (fun j hj =>
    threshold a b c hconn w B hi j (hflag j hj.le))
  have htot : ∑ e, w e = ∑ s ∈ F, s.card := by simpa [w] using double_count Finset.univ F
  have hcst (s : Finset E) (hs : s ∈ F) : (s.card:ℝ) ≤ α*c := (Finset.mem_filter.mp hs).2.2.1
  have hcost : (∑ s ∈ F, (s.card:ℝ)) ≤ F.card*(α*c) := by
    simpa using Finset.sum_le_sum hcst
  have hsmall : (∑ s ∈ F, ((s ∩ B).card:ℝ)) ≤ 2*α*F.card := by
    change c*(∑ e ∈ B, (F.filter fun s => e ∈ s).card) ≤ _ at hh
    rw [double_count, htot] at hh
    have hh' : (c:ℝ)*(∑ s ∈ F, ((s∩B).card:ℝ)) ≤ 2*(∑ s ∈ F, (s.card:ℝ)) := by exact_mod_cast hh
    apply (le_of_mul_le_mul_left (a := (c:ℝ)) _ (by exact_mod_cast hc))
    nlinarith
  let small := F.filter fun s => (s∩B).card ≤ k
  let big := F.filter fun s => k < (s∩B).card
  have hsplit : small.card + big.card = F.card := by
    simpa [small,big,not_le] using F.card_filter_add_card_filter_not (fun s => (s∩B).card ≤ k)
  have hbig : ((k:ℝ)+1)*big.card ≤ 2*α*F.card := by
    apply le_trans _ hsmall
    calc
      _ = ∑ _s ∈ big, ((k:ℝ)+1) := by simp [mul_comm]; ring
      _ ≤ ∑ s ∈ big, ((s∩B).card:ℝ) := Finset.sum_le_sum (fun s hs => by
        exact_mod_cast (show k+1 ≤ (s∩B).card from (Finset.mem_filter.mp hs).2))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
  have hsmall_card : small.card ≤ (k+1)*(Fintype.card V)^k := by
    apply le_trans _ (few_patterns B _ k Fintype.card_pos hB.le)
    apply Finset.card_le_card_of_injOn (fun s => s∩B)
    · intro s hs
      exact Finset.mem_biUnion.mpr ⟨(s∩B).card,Finset.mem_range.mpr (by
        have hh := (Finset.mem_filter.mp hs).2
        omega), Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,rfl⟩⟩
    · intro s hs t ht he
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      exact cut_inj a b B hspan _ _ he
  have hh₁ : (small.card:ℝ)+big.card = F.card := by exact_mod_cast hsplit
  have hh₂ : (small.card:ℝ) ≤ ((k:ℝ)+1)*(Fintype.card V:ℝ)^k := by exact_mod_cast hsmall_card
  change (F.card:ℝ) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hh₂ (show 0 ≤ (k:ℝ)+1 by positivity),
    congrArg (fun x : ℝ => ((k:ℝ)+1)*x) hh₁]

end OMA.X_mo_84166

namespace OMA.X_mo_84166

abbrev Verts (k m : ℕ) := Bool ⊕ (Fin k × Fin m)
abbrev Edges (k m : ℕ) := Fin k × Fin (m+1)

def path {k m : ℕ} (j : Fin k) (p : ℕ) : Verts k m :=
  if h₀ : p = 0 then .inl false else if h : p ≤ m then .inr (j,⟨p-1,by omega⟩) else .inl true

def left {k m : ℕ} (e : Edges k m) : Verts k m := path e.1 e.2.val
def right {k m : ℕ} (e : Edges k m) : Verts k m := path e.1 (e.2.val+1)

def level {k m : ℕ} : Verts k m → ℕ
  | .inl false => 0
  | .inl true => m+1
  | .inr (_,l) => l.val+1

lemma level_path {k m : ℕ} (j : Fin k) (p : ℕ) (hp : p ≤ m+1) :
    level (path j p : Verts k m) = p := by
  unfold path
  split_ifs <;> simp [level] <;> omega

lemma path_internal {k m : ℕ} (j : Fin k) (l : Fin m) :
    path j (l.val+1) = (Sum.inr (j,l) : Verts k m) := by simp [path,l.isLt]

lemma path_branch {k m : ℕ} {i j : Fin k} {p : ℕ} (hp : 0 < p) (hp' : p ≤ m)
    (h : (path i p : Verts k m) = path j p) : i = j := by
  simpa [path,hp.ne',hp'] using h

lemma theta_simple {k m : ℕ} (hm : 0 < m) :
    (∀ e : Edges k m, left e ≠ right e) ∧
      Function.Injective (fun e : Edges k m => s(left e,right e)) := by
  have ha (e : Edges k m) : level (left e) = e.2.val := level_path _ _ (by omega)
  have hb (e : Edges k m) : level (right e) = e.2.val+1 := level_path _ _ (by omega)
  constructor
  · intro e h
    have hh := congrArg level h
    rw [ha,hb] at hh
    omega
  intro e f h
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have hh := congrArg level h₁
    rw [ha,ha] at hh
    have hp : e.2 = f.2 := Fin.ext hh
    refine Prod.ext ?_ hp
    by_cases z : e.2.val = 0
    · apply path_branch (m := m) (p := e.2.val+1) (by omega) (by omega)
      simpa only [right,← hp] using h₂
    · apply path_branch (m := m) (p := e.2.val) (by omega) (by have := e.2.isLt; omega)
      simpa only [left,← hp] using h₁
  · have h₃ := congrArg level h₁
    have h₄ := congrArg level h₂
    rw [ha,hb] at h₃
    rw [hb,ha] at h₄
    omega

def pattern {k m : ℕ} (J : Fin k → Fin (m+1)) : Finset (Edges k m) :=
  Finset.univ.image (fun i => (i,J i))

lemma mem_pattern {k m : ℕ} (J : Fin k → Fin (m+1)) (e : Edges k m) :
    e ∈ pattern J ↔ e.2 = J e.1 := by
  rcases e with ⟨j,i⟩
  simp [pattern,eq_comm]

lemma pattern_card {k m : ℕ} (J : Fin k → Fin (m+1)) : (pattern J).card = k := by
  rw [pattern,Finset.card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]
  simp

lemma pattern_inj {k m : ℕ} : Function.Injective (@pattern k m) := by
  intro J H hh
  funext j
  have h : (j,J j) ∈ pattern J := (mem_pattern _ _).mpr rfl
  rw [hh] at h
  exact (mem_pattern _ _).mp h

def patternColor {k m : ℕ} (J : Fin k → Fin (m+1)) : Color (Verts k m)
  | .inl false => 0
  | .inl true => 1
  | .inr (j,l) => if l.val+1 ≤ (J j).val then 0 else 1

lemma patternColor_path {k m : ℕ} (J : Fin k → Fin (m+1)) (j : Fin k) (p : ℕ) (hp : p ≤ m+1) :
    patternColor J (path j p) = if p ≤ (J j).val then 0 else 1 := by
  unfold path
  split_ifs <;> simp_all [patternColor] <;> grind [Fin.isLt]

lemma cut_pattern {k m : ℕ} (J : Fin k → Fin (m+1)) :
    cut left right (patternColor J) = pattern J := by
  ext e
  rw [mem_pattern]
  rw [mem_cut,row_apply,sub_ne_zero]
  change (patternColor J (path e.1 e.2.val) ≠ patternColor J (path e.1 (e.2.val+1))) ↔ _
  rw [patternColor_path _ _ _ (by omega),patternColor_path _ _ _ (by have := e.2.isLt; omega)]
  rw [← Fin.val_inj]
  split_ifs <;> simp_all <;> omega

lemma chain_const (g : ℕ → K) {p q : ℕ} (hp : p ≤ q)
    (hh : ∀ i, p ≤ i → i < q → g i = g (i+1)) : g p = g q := by
  induction q, hp using Nat.le_induction with
  | base => rfl
  | succ q h ih => exact (ih (fun i hi hq => hh i hi (by omega))).trans (hh q h (by omega))

lemma constrained {k m : ℕ} (J : Fin k → Fin (m+1)) (x : Color (Verts k m))
    (hs : cut left right x ⊆ pattern J) :
    (∀ v, x v = x (.inl false)) ∨ cut left right x = pattern J := by
  have adj (j : Fin k) (i : ℕ) (hi : i < m+1) (hne : i ≠ (J j).val) :
      x (path j i) = x (path j (i+1)) := by
    by_contra hc
    let e : Edges k m := (j,⟨i,hi⟩)
    have he : e ∈ cut left right x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
    exact hne (congrArg Fin.val ((mem_pattern _ _).mp (hs he)))
  have before (j : Fin k) (p : ℕ) (h : p ≤ (J j).val) :
      x (path j p) = x (.inl false) := by
    have hh := chain_const (fun i => x (path j i)) (Nat.zero_le p) (fun i _ hi =>
      adj j i (by have := (J j).isLt; omega) (by omega))
    simpa [path] using hh.symm
  have after_ (j : Fin k) (p : ℕ) (h : (J j).val < p) (h' : p ≤ m+1) :
      x (path j p) = x (.inl true) := by
    have hh := chain_const (fun i => x (path j i)) h' (fun i hi hi' => adj j i hi' (by omega))
    simpa [path] using hh
  by_cases he : x (.inl false) = x (.inl true)
  · left
    rintro (b|⟨j,l⟩)
    · cases b <;> simp [he]
    · rw [← path_internal j l]
      rcases le_or_gt (l.val+1) (J j).val with h|h
      · exact before j _ h
      · exact (after_ j _ h (by have := l.isLt; omega)).trans he.symm
  · right
    apply Finset.Subset.antisymm hs
    intro e h
    have hJ := congrArg Fin.val ((mem_pattern _ _).mp h)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change x (path e.1 e.2.val) ≠ x (path e.1 (e.2.val+1))
    rw [before _ _ hJ.le,after_ _ _ (by omega) (by have := e.2.isLt; omega)]
    exact he

lemma cut_constant {k m : ℕ} (x : Color (Verts k m)) (h : ∀ v, x v = x (.inl false)) :
    cut left right x = ∅ := by
  ext e
  simp [cut,h (left e),h (right e)]

lemma minimal_of {V E : Type} [Fintype V] [Fintype E] (a b : E → V) (B : ℝ)
    (s : Finset E) (x : Color V) (hx : cut a b x = s) (hn : s.Nonempty) (hb : (s.card:ℝ) ≤ B)
    (hm : ∀ y : Color V, (cut a b y).Nonempty → cut a b y ⊆ s → cut a b y = s) :
    s ∈ minimalCuts a b B := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩,hn,hb,?_⟩
  intro t ht
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ht
  exact hm y

set_option maxHeartbeats 1400000 in
lemma theta_lower {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m) (α : ℝ) (hα : (k:ℝ) ≤ 2*α) :
    connectivity (@left k m) right 2 ∧
    (m+1)^k ≤ (minimalCuts (@left k m) right (2*α)).card := by
  classical
  let j₀ : Fin k := ⟨0,by omega⟩
  let l₀ : Fin m := ⟨0,hm⟩
  let p₀ : Fin (m+1) := 0
  let p₁ : Fin (m+1) := ⟨1,by omega⟩
  let v : Verts k m := .inr (j₀,l₀)
  let x₀ (w : Verts k m) : K := if w = v then 1 else 0
  have hv (j : Fin k) (p : ℕ) : (path j p : Verts k m) = v ↔ j = j₀ ∧ p = 1 := by
    unfold path
    split_ifs <;> simp [v,l₀,Fin.ext_iff] <;> omega
  have hcut : cut left right x₀ = {(j₀,p₀),(j₀,p₁)} := by
    ext e
    obtain ⟨j,l⟩ := e
    rw [mem_cut,row_apply,sub_ne_zero]
    change ((if (path j l.val : Verts k m) = v then (1:K) else 0) ≠
      (if (path j (l.val+1) : Verts k m) = v then 1 else 0)) ↔ _
    simp only [hv,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    have h₀ : l = p₀ ↔ l.val = 0 := Fin.ext_iff
    have h₁ : l = p₁ ↔ l.val = 1 := Fin.ext_iff
    rw [h₀,h₁]
    split_ifs <;> simp_all <;> omega
  have hpair : (j₀,p₀) ≠ (j₀,p₁) := by simp [p₀,p₁,Fin.ext_iff]
  constructor
  · constructor
    · intro x hx
      by_contra! hc
      have hn : (cut left right x).Nonempty := by
        by_contra! hempty
        have hs : cut left right x ⊆ pattern (fun _ => p₀) := by simp [hempty]
        rcases constrained _ x hs with hh|hh
        · obtain ⟨u,v',hu⟩ := hx
          exact hu ((hh _).trans (hh _).symm)
        · have := congrArg Finset.card hh
          rw [pattern_card] at this
          omega
      obtain ⟨e,he⟩ := hn
      let J : Fin k → Fin (m+1) := fun _ => e.2
      have hs : cut left right x ⊆ pattern J := by
        intro f hf
        rw [Finset.card_le_one_iff.mp (by omega : (cut left right x).card ≤ 1) hf he]
        exact (mem_pattern _ _).mpr rfl
      rcases constrained _ x hs with hh|hh
      · obtain ⟨u,v',hu⟩ := hx
        exact hu ((hh _).trans (hh _).symm)
      · rw [hh,pattern_card] at hc
        omega
    · refine ⟨x₀,⟨v,.inl false,by simp [x₀,v]⟩,?_⟩
      simp [hcut,hpair]
  · have hmem (J : Fin k → Fin (m+1)) : pattern J ∈ minimalCuts left right (2*α) := by
      apply minimal_of left right (2*α) _ (patternColor J) (cut_pattern J)
      · exact Finset.card_pos.mp (by rw [pattern_card]; omega)
      · simpa [pattern_card] using hα
      · intro x hn hsub
        rcases constrained J x hsub with hh|hh
        · exact False.elim (by simpa [cut_constant x hh] using hn)
        · exact hh
    have h := Finset.card_le_card_of_injOn (@pattern k m) (s := Finset.univ) (fun x _ => hmem x)
      pattern_inj.injOn
    simpa using h

end OMA.X_mo_84166

theorem OMA.solution : type_of% @OMA.S_mo_84166.main := by
  intro α hα k hk hk'
  refine ⟨OMA.X_mo_84166.upper α hα k hk',?_⟩
  intro m hm
  have hk'' : 2 ≤ k := by
    by_contra! hn
    have hh : (k:ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    linarith
  obtain ⟨hc,hl⟩ := OMA.X_mo_84166.theta_lower hk'' hm α hk
  obtain ⟨hn,hi⟩ := OMA.X_mo_84166.theta_simple (k := k) hm
  exact ⟨_,_,inferInstance,inferInstance,_,_,by simp [OMA.X_mo_84166.Verts],hn,hi,hc,hl⟩
