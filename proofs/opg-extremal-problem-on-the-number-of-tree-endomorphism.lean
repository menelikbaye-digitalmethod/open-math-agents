import OMAStatements.S_opg_extremal_problem_on_the_number_of_tree_endomorphism
open SimpleGraph
-- 以下先从边的像恢复顶点映射，再计算星图的同态数。

namespace TreeCount

variable {V : Type*} {G : SimpleGraph V}

lemma spread (c : G.Connected) (a : V) (P : V → Prop) (ha : P a)
    (step : ∀ {u v}, G.Adj u v → P u → P v) (v : V) : P v := by
  have along {x y : V} (p : G.Walk x y) : P y → P x := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hy => step h.symm (ih hy)
  exact along (c v a).some ha

lemma edgePair {f g : G →g G} (he : f.mapEdgeSet = g.mapEdgeSet)
    {a b : V} (h : G.Adj a b) :
    f a = g a ∧ f b = g b ∨ f a = g b ∧ f b = g a :=
  Sym2.eq_iff.mp (congrArg Subtype.val (congrFun he ⟨s(a,b), h⟩))

-- 两个不同同态若在每条无向边上有相同的像，则所有边的像恒定。
lemma edgeCollision (c : G.Connected) {f g : G →g G}
    (he : f.mapEdgeSet = g.mapEdgeSet) (hne : f ≠ g) (e₀ : G.edgeSet) :
    (∀ v, f v ≠ g v) ∧ ∀ e, f.mapEdgeSet e = f.mapEdgeSet e₀ := by
  have hd (v : V) : f v ≠ g v := by
    intro hv
    apply hne
    ext x
    apply spread c v (fun w => f w = g w) hv _ x
    intro u w huw hu
    rcases edgePair he huw with h | h
    · exact h.2
    · exact h.2.trans (hu.symm.trans h.1)
  have swap {u v : V} (h : G.Adj u v) : f u = g v ∧ f v = g u :=
    (edgePair he h).resolve_left (fun hh => hd u hh.1)
  let r : V := c.nonempty.some
  have pair (v : V) : s(f v,g v) = s(f r,g r) := by
    apply spread c r (fun w => s(f w,g w) = s(f r,g r)) rfl _ v
    intro x y hxy hx
    exact (Sym2.eq_iff.mpr (Or.inr ⟨(swap hxy).2, (swap hxy).1.symm⟩)).trans hx
  have canonical (e : G.edgeSet) : (f.mapEdgeSet e).val = s(f r,g r) := by
    obtain ⟨e, h⟩ := e
    induction e using Sym2.ind with
    | _ u v =>
      change s(f u,f v) = _
      rw [(swap (show G.Adj u v from h)).2]
      exact pair u
  exact ⟨hd, fun e => Subtype.ext ((canonical e).trans (canonical e₀).symm)⟩

-- 非恒定记录决定同态；每个恒定记录至多需要一个额外编码。
lemma edgeBound [Finite V] [LinearOrder V] (c : G.Connected) {a b : V} (hab : G.Adj a b) :
    Nat.card (G →g G) ≤ Nat.card G.edgeSet ^ Nat.card G.edgeSet + Nat.card G.edgeSet := by
  classical
  let e₀ : G.edgeSet := ⟨s(a,b), hab⟩
  let special (f : G →g G) := (∀ e, f.mapEdgeSet e = f.mapEdgeSet e₀) ∧ f b < f a
  let code (f : G →g G) : (G.edgeSet → G.edgeSet) ⊕ G.edgeSet :=
    if special f then Sum.inr (f.mapEdgeSet e₀) else Sum.inl f.mapEdgeSet
  have inj : Function.Injective code := by
    intro f g eqc
    by_contra hne
    dsimp only [code] at eqc
    split_ifs at eqc with hf hg hg
    · have he : f.mapEdgeSet = g.mapEdgeSet := funext fun e =>
        (hf.1 e).trans ((Sum.inr.inj eqc).trans (hg.1 e).symm)
      have hh := (edgePair he hab).resolve_left (fun h => (edgeCollision c he hne e₀).1 a h.1)
      exact (not_lt_of_gt hf.2) (hh.1 ▸ hh.2 ▸ hg.2)
    · have he := Sum.inl.inj eqc
      obtain ⟨hd, hc⟩ := edgeCollision c he hne e₀
      have hh := (edgePair he hab).resolve_left (fun h => hd a h.1)
      have hf' : ¬ f b < f a := fun h => hf ⟨hc, h⟩
      apply hg
      refine ⟨he ▸ hc, ?_⟩
      rw [← hh.1, ← hh.2]
      exact lt_of_le_of_ne (le_of_not_gt hf') (f.map_rel hab).ne
  simpa only [Nat.card_sum, Nat.card_fun] using Nat.card_le_card_of_injective code inj

abbrev S := OMA.S_opg_extremal_problem_on_the_number_of_tree_endomorphism.starGraph

lemma stmtStarEq (m : ℕ) : S (m + 1) = SimpleGraph.starGraph (0 : Fin (m+1)) := by
  ext u v
  simp [S, OMA.S_opg_extremal_problem_on_the_number_of_tree_endomorphism.starGraph,
    SimpleGraph.starGraph_adj, or_comm]

-- 先选中心像，再为每一片叶子独立选择中心像的一个邻点。
def starHomEquiv {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    (SimpleGraph.starGraph (0 : Fin (m+1)) →g G) ≃ (Σ v, Fin m → G.neighborSet v) where
  toFun f := ⟨f 0, fun i => ⟨f i.succ, f.map_rel (SimpleGraph.starGraph_center_adj (Fin.succ_ne_zero i).symm)⟩⟩
  invFun x := {
    toFun := Fin.cases x.1 fun i => (x.2 i).val
    map_rel' := by
      intro u v huv
      rcases SimpleGraph.starGraph_adj.mp huv with ⟨hne, rfl | rfl⟩
      · cases v using Fin.cases with
        | zero => exact (hne rfl).elim
        | succ i => exact (x.2 i).property
      · cases u using Fin.cases with
        | zero => exact (hne rfl).elim
        | succ i => exact (x.2 i).property.symm }
  left_inv f := by ext v; cases v using Fin.cases <;> rfl
  right_inv x := by cases x; rfl

lemma starHomCard {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    Nat.card (S (m+1) →g G) = ∑ v, G.degree v ^ m := by
  rw [stmtStarEq, Nat.card_congr (starHomEquiv G m), Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, card_neighborSet_eq_degree]

lemma starCard (m : ℕ) : Nat.card (S (m+1) →g S (m+1)) = m^m+m := by
  nth_rw 2 [stmtStarEq]
  rw [starHomCard, Fin.sum_univ_succ]
  simp [degree_starGraph_center, degree_starGraph_of_ne_center (Fin.succ_ne_zero _)]

lemma upper (n : ℕ) (T : SimpleGraph (Fin n)) (h : T.IsTree) :
    Nat.card (T →g T) ≤ Nat.card (S n →g S n) := by
  cases n with
  | zero => exact h.connected.nonempty.elim Fin.elim0
  | succ m =>
    rw [starCard]
    cases m with
    | zero =>
      have sub (x y : Fin (0+1)) : x = y := Fin.ext (by omega)
      let _ : Subsingleton (T →g T) := ⟨fun _ _ => RelHom.ext (fun _ => sub _ _)⟩
      let _ : Nonempty (T →g T) := ⟨RelHom.id _⟩
      simp [Nat.card_unique]
    | succ k =>
      obtain ⟨b, hb⟩ := h.connected.preconnected.exists_adj_of_nontrivial (0 : Fin (k+1+1))
      have he := (SimpleGraph.isTree_iff_connected_and_card.mp h).2
      rw [Nat.card_fin] at he
      simpa only [Nat.add_right_cancel he] using edgeBound h.connected hb

end TreeCount

open SimpleGraph

namespace TreeLaw

variable {V W : Type*} {T : SimpleGraph V} (G : SimpleGraph W)

def leafExtend [DecidableEq V] {l : V} (p : ({l}ᶜ : Set V))
    (hu : ∀ v, T.Adj l v → v = p.val)
    (z : Σ f : T.induce {l}ᶜ →g G, G.neighborSet (f p)) : T →g G where
  toFun v := if hv : v = l then z.2.val else z.1 ⟨v,hv⟩
  map_rel' := by
    intro u v huv
    split_ifs with ha hb hb
    · exact (huv.ne (ha.trans hb.symm)).elim
    · subst u
      have h : (⟨v,hb⟩ : ({l}ᶜ : Set V)) = p := Subtype.ext (hu v huv)
      rw [h]
      exact z.2.property.symm
    · subst v
      have h : (⟨u,ha⟩ : ({l}ᶜ : Set V)) = p := Subtype.ext (hu u huv.symm)
      rw [h]
      exact z.2.property
    · exact z.1.map_rel huv

-- 删去一片叶后，原同态等价于小树上的同态及其父点像的一个邻点。
def leafEquiv [DecidableEq V] {l : V} (p : ({l}ᶜ : Set V)) (ha : T.Adj l p.val)
    (hu : ∀ v, T.Adj l v → v = p.val) :
    (Σ f : T.induce {l}ᶜ →g G, G.neighborSet (f p)) ≃ (T →g G) where
  toFun := leafExtend G p hu
  invFun f := ⟨⟨fun v => f v.val, fun h => f.map_rel h⟩, ⟨f l, (f.map_rel ha).symm⟩⟩
  left_inv := by
    rintro ⟨f,y⟩
    apply Sigma.ext
    · apply RelHom.ext
      intro v
      simp [leafExtend, show v.val ≠ l from v.property]
    · have same {P Q : W → Prop} (hPQ : P = Q) {x : Subtype P} {y : Subtype Q}
          (hxy : x.val = y.val) : HEq x y := by
        subst Q
        exact heq_of_eq (Subtype.ext hxy)
      apply same
      · funext w
        change (w ∈ G.neighborSet _) = (w ∈ G.neighborSet (f p))
        simp [leafExtend, show p.val ≠ l from p.property]
      · simp [leafExtend]
  right_inv := by
    intro f
    apply RelHom.ext
    intro v
    by_cases h : v = l <;> simp [leafExtend, h]

open scoped Classical
open Finset

variable [Fintype W]
structure Chain (G : SimpleGraph W) where
  pi : W → ℝ
  pi_pos : ∀ x, 0 < pi x
  pi_sum : ∑ x, pi x = 1
  prob : (x : W) → G.neighborSet x → ℝ
  prob_pos : ∀ x y, 0 < prob x y
  prob_sum : ∀ x, ∑ y, prob x y = 1
  stationary : ∀ F : W → ℝ,
    (∑ x, pi x * (∑ y : G.neighborSet x, prob x y * F y.val)) = ∑ x, pi x * F x

noncomputable def initial (K : Chain G) := ∑ x, K.pi x * Real.log (K.pi x)
noncomputable def cost (K : Chain G) := ∑ x, K.pi x * ∑ y, K.prob x y * Real.log (K.prob x y)

def HasLaw [Fintype V] (T : SimpleGraph V) (K : Chain G) (s : ℝ) : Prop :=
  ∃ μ : (T →g G) → ℝ, (∀ f, 0 < μ f) ∧ (∑ f, μ f = 1) ∧
    (∀ v (F : W → ℝ), (∑ f, μ f * F (f v)) = ∑ x, K.pi x * F x) ∧
    ∑ f, μ f * Real.log (μ f) = s

noncomputable abbrev homEnum [Fintype V] (T : SimpleGraph V) : Fintype (T →g G) := inferInstance

def singleEquiv [Subsingleton V] (T : SimpleGraph V) (a : V) : W ≃ (T →g G) where
  toFun x := ⟨fun _ => x, fun {v w} h => (h.ne (Subsingleton.elim v w)).elim⟩
  invFun f := f a
  left_inv _ := rfl
  right_inv f := RelHom.ext fun v => congrArg f (Subsingleton.elim a v)

lemma singletonLaw [Fintype V] [Subsingleton V] (T : SimpleGraph V) (a : V) (K : Chain G) :
    HasLaw G T K (initial G K) := by
  let e := singleEquiv G T a
  refine ⟨fun f => K.pi (f a), fun f => K.pi_pos _, ?_, ?_, ?_⟩
  · rw [← e.sum_comp]
    exact K.pi_sum
  · intro v F
    rw [← e.sum_comp]
    rfl
  · rw [← e.sum_comp]
    rfl

set_option maxHeartbeats 1600000 in
lemma leafLaw [Fintype V] {T : SimpleGraph V} {l : V} (p : ({l}ᶜ : Set V))
    (ha : T.Adj l p.val) (hu : ∀ v, T.Adj l v → v = p.val) (K : Chain G) (s : ℝ)
    (old : HasLaw G (T.induce {l}ᶜ) K s) : HasLaw G T K (s + cost G K) := by
  obtain ⟨μ, hpos, hone, hmarg, hlog⟩ := old
  let _ : Fintype (T.induce {l}ᶜ →g G) := homEnum G (T.induce {l}ᶜ)
  let e := leafEquiv G p ha hu
  have atLeaf (z) : e z l = z.2.val := dif_pos rfl
  have atOld (z) (v : V) (hv : v ≠ l) : e z v = z.1 ⟨v,hv⟩ := dif_neg hv
  let weight (z : Σ f : T.induce {l}ᶜ →g G, G.neighborSet (f p)) := μ z.1 * K.prob (z.1 p) z.2
  refine ⟨fun f => weight (e.symm f), fun f => mul_pos (hpos _) (K.prob_pos _ _), ?_, ?_, ?_⟩
  · rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, weight, ← Finset.mul_sum, K.prob_sum, mul_one]
    exact hone
  · intro v F
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, weight]
    by_cases hv : v = l
    · subst v
      simp only [atLeaf]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      exact (hmarg p _).trans (K.stationary F)
    · simp only [fun z => atOld z v hv]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, K.prob_sum, mul_one]
      exact hmarg ⟨v,hv⟩ F
  · rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sigma, weight]
    simp_rw [Real.log_mul (hpos _).ne' (K.prob_pos _ _).ne', mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← hlog]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, ← Finset.mul_sum, K.prob_sum, mul_one]
    · simp_rw [mul_assoc, ← Finset.mul_sum]
      exact hmarg p (fun x => ∑ y, K.prob x y * Real.log (K.prob x y))

universe u

-- 按顶点数归纳；每次接回一片叶，用平稳转移概率恢复分布。
lemma treeLaw [Fintype V] (T : SimpleGraph V) (ht : T.IsTree) (K : Chain G) :
    HasLaw G T K (initial G K + ((Fintype.card V : ℝ)-1)*cost G K) := by
  have aux (N : ℕ) : ∀ (A : Type _) [Fintype A] (U : SimpleGraph A), U.IsTree → Fintype.card A = N →
      HasLaw G U K (initial G K + ((Fintype.card A : ℝ)-1)*cost G K) := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro A inst U ht hN
      let _ : Nonempty A := ht.connected.nonempty
      cases subsingleton_or_nontrivial A with
      | inl hs =>
        let _ := hs
        let _ : Unique A := uniqueOfSubsingleton (Classical.arbitrary A)
        simpa using singletonLaw G U (Classical.arbitrary A) K
      | inr hn =>
        let _ := hn
        obtain ⟨l,hd⟩ := ht.exists_vert_degree_one_of_nontrivial
        obtain ⟨q,ha,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hd
        let p : ({l}ᶜ : Set A) := ⟨q,ha.ne.symm⟩
        let U' := U.induce {l}ᶜ
        have ht' : U'.IsTree := ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hd,
          ht.isAcyclic.induce _⟩
        have hc : Fintype.card ({l}ᶜ : Set A) + 1 = Fintype.card A := by
          have eqc : Fintype.card ({l}ᶜ : Set A) = Fintype.card A - 1 := by
            change Fintype.card {v : A // ¬ v = l} = _
            rw [Fintype.card_subtype_compl]
            simp
          have := Fintype.card_pos (α := A)
          omega
        have old := ih (Fintype.card ({l}ᶜ : Set A)) (by omega) _ U' ht' rfl
        have new := leafLaw G p ha hu K _ old
        have hr : (Fintype.card ({l}ᶜ : Set A) : ℝ) + 1 = Fintype.card A := by exact_mod_cast hc
        convert new using 1
        rw [← hr]
        ring
  exact aux _ V T ht rfl

-- 对同态概率的倒数使用对数的凹性，把分布熵与同态数相连。
lemma lawBound [Fintype V] (T : SimpleGraph V) (K : Chain G) {s : ℝ} (h : HasLaw G T K s) :
    -s ≤ Real.log (Nat.card (T →g G)) := by
  obtain ⟨μ,hp,hs,_,he⟩ := h
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := μ) (p := fun f => (μ f)⁻¹)
    (fun i _ => (hp i).le) hs (fun i _ => inv_pos.mpr (hp i))
  simp only [smul_eq_mul, Real.log_inv, mul_neg, Finset.sum_neg_distrib, he] at hj
  simpa [Nat.card_eq_fintype_card, mul_inv_cancel₀ (hp _).ne'] using hj

lemma entropyBound [Fintype V] (T : SimpleGraph V) (ht : T.IsTree) (K : Chain G) :
    -(initial G K + ((Fintype.card V : ℝ)-1)*cost G K) ≤ Real.log (Nat.card (T →g G)) :=
  lawBound G T K (treeLaw G T ht K)

def edgeReverse (G : SimpleGraph W) : (Σ x, G.neighborSet x) ≃ (Σ x, G.neighborSet x) where
  toFun z := ⟨z.2.val,⟨z.1,z.2.property.symm⟩⟩
  invFun z := ⟨z.2.val,⟨z.1,z.2.property.symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma neighborSumSwap (F : W → ℝ) :
    (∑ x, ∑ y : G.neighborSet x, F y.val) = ∑ x, (G.degree x : ℝ) * F x := by
  calc
    _ = ∑ z : Σ x, G.neighborSet x, F z.2.val := (Fintype.sum_sigma _).symm
    _ = ∑ z : Σ x, G.neighborSet x, F z.1 := (edgeReverse G).sum_comp (fun z => F z.1)
    _ = _ := by simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
      card_neighborSet_eq_degree, nsmul_eq_mul]

noncomputable def volume := ∑ x, (G.degree x : ℝ)

lemma volume_pos [Nonempty W] (hp : ∀ x, 0 < G.degree x) : 0 < volume G :=
  Finset.sum_pos (fun x _ => by exact_mod_cast hp x) Finset.univ_nonempty

noncomputable def uniformChain [Nonempty W] (hp : ∀ x, 0 < G.degree x) : Chain G where
  pi x := G.degree x / volume G
  pi_pos x := div_pos (by exact_mod_cast hp x) (volume_pos G hp)
  pi_sum := by rw [← Finset.sum_div]; exact div_self (volume_pos G hp).ne'
  prob x _ := (G.degree x : ℝ)⁻¹
  prob_pos x _ := inv_pos.mpr (by exact_mod_cast hp x)
  prob_sum x := by
    simp only [Finset.sum_const, Finset.card_univ, card_neighborSet_eq_degree, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (hp x).ne')
  stationary F := by
    simp_rw [← Finset.mul_sum]
    calc
      _ = (∑ x, ∑ y : G.neighborSet x, F y.val) / volume G := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x hx
        field_simp [(show (G.degree x : ℝ) ≠ 0 by exact_mod_cast (hp x).ne')]
      _ = _ := by
        rw [neighborSumSwap G, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro x _
        ring

noncomputable def meanLog := ∑ x, ((G.degree x : ℝ) / volume G) * Real.log (G.degree x)

lemma uniformInitial [Nonempty W] (hp : ∀ x, 0 < G.degree x) :
    initial G (uniformChain G hp) = meanLog G - Real.log (volume G) := by
  have hn (x : W) : (G.degree x : ℝ) ≠ 0 := by exact_mod_cast (hp x).ne'
  simp only [initial, uniformChain, Real.log_div (hn _) (volume_pos G hp).ne', mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  change _ - volume G / volume G * _ = _
  rw [div_self (volume_pos G hp).ne', one_mul]
  rfl

lemma uniformCost [Nonempty W] (hp : ∀ x, 0 < G.degree x) :
    cost G (uniformChain G hp) = -meanLog G := by
  have hn (x : W) : (G.degree x : ℝ) ≠ 0 := by exact_mod_cast (hp x).ne'
  simp only [cost, uniformChain, Real.log_inv, Finset.sum_const, Finset.card_univ,
    card_neighborSet_eq_degree, nsmul_eq_mul, meanLog, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  field_simp [hn x]

lemma uniformEntropy [Nonempty W] [Fintype V] (T : SimpleGraph V) (ht : T.IsTree)
    (hp : ∀ x, 0 < G.degree x) :
    Real.log (volume G) + ((Fintype.card V : ℝ)-2)*meanLog G ≤ Real.log (Nat.card (T →g G)) := by
  have hh := entropyBound G T ht (uniformChain G hp)
  rw [uniformInitial, uniformCost] at hh
  linarith

end TreeLaw
open SimpleGraph
namespace TreeLower

lemma pathMapEq {k : ℕ} {f g : pathGraph (k+1) →g pathGraph (k+1)}
    (h0 : f 0 = g 0) (hd : ∀ i : Fin k, f i.castSucc < f i.succ ↔ g i.castSucc < g i.succ) : f=g := by
  apply RelHom.ext
  intro v
  induction v using Fin.induction with
  | zero => exact h0
  | succ i ih =>
    have hdir := hd i
    have had : (pathGraph (k+1)).Adj i.castSucc i.succ := pathGraph_adj.mpr (Or.inl rfl)
    have hf := pathGraph_adj.mp (f.map_rel had)
    have hg := pathGraph_adj.mp (g.map_rel had)
    rw [ih] at hf hdir
    simp only [Fin.lt_def] at hdir
    exact Fin.ext (by omega)

lemma pathEdgeBound (m : ℕ) :
    Nat.card (pathGraph (m+2) →g pathGraph (m+2)) ≤ (m+1)*2^(m+1) := by
  let b := (0 : Fin (m+1)).succ
  have firstAdj : (pathGraph (m+2)).Adj 0 b := pathGraph_adj.mpr (Or.inl rfl)
  let X := pathGraph (m+2) →g pathGraph (m+2)
  let idx (f : X) : Fin (m+1) := ⟨min (f 0).val (f b).val, by
    have h := pathGraph_adj.mp (f.map_rel firstAdj)
    have := (f 0).isLt
    have := (f b).isLt
    omega⟩
  let code (f : X) : Fin (m+1) × (Fin (m+1) → Bool) :=
    (idx f, fun i => decide (f i.castSucc < f i.succ))
  have inj : Function.Injective code := by
    intro f g he
    have hd (i : Fin (m+1)) : f i.castSucc < f i.succ ↔ g i.castSucc < g i.succ :=
      decide_eq_decide.mp (congrFun (congrArg Prod.snd he) i)
    apply pathMapEq _ hd
    have hf := pathGraph_adj.mp (f.map_rel firstAdj)
    have hg := pathGraph_adj.mp (g.map_rel firstAdj)
    have hs : (f 0).val < (f b).val ↔ (g 0).val < (g b).val := hd 0
    have hmin : min (f 0).val (f b).val = min (g 0).val (g b).val :=
      congrArg Fin.val (congrArg Prod.fst he)
    exact Fin.ext (by omega)
  simpa [Nat.card_prod, Nat.card_fun, X] using Nat.card_le_card_of_injective code inj

end TreeLower

open SimpleGraph
open scoped Classical
namespace TreeLaw

lemma meanCredit (d : ℕ) (hd : 0 < d) :
    (2*(d:ℝ)-2)*Real.log 2 ≤ (d:ℝ)*Real.log d := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have h3 : 4*Real.log 2 ≤ 3*Real.log 3 := by
    have hh := Real.log_le_log (by norm_num : 0<(2:ℝ)^4) (by norm_num : (2:ℝ)^4 ≤ 3^3)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  by_cases h : d < 4
  · interval_cases d <;> norm_num at * <;> linarith
  · have hh := Real.log_le_log (by norm_num : 0<(2:ℝ)^2) (show (2:ℝ)^2 ≤ d by exact_mod_cast (show 4 ≤ d by omega))
    rw [Real.log_pow] at hh
    push_cast at hh
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) d)]

lemma creditFour (d : ℕ) (hd : 4 ≤ d) :
    (2*(d:ℝ)-2)*Real.log 2 + 2*Real.log 2 ≤ (d:ℝ)*Real.log d := by
  have hh := Real.log_le_log (by norm_num : 0<(2:ℝ)^2) (show (2:ℝ)^2 ≤ d by exact_mod_cast hd)
  rw [Real.log_pow] at hh
  push_cast at hh
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) d)]

lemma creditThree (d : ℕ) (hd : 3 ≤ d) :
    (2*(d:ℝ)-2)*Real.log 2 + (2/3)*Real.log 2 ≤ (d:ℝ)*Real.log d := by
  by_cases h : d=3
  · subst d
    have hh := Real.log_le_log (by norm_num : 0<(2:ℝ)^14) (by norm_num : (2:ℝ)^14 ≤ 3^9)
    rw [Real.log_pow, Real.log_pow] at hh
    push_cast at *
    linarith
  · have hh := creditFour d (by omega)
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

-- 度数和固定时，分叉点对加权对数和的贡献给出所需路径下界。
lemma lowerOfCredit (m : ℕ) (T : SimpleGraph (Fin (m+2))) (ht : T.IsTree)
    (c : Fin (m+2) → ℝ) (hc : 2*Real.log 2 ≤ ∑ x, c x)
    (hcredit : ∀ x, (2*(T.degree x:ℝ)-2)*Real.log 2 + c x ≤ (T.degree x:ℝ)*Real.log (T.degree x)) :
    Nat.card (pathGraph (m+2) →g pathGraph (m+2)) ≤ Nat.card (T →g T) := by
  have hp (x) : 0 < T.degree x := ht.preconnected.minDegree_pos_of_nontrivial.trans_le (T.minDegree_le_degree x)
  have hsum := T.sum_degrees_eq_twice_card_edges
  have he := ht.card_edgeFinset
  rw [Fintype.card_fin] at he
  have hh : ∑ x, T.degree x = 2*(m+1) := by omega
  have hr : (∑ x, (T.degree x : ℝ)) = 2*((m:ℝ)+1) := by exact_mod_cast hh
  have hvol : volume T = 2*((m:ℝ)+1) := hr
  have base : (∑ x, ((2*(T.degree x:ℝ)-2)*Real.log 2 + c x))
      = (2*(m:ℝ))*Real.log 2 + ∑ x, c x := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hr]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hmean : Real.log 2 ≤ meanLog T := by
    have hh' := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hcredit x)
    rw [base] at hh'
    simp only [meanLog, div_mul_eq_mul_div, ← Finset.sum_div]
    apply (le_div_iff₀ (volume_pos T hp)).mpr
    rw [hvol]
    linarith
  have hent := uniformEntropy T T ht hp
  rw [hvol, Fintype.card_fin] at hent
  push_cast at hent
  have hl : Real.log (((m:ℝ)+1)*2^(m+1)) ≤ Real.log (Nat.card (T →g T)) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [Real.log_mul (by norm_num) (by positivity)] at hent
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg (α:=ℝ) m)]
  have nt : Nonempty (T →g T) := ⟨RelHom.id _⟩
  have hpos : 0 < (Nat.card (T →g T) : ℝ) := by exact_mod_cast (Nat.card_pos (α:=T →g T))
  have le := (Real.log_le_log_iff (by positivity) hpos).mp hl
  apply (TreeLower.pathEdgeBound m).trans
  exact_mod_cast le

lemma lowerOfFour (m : ℕ) (T : SimpleGraph (Fin (m+2))) (ht : T.IsTree) (r : Fin (m+2))
    (hd : 4 ≤ T.degree r) :
    Nat.card (pathGraph (m+2) →g pathGraph (m+2)) ≤ Nat.card (T →g T) := by
  apply lowerOfCredit m T ht (fun x => if x=r then 2*Real.log 2 else 0)
  · simp
  · intro x
    by_cases hx : x=r
    · subst x
      simpa using creditFour (T.degree r) hd
    · simpa [hx] using meanCredit (T.degree x)
        (ht.preconnected.minDegree_pos_of_nontrivial.trans_le (T.minDegree_le_degree x))

lemma lowerOfThreeForks (m : ℕ) (T : SimpleGraph (Fin (m+2))) (ht : T.IsTree)
    (A : Finset (Fin (m+2))) (hc : A.card = 3) (hd : ∀ x ∈ A, 3 ≤ T.degree x) :
    Nat.card (pathGraph (m+2) →g pathGraph (m+2)) ≤ Nat.card (T →g T) := by
  apply lowerOfCredit m T ht (fun x => if x ∈ A then (2/3)*Real.log 2 else 0)
  · simp [hc]
    linarith
  · intro x
    by_cases hx : x ∈ A
    · simpa [hx] using creditThree (T.degree x) (hd x hx)
    · simpa [hx] using meanCredit (T.degree x)
        (ht.preconnected.minDegree_pos_of_nontrivial.trans_le (T.minDegree_le_degree x))

end TreeLaw

open scoped Classical
open Finset
open SimpleGraph
namespace PositiveTrial

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def neighbor (x : V → ℝ) (u : V) := ∑ v : G.neighborSet u, x v.val
noncomputable def wt (x : V → ℝ) (u : V) := x u * neighbor G x u / 2
noncomputable def Z (x : V → ℝ) := ∑ u, wt G x u

lemma swap (F : V → V → ℝ) :
    (∑ u, ∑ v : G.neighborSet u, F v.val u) = ∑ u, ∑ v : G.neighborSet u, F u v.val := by
  simpa only [Fintype.sum_sigma, TreeLaw.edgeReverse, Equiv.coe_fn_mk] using
    (TreeLaw.edgeReverse G).sum_comp (fun z => F z.1 z.2.val)

variable (x : V → ℝ) (hx : ∀ u, 0 < x u) (ha : ∀ u, 0 < neighbor G x u)

lemma wt_pos (hx : ∀ u, 0 < x u) (ha : ∀ u, 0 < neighbor G x u) (u : V) :
    0 < wt G x u := div_pos (mul_pos (hx u) (ha u)) (by norm_num)
lemma Zpos [Nonempty V] (hx : ∀ u, 0 < x u) (ha : ∀ u, 0 < neighbor G x u) :
    0 < Z G x := Finset.sum_pos (fun u _ => wt_pos G x hx ha u) Finset.univ_nonempty

noncomputable def chain [Nonempty V] : TreeLaw.Chain G where
  pi u := wt G x u / Z G x
  pi_pos u := div_pos (wt_pos G x hx ha u) (Zpos G x hx ha)
  pi_sum := by rw [← Finset.sum_div]; exact div_self (Zpos G x hx ha).ne'
  prob u v := x v.val / neighbor G x u
  prob_pos u v := div_pos (hx _) (ha _)
  prob_sum u := by rw [← Finset.sum_div]; exact div_self (ha u).ne'
  stationary F := by
    have localEq (u : V) : wt G x u / Z G x * (∑ v : G.neighborSet u, x v.val / neighbor G x u * F v.val)
        = (∑ v : G.neighborSet u, x v.val * x u * F v.val)/(2*Z G x) := by
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [wt]
      field_simp [(ha u).ne', (Zpos G x hx ha).ne']
    simp_rw [localEq, ← Finset.sum_div]
    rw [swap G (fun v u => x v * x u * F v), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u _
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    unfold wt neighbor
    ring

noncomputable def drift := ∑ u, wt G x u * Real.log (wt G x u / (x u)^2)

lemma chainInitial [Nonempty V] :
    TreeLaw.initial G (chain G x hx ha) = (∑ u, wt G x u * Real.log (wt G x u)) / Z G x - Real.log (Z G x) := by
  have hz := (Zpos G x hx ha).ne'
  simp only [TreeLaw.initial, chain, Real.log_div (wt_pos G x hx ha _).ne' hz, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, div_mul_eq_mul_div, ← Finset.sum_div]
  change _ - Z G x * Real.log (Z G x) / Z G x = _
  field_simp

lemma chainCost [Nonempty V] :
    TreeLaw.cost G (chain G x hx ha) = -Real.log 2 - drift G x / Z G x := by
  let K := chain G x hx ha
  have hh (u : V) : (∑ y, K.prob u y * Real.log (K.prob u y)) =
      (∑ y, K.prob u y * Real.log (x y.val)) - Real.log (neighbor G x u) := by
    have hn (y : G.neighborSet u) : Real.log (K.prob u y) =
        Real.log (x y.val) - Real.log (neighbor G x u) := Real.log_div (hx _).ne' (ha _).ne'
    simp_rw [hn, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, K.prob_sum, one_mul]
  change (∑ u, K.pi u * ∑ y, K.prob u y * Real.log (K.prob u y)) = _
  simp_rw [hh, mul_sub, Finset.sum_sub_distrib]
  rw [K.stationary (fun u => Real.log (x u))]
  have hl (u : V) : Real.log (wt G x u / (x u)^2) =
      Real.log (neighbor G x u) - Real.log (x u) - Real.log 2 := by
    rw [Real.log_div (wt_pos G x hx ha u).ne' (pow_ne_zero _ (hx u).ne'), wt,
      Real.log_div (mul_ne_zero (hx u).ne' (ha u).ne') (by norm_num), Real.log_mul (hx u).ne' (ha u).ne',
      Real.log_pow]
    push_cast
    ring
  have hr : drift G x / Z G x = (∑ u, K.pi u * Real.log (neighbor G x u)) -
      (∑ u, K.pi u * Real.log (x u)) - Real.log 2 := by
    unfold drift
    rw [Finset.sum_div]
    simp_rw [← div_mul_eq_mul_div, hl]
    change (∑ u, K.pi u * (_ - _ - _)) = _
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, K.pi_sum, one_mul]
  linarith

lemma driftLower (hx : ∀ u, 0 < x u) (ha : ∀ u, 0 < neighbor G x u) :
    Z G x - (∑ u, (x u)^2) ≤ drift G x := by
  unfold Z drift
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro u _
  have hw := wt_pos G x hx ha u
  have hxx := hx u
  have hlog := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hxx) hw)
  rw [Real.log_div (sq_pos_of_pos hxx).ne' hw.ne'] at hlog
  rw [Real.log_div hw.ne' (sq_pos_of_pos hxx).ne']
  have hh := mul_le_mul_of_nonneg_left hlog hw.le
  have hdiv : wt G x u * ((x u)^2/wt G x u) = (x u)^2 := by field_simp
  nlinarith

-- 取正顶点权构造可逆链，再用对数与指数函数的切线不等式。
lemma trial (n : ℕ) (T : SimpleGraph V) (ht : T.IsTree) (hcard : Fintype.card V = n+2)
    (x : V → ℝ) (hx : ∀ u, 0 < x u) (ha : ∀ u, 0 < neighbor T x u) :
    2^(n+1) * (Z T x + n*(Z T x - ∑ u, (x u)^2) + 2*∑ u, wt T x u*(1-x u))
      ≤ (Nat.card (T →g T) : ℝ) := by
  let _ : Nonempty V := ht.nonempty
  let K := chain T x hx ha
  have hz := Zpos T x hx ha
  have hnon : Nonempty (T →g T) := ⟨RelHom.id _⟩
  have hnum : 0 < (Nat.card (T →g T):ℝ) := by exact_mod_cast (Nat.card_pos (α:=T →g T))
  have h := TreeLaw.entropyBound T T ht K
  dsimp only [K] at h
  rw [chainInitial, chainCost, hcard] at h
  push_cast at h
  have hid : ∑ u, wt T x u * Real.log (wt T x u) =
      drift T x + 2*∑ u, wt T x u * Real.log (x u) := by
    unfold drift
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [Real.log_div (wt_pos T x hx ha u).ne' (pow_ne_zero _ (hx u).ne'), Real.log_pow]
    push_cast
    ring
  rw [hid] at h
  let q := (n*drift T x - 2*∑ u, wt T x u*Real.log (x u))/Z T x
  have hl : Real.log (2^(n+1)*Z T x) + q ≤ Real.log (Nat.card (T →g T)) := by
    rw [Real.log_mul (by positivity) hz.ne', Real.log_pow]
    push_cast
    dsimp [q]
    linarith only [h, (show -( (drift T x + 2 * ∑ u, wt T x u * Real.log (x u)) / Z T x - Real.log (Z T x) +
       ((n:ℝ)+2-1)*(-Real.log 2-drift T x/Z T x)) =
        ((n:ℝ)+1)*Real.log 2 + Real.log (Z T x) +
        (n*drift T x-2*∑ u, wt T x u*Real.log (x u))/Z T x by ring)]
  have hexp := Real.exp_le_exp.mpr hl
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_log hnum] at hexp
  have hf := Real.add_one_le_exp q
  have hq : Z T x * q = n*drift T x - 2*∑ u, wt T x u*Real.log (x u) := by dsimp [q]; field_simp
  have hs : (∑ u, wt T x u*(1-x u)) ≤ -(∑ u, wt T x u * Real.log (x u)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro u _
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (hx u)) (wt_pos T x hx ha u).le]
  have hcoef : Z T x + n*(Z T x - ∑ u, (x u)^2) + 2*∑ u, wt T x u*(1-x u) ≤
      Z T x * Real.exp q := by
    nlinarith [mul_le_mul_of_nonneg_left hf hz.le, mul_le_mul_of_nonneg_left (driftLower T x hx ha) (Nat.cast_nonneg (α:=ℝ) n)]
  exact (mul_le_mul_of_nonneg_left hcoef (by positivity)).trans (by simpa only [mul_assoc] using hexp)

end PositiveTrial

open SimpleGraph
open Finset
open scoped Classical
namespace PositiveTrial
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def arcs (F : V → V → ℝ) := ∑ u, ∑ v : G.neighborSet u, F u v.val

lemma vertexArc (x F : V → ℝ) :
    2*(∑ u, wt G x u * F u) = arcs G (fun u v => x u*x v*F u) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [wt,neighbor, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

lemma twiceZ (x : V → ℝ) : 2*Z G x = arcs G (fun u v => x u*x v) := by
  simpa only [Z, mul_one] using vertexArc G x (fun _ => 1)

lemma twiceScore (x : V → ℝ) :
    2*(Z G x + 2*∑ u, wt G x u*(1-x u)) =
      arcs G (fun u v => x u*x v*(3-x u-x v)) := by
  let F (u v : V) := x u*x v*(1-x u)
  have hs : arcs G (fun u v => F v u) = arcs G F := swap G F
  have h : arcs G (fun u v => x u*x v*(3-x u-x v)) =
      arcs G (fun u v => x u*x v) + (arcs G F + arcs G (fun u v => F v u)) := by
    unfold arcs
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    dsimp [F]
    ring
  rw [h, hs, ← twiceZ, ← vertexArc G x (fun u => 1-x u)]
  ring

lemma trial_nat (m b : ℕ) (ht : G.IsTree) (hc : Fintype.card V=m+2) (x : V → ℝ)
    (hx : ∀ u,0<x u) (hE : (∑ u, (x u)^2) ≤ Z G x)
    (hB : (b:ℝ) ≤ Z G x + 2*∑ u, wt G x u*(1-x u)) :
    b*2^(m+1) ≤ Nat.card (G →g G) := by
  have hn : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ha (u : V) : 0 < neighbor G x u := by
    obtain ⟨v,hv⟩ := ht.preconnected.exists_adj_of_nontrivial u
    let _ : Nonempty (G.neighborSet u) := ⟨⟨v,hv⟩⟩
    exact Finset.sum_pos (fun y _ => hx y.val) Finset.univ_nonempty
  have hh := trial m G ht hc x hx ha
  have hb : (b:ℝ) ≤ Z G x + m*(Z G x-∑ u, (x u)^2) + 2*∑ u, wt G x u*(1-x u) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sub_nonneg.mpr hE)]
  have res := (mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 2^(m+1) by positivity)).trans hh
  rw [mul_comm] at res
  exact_mod_cast res

noncomputable def leaves := Finset.univ.filter (fun v => G.degree v=1)

-- 在叶上取权二分之一，其余顶点取一，求和后只剩顶点数与叶数。
lemma leafTrial (m l : ℕ) (ht : G.IsTree) (hc : Fintype.card V=m+2)
    (hleaf : (leaves G).card=l) :
    (2:ℝ)^(m+1)*((m:ℝ)+1-l/4+m*(-1+l/4)) ≤ (Nat.card (G →g G):ℝ) := by
  let I (v : V) : ℝ := if G.degree v=1 then 1 else 0
  let x (v : V) : ℝ := 1-I v/2
  have hI : ∑ v, I v = (l:ℝ) := by
    simpa [I, leaves, Finset.sum_boole] using (show ((leaves G).card:ℝ)=l by exact_mod_cast hleaf)
  have hII : ∀ v, (G.degree v:ℝ)*I v = I v := by
    intro v
    by_cases h : G.degree v=1 <;> simp [I,h]
  have hsum : ∑ v, (G.degree v:ℝ) = 2*((m:ℝ)+1) := by
    have hh := ht.card_edgeFinset
    have hs := G.sum_degrees_eq_twice_card_edges
    have he : ∑ v, G.degree v = 2*(m+1) := by omega
    exact_mod_cast he
  have eI : arcs G (fun u _ => I u) = (l:ℝ) := by
    simp only [arcs, Finset.sum_const, Finset.card_univ, card_neighborSet_eq_degree, nsmul_eq_mul, hII]
    exact hI
  have eJ : arcs G (fun _ v => I v) = (l:ℝ) := (swap G (fun u _ => I u)).trans eI
  have diag (v : V) : x v ^ 2 = 1-3/4*I v := by
    by_cases h : G.degree v=1 <;> norm_num [x,I,h]
  have hN : ∑ u, (x u)^2 = (m:ℝ)+2-3/4*l := by
    simp_rw [diag, Finset.sum_sub_distrib, ← Finset.mul_sum, hI, Finset.sum_const, Finset.card_univ, hc]
    push_cast
    ring
  have lin (a : ℝ) : arcs G (fun u v => 1 - I u*a - I v*a) =
      2*((m:ℝ)+1) - l*a - l*a := by
    unfold arcs at *
    simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, eI,eJ]
    simp only [Finset.sum_const, Finset.card_univ, card_neighborSet_eq_degree, nsmul_eq_mul, mul_one, hsum]
  have hZ : (m:ℝ)+1-l/2 ≤ Z G x := by
    have hh (u v : V) : 1 - I u*(1/2) - I v*(1/2) ≤ x u*x v := by
      by_cases h : G.degree u=1 <;> by_cases h' : G.degree v=1 <;> norm_num [I,x,h,h']
    have hm : arcs G (fun u v => 1-I u*(1/2)-I v*(1/2)) ≤ arcs G (fun u v => x u*x v) :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hh u v))
    rw [lin, ← twiceZ] at hm
    linarith
  have score (u v : V) : x u*x v*(3-x u-x v) = 1-I u*(1/4)-I v*(1/4) := by
    by_cases h : G.degree u=1 <;> by_cases h' : G.degree v=1 <;> norm_num [I,x,h,h']
  have hs := twiceScore G x
  unfold arcs at hs
  simp_rw [score] at hs
  change _ = arcs G (fun u v => 1-I u*(1/4)-I v*(1/4)) at hs
  rw [lin] at hs
  have hn : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hx (u : V) : 0 < x u := by by_cases h : G.degree u=1 <;> norm_num [x,I,h]
  have ha (u : V) : 0 < neighbor G x u := by
    obtain ⟨v,hv⟩ := ht.preconnected.exists_adj_of_nontrivial u
    let _ : Nonempty (G.neighborSet u) := ⟨⟨v,hv⟩⟩
    exact Finset.sum_pos (fun y _ => hx y.val) Finset.univ_nonempty
  apply le_trans _ (trial m G ht hc x hx ha)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [hN]
  nlinarith [mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg (α:=ℝ) m)]

lemma fourLeaf (m : ℕ) (ht : G.IsTree) (hc : Fintype.card V=m+2)
    (hleaf : (leaves G).card=4) : m*2^(m+1) ≤ Nat.card (G →g G) := by
  have hh := leafTrial G m 4 ht hc hleaf
  norm_num at hh
  rw [mul_comm] at hh
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hh

end PositiveTrial

open SimpleGraph
open scoped Classical
namespace PathCase

lemma predecessor {V : Type*} {T : SimpleGraph V} (ht : T.IsTree) (r v : V) {k : ℕ}
    (h : T.dist r v = k+1) : ∃ u, T.Adj v u ∧ T.dist r u = k := by
  obtain ⟨p,hp⟩ := ht.connected.exists_walk_length_eq_dist v r
  rw [dist_comm, h] at hp
  cases p with
  | nil => simp at hp
  | @cons x u z had q =>
    use u, had
    have hle := dist_le q
    rw [dist_comm] at hle
    have hd := ht.dist_eq_dist_add_one_of_adj r had
    simp only [Walk.length_cons] at hp
    omega

lemma tripleNeighbors {V : Type*} [Fintype V] {T : SimpleGraph V} {r x y z : V}
    (hx : T.Adj r x) (hy : T.Adj r y) (hz : T.Adj r z)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) : 3 ≤ T.degree r := by
  have hs : ({x,y,z} : Finset V) ⊆ T.neighborFinset r := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact (T.mem_neighborFinset _ _).mpr hx
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact (T.mem_neighborFinset _ _).mpr hy
    obtain rfl := Finset.mem_singleton.mp hw
    exact (T.mem_neighborFinset _ _).mpr hz
  have hh := Finset.card_le_card hs
  simpa [hxy,hxz,hyz] using hh

-- 从叶出发依距离编号。最大度数为二时，同一距离层至多有一个点。
lemma pathCase (n : ℕ) (T : SimpleGraph (Fin n)) (ht : T.IsTree)
    (hdeg : ∀ x, T.degree x ≤ 2) :
    Nat.card (pathGraph n →g pathGraph n) = Nat.card (T →g T) := by
  cases n with
  | zero => exact ht.nonempty.elim Fin.elim0
  | succ n =>
    cases n with
    | zero =>
      have e : T = pathGraph 1 := by
        ext v w
        have he : v=w := Fin.ext (by omega)
        subst w
        simp
      rw [e]
    | succ m =>
      obtain ⟨r,hr⟩ := ht.exists_vert_degree_one_of_nontrivial
      have injNat : Function.Injective (T.dist r) := by
        have levels (k : ℕ) : ∀ x y, T.dist r x = k → T.dist r y = k → x=y := by
          induction k with
          | zero =>
            intro x y hx hy
            exact (ht.connected.dist_eq_zero_iff.mp hx).symm.trans (ht.connected.dist_eq_zero_iff.mp hy)
          | succ k ih =>
            intro x y hx hy
            obtain ⟨a,ha,hda⟩ := predecessor ht r x hx
            obtain ⟨b,hb,hdb⟩ := predecessor ht r y hy
            have eqab := ih a b hda hdb
            subst b
            cases k with
            | zero =>
              have har := ht.connected.dist_eq_zero_iff.mp hda
              subst a
              obtain ⟨p,_,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hr
              exact (hu x ha.symm).trans (hu y hb.symm).symm
            | succ k =>
              obtain ⟨p,hp,hdp⟩ := predecessor ht r a hda
              by_contra hxy
              have hxp : x≠p := fun h => by rw [h] at hx; omega
              have hyp : y≠p := fun h => by rw [h] at hy; omega
              have := tripleNeighbors ha.symm hb.symm hp hxy hxp hyp
              have := hdeg a
              omega
        exact fun {x y} eqd => levels _ x y rfl eqd.symm
      let f (v : Fin (m+1+1)) : Fin (m+1+1) := ⟨T.dist r v,by
        obtain ⟨p,hp,hl⟩ := ht.connected.exists_path_of_dist r v
        have hs := hp.isTrail.length_le_card_edgeFinset
        have he := ht.card_edgeFinset
        rw [Fintype.card_fin] at he
        omega⟩
      have hf : Function.Injective f := fun _ _ eqf => injNat (congrArg Fin.val eqf)
      let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf)
      have hback {v w : Fin (m+1+1)} (hh : T.dist r v + 1 = T.dist r w) : T.Adj v w := by
        obtain ⟨a,ha,hda⟩ := predecessor ht r w hh.symm
        exact injNat hda ▸ ha.symm
      let iso : T ≃g pathGraph (m+1+1) := {
        toEquiv := e
        map_rel_iff' := by
          intro x y
          rw [pathGraph_adj]
          change (T.dist r x + 1 = T.dist r y ∨ T.dist r y + 1 = T.dist r x) ↔ T.Adj x y
          constructor
          · rintro (h|h)
            · exact hback h
            · exact (hback h).symm
          · intro h
            obtain hh | hh := ht.dist_eq_dist_add_one_of_adj r h
            · exact Or.inr hh.symm
            · exact Or.inl hh.symm }
      exact (Nat.card_congr (iso.homCongr iso)).symm

end PathCase

open SimpleGraph
open scoped Classical
namespace Tripod

abbrev Vert (L : Fin 3 → ℕ) := Option (Σ i, Fin (L i))

def depth {L : Fin 3 → ℕ} : Vert L → ℕ
  | none => 0
  | some z => z.2.val+1

def agree {L : Fin 3 → ℕ} : Vert L → Vert L → Prop
  | some a, some b => a.1=b.1
  | _,_ => True

def graph (L : Fin 3 → ℕ) : SimpleGraph (Vert L) where
  Adj x y := agree x y ∧ (depth x+1=depth y ∨ depth y+1=depth x)
  symm.symm x y h := by
    obtain ⟨hab,hd⟩ := h
    exact ⟨by cases x <;> cases y <;> simp_all [agree], Or.symm hd⟩
  loopless.irrefl x h := by omega

variable {V : Type*} [Fintype V] {T : SimpleGraph V} {r : V}

lemma parentUnique (ht : T.IsTree) {v p q : V} (hp : T.Adj v p) (hq : T.Adj v q)
    (ep : T.dist r p+1 = T.dist r v) (eq : T.dist r q+1 = T.dist r v) : p=q := by
  obtain ⟨P,hP⟩ := ht.connected.exists_walk_length_eq_dist p r
  obtain ⟨Q,hQ⟩ := ht.connected.exists_walk_length_eq_dist q r
  have h (p : V) (a : T.Adj v p) (P : T.Walk p r) (hP : P.length = T.dist p r)
      (hh : T.dist r p+1=T.dist r v) : (P.cons a).IsPath := by
    apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_cons, hP, dist_comm (u:=p), hh, dist_comm]
  have same := (ht.isAcyclic.subsingleton_path v r).elim
    (⟨P.cons hp, h p hp P hP ep⟩ : T.Path v r) ⟨Q.cons hq,h q hq Q hQ eq⟩
  simpa only [Walk.snd_cons] using congrArg (fun a : T.Path v r => a.val.snd) same

inductive Arm (T : SimpleGraph V) (r a : V) : ℕ → V → Prop
  | first : Arm T r a 0 a
  | next {k u v} : Arm T r a k u → T.Adj u v → T.dist r v = k+2 → Arm T r a (k+1) v

lemma Arm.height {a v : V} (ha : T.Adj r a) {k : ℕ} (h : Arm T r a k v) :
    T.dist r v=k+1 := by
  cases h with
  | first => exact dist_eq_one_iff_adj.mpr ha
  | next _ _ hd => exact hd

lemma Arm.earlier {a v : V} {j k : ℕ} (h : Arm T r a k v) (hj : j ≤ k) :
    ∃ w, Arm T r a j w := by
  induction h with
  | first =>
    obtain rfl : j=0 := by omega
    exact ⟨_,.first⟩
  | @next k u v prev had hv ih =>
    rcases Nat.eq_or_lt_of_le hj with he|he
    · subst j
      exact ⟨_,.next prev had hv⟩
    · exact ih (by omega)

lemma armVertex (ht : T.IsTree) (hdeg : ∀ v, v≠r → T.degree v ≤ 2) {a : V} (ha : T.Adj r a)
    {k : ℕ} {u v : V} (hu : Arm T r a k u) (hv : Arm T r a k v) : u=v := by
  induction hu generalizing v with
  | first => cases hv; rfl
  | @next k p u hpu hxu hdu ih =>
    cases hv with
    | @next _ q _ hpq hxv hdv =>
      have epq := ih hpq
      subst q
      have dp := hpu.height ha
      obtain ⟨z,hz,hdz⟩ := PathCase.predecessor ht r p dp
      by_contra huv
      have huz : u≠z := fun h => by rw [h] at hdu; omega
      have hvz : v≠z := fun h => by rw [h] at hdv; omega
      have h3 := PathCase.tripleNeighbors hxu hxv hz huv huz hvz
      have h2 := hdeg p (fun he => by rw [he,dist_self] at dp; omega)
      omega

lemma armLabel (ht : T.IsTree) {a b : V} (ha : T.Adj r a) (hb : T.Adj r b)
    {k : ℕ} {v : V} (h : Arm T r a k v) (h' : Arm T r b k v) : a=b := by
  induction h with
  | first => cases h'; rfl
  | @next k u v old he hd ih =>
    cases h' with
    | @next _ w _ old' he' hd' =>
      have euw := parentUnique ht he.symm he'.symm
        (by rw [old.height ha,hd]) (by rw [old'.height hb,hd])
      subst w
      exact ih old'

lemma armCover (ht : T.IsTree) {k : ℕ} {v : V} (hd : T.dist r v=k+1) :
    ∃ a, T.Adj r a ∧ Arm T r a k v := by
  induction k generalizing v with
  | zero => exact ⟨v, dist_eq_one_iff_adj.mp hd,.first⟩
  | succ k ih =>
    obtain ⟨p,hp,dp⟩ := PathCase.predecessor ht r v hd
    obtain ⟨a,ha,hA⟩ := ih dp
    exact ⟨a,ha,.next hA hp.symm hd⟩

noncomputable def lengthAt (ht : T.IsTree) (a : T.neighborSet r) :=
  Nat.findGreatest (fun k => ∃ v, Arm T r a.val k v) (Fintype.card V) + 1

lemma armBound (ht : T.IsTree) (a : T.neighborSet r) {k : ℕ} {v : V} (h : Arm T r a.val k v) :
    k < lengthAt ht a := by
  have hh := h.height a.property
  obtain ⟨p,his,hlen⟩ := ht.connected.exists_path_of_dist r v
  have hlen' := his.isTrail.length_le_card_edgeFinset
  have card := ht.card_edgeFinset
  apply Nat.lt_succ_of_le
  exact Nat.le_findGreatest (by omega) ⟨v,h⟩

lemma armExists (ht : T.IsTree) (a : T.neighborSet r) (i : Fin (lengthAt ht a)) :
    ∃ v, Arm T r a.val i.val v := by
  have ex : ∃ v, Arm T r a.val 0 v := ⟨_,.first⟩
  have top := Nat.findGreatest_spec (P:=fun k => ∃ v, Arm T r a.val k v)
    (Nat.zero_le (Fintype.card V)) ex
  obtain ⟨v,hv⟩ := top
  exact hv.earlier (Nat.le_of_lt_succ i.isLt)

noncomputable def vertex (ht : T.IsTree) (a : T.neighborSet r) (i : Fin (lengthAt ht a)) :=
  (armExists ht a i).choose

lemma vertex_arm (ht : T.IsTree) (a : T.neighborSet r) (i : Fin (lengthAt ht a)) :
    Arm T r a.val i.val (vertex ht a i) := (armExists ht a i).choose_spec

-- 按唯一三度点的三个邻点给臂编号，再按臂长排序得到标准形。
lemma classification (ht : T.IsTree) (hr : T.degree r = 3)
    (hdeg : ∀ v, v≠r → T.degree v ≤ 2) :
    ∃ L : Fin 3 → ℕ, (∀ i, 0 < L i) ∧ Monotone L ∧ Nonempty (graph L ≃g T) := by
  let e₀ : Fin 3 ≃ T.neighborSet r := (Fintype.equivFinOfCardEq (by rwa [card_neighborSet_eq_degree])).symm
  let e := (Tuple.sort (fun i => lengthAt ht (e₀ i))).trans e₀
  let L (i : Fin 3) := lengthAt ht (e i)
  let f : Vert L → V := fun z => z.elim r (fun p => vertex ht (e p.1) p.2)
  have hArm (a : Fin 3) (i : Fin (L a)) : Arm T r (e a).val i.val (f (some ⟨a,i⟩)) :=
    vertex_arm ht _ _
  have heights (z : Vert L) : T.dist r (f z) = depth z := by
    cases z with
    | none => exact dist_self
    | some z => exact (hArm z.1 z.2).height (e _).property
  have hin : Function.Injective f := by
    intro u v h
    have hd := (heights u).symm.trans ((congrArg (T.dist r) h).trans (heights v))
    cases u with
    | none => cases v <;> simp_all [depth]
    | some u =>
      cases v with
      | none => simp [depth] at hd
      | some v =>
        rcases u with ⟨a,i⟩
        rcases v with ⟨b,j⟩
        have eqi : i.val=j.val := by simpa [depth] using hd
        have hb := hArm b j
        rw [←eqi,←h] at hb
        have ab := armLabel ht (e a).property (e b).property (hArm a i) hb
        obtain rfl : a=b := e.injective (Subtype.ext ab)
        obtain rfl : i=j := Fin.ext eqi
        rfl
  have hsur : Function.Surjective f := by
    intro v
    by_cases hv : r=v
    · exact ⟨none,hv⟩
    have pos := ht.connected.pos_dist_of_ne hv
    obtain ⟨k,hk⟩ : ∃ k, T.dist r v = k+1 := ⟨_,(Nat.sub_add_cancel pos).symm⟩
    obtain ⟨a,ha,H⟩ := armCover ht hk
    obtain ⟨j,hj⟩ := e.surjective (⟨a,ha⟩ : T.neighborSet r)
    let i : Fin (L j) := ⟨k,by
      have := armBound ht ⟨a,ha⟩ H
      simpa [L,hj] using this⟩
    refine ⟨some ⟨j,i⟩, ?_⟩
    apply armVertex ht hdeg (e j).property (hArm j i)
    simpa only [hj] using H
  have forward (u v : Vert L) (h : T.Adj (f u) (f v)) (hd : depth u+1=depth v) : agree u v := by
    cases u with
    | none => trivial
    | some u =>
      cases v with
      | none => trivial
      | some v =>
        obtain ⟨a,i⟩ := u
        obtain ⟨b,j⟩ := v
        have ej : j.val=i.val+1 := by simp only [depth] at hd; omega
        have hv := hArm b j
        rw [ej] at hv
        generalize hfv : f (some ⟨b,j⟩) = v at *
        cases hv with
        | next old hw dw =>
          have pp := parentUnique ht h.symm hw.symm
            (by rw [(hArm a i).height (e _).property,dw])
            (by rw [old.height (e _).property,dw])
          rw [←pp] at old
          exact e.injective (Subtype.ext (armLabel ht (e a).property (e b).property (hArm a i) old))
  have back (u v : Vert L) (hg : agree u v) (hd : depth u+1=depth v) : T.Adj (f u) (f v) := by
    cases u with
    | none =>
      apply dist_eq_one_iff_adj.mp
      exact (heights v).trans hd.symm
    | some u =>
      cases v with
      | none => simp [depth] at hd
      | some v =>
        obtain ⟨a,i⟩ := u
        obtain ⟨b,j⟩ := v
        change a=b at hg
        subst b
        have ej : j.val=i.val+1 := by simp only [depth] at hd; omega
        have hv := hArm a j
        rw [ej] at hv
        generalize hfv : f (some ⟨a,j⟩) = v at *
        cases hv with
        | next old hw _ =>
          exact armVertex ht hdeg (e a).property old (hArm a i) ▸ hw
  have symAgree {u v : Vert L} (h : agree u v) : agree v u := by
    cases u <;> cases v <;> simp_all [agree]
  refine ⟨L,fun i => Nat.zero_lt_succ _, Tuple.monotone_sort (fun i => lengthAt ht (e₀ i)),
    ⟨{ toEquiv := Equiv.ofBijective f ⟨hin,hsur⟩, map_rel_iff' := ?_ }⟩⟩
  intro u v
  change T.Adj (f u) (f v) ↔ agree u v ∧ _
  constructor
  · intro h
    rcases ht.dist_eq_dist_add_one_of_adj r h with hh|hh
    · rw [heights,heights] at hh
      exact ⟨symAgree (forward v u h.symm hh.symm), Or.inr hh.symm⟩
    · rw [heights,heights] at hh
      exact ⟨forward u v h hh.symm, Or.inl hh.symm⟩
  · rintro ⟨h,hd|hd⟩
    · exact back u v h hd
    · exact (back v u (symAgree h) hd).symm

end Tripod
open SimpleGraph

namespace ForkTarget

abbrev P := SimpleGraph.pathGraph

-- 把编号零的顶点复制一份；两个副本具有相同的邻点。
def stem (m : ℕ) : Option (Fin (m+1)) → Fin (m+1) := fun v => v.getD 0
def Y (m : ℕ) := (P (m+1)).comap (stem m)

def alt (m : ℕ) (i : Fin (m+1)) : Option (Fin (m+1)) := if i=0 then none else some i

lemma stem_alt (m : ℕ) (i : Fin (m+1)) : stem m (alt m i) = i := by
  by_cases hi : i=0 <;> simp [stem, alt, hi]

def copyHom (m : ℕ) (which : Bool) : P (m+1) →g Y m where
  toFun i := if which then alt m i else some i
  map_rel' := by
    intro v w h
    change (P (m+1)).Adj (stem m _) (stem m _)
    cases which with
    | false => exact h
    | true =>
      change (P (m+1)).Adj (stem m (alt m v)) (stem m (alt m w))
      simpa only [stem_alt] using h

def revHom (m : ℕ) : P m →g P m where
  toFun i := i.rev
  map_rel' := by
    intro x y h
    rw [pathGraph_adj] at h ⊢
    simp only [Fin.val_rev]
    omega

def trim {V : Type*} {G : SimpleGraph V} {m : ℕ} (f : G →g P (m+2))
    (h : ∀ v, f v ≠ Fin.last (m+1)) : G →g P (m+1) where
  toFun v := ⟨(f v).val, by
    have hx := h v
    have := (f v).isLt
    have hne : (f v).val ≠ m+1 := fun hval => hx (Fin.ext hval)
    omega⟩
  map_rel' := fun hu => pathGraph_adj.mpr ((pathGraph_adj (n:=m+2)).mp (f.map_rel hu))

lemma forkCount {V : Type*} [Finite V] {G : SimpleGraph V} (m : ℕ)
    (avoid : ∀ f : G →g P (m+2), (∀ v, f v ≠ 0) ∨ (∀ v, f v ≠ Fin.last (m+1))) :
    Nat.card (G →g P (m+2)) ≤ Nat.card (G →g Y m) := by
  classical
  let L (f : G →g P (m+2)) := ∀ v, f v ≠ Fin.last (m+1)
  have other (f : G →g P (m+2)) (hf : ¬ L f) (v : V) :
      ((revHom _).comp f) v ≠ Fin.last (m+1) := by
    have hx := (avoid f).resolve_right hf v
    change (f v).rev ≠ _
    intro hh
    apply hx
    have he := congrArg Fin.rev hh
    simpa using he
  let encode (f : G →g P (m+2)) : G →g Y m :=
    if hf : L f then (copyHom m false).comp (trim f hf)
    else (copyHom m true).comp (trim ((revHom _).comp f) (other f hf))
  have decL (f : G →g P (m+2)) (hf : L f) (v : V) :
      (stem m (encode f v)).castSucc = f v := by
    simp only [encode, dif_pos hf]
    rfl
  have decR (f : G →g P (m+2)) (hf : ¬L f) (v : V) :
      (stem m (encode f v)).castSucc = (f v).rev := by
    simp only [encode, dif_neg hf]
    change (stem m (alt m _)).castSucc = _
    rw [stem_alt]
    rfl
  have marker (f : G →g P (m+2)) : L f ↔ ∀ v, encode f v ≠ none := by
    constructor
    · intro hf v
      simp only [encode, dif_pos hf]
      exact Option.some_ne_none _
    · intro hall
      by_contra hf
      have hex : ∃ v, f v = Fin.last (m+1) := by simpa [L] using hf
      obtain ⟨v,hv⟩ := hex
      apply hall v
      simp only [encode, dif_neg hf]
      change alt m _ = none
      apply if_pos
      apply Fin.ext
      change ((f v).rev).val = 0
      simp [hv]
  apply Nat.card_le_card_of_injective encode
  intro f g he
  have iffL := (marker f).trans ((show (∀ v, encode f v ≠ none) ↔ (∀ v, encode g v ≠ none) by rw [he]).trans (marker g).symm)
  apply RelHom.ext
  intro v
  by_cases hf : L f
  · rw [← decL f hf v, he, decL g (iffL.mp hf) v]
  · apply Fin.rev_injective
    rw [← decR f hf v, he, decR g (fun h => hf (iffL.mpr h)) v]

-- 若连通源图的像包含路的两个端点，则每个中间编号也必出现。
lemma coversPath {V : Type*} {G : SimpleGraph V} {m : ℕ} (h : G.Preconnected)
    (f : G →g P (m+1)) {u v : V} (hu : f u = 0) (hv : f v = Fin.last m) :
    Function.Surjective f := by
  intro k
  by_contra! hmiss
  have hstep {a b : V} (ha : G.Adj a b) (hk : (f a).val < k.val) : (f b).val < k.val := by
    have hh := pathGraph_adj.mp (f.map_rel ha)
    have hn := hmiss b
    have hh' : (f b).val ≠ k.val := fun hval => hn (Fin.ext hval)
    omega
  have along {a b : V} (p : G.Walk a b) : (f b).val < k.val → (f a).val < k.val := by
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hx => hstep h.symm (ih hx)
  have hk : 0 < k.val := by
    have hh := hmiss u
    rw [hu] at hh
    exact Nat.pos_of_ne_zero (fun hk => hh (Fin.ext hk.symm))
  have hbad := along (h v u).some (by simpa [hu] using hk)
  simp only [hv, Fin.val_last] at hbad
  omega

open scoped Classical

variable {W : Type*} (G : SimpleGraph W)

-- 构造路径同态，只须给出依次相邻的顶点。
def mkPath {m : ℕ} (f : Fin (m+1) → W)
    (h : ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ)) : P (m+1) →g G where
  toFun := f
  map_rel' := by
    intro x y hxy
    have move {x y : Fin (m+1)} (he : x.val+1=y.val) : G.Adj (f x) (f y) := by
      let i : Fin m := ⟨x.val,by omega⟩
      have hi : i.castSucc = x := Fin.ext rfl
      have hj : i.succ = y := Fin.ext he
      simpa only [hi,hj] using h i
    rcases pathGraph_adj.mp hxy with h | h
    · exact move h
    · exact (move h).symm

def dropFirst {m : ℕ} (f : P (m+2) →g G) : P (m+1) →g G where
  toFun i := f i.succ
  map_rel' := by
    intro x y h
    apply f.map_rel
    rw [pathGraph_adj] at h ⊢
    simp only [Fin.val_succ]
    omega

def prepend {m : ℕ} (f : P (m+1) →g G) (y : G.neighborSet (f 0)) : P (m+2) →g G :=
  mkPath G (Fin.cases y.val f) (by
    intro i
    cases i using Fin.cases with
    | zero => exact y.property.symm
    | succ i => exact f.map_rel (pathGraph_adj.mpr (Or.inl rfl) :
        (P (m+1)).Adj i.castSucc i.succ))

def oneMore (m : ℕ) : (P (m+2) →g G) ≃ Σ f : P (m+1) →g G, G.neighborSet (f 0) where
  toFun f := ⟨dropFirst G f, ⟨f 0, (f.map_rel (pathGraph_adj.mpr (Or.inl rfl) :
    (P (m+2)).Adj 0 (0 : Fin (m+1)).succ)).symm⟩⟩
  invFun z := prepend G z.1 z.2
  left_inv f := by apply RelHom.ext; intro i; cases i using Fin.cases <;> rfl
  right_inv z := by cases z; rfl

def forkHomEquiv (m : ℕ) : (Y (m+1) →g G) ≃
    Σ f : P (m+1) →g G, G.neighborSet (f 0) × G.neighborSet (f 0) where
  toFun f := ⟨dropFirst G (f.comp (copyHom _ false)), ⟨f none, f.map_rel
    (show (Y (m+1)).Adj (some (0 : Fin (m+1)).succ) none from pathGraph_adj.mpr (Or.inr rfl))⟩,
    ⟨f (some 0), f.map_rel (show (Y (m+1)).Adj (some (0 : Fin (m+1)).succ) (some 0) from
      pathGraph_adj.mpr (Or.inr rfl))⟩⟩
  invFun z := {
    toFun := fun v => v.elim z.2.1.val (Fin.cases z.2.2.val z.1)
    map_rel' := by
      intro u v h
      have rel := pathGraph_adj.mp (show (P (m+2)).Adj (stem _ u) (stem _ v) from h)
      cases u with
      | none =>
        cases v with
        | none => exact (h.ne rfl).elim
        | some v =>
          cases v using Fin.cases with
          | zero => exact ((P (m+2)).loopless.irrefl 0 h).elim
          | succ i =>
            have hi : i=0 := Fin.ext (by simp [stem] at rel; omega)
            subst i
            exact z.2.1.property.symm
      | some u =>
        cases v with
        | none =>
          cases u using Fin.cases with
          | zero => exact ((P (m+2)).loopless.irrefl 0 h).elim
          | succ i =>
            have hi : i=0 := Fin.ext (by simp [stem] at rel; omega)
            subst i
            exact z.2.1.property
        | some v =>
          cases u using Fin.cases with
          | zero =>
            cases v using Fin.cases with
            | zero => exact (h.ne rfl).elim
            | succ j =>
              have hj : j=0 := Fin.ext (by simp [stem] at rel; omega)
              subst j
              exact z.2.2.property.symm
          | succ i =>
            cases v using Fin.cases with
            | zero =>
              have hi : i=0 := Fin.ext (by simp [stem] at rel; omega)
              subst i
              exact z.2.2.property
            | succ j =>
              exact z.1.map_rel (pathGraph_adj.mpr (by simp [stem] at rel; omega)) }
  left_inv f := by
    apply RelHom.ext
    intro x
    cases x with
    | none => rfl
    | some i => cases i using Fin.cases <;> rfl
  right_inv z := by cases z; rfl

abbrev Root (m : ℕ) (x : W) := {f : P (m+1) →g G // f 0 = x}
noncomputable def ways (m : ℕ) (x : W) := Nat.card (Root G m x)

def rootStep (m : ℕ) (x : W) : Root G (m+1) x ≃ Σ y : G.neighborSet x, Root G m y.val where
  toFun f := ⟨⟨dropFirst G f.val 0, by
    change G.Adj x _
    apply (congrArg (fun a => G.Adj a (dropFirst G f.val 0)) f.property).mp
    exact f.val.map_rel (pathGraph_adj.mpr (Or.inl rfl) :
      (P (m+2)).Adj 0 (0 : Fin (m+1)).succ)⟩,
    ⟨dropFirst G f.val,rfl⟩⟩
  invFun z := ⟨prepend G z.2.val ⟨x, z.2.property.symm ▸ z.1.property.symm⟩, rfl⟩
  left_inv f := by
    apply Subtype.ext
    apply RelHom.ext
    intro i
    cases i using Fin.cases with
    | zero => exact f.property.symm
    | succ i => rfl
  right_inv z := by
    rcases z with ⟨⟨y,hy⟩,⟨f,hf⟩⟩
    change f 0 = y at hf
    subst y
    rfl

lemma waysZero (x : W) : ways G 0 x = 1 := by
  let _ : Nonempty (Root G 0 x) := ⟨⟨mkPath G (fun _ => x) (fun i => i.elim0), rfl⟩⟩
  let _ : Subsingleton (Root G 0 x) := ⟨fun f g => Subtype.ext (RelHom.ext (fun i => by
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi, f.property, g.property]))⟩
  exact Nat.card_unique

lemma waysSucc [Fintype W] (m : ℕ) (x : W) :
    ways G (m+1) x = ∑ y : G.neighborSet x, ways G m y.val := by
  rw [ways, Nat.card_congr (rootStep G m x), Nat.card_sigma]
  rfl

lemma waysMono [Fintype W] (hp : ∀ x, 0 < G.degree x) (m : ℕ) (x : W) :
    ways G m x ≤ ways G (m+1) x := by
  induction m generalizing x with
  | zero =>
    rw [waysZero, waysSucc]
    simp only [waysZero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_neighborSet_eq_degree]
    exact hp x
  | succ m ih =>
    rw [waysSucc G (m+1), waysSucc G m]
    exact Finset.sum_le_sum (fun y _ => ih y)

variable [Fintype W]

lemma sumRoot (m : ℕ) (F : W → ℕ) :
    (∑ f : P (m+1) →g G, F (f 0)) = ∑ x, ways G m x * F x := by
  let e := Equiv.sigmaFiberEquiv (fun f : P (m+1) →g G => f 0)
  rw [← e.sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ _f : Root G m x, F x := by
      apply Finset.sum_congr rfl
      intro f _
      exact congrArg F f.property
    _ = _ := by simp only [ways, Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

lemma pathTwoCard (m : ℕ) : Nat.card (P (m+3) →g G) =
    ∑ x, ways G m x * ∑ y : G.neighborSet x, G.degree y.val := by
  rw [Nat.card_congr (oneMore G (m+1)), Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  rw [← (oneMore G m).symm.sum_comp, Fintype.sum_sigma]
  exact sumRoot G m (fun x => ∑ y : G.neighborSet x, G.degree y.val)

lemma forkTwoCard (m : ℕ) : Nat.card (Y (m+1) →g G) =
    ∑ x, ways G m x * (G.degree x * G.degree x) := by
  rw [Nat.card_congr (forkHomEquiv G m), Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, card_neighborSet_eq_degree]
  exact sumRoot G m (fun x => G.degree x * G.degree x)

lemma leafWays (hp : ∀ x, 0 < G.degree x) {x y : W} (hxy : G.Adj x y)
    (hd : G.degree x = 1) (m : ℕ) : ways G m x ≤ ways G m y := by
  obtain ⟨w,_,hw⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
  let _ : Unique (G.neighborSet x) := {
    default := ⟨y,hxy⟩
    uniq := fun z => Subtype.ext ((hw z.val z.property).trans (hw _ hxy).symm) }
  cases m with
  | zero => simp only [waysZero, le_refl]
  | succ m =>
    rw [waysSucc G m x, Fintype.sum_unique]
    exact waysMono G hp m y

noncomputable def edgeSum (F : W → W → ℕ) := ∑ x, ∑ y : G.neighborSet x, F x y.val

lemma edgeSumSwap (F : W → W → ℕ) : edgeSum G (fun x y => F y x) = edgeSum G F := by
  let e : (Σ x, G.neighborSet x) ≃ (Σ x, G.neighborSet x) := {
    toFun := fun z => ⟨z.2.val,⟨z.1,z.2.property.symm⟩⟩
    invFun := fun z => ⟨z.2.val,⟨z.1,z.2.property.symm⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa only [Fintype.sum_sigma, edgeSum, e, Equiv.coe_fn_mk] using e.sum_comp (fun z => F z.1 z.2.val)

lemma edgeSumAdd (A B : W → W → ℕ) :
    edgeSum G (fun x y => A x y+B x y) = edgeSum G A + edgeSum G B := by
  simp only [edgeSum, Finset.sum_add_distrib]

lemma sourceForkLe (hp : ∀ x, 0 < G.degree x) (hb : ∀ x, G.degree x ≤ 2) (m : ℕ) :
    Nat.card (P (m+3) →g G) ≤ Nat.card (Y (m+1) →g G) := by
  let Wt := ways G m
  let d := G.degree
  let A (x y : W) := Wt x * d y
  let B (x _y : W) := Wt x * d x
  have ordered {x y : W} (hxy : G.Adj x y) (hlt : d x < d y) : Wt x ≤ Wt y := by
    have hx := hp x
    have hy := hb y
    apply leafWays G hp hxy _ m
    change G.degree x < G.degree y at hlt
    omega
  have pair {x y : W} (hxy : G.Adj x y) : A x y + A y x ≤ B x y + B y x := by
    dsimp only [A,B]
    rcases lt_trichotomy (d x) (d y) with hl|he|hl
    · have hh := ordered hxy hl
      zify at hl hh ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl.le)]
    · rw [he]
    · have hh := ordered hxy.symm hl
      zify at hl hh ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl.le)]
  have total : edgeSum G (fun x y => A x y+A y x) ≤ edgeSum G (fun x y => B x y+B y x) :=
    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => pair y.property))
  rw [edgeSumAdd,edgeSumAdd,edgeSumSwap G A,edgeSumSwap G B] at total
  rw [pathTwoCard, forkTwoCard]
  have ha : edgeSum G A = ∑ x, ways G m x * ∑ y : G.neighborSet x, G.degree y.val := by
    simp only [edgeSum, A, Wt, d, Finset.mul_sum]
  have hbb : edgeSum G B = ∑ x, ways G m x * (G.degree x * G.degree x) := by
    simp only [edgeSum, B, Wt, d, Finset.sum_const, Finset.card_univ, card_neighborSet_eq_degree,
      nsmul_eq_mul, Nat.cast_id]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [ha,hbb] at total
  omega

lemma pathDegree (n : ℕ) (x : Fin n) : (P n).degree x ≤ 2 := by
  let side (y : (P n).neighborSet x) : Bool := decide (y.val < x)
  have hin : Function.Injective side := by
    intro y z he
    have hh : y.val < x ↔ z.val < x := decide_eq_decide.mp he
    have hy := pathGraph_adj.mp y.property
    have hz := pathGraph_adj.mp z.property
    simp only [Fin.lt_def] at hh
    exact Subtype.ext (Fin.ext (by omega))
  simpa only [card_neighborSet_eq_degree, Fintype.card_bool] using Fintype.card_le_of_injective side hin

-- 两片短叶，一条长度为 k+1 的臂。
lemma exceptional (k : ℕ) :
    Nat.card (P (k+4) →g P (k+4)) ≤ Nat.card (Y (k+2) →g Y (k+2)) := by
  let n := k+4
  have hp (x : Fin (k+4)) : 0 < (P (k+4)).degree x :=
    (pathGraph_preconnected (k+4)).minDegree_pos_of_nontrivial.trans_le ((P _).minDegree_le_degree x)
  apply (sourceForkLe (P (k+4)) hp (pathDegree _) (k+1)).trans
  apply forkCount
  intro f
  by_contra! h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  let B := Fin (k+3)
  let r : B := ⟨1,by omega⟩
  let b : B := ⟨2,by omega⟩
  have h0 : (Y (k+2)).Adj (some r) (some 0) := pathGraph_adj.mpr (Or.inr rfl)
  have h1 : (Y (k+2)).Adj (some r) none := pathGraph_adj.mpr (Or.inr rfl)
  have h2 : (Y (k+2)).Adj (some r) (some b) := pathGraph_adj.mpr (Or.inl rfl)
  have reach (v : Option B) : (Y (k+2)).Reachable (some r) v := by
    cases v with
    | none => exact h1.reachable
    | some i => exact ((pathGraph_preconnected _ r i).map (copyHom (k+2) false))
  have conn : (Y (k+2)).Preconnected := fun x y => (reach x).symm.trans (reach y)
  have sur := coversPath conn f hu hv
  have hin := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur, by simp⟩).1
  have ne01 : (f (some 0)).val ≠ (f none).val := fun he => Option.some_ne_none _ (hin (Fin.ext he))
  have ne12 : (f none).val ≠ (f (some b)).val := fun he => Option.some_ne_none b (hin (Fin.ext he)).symm
  have ne02 : (f (some 0)).val ≠ (f (some b)).val := by
    intro he
    have hh := Option.some.inj (hin (Fin.ext he))
    have := congrArg Fin.val hh
    change 0 = 2 at this
    contradiction
  have h0' := pathGraph_adj.mp (f.map_rel h0)
  have h1' := pathGraph_adj.mp (f.map_rel h1)
  have h2' := pathGraph_adj.mp (f.map_rel h2)
  omega

end ForkTarget

namespace ForkTarget
open scoped Classical

lemma waysUpperStep {W : Type*} [Fintype W] (G : SimpleGraph W) (hd : ∀ u, G.degree u ≤ 2)
    (k : ℕ) (x : W) : ways G (k+1) x ≤ 2*ways G k x := by
  induction k generalizing x with
  | zero =>
    rw [waysSucc, waysZero]
    simpa only [waysZero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_one,
      card_neighborSet_eq_degree] using hd x
  | succ k ih =>
    rw [waysSucc G (k+1), waysSucc G k, Finset.mul_sum]
    exact Finset.sum_le_sum (fun y _ => ih y)

lemma sourceGrow {k n : ℕ} :
    Nat.card (P (k+2) →g P n) ≤ 2 * Nat.card (P (k+1) →g P n) := by
  have sums (j : ℕ) : Nat.card (P (j+1) →g P n) = ∑ x, ways (P n) j x := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun f : P (j+1) →g P n => f 0)), Nat.card_sigma]
    rfl
  rw [sums (k+1), sums k, Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _ => waysUpperStep (P n) (pathDegree n) k x)

lemma targetGrow (k n : ℕ) :
    Nat.card (P (k+1) →g P (n+2)) ≤ Nat.card (P (k+1) →g P (n+1)) + 2^k := by
  let X := P (k+1) →g P (n+2)
  let dir (f : X) (i : Fin k) := decide (f i.castSucc < f i.succ)
  let L (f : X) := ∀ v, f v ≠ Fin.last (n+1)
  let encode (f : X) : (P (k+1) →g P (n+1)) ⊕ (Fin k → Bool) := if h : L f then Sum.inl (trim f h) else Sum.inr (dir f)
  have hin : Function.Injective encode := by
    intro f g he
    dsimp only [encode] at he
    split_ifs at he with hf hg hg
    · apply RelHom.ext
      intro x
      exact Fin.ext (congrArg (fun p : P (k+1) →g P (n+1) => (p x).val) (Sum.inl.inj he))
    · have hh := Sum.inr.inj he
      have offset (x : Fin (k+1)) : (f x).val + (g 0).val = (g x).val + (f 0).val := by
        induction x using Fin.induction with
        | zero => omega
        | succ i ih =>
          have hs : (f i.castSucc).val < (f i.succ).val ↔ (g i.castSucc).val < (g i.succ).val :=
            decide_eq_decide.mp (congrFun hh i)
          have had : (P (k+1)).Adj i.castSucc i.succ := pathGraph_adj.mpr (Or.inl rfl)
          have hf' := pathGraph_adj.mp (f.map_rel had)
          have hg' := pathGraph_adj.mp (g.map_rel had)
          omega
      obtain ⟨a,ha⟩ : ∃ a, f a = Fin.last (n+1) := by simpa [L] using hf
      obtain ⟨b,hb⟩ : ∃ b, g b = Fin.last (n+1) := by simpa [L] using hg
      have h1 := offset a
      have h2 := offset b
      rw [ha,Fin.val_last] at h1
      rw [hb,Fin.val_last] at h2
      apply RelHom.ext
      intro v
      exact Fin.ext (by have := offset v; have := (f b).isLt; have := (g a).isLt; omega)
  simpa [X, Nat.card_sum, Nat.card_fun] using Nat.card_le_card_of_injective encode hin

-- 先延长靶路控制新出现的游走，再延长源路控制每条游走的延拓数。
lemma growBound (k b d : ℕ) (hb : Nat.card (P (k+1) →g P (k+1)) ≤ b*2^k) :
    Nat.card (P (k+d+1) →g P (k+d+1)) ≤ (b+d)*2^(k+d) := by
  have tg (t : ℕ) : Nat.card (P (k+1) →g P (k+t+1)) ≤ (b+t)*2^k := by
    induction t with
    | zero => simpa using hb
    | succ t ih =>
      exact (targetGrow k (k+t)).trans (by nlinarith)
  have sg (t n : ℕ) : Nat.card (P (k+t+1) →g P n) ≤ 2^t * Nat.card (P (k+1) →g P n) := by
    induction t with
    | zero => simp
    | succ t ih =>
      exact (sourceGrow (k:=k+t) (n:=n)).trans (by rw [pow_succ]; nlinarith)
  calc
    _ ≤ _ := sg d (k+d+1)
    _ ≤ 2^d*((b+d)*2^k) := Nat.mul_le_mul_left _ (tg d)
    _ = _ := by rw [pow_add]; ring

-- 显式表的每一行只遍历一遍顶点，供固定小阶的核内算术验证。
def stepTable (n : ℕ) (v : Fin n → ℕ) (i : Fin n) :=
  ∑ j : Fin n, if i.val+1=j.val ∨ j.val+1=i.val then v j else 0

lemma waysTable (n k : ℕ) (x : Fin n) :
    ways (P n) (k+1) x = stepTable n (ways (P n) k) x := by
  rw [waysSucc]
  classical
  let q (y : Fin n) := y ∈ (P n).neighborSet x
  have eqs := Fintype.sum_subtype_add_sum_subtype (p:=q)
    (fun y => if q y then ways (P n) k y else 0)
  simp only [Subtype.property, if_true] at eqs
  have hbad : ∀ y : {y // ¬q y}, (if q y.val then ways (P n) k y.val else 0) = 0 :=
    fun y => if_neg y.property
  simp_rw [hbad] at eqs
  calc
    _ = ∑ y : {y // q y}, ways (P n) k y.val := Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
    _ = ∑ y, if q y then ways (P n) k y else 0 := by simpa only [Finset.sum_const_zero, add_zero] using eqs
    _ = _ := by
      unfold stepTable
      apply Finset.sum_congr rfl
      intro y _
      simp only [q, mem_neighborSet, pathGraph_adj]

lemma tableCertificate (n k : ℕ) (v : Fin (k+1) → Fin n → ℕ) (h0 : ∀ x, v 0 x = 1)
    (hs : ∀ i : Fin k, ∀ x, v i.succ x = stepTable n (v i.castSucc) x) :
    Nat.card (P (k+1) →g P n) = ∑ x, v (Fin.last k) x := by
  have h (i : Fin (k+1)) : ways (P n) i.val = v i := by
    induction i using Fin.induction with
    | zero => funext x; exact (waysZero _ _).trans (h0 x).symm
    | succ i ih =>
      funext x
      exact (waysTable n i.val x).trans ((congrArg (fun t => stepTable n t x) ih).trans (hs i x).symm)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun f : P (k+1) →g P n => f 0)), Nat.card_sigma]
  exact congrArg (fun t : Fin n → ℕ => ∑ x, t x) (h (Fin.last k))

end ForkTarget

namespace ForkTarget

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma path4 : Nat.card (P 4 →g P 4) = 16 := by
  let v : Fin 4 → Fin 4 → ℕ := ![![1,1,1,1],
    ![1,2,2,1],
    ![2,3,3,2],
    ![3,5,5,3]]
  have h := tableCertificate 4 3 v (by decide +revert) (by decide +revert)
  exact h.trans (by dsimp only [v]; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma path5 : Nat.card (P 5 →g P 5) = 42 := by
  let v : Fin 5 → Fin 5 → ℕ := ![![1,1,1,1,1],
    ![1,2,2,2,1],
    ![2,3,4,3,2],
    ![3,6,6,6,3],
    ![6,9,12,9,6]]
  have h := tableCertificate 5 4 v (by decide +revert) (by decide +revert)
  exact h.trans (by dsimp only [v]; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma path6 : Nat.card (P 6 →g P 6) = 104 := by
  let v : Fin 6 → Fin 6 → ℕ := ![![1,1,1,1,1,1],
    ![1,2,2,2,2,1],
    ![2,3,4,4,3,2],
    ![3,6,7,7,6,3],
    ![6,10,13,13,10,6],
    ![10,19,23,23,19,10]]
  have h := tableCertificate 6 5 v (by decide +revert) (by decide +revert)
  exact h.trans (by dsimp only [v]; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma path7 : Nat.card (P 7 →g P 7) = 252 := by
  let v : Fin 7 → Fin 7 → ℕ := ![![1,1,1,1,1,1,1],
    ![1,2,2,2,2,2,1],
    ![2,3,4,4,4,3,2],
    ![3,6,7,8,7,6,3],
    ![6,10,14,14,14,10,6],
    ![10,20,24,28,24,20,10],
    ![20,34,48,48,48,34,20]]
  have h := tableCertificate 7 6 v (by decide +revert) (by decide +revert)
  exact h.trans (by dsimp only [v]; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma path8 : Nat.card (P 8 →g P 8) = 592 := by
  let v : Fin 8 → Fin 8 → ℕ := ![![1,1,1,1,1,1,1,1],
    ![1,2,2,2,2,2,2,1],
    ![2,3,4,4,4,4,3,2],
    ![3,6,7,8,8,7,6,3],
    ![6,10,14,15,15,14,10,6],
    ![10,20,25,29,29,25,20,10],
    ![20,35,49,54,54,49,35,20],
    ![35,69,89,103,103,89,69,35]]
  have h := tableCertificate 8 7 v (by decide +revert) (by decide +revert)
  exact h.trans (by dsimp only [v]; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma path9 : Nat.card (P 9 →g P 9) = 1370 := by
  let v : Fin 9 → Fin 9 → ℕ := ![![1,1,1,1,1,1,1,1,1],
    ![1,2,2,2,2,2,2,2,1],
    ![2,3,4,4,4,4,4,3,2],
    ![3,6,7,8,8,8,7,6,3],
    ![6,10,14,15,16,15,14,10,6],
    ![10,20,25,30,30,30,25,20,10],
    ![20,35,50,55,60,55,50,35,20],
    ![35,70,90,110,110,110,90,70,35],
    ![70,125,180,200,220,200,180,125,70]]
  have h := tableCertificate 9 8 v (by decide +revert) (by decide +revert)
  exact h.trans (by dsimp only [v]; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma path10 : Nat.card (P 10 →g P 10) = 3112 := by
  let v : Fin 10 → Fin 10 → ℕ := ![![1,1,1,1,1,1,1,1,1,1],
    ![1,2,2,2,2,2,2,2,2,1],
    ![2,3,4,4,4,4,4,4,3,2],
    ![3,6,7,8,8,8,8,7,6,3],
    ![6,10,14,15,16,16,15,14,10,6],
    ![10,20,25,30,31,31,30,25,20,10],
    ![20,35,50,56,61,61,56,50,35,20],
    ![35,70,91,111,117,117,111,91,70,35],
    ![70,126,181,208,228,228,208,181,126,70],
    ![126,251,334,409,436,436,409,334,251,126]]
  have h := tableCertificate 10 9 v (by decide +revert) (by decide +revert)
  exact h.trans (by dsimp only [v]; decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
lemma path11 : Nat.card (P 11 →g P 11) = 6996 := by
  let v : Fin 11 → Fin 11 → ℕ := ![![1,1,1,1,1,1,1,1,1,1,1],
    ![1,2,2,2,2,2,2,2,2,2,1],
    ![2,3,4,4,4,4,4,4,4,3,2],
    ![3,6,7,8,8,8,8,8,7,6,3],
    ![6,10,14,15,16,16,16,15,14,10,6],
    ![10,20,25,30,31,32,31,30,25,20,10],
    ![20,35,50,56,62,62,62,56,50,35,20],
    ![35,70,91,112,118,124,118,112,91,70,35],
    ![70,126,182,209,236,236,236,209,182,126,70],
    ![126,252,335,418,445,472,445,418,335,252,126],
    ![252,461,670,780,890,890,890,780,670,461,252]]
  have h := tableCertificate 11 10 v (by decide +revert) (by decide +revert)
  exact h.trans (by dsimp only [v]; decide)

lemma boundNum (k b n : ℕ) (hc : k+1≤n) (hb : Nat.card (P (k+1) →g P (k+1)) ≤ b*2^k) :
    Nat.card (P n →g P n) ≤ (b+(n-(k+1)))*2^(n-1) := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hc
  have hn : n=k+s+1 := by omega
  have hm : n-1=k+s := by omega
  rw [hm, show n-(k+1)=s by omega, hn]
  exact growBound k b s hb

lemma pathMinusTwo (n : ℕ) (hn : 4≤n) : Nat.card (P n →g P n) ≤ (n-2)*2^(n-1) := by
  have h := boundNum 3 2 n hn (by rw [path4]; decide)
  simpa only [show 2+(n-(3+1))=n-2 by omega] using h

lemma pathMinusFour (n : ℕ) (hn : 11≤n) : Nat.card (P n →g P n) ≤ (n-4)*2^(n-1) := by
  have h := boundNum 10 7 n hn (by rw [path11]; decide)
  simpa only [show 7+(n-(10+1))=n-4 by omega] using h

end ForkTarget

open scoped Classical
open SimpleGraph
namespace Tripod

variable {L : Fin 3 → ℕ}
abbrev Seg (L : Fin 3 → ℕ) := Σ i, Fin (L i)

def par (p : Seg L) : Vert L :=
  if h : p.2.val = 0 then none else some ⟨p.1,⟨p.2.val-1,by omega⟩⟩

lemma par_depth (p : Seg L) : depth (par p)+1 = depth (some p) := by
  dsimp only [par]
  split_ifs <;> simp [depth] <;> omega

lemma par_adj (p : Seg L) : (graph L).Adj (par p) (some p) := by
  refine ⟨?_, Or.inl (par_depth p)⟩
  dsimp only [par]
  split_ifs <;> trivial

lemma par_eq (u : Vert L) (p : Seg L) (ha : (graph L).Adj u (some p))
    (hd : depth u+1=depth (some p)) : u=par p := by
  cases u with
  | none =>
    have hh : p.2.val=0 := by simp [depth] at hd; omega
    simp [par,hh]
  | some q =>
    obtain ⟨a,i⟩ := q
    obtain ⟨b,j⟩ := p
    obtain rfl : a=b := ha.1
    simp only [depth] at hd
    have hh : j.val≠0 := by omega
    simp only [par, dif_neg hh, Option.some.injEq]
    congr 1
    exact Fin.ext (by simp; omega)

lemma edgeArc (F : Vert L → Vert L → ℝ) :
    PositiveTrial.arcs (graph L) F =
      ∑ p : Seg L, (F (par p) (some p) + F (some p) (par p)) := by
  let Y := Σ u : Vert L, (graph L).neighborSet u
  let E (s : Seg L ⊕ Seg L) : Y :=
    s.elim (fun p => ⟨par p,⟨some p,par_adj p⟩⟩) (fun p => ⟨some p,⟨par p,(par_adj p).symm⟩⟩)
  have hin : Function.Injective E := by
    rintro (a|a) (b|b) he
    · exact congrArg Sum.inl (Option.some.inj (congrArg (fun z : Y => z.2.val) he))
    · have h1 : par a=some b := congrArg Sigma.fst he
      have h2 : some a=par b := congrArg (fun z : Y => z.2.val) he
      have h3 := par_depth a
      have h4 := par_depth b
      rw [h1,h2] at h3
      omega
    · have h1 : some a=par b := congrArg Sigma.fst he
      have h2 : par a=some b := congrArg (fun z : Y => z.2.val) he
      have h3 := par_depth a
      have h4 := par_depth b
      rw [h2,h1] at h3
      omega
    · exact congrArg Sum.inr (Option.some.inj (congrArg Sigma.fst he))
  have hsur : Function.Surjective E := by
    rintro ⟨u,⟨v,hv⟩⟩
    have get (u v : Vert L) (h : (graph L).Adj u v) (hd : depth u+1=depth v) :
        ∃ p : Seg L, u=par p ∧ v=some p := by
      cases v with
      | none => simp [depth] at hd
      | some p => exact ⟨p,par_eq u p h hd,rfl⟩
    rcases hv.2 with hd|hd
    · obtain ⟨p,rfl,rfl⟩ := get u v hv hd
      exact ⟨Sum.inl p,rfl⟩
    · obtain ⟨p,rfl,rfl⟩ := get v u hv.symm hd
      exact ⟨Sum.inr p,rfl⟩
  let eqv := Equiv.ofBijective E ⟨hin,hsur⟩
  have heq := eqv.sum_comp (fun z : Y => F z.1 z.2.val)
  rw [Fintype.sum_sum_type] at heq
  change (∑ p : Seg L, F (par p) (some p)) + (∑ p : Seg L, F (some p) (par p)) =
    ∑ z : Y, F z.1 z.2.val at heq
  rw [← Finset.sum_add_distrib] at heq
  rw [heq]
  exact (Fintype.sum_sigma (fun z : Y => F z.1 z.2.val)).symm

noncomputable def ramp (t j : ℕ) : ℝ := if j<t then ((j:ℝ)+1)/((t:ℝ)+1) else 1

noncomputable def potential (L t : Fin 3 → ℕ) : Vert L → ℝ
  | none => 1
  | some p => ramp (t p.1) (L p.1 - 1 - p.2.val)

lemma ramp_pos (t j : ℕ) : 0 < ramp t j := by unfold ramp; split_ifs <;> positivity

lemma potential_pos (t : Fin 3 → ℕ) (u : Vert L) : 0 < potential L t u := by
  cases u with
  | none => exact zero_lt_one
  | some p => exact ramp_pos _ _

lemma par_potential (t : Fin 3 → ℕ) (ht : ∀ i,t i ≤ L i) (p : Seg L) :
    potential L t (par p) = ramp (t p.1) (L p.1-1-p.2.val+1) := by
  dsimp only [par]
  split_ifs with h
  · change 1 = _
    apply (if_neg _).symm
    have := ht p.1
    have := p.2.isLt
    omega
  · change ramp _ (L p.1-1-(p.2.val-1)) = _
    congr 1
    have := p.2.isLt
    omega

lemma sumRamp (t : Fin 3 → ℕ) (ht : ∀ i,t i ≤ L i) (F : ℝ → ℝ → ℝ) (hF : F 1 1=0) :
    (∑ p : Seg L, F (potential L t (some p)) (potential L t (par p))) =
      ∑ i, ∑ j ∈ Finset.range (t i), F (ramp (t i) j) (ramp (t i) (j+1)) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [par_potential t ht]
  let f (j : ℕ) := F (ramp (t i) j) (ramp (t i) (j+1))
  change (∑ j : Fin (L i), f (L i-1-j.val)) = ∑ j ∈ Finset.range (t i), f j
  have perm := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (L i))) (fun j : Fin (L i) => f j.val)
  have val (j : Fin (L i)) : (Fin.revPerm j).val = L i-1-j.val := by
    change j.rev.val = _
    rw [Fin.val_rev]
    omega
  simp only [val] at perm
  calc
    _ = ∑ j : Fin (L i), f j.val := perm
    _ = ∑ j ∈ Finset.range (L i), f j := Fin.sum_univ_eq_sum_range f _
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (ht i)) _ |>.symm
      intro j hj hn
      have hh : t i ≤ j := by simpa using hn
      simp [f,ramp,show ¬j<t i by omega,show ¬j+1<t i by omega,hF]

noncomputable def edgeLoss (t : ℕ) := ∑ j ∈ Finset.range t, (1-ramp t j*ramp t (j+1))
noncomputable def squareLoss (t : ℕ) := ∑ j ∈ Finset.range t, (1-(ramp t j)^2)
noncomputable def scoreLoss (t : ℕ) := ∑ j ∈ Finset.range t,
  (1-ramp t j*ramp t (j+1)*(3-ramp t j-ramp t (j+1)))

-- 从各叶向中心逐步增权。长臂上的恒权段在三个亏损和中均为零。
lemma trialTripod (n b : ℕ) (hcard : Fintype.card (Vert L)=n+2) (hG : (graph L).IsTree)
    (t : Fin 3 → ℕ) (ht : ∀ i,t i ≤ L i) (henergy : 1 + (∑ i, edgeLoss (t i)) ≤ ∑ i, squareLoss (t i))
    (hscore : (b:ℝ) ≤ (n:ℝ)+1 - ∑ i, scoreLoss (t i)) :
    b*2^(n+1) ≤ Nat.card (graph L →g graph L) := by
  let x := potential L t
  have hcnt : Fintype.card (Seg L)=n+1 := by
    change Fintype.card (Option (Seg L))=n+2 at hcard
    rw [Fintype.card_option] at hcard
    omega
  have ones : (∑ _ : Seg L, (1:ℝ)) = (n:ℝ)+1 := by simp [hcnt]
  have edge := sumRamp t ht (fun x y => 1-x*y) (by norm_num)
  change (∑ p : Seg L, (1-x (some p)*x (par p))) = ∑ i, edgeLoss (t i) at edge
  rw [Finset.sum_sub_distrib,ones] at edge
  have sq := sumRamp t ht (fun x _ => 1-x^2) (by norm_num)
  change (∑ p : Seg L, (1-x (some p)^2)) = ∑ i, squareLoss (t i) at sq
  rw [Finset.sum_sub_distrib,ones] at sq
  have score := sumRamp t ht (fun x y => 1-x*y*(3-x-y)) (by norm_num)
  change (∑ p : Seg L, (1-x (some p)*x (par p)*(3-x (some p)-x (par p)))) = ∑ i, scoreLoss (t i) at score
  rw [Finset.sum_sub_distrib,ones] at score
  have z := PositiveTrial.twiceZ (graph L) x
  rw [edgeArc] at z
  have ez : (∑ p : Seg L, (x (par p)*x (some p)+x (some p)*x (par p))) =
      2*∑ p : Seg L, x (some p)*x (par p) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [ez] at z
  have sc := PositiveTrial.twiceScore (graph L) x
  rw [edgeArc] at sc
  have esc : (∑ p : Seg L, (x (par p)*x (some p)*(3-x (par p)-x (some p))+
      x (some p)*x (par p)*(3-x (some p)-x (par p)))) =
      2*(∑ p : Seg L, x (some p)*x (par p)*(3-x (some p)-x (par p))) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
  rw [esc] at sc
  apply PositiveTrial.trial_nat (graph L) n b hG hcard x (potential_pos t)
  · change (∑ u : Option (Seg L), (x u)^2) ≤ _
    rw [Fintype.sum_option]
    change 1^2 + _ ≤ _
    linarith
  · linarith

end Tripod

open SimpleGraph
namespace Tripod

abbrev DL (k : ℕ) : Fin 3 → ℕ := ![1,1,k+1]

def encodeD (k : ℕ) : Vert (DL k) → Option (Fin (k+2+1))
  | none => some ⟨1,by omega⟩
  | some ⟨0,_⟩ => none
  | some ⟨1,_⟩ => some 0
  | some ⟨2,j⟩ => some ⟨j.val+2,by have h := j.isLt; change _ < k+1 at h; omega⟩

def decodeD (k : ℕ) : Option (Fin (k+2+1)) → Vert (DL k)
  | none => some ⟨0,⟨0,by change 0<1; decide⟩⟩
  | some j => if j.val=0 then some ⟨1,⟨0,by change 0<1; decide⟩⟩ else if j.val=1 then none
      else some ⟨2,⟨j.val-2,by have := j.isLt; change _ < k+1; omega⟩⟩

def exceptionalIso (k : ℕ) : graph (DL k) ≃g ForkTarget.Y (k+2) where
  toFun := encodeD k
  invFun := decodeD k
  left_inv := by
    rintro (_|⟨i,j⟩)
    · rfl
    fin_cases i
    · obtain ⟨j,hj⟩ := j
      change j<1 at hj
      have h : j=0 := by omega
      subst j; rfl
    · obtain ⟨j,hj⟩ := j
      change j<1 at hj
      have h : j=0 := by omega
      subst j; rfl
    · simp [encodeD,decodeD]; rfl
  right_inv := by
    rintro (_|j)
    · rfl
    by_cases hz : j.val=0
    · have hj : j=0 := Fin.ext hz
      subst j; rfl
    by_cases ho : j.val=1
    · simp [decodeD,hz,ho,encodeD,Fin.ext_iff]
    · simp [decodeD,hz,ho,encodeD,Fin.ext_iff]; omega
  map_rel_iff' := by
    intro v w
    change (pathGraph (k+2+1)).Adj (ForkTarget.stem _ (encodeD k v)) (ForkTarget.stem _ (encodeD k w)) ↔ _
    rw [pathGraph_adj]
    rcases v with _|⟨i,a⟩ <;> rcases w with _|⟨j,b⟩
    · simp [encodeD,ForkTarget.stem,graph,agree,depth]
    · fin_cases j <;> have hb := b.isLt <;> simp [DL] at hb <;>
        simp [encodeD,ForkTarget.stem,graph,agree,depth] <;> omega
    · fin_cases i <;> have ha := a.isLt <;> simp [DL] at ha <;>
        simp [encodeD,ForkTarget.stem,graph,agree,depth] <;> omega
    · fin_cases i <;> fin_cases j <;> have ha := a.isLt <;> have hb := b.isLt <;>
        simp [DL] at ha hb <;> simp [encodeD,ForkTarget.stem,graph,agree,depth] <;> omega

end Tripod

open scoped Classical
open SimpleGraph
namespace Tripod

lemma vertexCount (L : Fin 3 → ℕ) :
    Fintype.card (Vert L) = L 0 + L 1 + L 2 + 1 := by
  change Fintype.card (Option (Σ i, Fin (L i))) = _
  simp [Fintype.card_sigma, Fin.sum_univ_three, Nat.add_assoc]

lemma smallThree {V : Type*} [Fintype V] (m : ℕ) (T : SimpleGraph V) (ht : T.IsTree)
    (hc : Fintype.card V=m+2) (hl : (PositiveTrial.leaves T).card=3) (hlo : 4≤ m) (hhi : m≤8) :
    Nat.card (pathGraph (m+2) →g pathGraph (m+2)) ≤ Nat.card (T →g T) := by
  have hh := PositiveTrial.leafTrial T m 3 ht hc hl
  interval_cases m <;> first
    | rw [ForkTarget.path6]; exact_mod_cast (show (104:ℝ) ≤ _ from le_trans (by norm_num) hh)
    | rw [ForkTarget.path7]; exact_mod_cast (show (252:ℝ) ≤ _ from le_trans (by norm_num) hh)
    | rw [ForkTarget.path8]; exact_mod_cast (show (592:ℝ) ≤ _ from le_trans (by norm_num) hh)
    | rw [ForkTarget.path9]; exact_mod_cast (show (1370:ℝ) ≤ _ from le_trans (by norm_num) hh)
    | rw [ForkTarget.path10]; exact_mod_cast (show (3112:ℝ) ≤ _ from le_trans (by norm_num) hh)

lemma large (L : Fin 3 → ℕ) (m : ℕ) (hc : Fintype.card (Vert L)=m+2) (ht : (graph L).IsTree)
    (hp : ∀ i,0<L i) (hm : Monotone L) (hn : 9≤ m) (hshort : ¬(L 0=1 ∧ L 1=1)) :
    Nat.card (pathGraph (m+2) →g pathGraph (m+2)) ≤ Nat.card (graph L →g graph L) := by
  have hsum := vertexCount L
  have h01 : L 0≤L 1 := hm (by decide : (0:Fin 3)≤1)
  have h12 : L 1≤L 2 := hm (by decide : (1:Fin 3)≤2)
  have hp0 := hp 0
  have hb := ForkTarget.pathMinusFour (m+2) (by omega)
  rw [show m+2-1=m+1 by omega, show m+2-4=m-2 by omega] at hb
  apply hb.trans
  have hr : ((m-2:ℕ):ℝ) = (m:ℝ)-2 := by rw [Nat.cast_sub (by omega : 2≤ m)]; norm_num
  by_cases h0 : 2≤L 0
  · apply trialTripod m (m-2) hc ht ![2,2,2]
    · intro i; fin_cases i <;> dsimp <;> omega
    · simp only [Fin.sum_univ_three, show (![2,2,2] : Fin 3 → ℕ) 2 = 2 from rfl]
      norm_num [edgeLoss,squareLoss,ramp,Finset.sum_range_succ]
    · rw [hr]
      simp only [Fin.sum_univ_three, show (![2,2,2] : Fin 3 → ℕ) 2 = 2 from rfl]
      norm_num [scoreLoss,ramp,Finset.sum_range_succ] <;> linarith
  by_cases h1 : 3≤L 1
  · apply trialTripod m (m-2) hc ht ![1,3,3]
    · intro i; fin_cases i <;> dsimp <;> omega
    · simp only [Fin.sum_univ_three, show (![1,3,3] : Fin 3 → ℕ) 2 = 3 from rfl]
      norm_num [edgeLoss,squareLoss,ramp,Finset.sum_range_succ]
    · rw [hr]
      simp only [Fin.sum_univ_three, show (![1,3,3] : Fin 3 → ℕ) 2 = 3 from rfl]
      norm_num [scoreLoss,ramp,Finset.sum_range_succ] <;> linarith
  · apply trialTripod m (m-2) hc ht ![1,2,5]
    · intro i; fin_cases i <;> dsimp <;> omega
    · simp only [Fin.sum_univ_three, show (![1,2,5] : Fin 3 → ℕ) 2 = 5 from rfl]
      norm_num [edgeLoss,squareLoss,ramp,Finset.sum_range_succ]
    · rw [hr]
      simp only [Fin.sum_univ_three, show (![1,2,5] : Fin 3 → ℕ) 2 = 5 from rfl]
      norm_num [scoreLoss,ramp,Finset.sum_range_succ] <;> linarith

-- 两条最短臂均长一时使用复制端点同构，其余按阶数选取比较界。
lemma oneFork (m : ℕ) (T : SimpleGraph (Fin (m+2))) (ht : T.IsTree) (r : Fin (m+2))
    (hr : T.degree r=3) (hd : ∀ v,v≠r → T.degree v≤2) (hl : (PositiveTrial.leaves T).card=3) :
    Nat.card (pathGraph (m+2) →g pathGraph (m+2)) ≤ Nat.card (T →g T) := by
  obtain ⟨L,hp,hm,⟨e⟩⟩ := classification ht hr hd
  have hc : Fintype.card (Vert L)=m+2 := (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin _)
  have vs := vertexCount L
  have h01 : L 0≤L 1 := hm (by decide : (0:Fin 3)≤1)
  have h12 : L 1≤L 2 := hm (by decide : (1:Fin 3)≤2)
  have hp0 := hp 0
  by_cases hD : L 0=1 ∧ L 1=1
  · obtain ⟨h0,h1⟩ := hD
    obtain ⟨k,hk⟩ : ∃ k, L 2=k+1 := Nat.exists_eq_succ_of_ne_zero (by have := hp 2; omega)
    have eqL : L=DL k := by funext i; fin_cases i <;> first | exact h0 | exact h1 | exact hk
    have count : m+2=k+4 := by omega
    rw [← Nat.card_congr (e.homCongr e), eqL, count]
    let f := exceptionalIso k
    rw [Nat.card_congr (f.homCongr f)]
    exact ForkTarget.exceptional k
  · by_cases hn : 9≤ m
    · rw [← Nat.card_congr (e.homCongr e)]
      exact large L m hc (e.isTree_iff.mpr ht) hp hm hn hD
    · exact smallThree m T ht (Fintype.card_fin _) hl (by omega) (by omega)

end Tripod

open scoped Classical
open SimpleGraph
namespace TreeExtremal

-- 在最大度数为三的非平凡树中，叶数比三度点数多二。
lemma leafForkCount (m : ℕ) (T : SimpleGraph (Fin (m+2))) (ht : T.IsTree)
    (hd : ∀ v,T.degree v≤3) :
    (PositiveTrial.leaves T).card = (Finset.univ.filter (fun v => T.degree v=3)).card+2 := by
  let I (k : ℕ) (v : Fin (m+2)) : ℕ := if T.degree v=k then 1 else 0
  have part (v : Fin (m+2)) : T.degree v + I 1 v = 2 + I 3 v := by
    have hp := ht.preconnected.minDegree_pos_of_nontrivial.trans_le (T.minDegree_le_degree v)
    have hv := hd v
    by_cases h : T.degree v=1 <;> by_cases j : T.degree v=3 <;> simp [I,h,j] <;> omega
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun v _ => part v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,I,Finset.sum_boole,Nat.cast_id] at hs
  have he := ht.card_edgeFinset
  have hh := T.sum_degrees_eq_twice_card_edges
  rw [Fintype.card_fin] at he
  unfold PositiveTrial.leaves
  omega

-- 按最大度数与三度点数分类。握手引理将最后两类化成三叶树与四叶树。
lemma lower (n : ℕ) (T : SimpleGraph (Fin n)) (ht : T.IsTree) :
    Nat.card (pathGraph n →g pathGraph n) ≤ Nat.card (T →g T) := by
  by_cases hd2 : ∀ v, T.degree v≤2
  · exact (PathCase.pathCase n T ht hd2).le
  obtain ⟨r,hr⟩ : ∃ r, 2<T.degree r := by simpa using hd2
  have hsize := T.degree_lt_card_verts r
  rw [Fintype.card_fin] at hsize
  obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩
  by_cases h4 : ∃ v, 4≤T.degree v
  · obtain ⟨v,hv⟩ := h4
    exact TreeLaw.lowerOfFour m T ht v hv
  have hd (v : Fin (m+2)) : T.degree v≤3 := by
    have : ¬4≤T.degree v := fun h => h4 ⟨v,h⟩
    omega
  let B := Finset.univ.filter (fun v => T.degree v=3)
  have mem (v : Fin (m+2)) : v∈B ↔ T.degree v=3 := by simp [B]
  by_cases hb : 3≤B.card
  · obtain ⟨A,hs,hc⟩ := Finset.exists_subset_card_eq hb
    exact TreeLaw.lowerOfThreeForks m T ht A hc (fun v hv => ((mem v).mp (hs hv)).ge)
  have hr3 : T.degree r=3 := by have := hd r; omega
  have hrB := (mem r).mpr hr3
  have hpos := Finset.card_pos.mpr (show B.Nonempty from ⟨r,hrB⟩)
  have hl := leafForkCount m T ht hd
  change (PositiveTrial.leaves T).card=B.card+2 at hl
  by_cases h1 : B.card=1
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h1
    have hra : r=a := by simpa [ha] using hrB
    apply Tripod.oneFork m T ht r hr3 _ (by omega)
    intro v hv
    have hn : T.degree v≠3 := by
      intro eq
      have hvB := (mem v).mpr eq
      have hvA : v=a := by simpa [ha] using hvB
      exact hv (hvA.trans hra.symm)
    have := hd v
    omega
  · have hfour : (PositiveTrial.leaves T).card=4 := by omega
    have p := ForkTarget.pathMinusTwo (m+2) (by omega)
    rw [show m+2-2=m by omega,show m+2-1=m+1 by omega] at p
    exact p.trans (PositiveTrial.fourLeaf T m ht (Fintype.card_fin _) hfour)

end TreeExtremal

theorem OMA.solution : type_of% @OMA.S_opg_extremal_problem_on_the_number_of_tree_endomorphism.main := by
  intro n T ht
  exact ⟨TreeExtremal.lower n T ht, TreeCount.upper n T ht⟩
