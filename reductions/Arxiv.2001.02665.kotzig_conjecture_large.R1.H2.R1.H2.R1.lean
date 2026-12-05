import OMAReductions.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H2_R1
import Mathlib

/-!
# Random forest embeddings and uniform completion of bare paths

Montgomery, Pokrovskiy and Sudakov, Theorem 2.5 and Lemma 2.7:
https://arxiv.org/html/2001.02665

Keep at least half of the supplied paths intact. Their interior vertices
retain both neighbours and certify a positive core density after single-pass
leaf pruning. The removed paths use precisely mk colours. The reservoir
laws allow dependence between the large vertex and colour pools. Within
each ground set the assignments to the large and small pools are independent
across elements, and the two small pools are independent of each other. A finite weighted
intersection gives an outcome supporting both the partial embedding and the
completion of its endpoints, even when those endpoints depend on the outcome.
-/

-- Credit: @Katsurado
namespace OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H2_R1_H2_R1
open Filter Finset SimpleGraph
open scoped Classical

/-- Partial rainbow forest embedding with the prescribed reservoir marginals. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let L := Nat.sqrt (2^Nat.sqrt (Nat.log 2 n))
    ∀ k : ℕ, k ≤ L → L < k+8340 →
    let B := n/(6400*k)
    let h := Nat.sqrt (Nat.sqrt (Nat.log 2 k))
    let m := min (B/2) (n/(k*2^h))
    let eta : ℝ := 1/2^(h^2)
    let mu : ℝ := 1/2^(h^3)
    let q : ℝ := (1-eta)*((m:ℝ)*k/n)
    let p : ℝ := 1/1000000
    let col (x y : Fin (2*n+1)) := min (x-y).val (y-x).val
    ∀ (T : SimpleGraph (Fin (n+1))) [DecidableRel T.Adj], T.IsTree →
    ∀ Q : Fin B → Fin (k+1) → Fin (n+1),
      (∀ a i b j, Q a i = Q b j → a=b ∧ i=j) →
      (∀ a (j : Fin k), T.Adj (Q a j.castSucc) (Q a j.succ)) →
      (∀ a (j : Fin (k+1)), 0 < j.val → j.val < k → T.degree (Q a j) = 2) →
    let core (x : Fin (n+1)) := ¬∃ (a : Fin B) (j : Fin (k+1)),
      a.val < m ∧ 0 < j.val ∧ j.val < k ∧ Q a j=x
    ∃ (N : ℕ) (w : Fin N → ℝ) (U V₀ : Fin N → Finset (Fin (2*n+1)))
        (C C₀ : Fin N → Finset ℕ),
        ((∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        (∀ i, Disjoint (U i) (V₀ i) ∧ Disjoint (C i) (C₀ i) ∧
           C i ⊆ Icc 1 n ∧ C₀ i ⊆ Icc 1 n) ∧
        (∀ A B, Disjoint A B →
          (∑ i, if A ⊆ U i ∧ B ⊆ V₀ i then w i else 0) = p^A.card*mu^B.card) ∧
        (∀ A B, A ∪ B ⊆ Icc 1 n → Disjoint A B →
          (∑ i, if A ⊆ C i ∧ B ⊆ C₀ i then w i else 0) = q^A.card*mu^B.card) ∧
        (∀ A B, B ⊆ Icc 1 n →
          (∑ i, if A ⊆ V₀ i ∧ B ⊆ C₀ i then w i else 0) = mu^(A.card+B.card))) ∧
        ∃ G : Finset (Fin N), 1/2 < ∑ i ∈ G, w i ∧ ∀ i ∈ G,
          ∃ (f : Fin (n+1) → Fin (2*n+1)) (D : Finset ℕ), D.card = m*k ∧
            D ⊆ Icc 1 n ∧ C i ∪ C₀ i ⊆ D ∧ Set.InjOn f {x | core x} ∧
            (∀ x, core x → f x ∉ U i ∪ V₀ i) ∧
            (∀ u v, core u → core v → T.Adj u v → col (f u) (f v) ∉ D) ∧
            ∀ u v w z, core u → core v → core w → core z →
              T.Adj u v → T.Adj w z → col (f u) (f v)=col (f w) (f z) → s(u,v)=s(w,z)

/-- Uniform completion for all requests under any law with the stated marginals. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let L := Nat.sqrt (2^Nat.sqrt (Nat.log 2 n))
    ∀ k : ℕ, k ≤ L → L < k+8340 → k%12=7 → 695 ∣ k →
    let B := n/(6400*k)
    let h := Nat.sqrt (Nat.sqrt (Nat.log 2 k))
    let m := min (B/2) (n/(k*2^h))
    let eta : ℝ := 1/2^(h^2)
    let mu : ℝ := 1/2^(h^3)
    let q : ℝ := (1-eta)*((m:ℝ)*k/n)
    let p : ℝ := 1/1000000
    let col (x y : Fin (2*n+1)) := min (x-y).val (y-x).val
    ∀ (N : ℕ) (w : Fin N → ℝ) (U V₀ : Fin N → Finset (Fin (2*n+1)))
        (C C₀ : Fin N → Finset ℕ),
      ((∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, Disjoint (U i) (V₀ i) ∧ Disjoint (C i) (C₀ i) ∧
         C i ⊆ Icc 1 n ∧ C₀ i ⊆ Icc 1 n) ∧
      (∀ A B, Disjoint A B →
        (∑ i, if A ⊆ U i ∧ B ⊆ V₀ i then w i else 0) = p^A.card*mu^B.card) ∧
      (∀ A B, A ∪ B ⊆ Icc 1 n → Disjoint A B →
        (∑ i, if A ⊆ C i ∧ B ⊆ C₀ i then w i else 0) = q^A.card*mu^B.card) ∧
      (∀ A B, B ⊆ Icc 1 n →
        (∑ i, if A ⊆ V₀ i ∧ B ⊆ C₀ i then w i else 0) = mu^(A.card+B.card))) →
      ∃ H : Finset (Fin N), 1/2 ≤ ∑ i ∈ H, w i ∧ ∀ i ∈ H,
        ∀ D : Finset ℕ, D.card=m*k → D ⊆ Icc 1 n → C i ∪ C₀ i ⊆ D →
        ∀ E : Fin m → Fin (k+1) → Fin (2*n+1),
          (∀ a j b l, (j=0 ∨ j=Fin.last k) → (l=0 ∨ l=Fin.last k) →
            E a j=E b l → a=b ∧ j=l) →
          (∀ a j, j=0 ∨ j=Fin.last k → E a j ∉ U i ∪ V₀ i) →
          ∃ Y : Fin m → Fin (k+1) → Fin (2*n+1),
            (∀ a j b l, Y a j=Y b l → a=b ∧ j=l) ∧
            (∀ a j, j=0 ∨ j=Fin.last k → Y a j=E a j) ∧
            (∀ a j, 0 < j.val → j.val < k → Y a j ∈ U i ∪ V₀ i) ∧
            (∀ a (j : Fin k), col (Y a j.castSucc) (Y a j.succ) ∈ D) ∧
            ∀ a (j : Fin k) b (l : Fin k), col (Y a j.castSucc) (Y a j.succ) =
              col (Y b l.castSucc) (Y b l.succ) → a=b ∧ j=l

theorem interior_neighbors {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    {m k : ℕ} (P : Fin m → Fin (k+1) → V)
    (inj : ∀ a i b j, P a i = P b j → a=b ∧ i=j)
    (ad : ∀ a (j : Fin k), T.Adj (P a j.castSucc) (P a j.succ))
    (bare : ∀ a (j : Fin (k+1)), 0 < j.val → j.val < k → T.degree (P a j) = 2)
    (a : Fin m) (j : Fin (k+1)) (hj : 0 < j.val) (jk : j.val < k)
    (v : V) (hv : T.Adj (P a j) v) :
    ∃ l : Fin k, s(P a j,v) = s(P a l.castSucc,P a l.succ) := by
  classical
  let u : Fin k := ⟨j.val-1,by omega⟩
  let w : Fin k := ⟨j.val,jk⟩
  have hu : u.succ = j := Fin.ext (by dsimp [u]; omega)
  have hw : w.castSucc = j := rfl
  have diff : P a u.castSucc ≠ P a w.succ := by
    intro e
    have h := congrArg Fin.val ((inj _ _ _ _ e).2)
    dsimp [u,w] at h
    omega
  have sub : ({P a u.castSucc, P a w.succ} : Finset V) ⊆ T.neighborFinset (P a j) := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact (T.mem_neighborFinset _ _).mpr (hu ▸ (ad a u).symm)
    · exact (T.mem_neighborFinset _ _).mpr (hw ▸ ad a w)
  have he : ({P a u.castSucc, P a w.succ} : Finset V) = T.neighborFinset (P a j) :=
    Finset.eq_of_subset_of_card_le sub (by
      rw [T.card_neighborFinset_eq_degree, bare a j hj jk, Finset.card_pair diff])
  have hm := (T.mem_neighborFinset _ _).mpr hv
  rw [← he] at hm
  rcases Finset.mem_insert.mp hm with h|h
  · subst v
    exact ⟨u,by rw [hu]; exact Sym2.eq_swap⟩
  · have eq := Finset.mem_singleton.mp h
    subst v
    exact ⟨w,by rw [hw]⟩

/- Every surviving interior from an unused path keeps both neighbours. -/
theorem retained_degree_two {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    {B k m : ℕ} (Q : Fin B → Fin (k+1) → V)
    (inj : ∀ a i b j, Q a i = Q b j → a=b ∧ i=j)
    (ad : ∀ a (j : Fin k), T.Adj (Q a j.castSucc) (Q a j.succ))
    (bare : ∀ a (j : Fin (k+1)), 0 < j.val → j.val < k → T.degree (Q a j) = 2)
    (a : Fin B) (unused : m ≤ a.val) (j : Fin (k+1)) (hj : 0 < j.val) (jk : j.val < k) :
    ∃ x y, x ≠ y ∧ T.Adj (Q a j) x ∧ T.Adj (Q a j) y ∧
      (∀ z, T.Adj (Q a j) z → z=x ∨ z=y) ∧
      ∀ b : Fin B, b.val < m → ∀ h, Q b h ≠ x ∧ Q b h ≠ y ∧ Q b h ≠ Q a j := by
  classical
  let u : Fin k := ⟨j.val-1,by omega⟩
  let w : Fin k := ⟨j.val,jk⟩
  have hu : u.succ = j := Fin.ext (by dsimp [u]; omega)
  have hw : w.castSucc = j := rfl
  have diff : Q a u.castSucc ≠ Q a w.succ := by
    intro eq
    have h := congrArg Fin.val ((inj _ _ _ _ eq).2)
    dsimp [u,w] at h
    omega
  have pair : ({Q a u.castSucc, Q a w.succ} : Finset V) = T.neighborFinset (Q a j) := by
    classical
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact (T.mem_neighborFinset _ _).mpr (hu ▸ (ad a u).symm)
      · exact (T.mem_neighborFinset _ _).mpr (hw ▸ ad a w)
    · rw [T.card_neighborFinset_eq_degree, bare a j hj jk, Finset.card_pair diff]
  refine ⟨_,_,diff,hu ▸ (ad a u).symm,hw ▸ ad a w,?_,?_⟩
  · intro z hz
    have h := (T.mem_neighborFinset _ _).mpr hz
    rw [← pair] at h
    simpa using h
  · intro b hb h
    have ne (i : Fin (k+1)) : Q b h ≠ Q a i := by
      intro eq
      have hh := congrArg Fin.val ((inj _ _ _ _ eq).1)
      omega
    exact ⟨ne _,ne _,ne _⟩

theorem common_outcome {N : ℕ} (w : Fin N → ℝ) (wn : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (G H : Finset (Fin N))
    (g : 1/2 < ∑ i ∈ G, w i) (h : 1/2 ≤ ∑ i ∈ H, w i) :
    ∃ i ∈ G, i ∈ H := by
  classical
  by_contra! none
  have dis : Disjoint G H := Finset.disjoint_left.mpr none
  have hu := Finset.sum_union dis (f := w)
  have le : (∑ i ∈ G ∪ H, w i) ≤ ∑ i, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => wn i)
  linarith

theorem join_paths {V W : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    {m k : ℕ} (P : Fin m → Fin (k+1) → V)
    (inj : ∀ a i b j, P a i = P b j → a=b ∧ i=j)
    (ad : ∀ a (j : Fin k), T.Adj (P a j.castSucc) (P a j.succ))
    (bare : ∀ a (j : Fin (k+1)), 0 < j.val → j.val < k → T.degree (P a j) = 2)
    (core : V → Prop) (hc : ∀ x, core x ↔ ¬∃ a j, 0 < j.val ∧ j.val < k ∧ P a j = x)
    (f : V → W) (free : Set W) (D : Finset ℕ) (c : W → W → ℕ)
    (sym : ∀ x y, c x y = c y x)
    (fi : Set.InjOn f {v | core v}) (avoid : ∀ x, core x → f x ∉ free)
    (old : ∀ u v, core u → core v → T.Adj u v → c (f u) (f v) ∉ D)
    (rf : ∀ u v w z, core u → core v → core w → core z →
      T.Adj u v → T.Adj w z → c (f u) (f v) = c (f w) (f z) → s(u,v)=s(w,z))
    (Y : Fin m → Fin (k+1) → W)
    (yi : ∀ a i b j, Y a i = Y b j → a=b ∧ i=j)
    (ends : ∀ a j, j=0 ∨ j=Fin.last k → Y a j=f (P a j))
    (inside : ∀ a j, 0 < j.val → j.val < k → Y a j ∈ free)
    (newcol : ∀ a (j : Fin k), c (Y a j.castSucc) (Y a j.succ) ∈ D)
    (rc : ∀ a (i : Fin k) b (j : Fin k),
      c (Y a i.castSucc) (Y a i.succ) = c (Y b j.castSucc) (Y b j.succ) → a=b ∧ i=j) :
    ∃ g : V ↪ W, ∀ u v w z, T.Adj u v → T.Adj w z →
      c (g u) (g v) = c (g w) (g z) → s(u,v)=s(w,z) := by
  classical
  let loc : Fin m × Fin (k+1) → V := fun e => P e.1 e.2
  let g (x : V) := if h : ∃ e, loc e = x then Y h.choose.1 h.choose.2 else f x
  have on (a j) : g (P a j) = Y a j := by
    have h : ∃ e, loc e = P a j := ⟨(a,j), rfl⟩
    simp only [g,dif_pos h]
    obtain ⟨h1,h2⟩ := inj _ _ _ _ h.choose_spec
    rw [h1,h2]
  have off (x) (hx : core x) : g x = f x := by
    by_cases h : ∃ e, loc e = x
    · obtain ⟨⟨a,j⟩,rfl⟩ := h
      have bound := j.isLt
      have nd : ¬ (0 < j.val ∧ j.val < k) := fun e => (hc _).mp hx ⟨a,j,e.1,e.2,rfl⟩
      exact (on a j).trans (ends a j (by
        rcases Nat.eq_zero_or_pos j.val with e|e
        · exact Or.inl (Fin.ext e)
        · exact Or.inr (Fin.ext (by change j.val=k; omega))))
    · simp only [g,dif_neg h]
  have inside' (x) (hx : ¬core x) : g x ∈ free := by
    rw [hc,not_not] at hx
    obtain ⟨a,j,h0,hk,rfl⟩ := hx
    rw [on]
    exact inside _ _ h0 hk
  have gi : Function.Injective g := by
    intro x y he
    by_cases hx : core x <;> by_cases hy : core y
    · exact fi hx hy ((off x hx).symm.trans (he.trans (off y hy)))
    · exact (avoid x hx (by rw [← off x hx,he]; exact inside' y hy)).elim
    · exact (avoid y hy (by rw [← off y hy,← he]; exact inside' x hx)).elim
    · rw [hc,not_not] at hx hy
      obtain ⟨a,i,_,_,rfl⟩ := hx
      obtain ⟨b,j,_,_,rfl⟩ := hy
      rw [on,on] at he
      obtain ⟨rfl,rfl⟩ := yi _ _ _ _ he
      rfl
  have cover (u v) (h : T.Adj u v) : (core u ∧ core v) ∨
      ∃ (a : Fin m) (j : Fin k), s(u,v)=s(P a j.castSucc,P a j.succ) := by
    by_cases hu : core u
    · by_cases hv : core v
      · exact Or.inl ⟨hu,hv⟩
      · rw [hc,not_not] at hv
        obtain ⟨a,j,h0,hk,rfl⟩ := hv
        obtain ⟨l,hl⟩ := interior_neighbors T P inj ad bare a j h0 hk u h.symm
        exact Or.inr ⟨a,l,Sym2.eq_swap.trans hl⟩
    · rw [hc,not_not] at hu
      obtain ⟨a,j,h0,hk,rfl⟩ := hu
      obtain ⟨l,hl⟩ := interior_neighbors T P inj ad bare a j h0 hk v h
      exact Or.inr ⟨a,l,hl⟩
  have neweq {u v a} {i : Fin k} (h : s(u,v)=s(P a i.castSucc,P a i.succ)) :
       c (g u) (g v)=c (Y a i.castSucc) (Y a i.succ) := by
    simp only [Sym2.eq,Sym2.rel_iff',Prod.swap_prod_mk,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [on]
    exact sym _ _
  refine ⟨⟨g,gi⟩,?_⟩
  intro u v w z uv wz eq
  change c (g u) (g v)=c (g w) (g z) at eq
  rcases cover _ _ uv with ⟨hu,hv⟩ | ⟨a,i,hi⟩ <;>
    rcases cover _ _ wz with ⟨hw,hz⟩ | ⟨b,j,hj⟩
  · rw [off _ hu,off _ hv,off _ hw,off _ hz] at eq
    exact rf _ _ _ _ hu hv hw hz uv wz eq
  · rw [off _ hu,off _ hv,neweq hj] at eq
    exact (old _ _ hu hv uv (by rw [eq]; exact newcol b j)).elim
  · rw [neweq hi,off _ hw,off _ hz] at eq
    exact (old _ _ hw hz wz (by rw [← eq]; exact newcol a i)).elim
  · obtain ⟨rfl,rfl⟩ := rc _ _ _ _ ((neweq hi).symm.trans (eq.trans (neweq hj)))
    exact hi.trans hj.symm

theorem main : H1 → H2 → OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H2_R1.H2 := by
  intro forest finish
  filter_upwards [forest,finish] with n hn₁ hn₂
  intro L T _ tree _ k hk cap close res div paths
  obtain ⟨Q,qi,qa,qb⟩ := paths
  let B := n/(6400*k)
  let h := Nat.sqrt (Nat.sqrt (Nat.log 2 k))
  let m := min (B/2) (n/(k*2^h))
  let eta : ℝ := 1/2^(h^2)
  let mu : ℝ := 1/2^(h^3)
  let q : ℝ := (1-eta)*((m:ℝ)*k/n)
  let p : ℝ := 1/1000000
  let col (x y : Fin (2*n+1)) := min (x-y).val (y-x).val
  let P (a : Fin m) (j : Fin (k+1)) := Q ⟨a.val,lt_of_lt_of_le a.isLt
    ((min_le_left ..).trans (Nat.div_le_self B 2))⟩ j
  let core (x : Fin (n+1)) := ¬∃ a j, 0 < j.val ∧ j.val < k ∧ P a j = x
  let kept (x : Fin (n+1)) := ¬∃ (a : Fin B) (j : Fin (k+1)),
    a.val < m ∧ 0 < j.val ∧ j.val < k ∧ Q a j=x
  have same (x) : kept x ↔ core x := by
    constructor
    · intro h ⟨a,j,hj,jk,eq⟩
      exact h ⟨_,j,a.isLt,hj,jk,eq⟩
    · intro h ⟨a,j,ha,hj,jk,eq⟩
      exact h ⟨⟨a.val,ha⟩,j,hj,jk,eq⟩
  obtain ⟨N,w,U,V₀,C,C₀,law,G,massG,near⟩ := hn₁ k cap close T tree Q qi qa qb
  obtain ⟨H,massH,far⟩ := hn₂ k cap close res div N w U V₀ C C₀ law
  obtain ⟨i,iG,iH⟩ := common_outcome w law.1 law.2.1 G H massG massH
  obtain ⟨f,D,sizeD,subD,keep,fi₀,av₀,old₀,rf₀⟩ := near i iG
  have fi : Set.InjOn f {x | core x} := fun _ hx _ hy he => fi₀ ((same _).mpr hx) ((same _).mpr hy) he
  have av := fun x (hx : core x) => av₀ x ((same _).mpr hx)
  have old := fun u v (hu : core u) (hv : core v) => old₀ u v ((same _).mpr hu) ((same _).mpr hv)
  have rf := fun u v w z (hu : core u) (hv : core v) (hw : core w) (hz : core z) =>
    rf₀ u v w z ((same _).mpr hu) ((same _).mpr hv) ((same _).mpr hw) ((same _).mpr hz)
  have pi : ∀ a j b l, P a j=P b l → a=b ∧ j=l := by
    intro a j b l eq
    obtain ⟨ha,hj⟩ := qi _ _ _ _ eq
    exact ⟨Fin.ext (congrArg (fun t : Fin B => t.val) ha),hj⟩
  have ends (a : Fin m) (j : Fin (k+1)) (hj : j=0 ∨ j=Fin.last k) : core (P a j) := by
    intro ⟨b,l,hl,hl',he⟩
    obtain ⟨rfl,rfl⟩ := pi _ _ _ _ he
    rcases hj with rfl|rfl
    · exact (Nat.not_lt_zero _ hl)
    · exact (Nat.lt_irrefl k hl')
  let E (a : Fin m) (j : Fin (k+1)) := f (P a j)
  have ei : ∀ a j b l, (j=0 ∨ j=Fin.last k) → (l=0 ∨ l=Fin.last k) →
      E a j=E b l → a=b ∧ j=l := by
    intro a j b l hj hl he
    exact pi _ _ _ _ (fi (ends _ _ hj) (ends _ _ hl) he)
  obtain ⟨Y,yi,ye,yv,yc,yr⟩ := far i iH D sizeD subD keep E ei
    (fun a j hj => av _ (ends _ _ hj))
  obtain ⟨g,rg⟩ := join_paths T P pi (fun a j => qa _ j) (fun a j => qb _ j)
    core (fun _ => Iff.rfl) f (↑(U i ∪ V₀ i) : Set _) D col
    (fun x y => min_comm ..) fi av old rf Y yi ye yv yc yr
  refine ⟨g,?_⟩
  intro x y u v xy uv he
  apply rg _ _ _ _ xy uv
  rcases he with he|he
  · have rev := congrArg Neg.neg he
    simp only [neg_sub] at rev
    dsimp [col]
    rw [he,rev]
  · have rev := congrArg Neg.neg he
    simp only [neg_sub] at rev
    dsimp [col]
    rw [he,rev,min_comm]

end OMA.R_Arxiv_2001_02665_kotzig_conjecture_large_R1_H2_R1_H2_R1
