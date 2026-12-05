import OMAStatements.S_oeis_a096597

/-!
# The outer diagonals of the plane-partition triangle A096597

Write m = n − k with k < n/2. An order ideal of n unit cubes that just
fits in an m-cube has a unique axis of length m. Two such axes would
already use 2m−1 > n cubes. The three choices give equal counts.

After choosing the vertical axis, delete its m cubes. The remainder
is a plane partition of k on the quadrant with its corner removed.
Conversely, every such remainder fits when the axis is restored.

For this last enumeration we formalize the one-cell specialization of
the modified jeu de taquin of Kadell used by Bruce E. Sagan. The hole starts at the missing
corner. An east move preserves weight and a south move removes one unit.
At the terminal hole in row d, the filled array is an ordinary plane
partition of k−d. The inverse starts at the first zero of row d. The
local inverse and strictly decreasing measures are proved in both
directions. Summing over d gives the claimed partial sum.

Source: https://oeis.org/A096597
Sagan, Combinatorial proofs of hook generating functions for skew plane
partitions, Theoretical Computer Science 117 (1993), 273–287, Theorem 2.1.
https://doi.org/10.1016/0304-3975(93)90319-O
-/

namespace Plane597

abbrev P3 := ℕ × ℕ × ℕ
def Ideal (S : Finset P3) : Prop := ∀ p ∈ S, ∀ q, q ≤ p → q ∈ S
def InCube (S : Finset P3) (m : ℕ) : Prop :=
  ∀ p ∈ S, p.1 < m ∧ p.2.1 < m ∧ p.2.2 < m

end Plane597

namespace Plane597

open OMA.S_oeis_a096597

private def q76 : (Σ _ : ℕ × ℕ, ℕ) ↪ P3 where
  toFun v := (v.1.1, v.1.2, v.2)
  inj' := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩ h
    change (a,b,c) = (d,e,f) at h
    obtain rfl : a = d := congrArg Prod.fst h
    obtain rfl : b = e := congrArg (fun v : P3 => v.2.1) h
    obtain rfl : c = f := congrArg (fun v : P3 => v.2.2) h
    rfl

def shape (n : ℕ) (π : ℕ × ℕ → ℕ) : Finset P3 :=
  (((Finset.range n) ×ˢ (Finset.range n)).sigma (fun b => Finset.range (π b))).map q76

theorem q37 {n i j z : ℕ} {π : ℕ × ℕ → ℕ} :
    (i,j,z) ∈ shape n π ↔ i < n ∧ j < n ∧ z < π (i,j) := by
  simp only [shape, Finset.mem_map, Finset.mem_sigma, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨u,v⟩,w⟩, ⟨⟨hu,hv⟩,hw⟩, eq⟩
    change (u,v,w) = (i,j,z) at eq
    cases eq
    exact ⟨hu,hv,hw⟩
  · rintro ⟨hi,hj,hz⟩
    exact ⟨⟨(i,j),z⟩, ⟨⟨hi,hj⟩,hz⟩, rfl⟩

theorem q19 {n i j z : ℕ} {π : ℕ × ℕ → ℕ} (h : IsPlanePartition n π) :
    (i,j,z) ∈ shape n π ↔ z < π (i,j) := by
  rw [q37]
  constructor
  · exact fun hl => hl.2.2
  · intro hz
    by_cases hi : n ≤ i
    · rw [h.1 i j (.inl hi)] at hz
      omega
    by_cases hj : n ≤ j
    · rw [h.1 i j (.inr hj)] at hz
      omega
    exact ⟨by omega, by omega, hz⟩

theorem q36 (n : ℕ) (π : ℕ × ℕ → ℕ) :
    (shape n π).card = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, π (i,j) := by
  simp only [shape, Finset.card_map, Finset.card_sigma, Finset.card_range, Finset.sum_product]

theorem q64 {n : ℕ} {π : ℕ × ℕ → ℕ} (h : IsPlanePartition n π) :
    (shape n π).card = n := (q36 n π).trans h.2.2

theorem q34 {n : ℕ} {π : ℕ × ℕ → ℕ} (h : IsPlanePartition n π) :
    Ideal (shape n π) := by
  rintro ⟨i,j,z⟩ hp ⟨a,b,c⟩ hle
  exact (q19 h).2 (lt_of_le_of_lt hle.2.2
    (lt_of_lt_of_le ((q19 h).1 hp) (h.2.1 a i b j hle.1 hle.2.1)))

private theorem q31 {S : Finset P3} {a : ℕ} (f : ℕ → P3)
    (hf : Function.Injective f) (hmem : ∀ i ≤ a, f i ∈ S) : a < S.card := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range (a+1)) (t := S) f
    (fun i hi => hmem i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hf.injOn
  simpa using h

theorem q23 {S : Finset P3} (h : Ideal S) {p : P3} (hp : p ∈ S) :
    p.1 < S.card ∧ p.2.1 < S.card ∧ p.2.2 < S.card := by
  obtain ⟨i,j,z⟩ := p
  refine ⟨q31 (fun a => (a,j,z)) (fun _ _ e => congrArg Prod.fst e)
    (fun _ ha => h _ hp _ ⟨ha,le_rfl,le_rfl⟩), ?_, ?_⟩
  · exact q31 (fun a => (i,a,z)) (fun _ _ e => congrArg (fun v : P3 => v.2.1) e)
      (fun _ ha => h _ hp _ ⟨le_rfl,ha,le_rfl⟩)
  · exact q31 (fun a => (i,j,a)) (fun _ _ e => congrArg (fun v : P3 => v.2.2) e)
      (fun _ ha => h _ hp _ ⟨le_rfl,le_rfl,ha⟩)

def height (S : Finset P3) (b : ℕ × ℕ) : ℕ :=
  S.sup (fun p => if (p.1,p.2.1) = b then p.2.2 + 1 else 0)

theorem q4 {S : Finset P3} (h : Ideal S) {i j z : ℕ} :
    (i,j,z) ∈ S ↔ z < height S (i,j) := by
  rw [height, Finset.lt_sup_iff]
  constructor
  · intro hp
    exact ⟨(i,j,z), hp, by simp⟩
  · rintro ⟨⟨a,b,c⟩, hp, hl⟩
    by_cases he : (a,b) = (i,j)
    · cases he
      simp only [if_true] at hl
      exact h (i,j,c) hp (i,j,z) ⟨le_rfl,le_rfl,by simpa using hl⟩
    · simp [he] at hl

theorem q20 {S : Finset P3} (h : Ideal S) : shape S.card (height S) = S := by
  ext p
  obtain ⟨i,j,z⟩ := p
  rw [q37]
  constructor
  · exact fun hm => (q4 h).2 hm.2.2
  · intro hm
    have ha := q23 h hm
    exact ⟨ha.1,ha.2.1,(q4 h).1 hm⟩

theorem q41 {n : ℕ} {π : ℕ × ℕ → ℕ} (h : IsPlanePartition n π) :
    height (shape n π) = π := by
  funext ⟨i,j⟩
  have w : ∀ z : ℕ, z < height (shape n π) (i,j) ↔ z < π (i,j) :=
    fun _ => (q4 (q34 h)).symm.trans (q19 h)
  have h1 := w (π (i,j))
  have h2 := w (height (shape n π) (i,j))
  omega

theorem q16 {S : Finset P3} (h : Ideal S) : IsPlanePartition S.card (height S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hb
    by_contra! hn
    have hm := (q4 h (z := 0)).2 (Nat.pos_of_ne_zero hn)
    obtain ⟨hi,hj,_⟩ := q23 h hm
    change i < S.card at hi
    change j < S.card at hj
    omega
  · intro a i b j ha hb
    by_contra! hn
    have hm := (q4 h).2 hn
    have hlow := h (i,j,height S (a,b)) hm (a,b,height S (a,b)) ⟨ha,hb,le_rfl⟩
    exact (Nat.lt_irrefl _ ((q4 h).1 hlow))
  · rw [← q36, q20 h]

def q89 (n : ℕ) : {π // IsPlanePartition n π} ≃ {S : Finset P3 // Ideal S ∧ S.card = n} where
  toFun p := ⟨shape n p.1, q34 p.2, q64 p.2⟩
  invFun S := ⟨height S.1, by simpa only [S.2.2] using q16 S.2.1⟩
  left_inv p := Subtype.ext (q41 p.2)
  right_inv S := Subtype.ext (by simpa [← S.2.2] using q20 S.2.1)

theorem q21 {n : ℕ} {π : ℕ × ℕ → ℕ} (h : IsPlanePartition n π) (m : ℕ) :
    FitsInBox m π ↔ InCube (shape n π) m := by
  constructor
  · rintro ⟨ht,hb⟩ ⟨i,j,z⟩ hmem
    have hz := (q19 h).1 hmem
    have hx : ¬ (m ≤ i ∨ m ≤ j) := by
      intro hl
      rw [hb i j hl] at hz
      omega
    exact ⟨by change i < m; omega, by change j < m; omega, lt_of_lt_of_le hz (ht i j)⟩
  · intro hc
    constructor
    · intro i j
      by_contra! hlt
      exact (Nat.lt_irrefl m) (hc (i,j,m) ((q19 h).2 hlt)).2.2
    · intro i j hb
      by_contra! hn
      obtain ⟨hi,hj,_⟩ := hc (i,j,0) ((q19 h).2 (Nat.pos_of_ne_zero hn))
      change i < m at hi
      change j < m at hj
      omega

end Plane597

namespace Plane597

open OMA.S_oeis_a096597

theorem q35 (n : ℕ) :
    numPlanePartitions n = Nat.card {S : Finset P3 // Ideal S ∧ S.card = n} :=
  Nat.card_congr (q89 n)

def q71 (n m : ℕ) :
    {π : ℕ × ℕ → ℕ // IsPlanePartition n π ∧ FitsInBox m π ∧ ¬ FitsInBox (m-1) π} ≃
    {S : Finset P3 // Ideal S ∧ S.card=n ∧ InCube S m ∧ ¬ InCube S (m-1)} where
  toFun π := ⟨shape n π.1, q34 π.2.1, q64 π.2.1,
    (q21 π.2.1 m).1 π.2.2.1, fun h => π.2.2.2 ((q21 π.2.1 (m-1)).2 h)⟩
  invFun s := ⟨height s.1, by
    rcases s with ⟨S,hi,hn,hm,hprev⟩
    subst n
    have hf (k : ℕ) : FitsInBox k (height S) ↔ InCube S k := by
      rw [q21 (q16 hi) k, q20 hi]
    exact ⟨q16 hi,(hf m).2 hm,fun w => hprev ((hf (m-1)).1 w)⟩⟩
  left_inv π := by
    rcases π with ⟨π,hi,hb,hm⟩
    apply Subtype.ext
    exact q41 hi
  right_inv s := by
    rcases s with ⟨S,hi,hn,hb,hm⟩
    subst n
    exact Subtype.ext (q20 hi)

theorem q93 (n m : ℕ) :
    T n m = Nat.card {S : Finset P3 // Ideal S ∧ S.card=n ∧ InCube S m ∧ ¬ InCube S (m-1)} :=
  Nat.card_congr (q71 n m)

end Plane597

namespace Plane597

private def ax (i : Fin 3) (t : ℕ) : P3 :=
  if i=0 then (t,0,0) else if i=1 then (0,t,0) else (0,0,t)

private theorem ax_inj (i : Fin 3) : Function.Injective (ax i) := by
  intro a b h
  fin_cases i <;> simpa [ax] using h

private theorem q66 (i : Fin 3) {u v : ℕ} (hu : u≤v) : ax i u ≤ ax i v := by
  fin_cases i <;> simp [ax,Prod.le_def,hu]

private theorem q94 {i j : Fin 3} (h : i≠j) (u v : ℕ) : ax i u ≠ ax j (v+1) := by
  fin_cases i <;> fin_cases j <;> simp_all [ax]

private theorem q69 {n m : ℕ} {S : Finset P3} (H : Ideal S) (hc : S.card=n)
    {i j : Fin 3} (ij : i≠j) (hi : ax i m ∈ S) (hj : ax j m ∈ S) : 2*m+1≤n := by
  let A := (Finset.range (m+1)).image (ax i)
  let B := (Finset.range m).image (fun k => ax j (k+1))
  have sep : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hq'
    exact q94 ij u v hv.symm
  have incl : A ∪ B ⊆ S := by
    intro q hq
    rcases Finset.mem_union.mp hq with a | b
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp a
      exact H _ hi _ (q66 i (by simpa using Finset.mem_range.mp hk))
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp b
      exact H _ hj _ (q66 j (Finset.mem_range.mp hk))
  have ca : A.card=m+1 := by simp [A,Finset.card_image_of_injective _ (ax_inj i)]
  have cb : B.card=m := by
    have inj : Function.Injective (fun k => ax j (k+1)) := (ax_inj j).comp Nat.succ_injective
    simp [B,Finset.card_image_of_injective _ inj]
  have bound := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint sep,ca,cb,hc] at bound
  omega

private theorem q77 {S : Finset P3} (H : Ideal S) (m : ℕ) :
    ¬InCube S m ↔ ax 0 m ∈ S ∨ ax 1 m ∈ S ∨ ax 2 m ∈ S := by
  constructor
  · intro h
    by_contra! h'
    apply h
    intro p hp
    obtain ⟨a,b,c⟩ := p
    change a < m ∧ b < m ∧ c < m
    constructor
    · by_contra! bad
      exact h'.1 (H _ hp _ (show ax 0 m ≤ (a,b,c) by simpa [ax,Prod.le_def] using bad))
    constructor
    · by_contra! bad
      exact h'.2.1 (H _ hp _ (show ax 1 m ≤ (a,b,c) by simpa [ax,Prod.le_def] using bad))
    · by_contra! bad
      exact h'.2.2 (H _ hp _ (show ax 2 m ≤ (a,b,c) by simpa [ax,Prod.le_def] using bad))
  · rintro (ha|ha|ha) hb
    · exact (lt_irrefl m) (hb _ ha).1
    · exact (lt_irrefl m) (hb _ ha).2.1
    · exact (lt_irrefl m) (hb _ ha).2.2

private def rot : P3 ≃ P3 where
  toFun p := (p.2.1,p.2.2,p.1)
  invFun p := (p.2.2,p.1,p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem q30 (S : Finset P3) (p : P3) :
    rot p ∈ rot.finsetCongr S ↔ p ∈ S := by simp

private theorem q96 (S : Finset P3) (n m : ℕ) :
    (Ideal (rot.finsetCongr S) ∧ (rot.finsetCongr S).card = n ∧ InCube (rot.finsetCongr S) m) ↔
    (Ideal S ∧ S.card=n ∧ InCube S m) := by
  have mono {a b : P3} : rot a ≤ rot b ↔ a ≤ b := by
    change (_ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _
    tauto
  have cub (a : P3) : ((rot a).1 < m ∧ (rot a).2.1 < m ∧ (rot a).2.2 < m) ↔
      (a.1 < m ∧ a.2.1 < m ∧ a.2.2 < m) := by
    dsimp [rot]
    tauto
  simp only [Equiv.finsetCongr_apply,Finset.card_map]
  constructor
  · rintro ⟨hi,hc,hu⟩
    refine ⟨?_,hc,?_⟩
    · intro p hp q hq
      exact (q30 S q).mp (hi _ ((q30 S p).mpr hp) _ (mono.mpr hq))
    · exact fun p hp => (cub p).mp (hu _ ((q30 S p).mpr hp))
  · rintro ⟨hi,hc,hu⟩
    refine ⟨?_,hc,?_⟩
    · intro p hp q hq
      obtain ⟨u,rfl⟩ := rot.surjective p
      obtain ⟨v,rfl⟩ := rot.surjective q
      exact (q30 S v).mpr (hi _ ((q30 S u).mp hp) _ (mono.mp hq))
    · intro p hp
      obtain ⟨u,rfl⟩ := rot.surjective p
      exact (cub u).mpr (hu _ ((q30 S u).mp hp))

private def q3 (n m : ℕ) (i : Fin 3) : Set (Finset P3) :=
  {S | Ideal S ∧ S.card=n ∧ InCube S m ∧ ax i (m-1) ∈ S}

private theorem q42 (n m : ℕ) {i j : Fin 3} (h : rot (ax i (m-1))=ax j (m-1)) :
    (q3 n m i).ncard=(q3 n m j).ncard := by
  have corr (S : Finset P3) : rot.finsetCongr S ∈ q3 n m j ↔ S ∈ q3 n m i := by
    change (Ideal _ ∧ _ ∧ InCube _ m ∧ _) ↔ Ideal _ ∧ _ ∧ InCube _ m ∧ _
    rw [←h,q30]
    have hc := q96 S n m
    tauto
  have im : rot.finsetCongr '' q3 n m i = q3 n m j := by
    ext S
    rcases rot.finsetCongr.surjective S with ⟨T,rfl⟩
    constructor
    · rintro ⟨U,hU,e⟩
      exact (corr T).mpr ((rot.finsetCongr.injective e) ▸ hU)
    · intro hc
      exact ⟨T,(corr T).mp hc,rfl⟩
  rw [←im, Set.ncard_image_of_injective _ rot.finsetCongr.injective]

private theorem q11 (n m : ℕ) (i : Fin 3) : (q3 n m i).Finite := by
  let box : Finset P3 := (Finset.range m) ×ˢ ((Finset.range m) ×ˢ (Finset.range m))
  apply box.powerset.finite_toSet.subset
  intro S h
  apply Finset.mem_powerset.mpr
  intro p hp
  simpa [box] using h.2.2.1 p hp

theorem q88 (n k : ℕ) (_hn : 1 ≤ n) (hk : k < n/2) :
    Set.ncard {S : Finset P3 | Ideal S ∧ S.card=n ∧ InCube S (n-k) ∧ ¬InCube S (n-k-1)} =
      3 * Set.ncard {S : Finset P3 | Ideal S ∧ S.card=n ∧ InCube S (n-k) ∧ (0,0,n-k-1) ∈ S} := by
  let m := n-k
  have sep {i j : Fin 3} (ij : i≠j) : Disjoint (q3 n m i) (q3 n m j) := by
    apply Set.disjoint_left.mpr
    intro S hi hj
    have bound := q69 hi.1 hi.2.1 ij hi.2.2.2 hj.2.2.2
    dsimp [m] at bound
    omega
  have part : {S : Finset P3 | Ideal S ∧ S.card=n ∧ InCube S m ∧ ¬InCube S (m-1)} =
      (q3 n m 0 ∪ q3 n m 1) ∪ q3 n m 2 := by
    ext S
    simp only [Set.mem_union,q3,Set.mem_ofPred_eq]
    by_cases hs : Ideal S
    · rw [q77 hs]; tauto
    · tauto
  have dis : Disjoint (q3 n m 0 ∪ q3 n m 1) (q3 n m 2) :=
    Set.disjoint_union_left.mpr ⟨sep (by decide),sep (by decide)⟩
  change _ = 3*(q3 n m 2).ncard
  rw [part,Set.ncard_union_eq dis
    ((q11 n m 0).union (q11 n m 1)) (q11 n m 2),
    Set.ncard_union_eq (sep (by decide)) (q11 n m 0) (q11 n m 1)]
  have h02 := q42 n m (i:=0) (j:=2) rfl
  have h10 := q42 n m (i:=1) (j:=0) rfl
  omega

theorem zface_iff {S : Finset P3} {n k : ℕ} (H : Ideal S) (hc : S.card=n)
    (hk : k<n/2) :
    (InCube S (n-k) ∧ (0,0,n-k-1) ∈ S) ↔
      (0,0,n-k-1) ∈ S ∧ (0,0,n-k) ∉ S := by
  constructor
  · rintro ⟨h,hz⟩
    exact ⟨hz,fun h' => (lt_irrefl _) (h _ h').2.2⟩
  · rintro ⟨hz,hn⟩
    refine ⟨?_,hz⟩
    by_contra outside
    have noOther (i : Fin 3) (hi : i≠2) (q : ax i (n-k) ∈ S) : False := by
      have smaller := H _ q _ (q66 i (show n-k-1≤n-k by omega))
      have count := q69 H hc hi smaller (show ax 2 (n-k-1) ∈ S from hz)
      omega
    rcases (q77 H _).mp outside with h|h|h
    · exact noOther 0 (by decide) h
    · exact noOther 1 (by decide) h
    · exact hn h

end Plane597

namespace Plane597
open Finset

def q8 (p : P3) : Prop := 0 < p.1 ∨ 0 < p.2.1

instance (p : P3) : Decidable (q8 p) := by unfold q8; infer_instance

/-- A finite 3D order ideal in the ambient poset with the vertical axis deleted. -/
def q7 (R : Finset P3) : Prop :=
  (∀ p ∈ R, q8 p) ∧ ∀ p ∈ R, ∀ q, q ≤ p → q8 q → q ∈ R

def ray (m : ℕ) : Finset P3 :=
  (range m).map ⟨fun z => (0,0,z),fun _ _ h => congrArg (fun p : P3 => p.2.2) h⟩

theorem q29 (p : P3) (m : ℕ) : p ∈ ray m ↔ p.1=0 ∧ p.2.1=0 ∧ p.2.2 < m := by
  rcases p with ⟨i,j,z⟩
  simp only [ray,mem_map,mem_range]
  change (∃ a, a < m ∧ ((0,0,a) : P3)=(i,j,z)) ↔ i=0 ∧ j=0 ∧ z < m
  constructor
  · rintro ⟨a,h,e⟩
    cases e
    exact ⟨rfl,rfl,h⟩
  · rintro ⟨rfl,rfl,h⟩
    exact ⟨z,h,rfl⟩

theorem q80 (m : ℕ) : (ray m).card=m := by simp [ray]

theorem q83 {R : Finset P3} (h : q7 R) {p : P3} (hp : p ∈ R) :
    p.1 ≤ R.card ∧ p.2.1 ≤ R.card ∧ p.2.2 < R.card := by
  rcases p with ⟨i,j,z⟩
  have along (a : ℕ) (f : ℕ → P3) (hf : ∀ b < a, f b ∈ R) (hi : Function.Injective f) :
      a ≤ R.card := by
    simpa using card_le_card_of_injOn (s:=range a) (t:=R) f
      (fun b hb => hf b (mem_range.mp hb)) hi.injOn
  refine ⟨along i (fun b => (b+1,j,z)) ?_ ?_, along j (fun b => (i,b+1,z)) ?_ ?_, ?_⟩
  · intro b hb
    exact h.2 _ hp _ ⟨by omega,le_rfl⟩ (Or.inl (by dsimp; omega))
  · intro a b e
    have := congrArg Prod.fst e
    simpa using this
  · intro b hb
    exact h.2 _ hp _ ⟨le_rfl,by exact ⟨show b+1 ≤ j by omega,le_rfl⟩⟩ (Or.inr (by dsimp; omega))
  · intro a b e
    have := congrArg (fun p : P3 => p.2.1) e
    simpa using this
  · exact along (z+1) (fun b => (i,j,b)) (fun b hb => h.2 _ hp _ ⟨le_rfl,le_rfl,show b ≤ z by omega⟩
      (h.1 (i,j,z) hp)) (fun _ _ e => congrArg (fun p : P3 => p.2.2) e)

def q24 (S : Finset P3) : Finset P3 := S.filter q8

theorem q74 {S : Finset P3} (h : Ideal S) : q7 (q24 S) := by
  exact ⟨fun _ hp => (mem_filter.mp hp).2,fun _ hp q hq ho =>
    mem_filter.mpr ⟨h _ (mem_filter.mp hp).1 q hq,ho⟩⟩

theorem q44 {R : Finset P3} (h : ∀ p ∈ R, q8 p) (m : ℕ) : Disjoint R (ray m) := by
  apply Finset.disjoint_left.mpr
  intro p hp hr
  have ha := h p hp
  obtain ⟨i,j,_⟩ := (q29 p m).mp hr
  unfold q8 at ha
  omega

theorem q49 {S : Finset P3} {m : ℕ} (h : Ideal S) (box : InCube S m)
    (top : (0,0,m-1) ∈ S) : q24 S ∪ ray m = S := by
  ext p
  simp only [q24,mem_union,mem_filter,q29]
  constructor
  · rintro (⟨hs,_⟩ | ⟨i,j,z⟩)
    · exact hs
    · exact h _ top p ⟨i.le,j.le,show p.2.2 ≤ m-1 by omega⟩
  · intro hp
    by_cases ho : q8 p
    · exact Or.inl ⟨hp,ho⟩
    · have bz := (box p hp).2.2
      simp only [q8,not_or,not_lt,Nat.le_zero] at ho
      exact Or.inr ⟨ho.1,ho.2,bz⟩

theorem q95 {R : Finset P3} {m : ℕ} (h : q7 R) (hm : R.card < m) :
    Ideal (R ∪ ray m) ∧ InCube (R ∪ ray m) m ∧ (0,0,m-1) ∈ R ∪ ray m := by
  have cover : InCube (R ∪ ray m) m := by
    intro p hp
    rcases mem_union.mp hp with hr|hr
    · obtain ⟨a,b,c⟩ := q83 h hr
      exact ⟨by omega,by omega,by omega⟩
    · obtain ⟨a,b,c⟩ := (q29 p m).mp hr
      exact ⟨by omega,by omega,c⟩
  refine ⟨?_,cover,mem_union_right _ ((q29 _ _).mpr ⟨rfl,rfl,by dsimp; omega⟩)⟩
  intro p hp q hq
  by_cases ho : q8 q
  · have ep : p ∈ R := by
      rcases mem_union.mp hp with hr|hr
      · exact hr
      · obtain ⟨i,j,_⟩ := (q29 p m).mp hr
        have le₁ := hq.1
        have le₂ := hq.2.1
        unfold q8 at ho
        omega
    exact mem_union_left _ (h.2 _ ep _ hq ho)
  · have hb := (cover p hp).2.2
    have hz := hq.2.2
    simp only [q8,not_or,not_lt,Nat.le_zero] at ho
    exact mem_union_right _ ((q29 _ _).mpr ⟨ho.1,ho.2,by omega⟩)

theorem q90 {R : Finset P3} (h : q7 R) (m : ℕ) :
    q24 (R ∪ ray m) = R := by
  ext p
  simp only [q24,mem_filter,mem_union,q29]
  constructor
  · rintro ⟨hp,ho⟩
    rcases hp with hp | ⟨i,j,_⟩
    · exact hp
    · unfold q8 at ho
      omega
  · exact fun hp => ⟨Or.inl hp,h.1 _ hp⟩

def q75 (n k : ℕ) (hk : k < n/2) :
    {S : Finset P3 // Ideal S ∧ S.card=n ∧ InCube S (n-k) ∧ (0,0,n-k-1) ∈ S} ≃
    {R : Finset P3 // q7 R ∧ R.card=k} where
  toFun S := ⟨q24 S.val,by
    obtain ⟨h,sz,bx,tp⟩ := S.property
    have hi := q74 h
    have eq := congrArg Finset.card (q49 h bx tp)
    rw [card_union_of_disjoint (q44 hi.1 _),q80,sz] at eq
    exact ⟨hi,by omega⟩⟩
  invFun R := ⟨R.val ∪ ray (n-k),by
    obtain ⟨h,bx,tp⟩ := q95 R.property.1 (m:=n-k) (by have := R.property.2; omega)
    exact ⟨h,by rw [card_union_of_disjoint (q44 R.property.1.1 _),q80,R.property.2]; omega,bx,tp⟩⟩
  left_inv S := Subtype.ext (q49 S.property.1 S.property.2.2.1 S.property.2.2.2)
  right_inv R := Subtype.ext (q90 R.property.1 _)

end Plane597

namespace Plane597

abbrev Table := (ℕ × ℕ) →₀ ℕ

def weight (f : Table) : ℕ := f.sum (fun _ v => v)

def q13 (f : Table) : ℕ := f.sum (fun p v => (p.1+p.2+1)*v)

structure q0 where
  row : ℕ
  col : ℕ
  tab : Table

structure Valid (s : q0) : Prop where
  zero : s.tab (s.row,s.col) = 0
  hor : ∀ r c, (r,c) ≠ (s.row,s.col) → (r,c+1) ≠ (s.row,s.col) →
    s.tab (r,c+1) ≤ s.tab (r,c)
  ver : ∀ r c, (r,c) ≠ (s.row,s.col) → (r+1,c) ≠ (s.row,s.col) →
    s.tab (r+1,c) ≤ s.tab (r,c)
  hgap : ∀ c, s.col=c+1 → s.tab (s.row,s.col+1) ≤ s.tab (s.row,c)
  vgap : ∀ r, s.row=r+1 → s.tab (s.row+1,s.col) ≤ s.tab (r,s.col)+1
  west : ∀ c, s.col=c+1 → 0 < s.tab (s.row,c)

def q12 (s : q0) : Prop :=
  s.tab (s.row,s.col+1) = 0 ∧ s.tab (s.row+1,s.col) = 0

inductive Slide : q0 → q0 → Prop
  | east (i j a : ℕ) (b : Table) (h₀ : b (i,j)=0) (h₁ : b (i,j+1)=0)
      (ha : 0<a) (he : b (i+1,j) ≤ a) :
      Slide ⟨i,j,b + Finsupp.single (i,j+1) a⟩
        ⟨i,j+1,b + Finsupp.single (i,j) a⟩
  | south (i j a : ℕ) (b : Table) (h₀ : b (i,j)=0) (h₁ : b (i+1,j)=0)
      (he : b (i,j+1) ≤ a) :
      Slide ⟨i,j,b + Finsupp.single (i+1,j) (a+1)⟩
        ⟨i+1,j,b + Finsupp.single (i,j) a⟩

end Plane597

namespace Plane597

def q10 (A : Table) : Prop :=
  (∀ i j : ℕ, A (i+1,j) ≤ A (i,j)) ∧ ∀ i j : ℕ, A (i,j+1) ≤ A (i,j)

def Punct (A : Table) : Prop :=
  A (0,0)=0 ∧ (∀ i j : ℕ, (i,j)≠(0,0) → A (i+1,j) ≤ A (i,j)) ∧
    ∀ i j : ℕ, (i,j)≠(0,0) → A (i,j+1) ≤ A (i,j)

end Plane597

namespace Plane597
open OMA.S_oeis_a096597

private theorem q51 (n : ℕ) :
    Finite {S : Finset P3 // Ideal S ∧ S.card=n} := by
  let B := Finset.range n ×ˢ (Finset.range n ×ˢ Finset.range n)
  have hf : {S : Finset P3 | Ideal S ∧ S.card=n}.Finite := by
    apply B.powerset.finite_toSet.subset
    intro S h
    apply Finset.mem_powerset.mpr
    intro p hp
    have b := q23 h.1 hp
    simpa [B,h.2] using b
  exact hf.to_subtype

theorem q65
    (ordinary : ∀ j : ℕ, {S : Finset P3 // Ideal S ∧ S.card=j} ≃
      {A : Table // q10 A ∧ weight A=j})
    (punct : ∀ k : ℕ, {R : Finset P3 // q7 R ∧ R.card=k} ≃
      {A : Table // Punct A ∧ weight A=k})
    (slides : ∀ k : ℕ, {A : Table // Punct A ∧ weight A=k} ≃
      (Σ j : Fin (k+1), {A : Table // q10 A ∧ weight A=j.val})) :
    type_of% @OMA.S_oeis_a096597.main := by
  intro n hn k hk
  let (j : Fin (k+1)) : Finite {A : Table // q10 A ∧ weight A=j.val} :=
    @Finite.of_equiv _ _ (q51 j.val) (ordinary j.val)
  have ca (j : ℕ) : Nat.card {A : Table // q10 A ∧ weight A=j} = numPlanePartitions j :=
    (Nat.card_congr (ordinary j)).symm.trans (q35 j).symm
  have base := (q93 n (n-k)).trans (q88 n k hn hk)
  rw [base]
  apply congrArg (3 * ·)
  calc
    _ = Nat.card (Σ j : Fin (k+1), {A : Table // q10 A ∧ weight A=j.val}) :=
      Nat.card_congr (((q75 n k hk).trans (punct k)).trans (slides k))
    _ = ∑ j : Fin (k+1), Nat.card {A : Table // q10 A ∧ weight A=j.val} := Nat.card_sigma
    _ = ∑ j : Fin (k+1), numPlanePartitions j := Finset.sum_congr rfl (fun j _ => ca j)
    _ = _ := Fin.sum_univ_eq_sum_range numPlanePartitions (k+1)

end Plane597

namespace Plane597

open Finset

private def q84 : (Σ _ : ℕ × ℕ, ℕ) ↪ P3 where
  toFun v := (v.1.1, v.1.2, v.2)
  inj' := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,f⟩ h
    change (a,b,c) = (d,e,f) at h
    cases h
    rfl

def q2 (A : Table) : Finset P3 :=
  (A.support.sigma (fun b => range (A b))).map q84

theorem mem_tableShape {A : Table} {i j z : ℕ} :
    (i,j,z) ∈ q2 A ↔ z < A (i,j) := by
  simp only [q2, mem_map, mem_sigma, mem_range]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,⟨_,hl⟩,he⟩
    change (a,b,c) = (i,j,z) at he
    cases he
    exact hl
  · intro hz
    have hi : (i,j) ∈ A.support := Finsupp.mem_support_iff.mpr (Nat.ne_of_gt ((Nat.zero_le z).trans_lt hz))
    exact ⟨⟨(i,j),z⟩,⟨hi,hz⟩,rfl⟩

theorem q14 (A : Table) : (q2 A).card = weight A := by
  simp only [q2, card_map, card_sigma, card_range,weight,Finsupp.sum]

noncomputable def q1 (S : Finset P3) : Table :=
  Finsupp.onFinset (S.image fun p => (p.1,p.2.1)) (height S) (by
    intro x h
    have hpos := Nat.pos_of_ne_zero h
    rw [height,Finset.lt_sup_iff] at hpos
    obtain ⟨p,hp,hv⟩ := hpos
    by_cases he : (p.1,p.2.1) = x
    · exact mem_image.mpr ⟨p,hp,he⟩
    · simp [he] at hv)

theorem q63 (S : Finset P3) (i j : ℕ) : q1 S (i,j) = height S (i,j) := rfl

private theorem q5 {S : Finset P3}
    (h : ∀ i j z c : ℕ, (i,j,z) ∈ S → c ≤ z → (i,j,c) ∈ S) (i j z : ℕ) :
    (i,j,z) ∈ S ↔ z < q1 S (i,j) := by
  rw [q63,height,Finset.lt_sup_iff]
  constructor
  · intro hp
    exact ⟨(i,j,z),hp,by simp⟩
  · rintro ⟨⟨a,b,c⟩,hp,hl⟩
    by_cases he : (a,b) = (i,j)
    · cases he
      exact h i j c z hp (by simpa using hl)
    · simp [he] at hl

private theorem q33 {S : Finset P3} (h : Ideal S) :
    ∀ i j z c : ℕ, (i,j,z) ∈ S → c ≤ z → (i,j,c) ∈ S :=
  fun _ _ _ _ hp hc => h _ hp _ ⟨le_rfl,le_rfl,hc⟩

private theorem q22 {S : Finset P3} (h : q7 S) :
    ∀ i j z c : ℕ, (i,j,z) ∈ S → c ≤ z → (i,j,c) ∈ S :=
  fun i j z _ hp hc => h.2 _ hp _ ⟨le_rfl,le_rfl,hc⟩ (h.1 (i,j,z) hp)

theorem q6 {S : Finset P3}
    (h : ∀ i j z c : ℕ, (i,j,z) ∈ S → c ≤ z → (i,j,c) ∈ S) :
    q2 (q1 S) = S := by
  ext ⟨i,j,z⟩
  exact mem_tableShape.trans (q5 h i j z).symm

theorem q17 (A : Table) : q1 (q2 A) = A := by
  apply Finsupp.ext
  rintro ⟨i,j⟩
  have h (z : ℕ) : z < q1 (q2 A) (i,j) ↔ z < A (i,j) :=
    (q5 (S := q2 A) (fun _ _ _ _ hp hc =>
      mem_tableShape.mpr (hc.trans_lt (mem_tableShape.mp hp))) i j z).symm.trans mem_tableShape
  have := h (q1 (q2 A) (i,j))
  have := h (A (i,j))
  omega

private theorem q91 {A : Table}
    (hver : ∀ i j : ℕ, (i,j) ≠ (0,0) → A (i+1,j) ≤ A (i,j))
    (hhor : ∀ i j : ℕ, (i,j) ≠ (0,0) → A (i,j+1) ≤ A (i,j))
    {i j u v : ℕ} (h₀ : (i,j) ≠ (0,0)) (hi : i ≤ u) (hj : j ≤ v) :
    A (u,v) ≤ A (i,j) := by
  have nz {a b : ℕ} (ha : i ≤ a) (hb : j ≤ b) : (a,b) ≠ (0,0) := by
    intro he
    cases he
    apply h₀
    simp only [Prod.mk.injEq]
    omega
  have hleft : A (u,j) ≤ A (i,j) := by
    induction u,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ u hu ih => exact (hver u j (nz hu le_rfl)).trans ih
  have htop : A (u,v) ≤ A (u,j) := by
    induction v,hj using Nat.le_induction with
    | base => exact le_rfl
    | succ v hv ih => exact (hhor u v (nz hi hv)).trans ih
  exact htop.trans hleft

theorem q46 {A : Table} (h : q10 A) : Ideal (q2 A) := by
  rintro ⟨u,v,z⟩ hp ⟨i,j,c⟩ ⟨hi,hj,hc⟩
  have ver : Antitone (fun w : ℕ => A (w,j)) := antitone_nat_of_succ_le (fun w => h.1 w j)
  have hor : Antitone (fun w : ℕ => A (u,w)) := antitone_nat_of_succ_le (fun w => h.2 u w)
  exact mem_tableShape.mpr <| hc.trans_lt <| (mem_tableShape.mp hp).trans_le ((hor hj).trans (ver hi))

theorem q56 {A : Table} (h : Punct A) : q7 (q2 A) := by
  constructor
  · rintro ⟨i,j,z⟩ hp
    have hz := mem_tableShape.mp hp
    by_contra! hn
    simp only [q8,not_or,not_lt,Nat.le_zero] at hn
    rcases hn with ⟨rfl,rfl⟩
    rw [h.1] at hz
    omega
  · rintro ⟨u,v,z⟩ hp ⟨i,j,c⟩ ⟨hi,hj,hc⟩ ho
    have nz : (i,j) ≠ (0,0) := by
      intro he
      cases he
      simp [q8] at ho
    exact mem_tableShape.mpr <| hc.trans_lt <| (mem_tableShape.mp hp).trans_le
      (q91 h.2.1 h.2.2 nz hi hj)

theorem q43 {S : Finset P3} (h : Ideal S) : q10 (q1 S) := by
  have mono (i j u v : ℕ) (hi : i ≤ u) (hj : j ≤ v) : q1 S (u,v) ≤ q1 S (i,j) := by
    by_contra! hh
    have hp := (q5 (q33 h) u v _).2 hh
    have h' := h _ hp (i,j,q1 S (i,j)) ⟨hi,hj,le_rfl⟩
    exact (Nat.lt_irrefl _) ((q5 (q33 h) i j _).1 h')
  exact ⟨fun i j => mono i j (i+1) j (by omega) le_rfl,
    fun i j => mono i j i (j+1) le_rfl (by omega)⟩

theorem q53 {S : Finset P3} (h : q7 S) : Punct (q1 S) := by
  have mono (i j u v : ℕ) (ho : (i,j) ≠ (0,0)) (hi : i ≤ u) (hj : j ≤ v) :
      q1 S (u,v) ≤ q1 S (i,j) := by
    by_contra! hh
    have hp := (q5 (q22 h) u v _).2 hh
    have hoff : q8 (i,j,q1 S (i,j)) := by
      by_cases hi0 : i=0
      · have hj0 : j ≠ 0 := fun hj0 => ho (by simp [hi0,hj0])
        exact Or.inr (Nat.pos_of_ne_zero hj0)
      · exact Or.inl (Nat.pos_of_ne_zero hi0)
    have h' := h.2 _ hp (i,j,q1 S (i,j)) ⟨hi,hj,le_rfl⟩ hoff
    exact (Nat.lt_irrefl _) ((q5 (q22 h) i j _).1 h')
  refine ⟨?_,fun i j ho => mono i j (i+1) j ho (by omega) le_rfl,
    fun i j ho => mono i j i (j+1) ho le_rfl (by omega)⟩
  by_contra! hp
  have hn := h.1 (0,0,0) ((q5 (q22 h) 0 0 0).2 (Nat.pos_of_ne_zero hp))
  simp [q8] at hn

noncomputable def q55 (n : ℕ) :
    {S : Finset P3 // Ideal S ∧ S.card=n} ≃ {A : Table // q10 A ∧ weight A=n} where
  toFun s := ⟨q1 s.1,q43 s.2.1,by
    rw [← q14,q6 (q33 s.2.1),s.2.2]⟩
  invFun a := ⟨q2 a.1,q46 a.2.1,(q14 a.1).trans a.2.2⟩
  left_inv s := Subtype.ext (q6 (q33 s.2.1))
  right_inv a := Subtype.ext (q17 a.1)

noncomputable def q68 (k : ℕ) :
    {S : Finset P3 // q7 S ∧ S.card=k} ≃ {A : Table // Punct A ∧ weight A=k} where
  toFun s := ⟨q1 s.1,q53 s.2.1,by
    rw [← q14,q6 (q22 s.2.1),s.2.2]⟩
  invFun a := ⟨q2 a.1,q56 a.2.1,(q14 a.1).trans a.2.2⟩
  left_inv s := Subtype.ext (q6 (q22 s.2.1))
  right_inv a := Subtype.ext (q17 a.1)

end Plane597

namespace Plane597
open Relation

/-- A strictly decreasing integer statistic guarantees a terminal state. -/
private theorem q39 {α : Type*} (r : α → α → Prop) (μ : α → ℕ)
    (desc : ∀ a b, r a b → μ b < μ a) (a : α) :
    ∃ b, ReflTransGen r a b ∧ ∀ c, ¬ r b c := by
  classical
  induction h : μ a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hstop : ∀ c, ¬ r a c
    · exact ⟨a,.refl,hstop⟩
    · push Not at hstop
      obtain ⟨b,ab⟩ := hstop
      obtain ⟨c,bc,hc⟩ := ih (μ b) (h ▸ desc _ _ ab) b rfl
      exact ⟨c,bc.head ab,hc⟩

private theorem q48 {α : Type*} {r : α → α → Prop}
    (det : ∀ a b c, r a b → r a c → b=c) {a b c : α}
    (ab : ReflTransGen r a b) (nb : ∀ d, ¬ r b d)
    (ac : ReflTransGen r a c) (nc : ∀ d, ¬ r c d) : b=c := by
  induction ab using ReflTransGen.head_induction_on generalizing c with
  | refl => exact ((reflTransGen_iff_eq nb).mp ac).symm
  | @head x y xy _ ih =>
    rcases ac.cases_head with e | ⟨y',xy',yc⟩
    · subst c
      exact (nc y xy).elim
    · obtain rfl := det x y' y xy' xy
      exact ih yc nc

/-- Finite forward and backward walks with unique moves pair their endpoints. -/
noncomputable def q92 {α : Type*} (r : α → α → Prop) (fwd back : α → ℕ)
    (hf : ∀ a b, r a b → fwd b < fwd a)
    (hb : ∀ a b, r a b → back a < back b)
    (df : ∀ a b c, r a b → r a c → b=c)
    (db : ∀ a b c, r b a → r c a → b=c) :
    {a : α // ∀ c, ¬ r c a} ≃ {b : α // ∀ c, ¬ r b c} := by
  classical
  let F (a : α) := (q39 r fwd hf a).choose
  let G (b : α) := (q39 (Function.swap r) back (fun x y e => hb y x e) b).choose
  have fs (a : α) : ReflTransGen r a (F a) ∧ ∀ c, ¬ r (F a) c :=
    (q39 r fwd hf a).choose_spec
  have gs (b : α) : ReflTransGen (Function.swap r) b (G b) ∧ ∀ c, ¬ r c (G b) :=
    (q39 (Function.swap r) back (fun x y e => hb y x e) b).choose_spec
  exact {
    toFun := fun a => ⟨F a.val,(fs _).2⟩
    invFun := fun b => ⟨G b.val,(gs _).2⟩
    left_inv := fun a => Subtype.ext (q48 (r:=Function.swap r) db (gs _).1 (gs _).2
      (reflTransGen_swap.mpr (fs _).1) a.property)
    right_inv := fun b => Subtype.ext (q48 df (fs _).1 (fs _).2
      (reflTransGen_swap.mp (gs _).1) b.property) }

end Plane597

namespace Plane597

/-- The local forward and backward slide rules pair starting holes with terminal holes. -/
noncomputable def q73
    (next : ∀ {s : q0}, Valid s → ¬q12 s → ∃ t, Valid t ∧ Slide s t)
    (prev : ∀ {t : q0}, Valid t → (t.row≠0 ∨ t.col≠0) → ∃ s, Valid s ∧ Slide s t)
    (funiq : ∀ {s t u : q0}, Slide s t → Slide s u → t=u)
    (buniq : ∀ {s t u : q0}, Valid s → Valid t → Slide s u → Slide t u → s=t)
    (wt : ∀ {s t : q0}, Slide s t → weight s.tab+s.row = weight t.tab+t.row)
    (pot : ∀ {s t : q0}, Slide s t → q13 t.tab < q13 s.tab)
    (rank : ∀ {s t : q0}, Slide s t → t.row+t.col = s.row+s.col+1)
    (active : ∀ {s t : q0}, Slide s t → ¬q12 s) (k : ℕ) :
    {s : q0 // Valid s ∧ (weight s.tab+s.row=k) ∧ s.row=0 ∧ s.col=0} ≃
    {s : q0 // Valid s ∧ (weight s.tab+s.row=k) ∧ q12 s} := by
  let Good := {s : q0 // Valid s ∧ weight s.tab+s.row=k}
  let R (s t : Good) := Slide s.val t.val
  have starting (s : Good) : (∀ c, ¬R c s) ↔ s.val.row=0 ∧ s.val.col=0 := by
    constructor
    · intro h
      by_contra! bad
      obtain ⟨c,vc,step⟩ := prev s.property.1 (by omega)
      exact h ⟨c,vc,(wt step).trans s.property.2⟩ step
    · rintro ⟨hr,hc⟩ c step
      have e := rank step
      rw [hr,hc] at e
      omega
  have ending (s : Good) : (∀ c, ¬R s c) ↔ q12 s.val := by
    constructor
    · intro h
      by_contra bad
      obtain ⟨c,vc,step⟩ := next s.property.1 bad
      exact h ⟨c,vc,(wt step).symm.trans s.property.2⟩ step
    · exact fun v c e => active e v
  let I : {s : q0 // Valid s ∧ (weight s.tab+s.row=k) ∧ s.row=0 ∧ s.col=0} ≃
      {s : Good // ∀ c, ¬R c s} := {
    toFun := fun s => ⟨⟨s.val,s.property.1,s.property.2.1⟩,(starting _).mpr s.property.2.2⟩
    invFun := fun s => ⟨s.val.val,s.val.property.1,s.val.property.2,(starting _).mp s.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let E : {s : Good // ∀ c, ¬R s c} ≃
      {s : q0 // Valid s ∧ (weight s.tab+s.row=k) ∧ q12 s} := {
    toFun := fun s => ⟨s.val.val,s.val.property.1,s.val.property.2,(ending _).mp s.property⟩
    invFun := fun s => ⟨⟨s.val,s.property.1,s.property.2.1⟩,(ending _).mpr s.property.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  apply I.trans
  refine (q92 R (fun s => q13 s.val.tab) (fun s => s.val.row+s.val.col)
    (fun _ _ h => pot h) (fun a b h => ?_)
    (fun _ _ _ h g => Subtype.ext (funiq h g))
    (fun _ b c h g => Subtype.ext (buniq b.property.1 c.property.1 h g))).trans E
  have e := rank h
  omega

end Plane597

namespace Plane597

/-- When the hole is in the first position, the slide inequalities are precisely those
of the punctured array. -/
theorem q25 (A : Table) : Valid ⟨0,0,A⟩ ↔ Punct A := by
  constructor
  · intro h
    refine ⟨h.zero,?_,?_⟩
    · exact fun i j hij => h.ver _ _ hij (by simp)
    · exact fun i j hij => h.hor _ _ hij (by simp)
  · rintro ⟨h0,hv,hh⟩
    refine ⟨h0,fun r c h _ => hh r c h,fun r c h _ => hv r c h,?_,?_,?_⟩ <;>
      intro i hi <;> simp at hi

noncomputable def q81 (k : ℕ) :
    {s : q0 // Valid s ∧ (weight s.tab + s.row = k) ∧ s.row=0 ∧ s.col=0} ≃
      {A : Table // Punct A ∧ weight A=k} where
  toFun := fun ⟨⟨r,c,A⟩,h⟩ => by
    rcases h with ⟨h,hn,hr,hc⟩
    change r=0 at hr
    change c=0 at hc
    subst r; subst c
    exact ⟨A,(q25 _).mp h,by simpa using hn⟩
  invFun A := ⟨⟨0,0,A.val⟩,(q25 _).mpr A.property.1,
    by simpa using A.property.2,rfl,rfl⟩
  left_inv := by
    rintro ⟨⟨r,c,A⟩,_,_,hr,hc⟩
    change r=0 at hr
    change c=0 at hc
    subst r; subst c; rfl
  right_inv := by rintro ⟨A,h⟩; rfl

theorem q27 {s : q0} (h : Valid s) (e : q12 s) : q10 s.tab := by
  constructor
  · intro i j
    by_cases p : (i,j)=(s.row,s.col)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      rw [e.2]; exact Nat.zero_le _
    by_cases q : (i+1,j)=(s.row,s.col)
    · rw [q,h.zero]; exact Nat.zero_le _
    exact h.ver _ _ p q
  · intro i j
    by_cases p : (i,j)=(s.row,s.col)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      rw [e.1]; exact Nat.zero_le _
    by_cases q : (i,j+1)=(s.row,s.col)
    · rw [q,h.zero]; exact Nat.zero_le _
    exact h.hor _ _ p q

private theorem q18 (A : Table) (r : ℕ) : ∃ c, A (r,c)=0 := by
  let C := A.support.sup Prod.snd
  refine ⟨C+1,Finsupp.notMem_support_iff.mp ?_⟩
  intro h
  have bound : C+1 ≤ C := Finset.le_sup (f:=Prod.snd) h
  omega

noncomputable def q9 (A : Table) (r : ℕ) : ℕ := Nat.find (q18 A r)

private theorem q38 (A : Table) (r : ℕ) : A (r,q9 A r)=0 :=
  Nat.find_spec (q18 A r)

private theorem q40 {A : Table} (h : q10 A) {r c : ℕ}
    (hz : A (r,c)=0) (hw : ∀ j, c=j+1 → 0<A (r,j)) : q9 A r=c := by
  apply le_antisymm (Nat.find_min' (q18 A r) hz)
  by_contra! lt
  cases c with
  | zero => omega
  | succ j =>
    change q9 A r < j+1 at lt
    have hj : q9 A r ≤ j := by omega
    have row : Antitone (fun k => A (r,k)) := antitone_nat_of_succ_le (h.2 r)
    have bound := row hj
    change A (r,j) ≤ A (r,q9 A r) at bound
    rw [q38] at bound
    have := hw j rfl
    omega

private theorem q72 (A : Table) (H : q10 A) (r : ℕ) :
    Valid ⟨r,q9 A r,A⟩ ∧ q12 ⟨r,q9 A r,A⟩ := by
  let c := q9 A r
  have h0 : A (r,c)=0 := q38 A r
  have e : A (r,c+1)=0 := Nat.le_zero.mp ((H.2 r c).trans_eq h0)
  have s : A (r+1,c)=0 := Nat.le_zero.mp ((H.1 r c).trans_eq h0)
  refine ⟨⟨h0,fun i j _ _ => H.2 i j,fun i j _ _ => H.1 i j,?_,?_,?_⟩,e,s⟩
  · intro j _
    change A (r,c+1) ≤ A (r,j)
    simp [e]
  · intro i _
    change A (r+1,c) ≤ A (i,c)+1
    simp [s]
  · intro j hj
    change c=j+1 at hj
    exact Nat.pos_of_ne_zero (Nat.find_min (q18 A r) (show j<c by omega))

/-- A stopped slide is determined by the ordinary table and the number of lost units.
Its hole is the first zero in the row indexed by those lost units. -/
noncomputable def q78 (k : ℕ) :
    {s : q0 // Valid s ∧ (weight s.tab + s.row = k) ∧ q12 s} ≃
      (Σ j : Fin (k+1), {A : Table // q10 A ∧ weight A=j.val}) where
  toFun s := ⟨⟨weight s.val.tab,by have := s.property.2.1; omega⟩,
    ⟨s.val.tab,q27 s.property.1 s.property.2.2,rfl⟩⟩
  invFun := fun ⟨j,A⟩ => by
    let d := k-j.val
    have h := q72 A.val A.property.1 d
    refine ⟨⟨d,q9 A.val d,A.val⟩,h.1,?_,h.2⟩
    change weight A.val + (k-j.val) = k
    have := j.isLt
    have := A.property.2
    omega
  left_inv := by
    rintro ⟨⟨r,c,A⟩,hv,wt, ht⟩
    have d : k-weight A=r := by change weight A+r=k at wt; omega
    have e : q9 A r=c := q40 (q27 hv ht) hv.zero hv.west
    apply Subtype.ext
    change (⟨k-weight A,q9 A (k-weight A),A⟩ : q0) = ⟨r,c,A⟩
    rw [d,e]
  right_inv := by
    rintro ⟨⟨j,hj⟩,⟨A,ha,hA⟩⟩
    change weight A=j at hA
    subst j
    rfl

end Plane597

namespace Plane597

private theorem q79 (b : Table) (p : ℕ×ℕ) (v : ℕ) :
    weight (b + Finsupp.single p v) = weight b + v := by
  simp [weight, Finsupp.sum_add_index]

private theorem q62 (b : Table) (p : ℕ×ℕ) (v : ℕ) :
    q13 (b + Finsupp.single p v) = q13 b + (p.1+p.2+1)*v := by
  simp [q13, Finsupp.sum_add_index,Nat.mul_add]

theorem q87 {s t} (h : Slide s t) : t.row+t.col=s.row+s.col+1 := by
  cases h <;> dsimp only <;> omega

theorem q82 {s t} (h : Slide s t) : weight s.tab+s.row = weight t.tab+t.row := by
  cases h <;> simp only [q79]
  all_goals omega

theorem q70 {s t} (h : Slide s t) : q13 t.tab < q13 s.tab := by
  cases h with
  | east i j a b _ _ ha _ =>
    simp only [q62]
    ring_nf
    omega
  | south i j a b _ _ _ =>
    simp only [q62]
    ring_nf
    omega

theorem q54 {s t} (h : Slide s t) : ¬q12 s := by
  cases h <;> simp_all [q12]
  all_goals omega

end Plane597

namespace Plane597

private theorem q26 {s t : q0} (hs : Valid s)
    (z : t.tab (t.row,t.col)=0)
    (same : ∀ p, p≠(s.row,s.col) → p≠(t.row,t.col) → t.tab p = s.tab p)
    (w : ∀ c, s.col=c+1 → (s.row,c)≠(t.row,t.col) → t.tab (s.row,s.col) ≤ t.tab (s.row,c))
    (e : (s.row,s.col+1)≠(t.row,t.col) → t.tab (s.row,s.col+1) ≤ t.tab (s.row,s.col))
    (n : ∀ r, s.row=r+1 → (r,s.col)≠(t.row,t.col) → t.tab (s.row,s.col) ≤ t.tab (r,s.col))
    (d : (s.row+1,s.col)≠(t.row,t.col) → t.tab (s.row+1,s.col) ≤ t.tab (s.row,s.col))
    (hg : ∀ c, t.col=c+1 → t.tab (t.row,t.col+1) ≤ t.tab (t.row,c))
    (vg : ∀ r, t.row=r+1 → t.tab (t.row+1,t.col) ≤ t.tab (r,t.col)+1)
    (wp : ∀ c, t.col=c+1 → 0<t.tab (t.row,c)) : Valid t := by
  refine ⟨z,?_,?_,hg,vg,wp⟩
  · intro r c h₀ h₁
    by_cases a : (r,c)=(s.row,s.col)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact e h₁
    by_cases b : (r,c+1)=(s.row,s.col)
    · obtain ⟨rfl,b'⟩ := Prod.mk.inj b
      simpa only [← b'] using w c b'.symm h₀
    rw [same _ b h₁,same _ a h₀]
    exact hs.hor r c a b
  · intro r c h₀ h₁
    by_cases a : (r,c)=(s.row,s.col)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      exact d h₁
    by_cases b : (r+1,c)=(s.row,s.col)
    · obtain ⟨b',rfl⟩ := Prod.mk.inj b
      simpa only [← b'] using n r b'.symm h₀
    rw [same _ b h₁,same _ a h₀]
    exact hs.ver r c a b

-- Generated four local directions.

theorem q52 (i j a : ℕ) (b : Table)
    (h₀ : b (i,j)=0) (h₁ : b (i,j+1)=0)
    (ha : 0<a) (he : b (i+1,j) ≤ a)
    (hs : Valid ⟨i,j,b + Finsupp.single (i,j+1) a⟩) : Valid ⟨i,j+1,b + Finsupp.single (i,j) a⟩ := by
  apply q26 hs
  · simp [h₁]
  · intro p hp hq
    dsimp only at hp hq ⊢
    simp [Ne.symm hp, Ne.symm hq]
  · intro c eq hne
    dsimp only at *
    subst j
    have z0 := hs.hgap (c) rfl
    simp_all [Prod.ext_iff]
  · intro hne
    dsimp only at *
    simp_all
  · intro r eq hne
    dsimp only at *
    subst i
    have z0 := hs.ver (r) (j+1) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    have z1 := hs.hor (r) (j) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    simp_all [Prod.ext_iff]
    omega
  · intro hne
    dsimp only at *
    simp_all [Prod.ext_iff]
  · intro c eq
    dsimp only at *
    have eq2 : c = j := by omega
    subst c
    have z0 := hs.hor (i) (j+1) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff] ; omega)
    simp_all [Finsupp.single_apply, Prod.ext_iff]
    split_ifs at * <;> omega
  · intro r eq
    dsimp only at *
    subst i
    have z0 := hs.ver (r) (j+1) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    have z1 := hs.ver ((r+1)) (j+1) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    simp_all [Prod.ext_iff]
    omega
  · intro c eq
    dsimp only at *
    have eq2 : c = j := by omega
    subst c
    simp_all

theorem q50 (i j a : ℕ) (b : Table)
    (h₀ : b (i,j)=0) (h₁ : b (i+1,j)=0)
    (he : b (i,j+1) ≤ a)
    (hs : Valid ⟨i,j,b + Finsupp.single (i+1,j) (a+1)⟩) : Valid ⟨i+1,j,b + Finsupp.single (i,j) a⟩ := by
  apply q26 hs
  · simp [h₁]
  · intro p hp hq
    dsimp only at hp hq ⊢
    simp [Ne.symm hp, Ne.symm hq]
  · intro c eq hne
    dsimp only at *
    subst j
    have z0 := hs.ver (i) (c) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    have z1 := hs.hor (i+1) (c) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    simp_all [Prod.ext_iff]
    omega
  · intro hne
    dsimp only at *
    simp_all [Prod.ext_iff]
  · intro r eq hne
    dsimp only at *
    subst i
    have z0 := hs.vgap (r) rfl
    simp_all [Prod.ext_iff]
  · intro hne
    dsimp only at *
    simp_all
  · intro c eq
    dsimp only at *
    subst j
    have z0 := hs.hor (i+1) (c) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    have z1 := hs.hor (i+1) ((c+1)) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    simp_all [Prod.ext_iff]
    omega
  · intro r eq
    dsimp only at *
    have eq2 : r = i := by omega
    subst r
    have z0 := hs.ver (i+1) (j) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff] ; omega)
    simp_all [Finsupp.single_apply, Prod.ext_iff]
    split_ifs at * <;> omega
  · intro c eq
    dsimp only at *
    subst j
    have z0 := hs.hor (i+1) (c) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    simp_all [Prod.ext_iff]
    omega

theorem q47 (i j a : ℕ) (b : Table)
    (h₀ : b (i,j)=0) (h₁ : b (i,j+1)=0)
    (ha : 0<a) (he : b (i+1,j) ≤ a)
    (guard : ∀ r, i=r+1 → a ≤ b (r,j+1))
    (hs : Valid ⟨i,j+1,b + Finsupp.single (i,j) a⟩) : Valid ⟨i,j,b + Finsupp.single (i,j+1) a⟩ := by
  apply q26 hs
  · simp [h₀]
  · intro p hp hq
    dsimp only at hp hq ⊢
    simp [Ne.symm hp, Ne.symm hq]
  · intro c eq hne
    dsimp only at *
    have eq2 : c = j := by omega
    subst c
    simp_all
  · intro hne
    dsimp only at *
    have z0 := hs.hgap (j) rfl
    simp_all [Prod.ext_iff]
  · intro r eq hne
    dsimp only at *
    subst i
    have z0 := guard (r) rfl
    simp_all [Prod.ext_iff]
  · intro hne
    dsimp only at *
    have z0 := hs.ver (i) (j) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    have z1 := hs.hor (i+1) (j) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    simp_all [Prod.ext_iff]
    omega
  · intro c eq
    dsimp only at *
    subst j
    have z0 := hs.hor (i) (c) (by simp [Prod.ext_iff] ; omega) (by simp [Prod.ext_iff])
    simp_all [Finsupp.single_apply, Prod.ext_iff]
    split_ifs at * <;> omega
  · intro r eq
    dsimp only at *
    subst i
    have z0 := hs.ver (r) (j) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    have z1 := hs.ver ((r+1)) (j) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    simp_all [Prod.ext_iff]
    omega
  · intro c eq
    dsimp only at *
    subst j
    have z0 := hs.hor (i) (c) (by simp [Prod.ext_iff] ; omega) (by simp [Prod.ext_iff])
    simp_all [Finsupp.single_apply, Prod.ext_iff]
    split_ifs at * <;> omega

theorem q45 (i j a : ℕ) (b : Table)
    (h₀ : b (i,j)=0) (h₁ : b (i+1,j)=0)
    (he : b (i,j+1) ≤ a)
    (guard : ∀ c, j=c+1 → a < b (i+1,c))
    (hs : Valid ⟨i+1,j,b + Finsupp.single (i,j) a⟩) : Valid ⟨i,j,b + Finsupp.single (i+1,j) (a+1)⟩ := by
  apply q26 hs
  · simp [h₀]
  · intro p hp hq
    dsimp only at hp hq ⊢
    simp [Ne.symm hp, Ne.symm hq]
  · intro c eq hne
    dsimp only at *
    subst j
    have z0 := guard (c) rfl
    simp_all [Prod.ext_iff]
  · intro hne
    dsimp only at *
    have z0 := hs.ver (i) (j+1) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    have z1 := hs.hor (i) (j) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    simp_all [Prod.ext_iff]
    omega
  · intro r eq hne
    dsimp only at *
    have eq2 : r = i := by omega
    subst r
    simp_all
  · intro hne
    dsimp only at *
    have z0 := hs.vgap (i) rfl
    simp_all [Prod.ext_iff]
  · intro c eq
    dsimp only at *
    subst j
    have z0 := hs.hor (i) (c) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    have z1 := hs.hor (i) ((c+1)) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    simp_all [Prod.ext_iff]
    omega
  · intro r eq
    dsimp only at *
    subst i
    have z0 := hs.ver (r) (j) (by simp [Prod.ext_iff] ; omega) (by simp [Prod.ext_iff])
    simp_all [Finsupp.single_apply, Prod.ext_iff]
    split_ifs at * <;> omega
  · intro c eq
    dsimp only at *
    subst j
    have z0 := hs.ver (i) (c) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    have z1 := guard (c) rfl
    simp_all [Prod.ext_iff]
    omega

end Plane597

namespace Plane597

theorem q85 {s : q0} (hs : Valid s) (hn : ¬q12 s) :
    ∃ t, Valid t ∧ Slide s t := by
  rcases s with ⟨i,j,f⟩
  by_cases e : f (i+1,j) ≤ f (i,j+1)
  · let b := f.erase (i,j+1)
    have h₀ : b (i,j)=0 := (Finsupp.erase_ne (by simp)).trans hs.zero
    have h₁ : b (i,j+1)=0 := Finsupp.erase_same
    have he : b (i+1,j) ≤ f (i,j+1) := by simpa [b,Finsupp.erase_ne (show (i+1,j)≠(i,j+1) by simp)] using e
    have ha : 0<f (i,j+1) := by
      simp only [q12,not_and] at hn
      by_contra! h
      exact (hn (by omega)) (by omega)
    have eq : b+Finsupp.single (i,j+1) (f (i,j+1))=f := Finsupp.erase_add_single _ _
    refine ⟨_, q52 i j _ b h₀ h₁ ha he (by rw [eq]; exact hs),?_⟩
    simpa only [eq] using Slide.east i j _ b h₀ h₁ ha he
  · let b := f.erase (i+1,j)
    let a := f (i+1,j)-1
    have ha : a+1=f (i+1,j) := by dsimp [a]; omega
    have h₀ : b (i,j)=0 := (Finsupp.erase_ne (by simp)).trans hs.zero
    have h₁ : b (i+1,j)=0 := Finsupp.erase_same
    have he : b (i,j+1) ≤ a := by
      rw [show b (i,j+1) = f (i,j+1) from Finsupp.erase_ne (by simp)]
      omega
    have eq : b+Finsupp.single (i+1,j) (a+1)=f := by rw [ha]; exact Finsupp.erase_add_single _ _
    refine ⟨_, q50 i j _ b h₀ h₁ he (by rw [eq]; exact hs),?_⟩
    simpa only [eq] using Slide.south i j _ b h₀ h₁ he

private theorem q67 (i j : ℕ) (f : Table) (ht : Valid ⟨i,j+1,f⟩)
    (guard : ∀ r, i=r+1 → f (i,j) ≤ f (r,j+1)) :
    ∃ s, Valid s ∧ Slide s ⟨i,j+1,f⟩ := by
  let b := f.erase (i,j)
  have h₀ : b (i,j)=0 := Finsupp.erase_same
  have h₁ : b (i,j+1)=0 := (Finsupp.erase_ne (by simp)).trans ht.zero
  have ha := ht.west j rfl
  have he : b (i+1,j) ≤ f (i,j) := by
    rw [show b (i+1,j) = f (i+1,j) from Finsupp.erase_ne (by simp)]
    exact ht.ver i j (by simp) (by simp)
  have g : ∀ r, i=r+1 → f (i,j) ≤ b (r,j+1) := by
    intro r eh
    rw [show b (r,j+1) = f (r,j+1) from Finsupp.erase_ne (by simp)]
    exact guard r eh
  have eq : b+Finsupp.single (i,j) (f (i,j))=f := Finsupp.erase_add_single _ _
  refine ⟨_, q47 i j _ b h₀ h₁ ha he g (by rw [eq]; exact ht), ?_⟩
  simpa only [eq] using Slide.east i j _ b h₀ h₁ ha he

private theorem q60 (i j : ℕ) (f : Table) (ht : Valid ⟨i+1,j,f⟩)
    (guard : ∀ c, j=c+1 → f (i,j) < f (i+1,c)) :
    ∃ s, Valid s ∧ Slide s ⟨i+1,j,f⟩ := by
  let b := f.erase (i,j)
  have h₀ : b (i,j)=0 := Finsupp.erase_same
  have h₁ : b (i+1,j)=0 := (Finsupp.erase_ne (by simp)).trans ht.zero
  have he : b (i,j+1) ≤ f (i,j) := by
    rw [show b (i,j+1) = f (i,j+1) from Finsupp.erase_ne (by simp)]
    exact ht.hor i j (by simp) (by simp)
  have g : ∀ c, j=c+1 → f (i,j) < b (i+1,c) := by
    intro c eh
    rw [show b (i+1,c) = f (i+1,c) from Finsupp.erase_ne (by simp)]
    exact guard c eh
  have eq : b+Finsupp.single (i,j) (f (i,j))=f := Finsupp.erase_add_single _ _
  refine ⟨_, q45 i j _ b h₀ h₁ he g (by rw [eq]; exact ht), ?_⟩
  simpa only [eq] using Slide.south i j _ b h₀ h₁ he

theorem q86 {t : q0} (ht : Valid t) (h : t.row≠0 ∨ t.col≠0) :
    ∃ s, Valid s ∧ Slide s t := by
  rcases t with ⟨i,j,f⟩
  rcases i with _|i <;> rcases j with _|j
  · simp at h
  · exact q67 0 j f ht (by intro r h; omega)
  · exact q60 i 0 f ht (by intro c h; omega)
  · by_cases e : f (i+1,j) ≤ f (i,j+1)
    · exact q67 _ j f ht (by
        intro r h
        rw [show r=i by omega]
        exact e)
    · exact q60 i _ f ht (by
        intro c h
        rw [show c=j by omega]
        omega)

end Plane597

namespace Plane597

private theorem q15 {b c : Table} {p : ℕ × ℕ} {u v : ℕ}
    (hb : b p=0) (hc : c p=0) (e : b+Finsupp.single p u=c+Finsupp.single p v) :
    b=c ∧ u=v := by
  have eq := congrArg (fun T : Table => T p) e
  have uv : u=v := by simpa [hb,hc] using eq
  subst v
  exact ⟨add_right_cancel e,rfl⟩

private theorem q32 {i j a d : ℕ} {b c : Table}
    (hb : b (i,j+1)=0) (hc : c (i+1,j)=0)
    (eb : b (i+1,j)≤a) (ec : c (i,j+1)≤d)
    (e : b+Finsupp.single (i,j+1) a=c+Finsupp.single (i+1,j) (d+1)) : False := by
  have east := congrArg (fun T : Table => T (i,j+1)) e
  have south := congrArg (fun T : Table => T (i+1,j)) e
  simp [hb,hc] at east south
  omega

private theorem q57 {s t s' t' : q0} (a : Slide s t) (b : Slide s' t')
    (h : s=s') : t=t' := by
  cases a with
  | east i j u B b0 b1 u1 gu =>
    cases b with
    | east l m v C c0 c1 v1 gv =>
      injection h with ih jh et
      subst l; subst m
      obtain ⟨rfl,rfl⟩ := q15 b1 c1 et
      rfl
    | south l m v C c0 c1 gv =>
      injection h with ih jh et
      subst l; subst m
      exact (q32 b1 c1 gu gv et).elim
  | south i j u B b0 b1 gu =>
    cases b with
    | east l m v C c0 c1 v1 gv =>
      injection h with ih jh et
      subst l; subst m
      exact (q32 c1 b1 gv gu et.symm).elim
    | south l m v C c0 c1 gv =>
      injection h with ih jh et
      subst l; subst m
      obtain ⟨rfl,hv⟩ := q15 b1 c1 et
      obtain rfl := Nat.succ.inj hv
      rfl

theorem q58 {s t u : q0} (a : Slide s t) (b : Slide s u) : t=u :=
  q57 a b rfl

private theorem q28 {i j a d : ℕ} {b c : Table}
    (hb : b (i+1,j)=0) (be : b (i+1,j+1)=0)
    (hc : c (i,j+1)=0) (cs : c (i+1,j+1)=0)
    (vb : Valid ⟨i+1,j,b+Finsupp.single (i+1,j+1) a⟩)
    (vc : Valid ⟨i,j+1,c+Finsupp.single (i+1,j+1) (d+1)⟩)
    (e : b+Finsupp.single (i+1,j) a=c+Finsupp.single (i,j+1) d) : False := by
  have north := congrArg (fun T : Table => T (i,j+1)) e
  have west := congrArg (fun T : Table => T (i+1,j)) e
  have ob := vb.ver i (j+1) (by simp) (by simp)
  have oc := vc.hor (i+1) j (by simp) (by simp)
  simp [hb,be,hc,cs] at north west ob oc
  omega

private theorem q59 {s t s' t' : q0} (a : Slide s t) (b : Slide s' t')
    (hs : Valid s) (hs' : Valid s') (h : t=t') : s=s' := by
  cases a with
  | east i j u B b0 b1 u1 gu =>
    cases b with
    | east l m v C c0 c1 v1 gv =>
      injection h with ih jh et
      subst l
      obtain rfl := Nat.succ.inj jh
      obtain ⟨rfl,rfl⟩ := q15 b0 c0 et
      rfl
    | south l m v C c0 c1 gv =>
      injection h with ih jh et
      subst i; subst m
      exact (q28 b0 b1 c0 c1 hs hs' et).elim
  | south i j u B b0 b1 gu =>
    cases b with
    | east l m v C c0 c1 v1 gv =>
      injection h with ih jh et
      subst l; subst j
      exact (q28 c0 c1 b0 b1 hs' hs et.symm).elim
    | south l m v C c0 c1 gv =>
      injection h with ih jh et
      subst m
      obtain rfl := Nat.succ.inj ih
      obtain ⟨rfl,rfl⟩ := q15 b0 c0 et
      rfl

theorem q61 {s t u : q0} (hs : Valid s) (ht : Valid t)
    (a : Slide s u) (b : Slide t u) : s=t := q59 a b hs ht rfl

end Plane597

open Plane597 in
theorem OMA.solution : type_of% @OMA.S_oeis_a096597.main := by
  apply q65 q55 q68
  intro k
  exact (q81 k).symm.trans ((q73 q85 q86 q58
      q61 q82 q70 q87 q54 k).trans (q78 k))
