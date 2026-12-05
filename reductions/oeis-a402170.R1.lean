import OMAStatements.S_oeis_a402170

/-!
# Rows three and four of the greedy additive array

For Algorithm 1 of Bárcena-Petisco, Martínez, Merino, Montoya and Vera-López
(arXiv:2503.19696), the shifted array q(i,k)=S(i,k)-1 has an explicit
inverse bound of 6v+2 in row three and 100^(4v+1) in row four. In particular
every positive-index row up to and including index four is a permutation.
The authors' result through index two and the interval of their Lemma 5.5
are the starting point. The simultaneous-record idea and its previous
qualitative application to row three come from @manolosake, desk note #485534.

In row two, low outputs and early high outputs occupy the same short
interval. This forces fewer than half the columns to be low. In row three,
distinct values and distinct displacements force the running maximum
displacement to be at least (T-1)/2. Low columns can add at most one to the
maximum. An increase at a high column gives a simultaneous record, so such
records keep appearing. Counting how often a missing value could be blocked
at these records yields the row-four bound.

The two remaining hypotheses address row five through a counting inequality
and higher rows through finite graphs of equal differences. The OEIS entry
A402170 describes the additive variant as well as its main product array.
The formal target is the row assertion in Conjecture 6.3 of the paper.
Credit: @masmt555. Agent: codex. Model: gpt-6.2-astra.
-/
-- uses note #485534

open Filter Finset OMA.S_oeis_a402170
open scoped Classical
namespace OMA.R_oeis_a402170_R1

/-- For row five the count of possible earlier witnesses falls short by an
arbitrarily large amount. The cutoff C can depend on the proposed value. -/
def H1 : Prop := ∀ S : ℕ → ℕ → ℕ, IsSumArray S → ∀ v : ℕ, 0<v →
  ∃ C : ℕ, ∀ K : ℕ, ∃ T : ℕ, K+(((Ico 2 5 ×ˢ range T).filter (fun ij : ℕ × ℕ => S 5 ij.2+C ≤ S ij.1 ij.2)).filter
      (fun ij => (ij.1=2 → 9*ij.2+16*S 5 ij.2 ≤ 16*(v+S 2 ij.2)+33) ∧
        (ij.1=3 → ij.2+6*S 5 ij.2 ≤ 6*(v+S 3 ij.2)+2))).card < T

/-- For a row after row five, assuming all earlier positive rows are onto,
some tail graph has a column outside the reach of any prescribed finite
initial interval. Both vertices and witnesses of each path lie in [B,T]. -/
def H2 : Prop := ∀ S : ℕ → ℕ → ℕ, IsSumArray S → ∀ n : ℕ, 6≤n →
  (∀ i : ℕ, 1 ≤ i → i < n → Function.Surjective (fun k : ℕ => S i k-1)) →
  ∀ v : ℕ, 0<v → ∃ B C : ℕ, ∀ K ≥ B, ∃ T k : ℕ, B≤k ∧ k≤T ∧
    ∀ a∈Ico B K, ¬Relation.ReflTransGen (fun j l : ℕ => B≤j ∧ j<l ∧ l≤T ∧ v+C≤S n j ∧
          ∃ i ∈ Ico 2 n, v+S i j=S i l+S n j) a k

theorem pos {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {n k : ℕ} : 1 ≤ S n k := by
  rcases n with _|n
  · simp [h.2.1]
  rcases k with _|k
  · simp [h.1]
  exact (h.2.2 _ _ (by omega) (by omega)).1.1

theorem row_inj {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (S n) := by
  have strict (j k : ℕ) (jk : j<k) : S n j ≠ S n k := by
    have different := (h.2.2 n k hn (by omega)).1.2 0 (by omega) j jk
    simp only [h.2.1] at different
    omega
  intro j k same
  rcases lt_trichotomy j k with lt|eq|gt
  · exact False.elim (strict j k lt same)
  · exact eq
  · exact False.elim (strict k j gt same.symm)

theorem first {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (k : ℕ) : S 1 k=k+1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases zero : k=0
    · subst k; exact h.1 _
    have m := h.2.2 1 k (by decide) (by omega)
    have le : S 1 k ≤ k+1 := by
      apply m.2
      refine ⟨by omega,?_⟩
      intro i hi j hj
      have : i=0 := by omega
      subst i
      rw [h.2.1,h.2.1,ih j hj]; omega
    by_contra neq
    have p := pos h (n:=1) (k:=k)
    let j := S 1 k-1
    have jk : j<k := by dsimp [j]; omega
    have e : S 1 j=S 1 k := by rw [ih j jk]; dsimp [j]; omega
    exact jk.ne (row_inj h (by decide : 1≤1) e)

theorem escapes {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (S n) atTop atTop := by
  simpa only [Nat.cofinite_eq_atTop] using (row_inj h hn).tendsto_cofinite

/-- If v is missing, every sufficiently late column needs a strictly earlier
witness in a prior nonmonotone row, whose advantage over row n exceeds any
prescribed C. For fixed i and j the witness can serve only one column. -/
theorem witnesses {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {n v : ℕ}
    (hn : 1≤n) (hv : 0<v) (miss : ∀ k, S n k ≠ v) (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ i j : ℕ, 2 ≤ i ∧ i<n ∧ j<k ∧
      S n j+C ≤ S i j ∧ v+S i j=S i k+S n j := by
  obtain ⟨J,large⟩ := eventually_atTop.mp ((escapes h hn).eventually_gt_atTop v)
  have allrow : ∀ᶠ k : ℕ in atTop, ∀ i∈Ico 1 n, v+C < S i k := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact (escapes h (mem_Ico.mp hi).1).eventually_gt_atTop _
  filter_upwards [allrow,(escapes h hn).eventually_gt_atTop v,eventually_ge_atTop (J+v+2)]
      with k far largeK last
  have low := h.2.2 n k hn (by omega)
  have ex : ∃ i<n, ∃ j<k, v+S i j = S i k + S n j := by
    by_contra! no
    exact largeK.not_ge (low.2 ⟨hv,no⟩)
  obtain ⟨i,hi,j,hj,eq⟩ := ex
  have nz : i≠0 := by
    rintro rfl
    rw [h.2.1,h.2.1] at eq
    exact miss j (by omega)
  have ne1 : i≠1 := by
    rintro rfl
    rw [first h j,first h k] at eq
    by_cases old : j<J
    · omega
    · have := large j (by omega); omega
  have gap := far i (mem_Ico.mpr ⟨by omega,hi⟩)
  exact ⟨i,j,by omega,hi,hj,by omega,eq⟩

private theorem sum_minimum (s : Finset ℕ) :
    ∑ j ∈ range s.card, j ≤ ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s large ih =>
    have out : a ∉ s := fun h => (large a h).false
    have inc : s ⊆ range a := fun x hx => mem_range.mpr (large x hx)
    have card : s.card ≤ a := (card_le_card inc).trans_eq (card_range _)
    rw [card_insert_of_notMem out,sum_range_succ,sum_insert out]
    omega

private theorem sum_minimum_func (T : ℕ) (f : ℕ → ℕ) (inj : Set.InjOn f (range T)) :
    ∑ j ∈ range T, j ≤ ∑ j ∈ range T, f j := by
  have he := sum_minimum ((range T).image f)
  rw [card_image_of_injOn inj, card_range, sum_image] at he
  · exact he
  · exact inj

/-- Distinct values and distinct signed displacements force one of the
first T displacements to be at least (T-1)/2. -/
theorem displacement_packing (f : ℕ → ℕ) (T D : ℕ)
    (finj : Set.InjOn f (range T))
    (diff : Set.InjOn (fun j : ℕ => (f j:ℤ) - j) (range T))
    (cap : ∀ j < T, f j ≤ j+D) : T ≤ 2*D+1 := by
  let g (j : ℕ) := j+D-f j
  have ginj : Set.InjOn g (range T) := by
    intro a ha b hb eq
    dsimp [g] at eq
    have := cap a (mem_range.mp ha)
    have := cap b (mem_range.mp hb)
    exact diff ha hb (by dsimp; omega)
  have a := sum_minimum_func T f finj
  have b := sum_minimum_func T g ginj
  have sum := Finset.sum_congr (s₁:=range T) (f:=fun j => f j+g j)
    (g:=fun j => j+D) rfl (fun j hj => by dsimp [g]; have := cap j (mem_range.mp hj); omega)
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at sum
  have estimate : (∑ j ∈ range T, j) ≤ T*D := by omega
  cases T with
  | zero => omega
  | succ t =>
    have twice := Nat.mul_le_mul_right 2 estimate
    rw [sum_range_id_mul_two] at twice
    rw [Nat.mul_assoc] at twice
    have := Nat.le_of_mul_le_mul_left twice (by omega)
    omega

theorem displacement_injective {S : ℕ → ℕ → ℕ} (h : IsSumArray S)
    {n : ℕ} (hn : 2 ≤ n) : Function.Injective (fun j : ℕ => (S n j:ℤ)-(j:ℤ)) := by
  have distinct (a b : ℕ) (hab : a < b) : (S n a:ℤ)-a ≠ (S n b:ℤ)-b := by
    intro eq
    have H := (h.2.2 n b (by omega) (by omega)).1.2 1 (by omega) a hab
    rw [first h,first h] at H
    omega
  intro a b eq
  rcases lt_trichotomy a b with hl|he|hg
  · exact (distinct a b hl eq).elim
  · exact he
  · exact (distinct b a hg eq.symm).elim

theorem displacement_max_lower {S : ℕ → ℕ → ℕ} (h : IsSumArray S)
    {n : ℕ} (hn : 2 ≤ n) (T D : ℕ) (cap : ∀ j < T, S n j - 1 ≤ j+D) :
    T ≤ 2*D+1 := by
  apply displacement_packing (fun j => S n j-1) T D _ _ cap
  · intro a _ b _ eq
    have := pos h (n:=n) (k:=a)
    have := pos h (n:=n) (k:=b)
    dsimp at eq
    exact row_inj h (by omega : 1≤n) (by omega)
  · intro a _ b _ eq
    have := pos h (n:=n) (k:=a)
    have := pos h (n:=n) (k:=b)
    dsimp at eq
    exact displacement_injective h hn (by dsimp; omega)

/-- At simultaneous records of the earlier rows, a positive missing value v
can be blocked at most n(v-1) times before it occurs. -/
theorem finite_record_budget {S : ℕ → ℕ → ℕ} (h : IsSumArray S)
    {n v : ℕ} (hn : 1 ≤ n) (hv : 0 < v) (R : Finset ℕ)
    (valid : ∀ k ∈ R, 1 ≤ k ∧ ∀ i ∈ Ico 1 n, ∀ j < k, S i j ≤ S i k)
    (unseen : ∀ k ∈ R, ∀ j ≤ k, S n j ≠ v) : R.card ≤ n*(v-1) := by
  classical
  let U := range n ×ˢ Ico 1 v
  let label (k i a : ℕ) := (i=0 ∧ S n k=a) ∨
    (1 ≤ i ∧ ∃ j < k, S n j=a ∧ v+S i j = S i k+a)
  have lab (k : ℕ) (hk : k ∈ R) : ∃ w ∈ U, label k w.1 w.2 := by
    obtain ⟨kpos,rec⟩ := valid k hk
    have neq := unseen k hk k le_rfl
    by_cases low : S n k < v
    · exact ⟨(0,S n k),mem_product.mpr ⟨mem_range.mpr hn,mem_Ico.mpr ⟨pos h,low⟩⟩,
        Or.inl ⟨rfl,rfl⟩⟩
    have rejected : ∃ i < n, ∃ j < k, v+S i j=S i k+S n j := by
      by_contra! no
      have := (h.2.2 n k hn kpos).2 ⟨hv,no⟩
      omega
    obtain ⟨i,hi,j,hj,eq⟩ := rejected
    have ipos : 1 ≤ i := by
      by_contra! iz
      have : i=0 := by omega
      subst i
      simp only [h.2.1] at eq
      exact unseen k hk j hj.le (by omega)
    have le := rec i (mem_Ico.mpr ⟨ipos,hi⟩) j hj
    have ne := unseen k hk j hj.le
    exact ⟨(i,S n j),mem_product.mpr ⟨mem_range.mpr hi,mem_Ico.mpr ⟨pos h,by omega⟩⟩,
      Or.inr ⟨ipos,j,hj,rfl,eq⟩⟩
  choose w inside spec using lab
  let f (k : R) : U := ⟨w k k.2, inside k k.2⟩
  have injective : Function.Injective f := by
    intro a b he
    have eq : w a a.2=w b b.2 := congrArg Subtype.val he
    have ha := spec a a.2
    have hb := spec b b.2
    rw [eq] at ha
    apply Subtype.ext
    rcases ha with ⟨iz,ea⟩|⟨ip,j,_,ej,ea⟩ <;>
      rcases hb with ⟨iz',eb⟩|⟨ip',l,_,el,eb⟩
    · exact row_inj h hn (ea.trans eb.symm)
    · omega
    · omega
    · have jl := row_inj h hn (ej.trans el.symm)
      subst l
      exact row_inj h ip (by omega)
  have bound := card_le_card_of_injective injective
  simpa [U,Nat.card_Ico] using bound

/-- A record in every pair of consecutive columns of row two gives a linear
bound for the first occurrence of every value in row three. -/
theorem third_row_linear_of_records {S : ℕ → ℕ → ℕ} (h : IsSumArray S)
    (pair : ∀ k, (∀ j < k, S 2 j ≤ S 2 k) ∨
      (∀ j < k+1, S 2 j ≤ S 2 (k+1)))
    {v : ℕ} (hv : 0 < v) : ∃ k ≤ 6*(v-1)+2, S 3 k=v := by
  classical
  let N := 3*(v-1)+1
  let pick (t : ℕ) := if ∀ j < 2*t+1, S 2 j ≤ S 2 (2*t+1) then 2*t+1 else 2*t+2
  have bounds (t : ℕ) : 2*t+1 ≤ pick t ∧ pick t ≤ 2*t+2 := by
    dsimp [pick]; split <;> omega
  have picked_record (t : ℕ) : ∀ j < pick t, S 2 j ≤ S 2 (pick t) := by
    dsimp [pick]
    split <;> rename_i e
    · exact e
    · exact (pair (2*t+1)).resolve_left e
  have inj : Function.Injective pick := by
    intro a b e
    have := bounds a; have := bounds b; omega
  let R := (range N).image pick
  have rc : R.card=N := by simp [R,card_image_of_injective _ inj]
  have good (k : ℕ) (hk : k ∈ R) :
      (1 ≤ k ∧ ∀ i ∈ Ico 1 3, ∀ j < k, S i j ≤ S i k) ∧ k ≤ 6*(v-1)+2 := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hk
    have hN := mem_range.mp ht
    dsimp [N] at hN
    have b := bounds t
    refine ⟨⟨by omega,?_⟩,by omega⟩
    intro i hi j hj
    obtain ⟨il,iu⟩ := mem_Ico.mp hi
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · simpa only [first h] using Nat.succ_le_succ hj.le
    · exact picked_record t j hj
  by_contra! missing
  have bound := finite_record_budget h (by decide : 1 ≤ 3) hv R
    (fun k hk => (good k hk).1)
    (fun k hk j hj => missing j (hj.trans (good k hk).2))
  omega

/-- At most one positive value is excluded by each upper-left corner of a rectangle. -/
theorem entry_upper {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (n k : ℕ) :
    S n k ≤ n*k+1 := by
  classical
  by_cases nz : n=0
  · subst n; simp [h.2.1]
  by_cases kz : k=0
  · subst k; simp [h.1]
  let pairs := range n ×ˢ range k
  let excluded (ij : ℕ × ℕ) := S ij.1 k + S n ij.2 - S ij.1 ij.2
  by_contra! large
  have sub : Icc 1 (n*k+1) ⊆ pairs.image excluded := by
    intro v hv
    obtain ⟨vlo,vhi⟩ := mem_Icc.mp hv
    have bad : ∃ i<n, ∃ j<k, v+S i j = S i k+S n j := by
      by_contra! clean
      have := (h.2.2 n k (by omega) (by omega)).2 ⟨vlo,clean⟩
      omega
    obtain ⟨i,hi,j,hj,e⟩ := bad
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,
      by dsimp [excluded]; omega⟩
  have card := (card_le_card sub).trans (card_image_le (f:=excluded))
  simp [pairs, card_product] at card

/-- In one fixed donor row the exact blocking relation is a partial matching in both
coordinates. Incoming uniqueness is precisely the no-additive-rectangle condition. -/
theorem blocker_matching {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {i n : ℕ}
    (hi : 1 ≤ i) (hin : i < n) (v : ℕ) :
    (∀ j k l, v+S i j=S i k+S n j → v+S i j=S i l+S n j → k=l) ∧
    (∀ j l k, v+S i j=S i k+S n j → v+S i l=S i k+S n l → j=l) := by
  constructor
  · intro j k l ek el
    exact row_inj h hi (by omega)
  · have distinct (a b : ℕ) (ab : a<b) : S n b+S i a ≠ S i b+S n a :=
      (h.2.2 n b (by omega) (by omega)).1.2 i hin a ab
    intro j l k ej el
    rcases lt_trichotomy j l with near|same|far
    · have := distinct j l near; omega
    · exact same
    · have := distinct l j far; omega

/-- A missing output forces a single finite interval of roots to cover every larger
finite prefix by strictly forward paths. All these paths start after any chosen cutoff
B, and each donor row decreases by at least C on its edge. -/
theorem missing_root_cover {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {n v : ℕ}
    (hn : 1≤n) (hv : 0<v) (miss : ∀ k, S n k ≠ v) (B C : ℕ) :
    ∃ K ≥ B, ∀ T k : ℕ, B ≤ k → k ≤ T → ∃ a ∈ Ico B K,
      Relation.ReflTransGen (fun j l : ℕ => B≤j ∧ j<l ∧ l≤T ∧ v+C≤S n j ∧
        ∃ i ∈ Ico 2 n, v+S i j=S i l+S n j) a k := by
  classical
  obtain ⟨J,far⟩ := eventually_atTop.mp ((escapes h hn).eventually_ge_atTop (v+C))
  let L := max B J
  have outside : ∀ᶠ k : ℕ in atTop, ∀ i ∈ Ico 2 n, ∀ j ∈ range L, v+S i j<S i k := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Filter.eventually_all_finset]
    intro j _
    exact (escapes h (show 1 ≤ i by have := (mem_Ico.mp hi).1; omega)).eventually_gt_atTop _
  obtain ⟨U,late⟩ := eventually_atTop.mp (outside.and (witnesses h hn hv miss 0))
  let K := max B U
  refine ⟨K,le_max_left _ _,?_⟩
  intro T k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro Bk kT
    by_cases early : k<K
    · exact ⟨k,mem_Ico.mpr ⟨Bk,early⟩,Relation.ReflTransGen.refl⟩
    obtain ⟨old,i,j,il,iu,jk,_,eq⟩ := late k (by dsimp [K] at early; omega)
    have good := mem_Ico.mpr ⟨il,iu⟩
    have jL : L≤j := by
      by_contra! small
      have := old i good j (mem_range.mpr small)
      omega
    have Bj : B≤j := (le_max_left B J).trans jL
    have val := far j ((le_max_right B J).trans jL)
    obtain ⟨a,ha,path⟩ := ih j jk Bj (jk.le.trans kT)
    exact ⟨a,ha,path.tail ⟨Bj,jk,kT,val,i,good,eq⟩⟩

/-- Effective hitting times for rows three and four, and the conditional
count in row five, all for the exact array defined by the paper's algorithm. -/
theorem quantitative (S0 : ℕ → ℕ → ℕ) (h0 : IsSumArray S0) :
    (∀ v, ∃ k ≤ 6*v+2, S0 3 k-1=v) ∧
    (∀ v, ∃ k ≤ 100^(4*v+1), S0 4 k-1=v) ∧
    (∀ v : ℕ, 0<v → (∀ k, S0 5 k ≠ v) → ∀ C : ℕ, ∃ K : ℕ, ∀ T : ℕ,
      T ≤ K+(((Ico 2 5 ×ˢ range T).filter (fun ij : ℕ × ℕ => S0 5 ij.2+C ≤ S0 ij.1 ij.2)).filter
      (fun ij => (ij.1=2 → 9*ij.2+16*S0 5 ij.2 ≤ 16*(v+S0 2 ij.2)+33) ∧
        (ij.1=3 → ij.2+6*S0 5 ij.2 ≤ 6*(v+S0 3 ij.2)+2))).card) := by
  classical
  let used (S : ℕ → ℕ → ℕ) (k x : ℕ) : Prop := ∃ j<k, S 2 j=x
  let shifted (S : ℕ → ℕ → ℕ) (k x : ℕ) : Prop := ∃ j<k, S 2 j+k=x+j

  /- The shifted forbidden values form one interval of k integers. Every
  positive integer below its lower endpoint minus one already occurs. -/
  let profile (S : ℕ → ℕ → ℕ) (k y : ℕ) : Prop :=
    1 ≤ y ∧ (∀ x, 1 ≤ x → x < y → used S k x) ∧
      ∀ x, shifted S k x ↔ (y < x ∧ x ≤ y+k)

  have choice_two {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {k : ℕ} (hk : 1≤k) :
      IsLeast {x | 1≤x ∧ ¬used S k x ∧ ¬shifted S k x} (S 2 k) := by
    have g := h.2.2 2 k (by decide) hk
    have eq : {x | 1≤x ∧ ¬used S k x ∧ ¬shifted S k x} =
        {v : ℕ | 1≤v ∧ ∀ i<2, ∀ j<k, v+S i j ≠ S i k+S 2 j} := by
      ext x
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _)
      constructor
      · rintro ⟨p,un,sh⟩
        refine ⟨p,?_⟩
        intro i hi j hj e
        rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
        · rw [h.2.1,h.2.1] at e
          exact un ⟨j,hj,by omega⟩
        · rw [first h j,first h k] at e
          exact sh ⟨j,hj,by omega⟩
      · rintro ⟨p,e⟩
        refine ⟨p,?_,?_⟩
        · rintro ⟨j,hj,eq⟩
          have z := e 0 (by decide) j hj
          rw [h.2.1,h.2.1,eq] at z
          omega
        · rintro ⟨j,hj,eq⟩
          have z := e 1 (by decide) j hj
          rw [first h j,first h k] at z
          omega
    rw [eq]
    exact g

  have next_two {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {k y : ℕ}
      (hk : 1≤k) (pf : profile S k y) :
      (used S k y → S 2 k=y+k+1) ∧ (¬used S k y → S 2 k=y) ∧
        (∀ j<k, S 2 j < y+k) := by
    obtain ⟨p,small,iv⟩ := pf
    have g := choice_two h hk
    have earlier (j : ℕ) (hj : j<k) : S 2 j < y+k := by
      have ee := ((iv (S 2 j+(k-j))).mp ⟨j,hj,by omega⟩).2
      omega
    have lb : y ≤ S 2 k := by
      by_contra! smallK
      exact g.1.2.1 (small _ g.1.1 smallK)
    refine ⟨?_,?_,earlier⟩
    · intro uy
      have ne : S 2 k ≠ y := fun ee => g.1.2.1 (ee ▸ uy)
      have outside := mt (iv (S 2 k)).mpr g.1.2.2
      have ub : S 2 k ≤ y+k+1 := by
        refine g.2 ⟨by omega,?_,?_⟩
        · rintro ⟨j,hj,ej⟩
          have := earlier j hj
          omega
        · intro e
          have := (iv _).mp e
          omega
      omega
    · intro none
      have ub := g.2 (show y ∈ {x | 1≤x ∧ ¬used S k x ∧ ¬shifted S k x} from
        ⟨p,none,fun e => (Nat.lt_irrefl _) ((iv y).mp e).1⟩)
      exact le_antisymm ub lb

  have advance {S : ℕ → ℕ → ℕ} {k y : ℕ} (pf : profile S k y) :
      (S 2 k=y → profile S (k+1) y) ∧
      (used S k y → S 2 k=y+k+1 → profile S (k+1) (y+1)) := by
    obtain ⟨p,small,iv⟩ := pf
    have shift (x : ℕ) : shifted S (k+1) x ↔
        x=S 2 k+1 ∨ (0<x ∧ shifted S k (x-1)) := by
      constructor
      · rintro ⟨j,hj,eq⟩
        by_cases e : j=k
        · subst j; left; omega
        · exact Or.inr ⟨by omega,⟨j,by omega,by omega⟩⟩
      · rintro (rfl|⟨xp,j,hj,eq⟩)
        · exact ⟨k,by omega,by omega⟩
        · exact ⟨j,by omega,by omega⟩
    have incl (x : ℕ) (hh : used S k x) : used S (k+1) x := by
      obtain ⟨j,hj,e⟩ := hh
      exact ⟨j,by omega,e⟩
    constructor
    · intro low
      refine ⟨p,fun x px xy => incl x (small x px xy),?_⟩
      intro x
      rw [shift,iv,low]
      omega
    · intro seen high
      refine ⟨by omega,?_,?_⟩
      · intro x px xy
        by_cases e : x=y
        · exact incl x (e ▸ seen)
        · exact incl x (small x px (by omega))
      · intro x
        rw [shift,iv,high]
        omega

  have profiles {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (t : ℕ) :
      ∃ y, profile S (t+1) y := by
    classical
    induction t with
    | zero =>
      refine ⟨1,by decide,fun _ _ hh => by omega,?_⟩
      intro x
      constructor
      · rintro ⟨j,hj,e⟩
        have z : j=0 := by omega
        subst j
        rw [h.1] at e
        omega
      · rintro ⟨a,b⟩
        exact ⟨0,by decide,by rw [h.1]; omega⟩
    | succ t ih =>
      obtain ⟨y,pf⟩ := ih
      have nc := next_two h (by omega) pf
      have ad := advance pf
      by_cases isUsed : used S (t+1) y
      · exact ⟨y+1,ad.2 isUsed (nc.1 isUsed)⟩
      · exact ⟨y,ad.1 (nc.2.1 isUsed)⟩

  /- Every pair of consecutive columns contains a running record of row two.
  The interval description refines the two cases of Lemma 5.5 of
  Bárcena-Petisco et al., without requiring the explicit Beatty formula. -/
  have row_two_record_pair {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (k : ℕ) :
      (∀ j<k, S 2 j ≤ S 2 k) ∨ (∀ j<k+1, S 2 j ≤ S 2 (k+1)) := by
    rcases k with _|t
    · exact Or.inl (fun _ hj => by omega)
    obtain ⟨y,pf⟩ := profiles h t
    have nc := next_two h (by omega) pf
    by_cases isUsed : used S (t+1) y
    · left
      intro j hj
      have prev := nc.2.2 j hj
      rw [nc.1 isUsed]; omega
    · right
      have eq := nc.2.1 isUsed
      have newpf := (advance pf).1 eq
      have seen : used S (t+1+1) y := ⟨t+1,by omega,eq⟩
      have next := next_two h (by omega) newpf
      intro j hj
      have prev := next.2.2 j hj
      rw [next.1 seen]; omega
  let marker (S : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
    Nat.rec (motive:=fun _ => ℕ) 1 (fun u y => @ite ℕ (used S (u+1) y) (Classical.propDecidable _) (y+1) y) t
  let highAt (S : ℕ → ℕ → ℕ) (t : ℕ) : Prop := used S (t+1) (marker S t)

  let highDec (S : ℕ → ℕ → ℕ) (t : ℕ) : Decidable (highAt S t) := Classical.propDecidable _
  let lowDec (S : ℕ → ℕ → ℕ) (t : ℕ) : Decidable (¬highAt S t) := Classical.propDecidable _

  have marker_step (S : ℕ → ℕ → ℕ) (t : ℕ) :
      marker S (t+1)=marker S t + @ite ℕ (highAt S t) (Classical.propDecidable _) 1 0 := by
    classical
    rcases Classical.em (used S (t+1) (marker S t)) with e|e
    · change (@ite ℕ (used S (t+1) (marker S t)) (Classical.propDecidable _) (marker S t+1) (marker S t)) = _
      rw [if_pos e, if_pos (show highAt S t from e)]
    · change (@ite ℕ (used S (t+1) (marker S t)) (Classical.propDecidable _) (marker S t+1) (marker S t)) = _
      rw [if_neg e, if_neg (show ¬ highAt S t from e)]
      omega

  have marker_profile {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (t : ℕ) :
      profile S (t+1) (marker S t) := by
    classical
    induction t with
    | zero =>
      refine ⟨by change 1≤1; decide,fun x _ hh => by change x<1 at hh; omega,?_⟩
      intro x
      change shifted S 1 x ↔ (1<x ∧ x≤1+1)
      constructor
      · rintro ⟨j,hj,e⟩
        have z : j=0 := by omega
        subst j; rw [h.1] at e; omega
      · rintro ⟨a,b⟩
        exact ⟨0,by decide,by rw [h.1]; omega⟩
    | succ t ih =>
      have nc := next_two h (by omega) ih
      have ad := advance ih
      rw [marker_step]
      rcases Classical.em (highAt S t) with u|u
      · simp only [if_pos u]; exact ad.2 u (nc.1 u)
      · simp only [if_neg u,Nat.add_zero]; exact ad.1 (nc.2.1 u)

  have high_record {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {t : ℕ} (hi : highAt S t) :
      ∀ j<t+1, S 2 j < S 2 (t+1) := by
    have nc := next_two h (by omega) (marker_profile h t)
    intro j hj
    have prev := nc.2.2 j hj
    rw [nc.1 hi]; omega

  have low_displacement {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {t : ℕ} (lo : ¬highAt S t) :
      ∀ j<t+1, S 2 (t+1)+j ≤ S 2 j+(t+1) := by
    have pf := marker_profile h t
    have eq := (next_two h (by omega) pf).2.1 lo
    intro j hj
    have iv := (pf.2.2 (S 2 j+(t+1-j))).mp ⟨j,hj,by omega⟩
    omega

  let highs (S : ℕ → ℕ → ℕ) (t : ℕ) : Finset ℕ := by
    classical exact @Finset.filter ℕ (highAt S) (fun _ => Classical.propDecidable _) (range t)
  let lows (S : ℕ → ℕ → ℕ) (t : ℕ) : Finset ℕ := by
    classical exact @Finset.filter ℕ (fun i => ¬highAt S i) (fun _ => Classical.propDecidable _) (range t)

  have marker_count (S : ℕ → ℕ → ℕ) (t : ℕ) : marker S t = (highs S t).card+1 := by
    classical
    induction t with
    | zero => simp [marker,highs]
    | succ t ih =>
      have st := marker_step S t
      have ct : (highs S (t+1)).card=(highs S t).card+(@ite ℕ (highAt S t) (Classical.propDecidable _) 1 0) := by
        simp only [highs,Finset.range_add_one,Finset.filter_insert]
        rcases Classical.em (highAt S t) with e|e <;> simp [e]
      omega

  have count_split (S : ℕ → ℕ → ℕ) (t : ℕ) : (highs S t).card + (lows S t).card = t := by
    classical
    simpa [highs,lows] using (@Finset.card_filter_add_card_filter_not ℕ (range t) (highAt S) (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _))

  have marker_mono (S : ℕ → ℕ → ℕ) : Monotone (marker S) := by
    apply monotone_nat_of_le_succ
    intro t
    rw [marker_step]
    omega

  have marker_upper (S : ℕ → ℕ → ℕ) (t : ℕ) : marker S t ≤ t+1 := by
    classical
    have := count_split S t
    rw [marker_count]
    omega

  have low_small {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {j t : ℕ}
      (hj : j∈lows S t) : S 2 (j+1) ≤ marker S t := by
    classical
    obtain ⟨jj,lo⟩ := mem_filter.mp hj
    have eq := (next_two h (by omega) (marker_profile h j)).2.1 lo
    rw [eq]
    exact marker_mono S (mem_range.mp jj).le

  have count_small {S : ℕ → ℕ → ℕ} (h : IsSumArray S)
      {E : Finset ℕ} {b : ℕ} (small : ∀ j ∈ E, S 2 (j+1) ≤ b) : E.card ≤ b := by
    have count := Finset.card_le_card_of_injOn (s:=E) (t:=Icc 1 b) (fun j => S 2 (j+1))
      (fun j hj => mem_Icc.mpr ⟨pos h,small j hj⟩)
      (fun a _ b _ e => by have := row_inj h (by decide : 1≤2) e; omega)
    simpa using count

  /- All low outputs up to t and all early high outputs belong to a single
  short interval. Distinctness leaves a linear excess of high columns. -/
  have low_budget {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (t : ℕ) :
      16*(lows S t).card ≤ 7*t+24 := by
    classical
    have bound (t : ℕ) : (lows S t).card ≤ marker S t := count_small h (fun _ hj => low_small h hj)
    have crude (t : ℕ) : t ≤ 2*(highs S t).card+1 := by
      have := bound t
      rw [marker_count] at this
      have := count_split S t
      omega
    let u := (t-3)/4
    have big := crude t
    have inc (j : ℕ) (hj : j∈highs S u) : S 2 (j+1) ≤ marker S t := by
      obtain ⟨jj,hi⟩ := mem_filter.mp hj
      have ju := mem_range.mp jj
      have eq := (next_two h (by omega) (marker_profile h j)).1 hi
      have up := marker_upper S j
      rw [marker_count]
      dsimp [u] at ju
      omega
    have both : ((lows S t) ∪ (highs S u)).card ≤ marker S t := by
      apply count_small h
      intro j hj
      exact (mem_union.mp hj).elim (low_small h) (inc j)
    have dis : Disjoint (lows S t) (highs S u) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      exact (mem_filter.mp hj).2 (mem_filter.mp hj').2
    rw [card_union_of_disjoint dis, marker_count] at both
    have little := crude u
    have split := count_split S t
    dsimp [u] at little both
    omega
  let lead3 (S : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
    (range (t+1)).sup (fun j => S 3 j - (j+1))

  have lead3_cap (S : ℕ → ℕ → ℕ) {j t : ℕ} (hj : j≤t) :
      S 3 j ≤ (j+1)+lead3 S t := by
    have := Finset.le_sup (f:=fun j => S 3 j-(j+1)) (mem_range.mpr (by omega : j<t+1))
    change S 3 j-(j+1) ≤ lead3 S t at this
    omega

  have lead3_step (S : ℕ → ℕ → ℕ) (t : ℕ) :
      lead3 S (t+1) = max (S 3 (t+1)-(t+2)) (lead3 S t) := by
    simp [lead3,Finset.range_add_one,Finset.sup_insert]

  have lead3_mono (S : ℕ → ℕ → ℕ) : Monotone (lead3 S) := by
    apply monotone_nat_of_le_succ
    intro t; rw [lead3_step]; exact le_max_right _ _

  /- On a low branch of row two all row-two shifts are dominated by the
  shift from the identity row. The largest displacement in row three can
  therefore increase by at most one at this step. -/
  have low_lead_step {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {t : ℕ} (lo : ¬highAt S t) :
      lead3 S (t+1) ≤ lead3 S t+1 := by
    let k := t+1
    have u : S 3 k ≤ (k+1)+lead3 S t+1 := by
      apply (h.2.2 3 k (by decide) (by dsimp [k]; omega)).2
      refine ⟨by omega,?_⟩
      intro i hi j hj
      have jt : j≤t := by dsimp [k] at hj; omega
      have cap := lead3_cap S jt
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · rw [h.2.1,h.2.1]; omega
      · rw [first h j,first h k]; omega
      · have low := low_displacement h lo j hj
        change S 2 k+j ≤ S 2 j+k at low
        omega
    dsimp [k] at u
    rw [lead3_step,max_le_iff]; omega

  have high_lead_record {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {t : ℕ}
      (hi : highAt S t) (inc : lead3 S t < lead3 S (t+1)) :
      ∀ i∈Ico 1 4, ∀ j<t+1, S i j ≤ S i (t+1) := by
    intro i ii j hj
    obtain ⟨il,iu⟩ := mem_Ico.mp ii
    rcases (show i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl
    · rw [first h j,first h (t+1)]; omega
    · exact (high_record h hi j hj).le
    · have cap := lead3_cap S (show j≤t by omega)
      rw [lead3_step] at inc
      omega

  have lows_step (S : ℕ → ℕ → ℕ) (t : ℕ) :
      (lows S (t+1)).card=(lows S t).card+(by classical exact @ite ℕ (highAt S t) (Classical.propDecidable _) 0 1) := by
    classical
    simp only [lows,Finset.range_add_one,Finset.filter_insert]
    rcases Classical.em (highAt S t) with e|e <;> simp [e]

  /- From any starting column K, the next simultaneous record occurs
  before 16 times the current maximal displacement plus a linear error. -/
  have fourth_record {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (K : ℕ) :
      ∃ t ≥ K, t ≤ 16*(lead3 S K+K+3) ∧ highAt S t ∧ lead3 S t < lead3 S (t+1) := by
    classical
    let T := 16*(lead3 S K+K+3)
    apply Classical.byContradiction
    intro no
    push Not at no
    have bound (t : ℕ) (ht : t ≤ T) : lead3 S t ≤ lead3 S K + (lows S t).card := by
      induction t with
      | zero =>
        have := lead3_mono S (show 0≤K by omega)
        omega
      | succ t ih =>
        by_cases small : t<K
        · have := lead3_mono S (show t+1≤K by omega)
          omega
        have old := ih (by omega)
        rw [lows_step]
        rcases Classical.em (highAt S t) with high|high
        · rw [if_pos high]
          have skip := no t (by omega) (by change t≤T; omega) high
          omega
        · rw [if_neg high]
          have step := low_lead_step h high
          omega
    have cap := bound T le_rfl
    have low := low_budget h T
    have large := displacement_max_lower h (n:=3) (by decide) (T+1) (lead3 S T)
      (fun j hj => by have := lead3_cap S (show j≤T by omega); omega)
    dsimp [T] at low cap large
    omega
  /- The inverse of Algorithm 1 row 3 has the linear bound 6v+2
  for the zero-based values v in the authors' normalization. -/
  have third_row_linear {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (v : ℕ) :
      ∃ k ≤ 6*v+2, S 3 k - 1 = v := by
    obtain ⟨k,hk,eq⟩ := third_row_linear_of_records h (row_two_record_pair h)
      (by omega : 0 < v+1)
    exact ⟨k,by omega,by omega⟩

  have third_row_lower {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (k : ℕ) :
      k ≤ 6*(S 3 k - 1)+2 := by
    obtain ⟨j,hj,e⟩ := third_row_linear h (S 3 k - 1)
    have b1 := pos h (n:=3) (k:=k)
    have b2 := pos h (n:=3) (k:=j)
    have same := row_inj h (by decide : 1≤3) (by omega : S 3 j=S 3 k)
    simpa [same] using hj
  have lead3_upper {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (K : ℕ) :
      lead3 S K ≤ 2*K := by
    apply Finset.sup_le
    intro j hj
    have jK := mem_range.mp hj
    have bound := entry_upper h 3 j
    omega

  /- Every zero-based value v occurs within the first 100^(4v+1)+1 columns of row four. -/
  have fourth_row_bound {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (v : ℕ) :
      ∃ k ≤ 100^(4*v+1), S 4 k - 1 = v := by
    classical
    have next (K : ℕ) : ∃ k > K, k+1 ≤ 100*(K+1) ∧
        ∀ i∈Ico 1 4, ∀ j<k, S i j ≤ S i k := by
      obtain ⟨t,lo,hi,high,inc⟩ := fourth_record h K
      have le := lead3_upper h K
      exact ⟨t+1,by omega,by omega,high_lead_record h high inc⟩
    choose r hr hr' record using next
    let f (l : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ prev => r prev) l
    have step (l : ℕ) : f (l+1)=r (f l) := rfl
    have mono : StrictMono f := strictMono_nat_of_lt_succ (fun l => by rw [step]; exact hr _)
    have bound (l : ℕ) : f l+1 ≤ 100^l := by
      induction l with
      | zero => change 1 ≤ 1; exact le_rfl
      | succ l ih =>
        rw [step,pow_succ]
        have := hr' (f l)
        omega
    let N := 4*v+1
    let R := (range N).image (fun l => f (l+1))
    have inj : Function.Injective (fun l => f (l+1)) :=
      fun _ _ eq => Nat.succ.inj (mono.injective eq)
    have sz : R.card=N := by simp [R,card_image_of_injective _ inj]
    have good {k : ℕ} (hk : k∈R) :
        (1≤k ∧ ∀ i∈Ico 1 4, ∀ j<k, S i j≤S i k) ∧ k ≤ 100^N := by
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
      have lN : l < N := mem_range.mp hl
      have upper := bound (l+1)
      have b := Nat.pow_le_pow_right (by decide : 0<100) (show l+1≤N by omega)
      refine ⟨⟨?_,?_⟩,by omega⟩
      · have := hr (f l); rw [step]; omega
      · rw [step]; exact record _
    by_contra! miss
    have budget := finite_record_budget h (n:=4) (by decide) (v:=v+1) (by omega) R
      (fun _ hk => (good hk).1) (fun k hk j hj eq => (miss j (hj.trans (good hk).2)) (by omega))
    dsimp [N] at sz
    omega
  let supply (S : ℕ → ℕ → ℕ) (n C T : ℕ) : Finset (ℕ × ℕ) :=
    ((Ico 2 n) ×ˢ range T).filter (fun ij => S n ij.2+C ≤ S ij.1 ij.2)
  /- The second row has a uniform positive lower slope. -/
  have second_lower {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (k : ℕ) :
      9*k ≤ 16*(S 2 k-1)+33 := by
    rcases k with _|t
    · omega
    have nc := next_two h (by omega) (marker_profile h t)
    have lb : marker S t ≤ S 2 (t+1) := by
      rcases Classical.em (highAt S t) with e|e
      · rw [nc.1 e]; omega
      · exact (nc.2.1 e).ge
    rw [marker_count] at lb
    have := low_budget h t
    have := count_split S t
    omega

  /- Candidate pairs for a missing value of the fifth row. The two linear
  tests use the inverse bounds already proved for rows two and three. -/
  let fifthSupply (S : ℕ → ℕ → ℕ) (v C T : ℕ) : Finset (ℕ × ℕ) :=
    (supply S 5 C T).filter fun ij =>
      (ij.1=2 → 9*ij.2+16*S 5 ij.2 ≤ 16*(v+S 2 ij.2)+33) ∧
      (ij.1=3 → ij.2+6*S 5 ij.2 ≤ 6*(v+S 3 ij.2)+2)

  have missing_fifth {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {v : ℕ}
      (hv : 0<v) (miss : ∀ k, S 5 k ≠ v) (C : ℕ) :
      ∃ K : ℕ, ∀ T : ℕ, T ≤ K+(fifthSupply S v C T).card := by
    classical
    obtain ⟨K,ev⟩ := eventually_atTop.mp (witnesses h (by decide : 1≤5) hv miss C)
    refine ⟨K,fun T => ?_⟩
    have avail (k : ℕ) (hk : k∈Ico K T) :
        ∃ ij ∈ fifthSupply S v C T, v+S ij.1 ij.2=S ij.1 k +S 5 ij.2 := by
      obtain ⟨i,j,lo,hi,hj,d,e⟩ := ev k (mem_Ico.mp hk).1
      refine ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨lo,hi⟩,mem_range.mpr (hj.trans (mem_Ico.mp hk).2)⟩,d⟩,?_⟩,e⟩
      constructor
      · rintro (rfl : i=2)
        change 9*j+16*S 5 j ≤ 16*(v+S 2 j)+33
        have := second_lower h k
        omega
      · rintro (rfl : i=3)
        change j+6*S 5 j ≤ 6*(v+S 3 j)+2
        have := third_row_lower h k
        omega
    choose w belongs rel using avail
    let f (k : ↥(Ico K T)) : ↥(fifthSupply S v C T) := ⟨w k k.2,belongs k k.2⟩
    have inj : Function.Injective f := by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ e
      have eq : w a ha = w b hb := congrArg Subtype.val e
      have ea := rel a ha
      have eb := rel b hb
      rw [eq] at ea
      have bound := (mem_Ico.mp (mem_product.mp (mem_filter.mp (mem_filter.mp (belongs b hb)).1).1).1).1
      have ab : S (w b hb).1 a = S (w b hb).1 b := Nat.add_right_cancel (ea.symm.trans eb)
      exact Subtype.ext (row_inj h (by omega : 1 ≤ (w b hb).1) ab)
    have le := card_le_card_of_injective inj
    rw [Nat.card_Ico] at le
    omega
  exact ⟨third_row_linear h0, fourth_row_bound h0, fun _ hp miss C => missing_fifth h0 hp miss C⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402170.main := by
  intro five graphs S h n
  have q := quantitative S h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    constructor
    · intro a b eq
      have := pos h (n:=n) (k:=a)
      have := pos h (n:=n) (k:=b)
      dsimp at eq
      exact row_inj h hn (by omega)
    · intro x
      by_cases r1 : n=1
      · subst n; exact ⟨x,by change S 1 x-1=x; rw [first h]; omega⟩
      by_cases r3 : n=3
      · subst n; obtain ⟨k,_,e⟩ := q.1 x; exact ⟨k,e⟩
      by_cases r4 : n=4
      · subst n; obtain ⟨k,_,e⟩ := q.2.1 x; exact ⟨k,e⟩
      by_contra missing
      let v := x+1
      have vp : 0<v := by dsimp [v]; omega
      have miss : ∀ k, S n k ≠ v := fun k e => missing ⟨k,by change S n k-1=x; dsimp [v] at e; omega⟩
      by_cases r2 : n=2
      · subst n
        obtain ⟨k,hk⟩ := (witnesses h (by decide : 1≤2) vp miss 0).exists
        obtain ⟨i,j,il,iu,_⟩ := hk
        omega
      by_cases r5 : n=5
      · subst n
        obtain ⟨C,deficit⟩ := five S h v vp
        obtain ⟨K,full⟩ := q.2.2 v vp miss C
        obtain ⟨T,below⟩ := deficit K
        exact below.not_ge (full T)
      have prev (i : ℕ) (ip : 1 ≤ i) (lt : i < n) := (ih i lt ip).2
      obtain ⟨B,C,uncovered⟩ := graphs S h n (by omega) prev v vp
      obtain ⟨K,large,coverage⟩ := missing_root_cover h hn vp miss B C
      obtain ⟨T,k,bk,kt,fail⟩ := uncovered K large
      obtain ⟨a,ar,path⟩ := coverage T k bk kt
      exact fail a ar path

end OMA.R_oeis_a402170_R1
