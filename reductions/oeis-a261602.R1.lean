import OMAStatements.S_oeis_a261602

/-!
# OEIS A261602 and the factorial weights of subsets of an array

The order count has an exact expression as a sum over sets of k cells.
Each selected row and each complementary column contributes a factorial.
The reduction proves this identity, positivity, transpose symmetry, and the
implication from log concavity and strict log concavity at the center to
the original assertion. MathOverflow 214941 gives the question and earlier
generating-function work of Gjergji Zaimi and Max Alekseyev.
-/

namespace OrderedPairs

/-- Independent permutations within each value of a label account for its ties. -/
theorem splitPerm {X G : Type*} (grade : X → G) :
    Nonempty ({p : Equiv.Perm X // ∀ x, grade (p x)=grade x} ≃
    ((g : G) → Equiv.Perm {x : X // grade x=g})) := by
  refine ⟨{ toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }⟩
  · intro p g
    exact
      { toFun := fun x => ⟨p.val x, (p.property x).trans x.property⟩
        invFun := fun y => ⟨p.val.symm y, by
          rw [← p.property (p.val.symm y), p.val.apply_symm_apply]
          exact y.property⟩
        left_inv := fun x => Subtype.ext (p.val.symm_apply_apply _)
        right_inv := fun y => Subtype.ext (p.val.apply_symm_apply _) }
  · exact fun f => ⟨Equiv.ofFiberEquiv f, Equiv.ofFiberEquiv_map f⟩
  · intro p; apply Subtype.ext; ext x; rfl
  · intro f
    funext g
    ext ⟨x,h⟩
    subst g
    rfl

theorem sorted_card {X G : Type*} [Fintype X] [Fintype G] [LinearOrder G]
    {N : ℕ} (index : Fin N ≃ X) (grade : X → G) :
    {p : Fin N ≃ X | Monotone (grade ∘ p)}.ncard =
    ∏ g : G, (Nat.card {x : X // grade x=g}).factorial := by
  classical
  let q : Fin N ≃ X := (Tuple.sort (grade ∘ index)).trans index
  have hq : Monotone (grade ∘ q) := Tuple.monotone_sort (grade ∘ index)
  have unique (p : Fin N ≃ X) (hp : Monotone (grade ∘ p)) (i : Fin N) :
      grade (p i)=grade (q i) := by
    let σ : Equiv.Perm (Fin N) := p.trans q.symm
    have hσ : Monotone ((grade ∘ q) ∘ σ) := by simpa [σ,Function.comp_def] using hp
    have h := Tuple.unique_monotone (σ:=σ) (τ:=Equiv.refl _) hσ hq
    simpa [σ,Function.comp_def] using congrFun h i
  let e : {p : Fin N ≃ X // Monotone (grade ∘ p)} ≃
      {p : Equiv.Perm X // ∀ x, grade (p x)=grade x} :=
    { toFun := fun p => ⟨q.symm.trans p.val, fun x => by
        simpa using unique p.val p.property (q.symm x)⟩
      invFun := fun u => ⟨q.trans u.val, fun i j hij => by
        change grade (u.val (q i)) ≤ grade (u.val (q j))
        rw [u.property, u.property]
        exact hq hij⟩
      left_inv := fun p => by apply Subtype.ext; ext i; simp
      right_inv := fun u => by apply Subtype.ext; ext x; simp }
  change Nat.card {p : Fin N ≃ X // Monotone (grade ∘ p)} = _
  obtain ⟨parts⟩ := splitPerm grade
  rw [Nat.card_congr (e.trans parts), Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm]

end OrderedPairs

namespace OrderedPairs
open OMA.S_oeis_a261602

section Labels
variable {n : ℕ} (S : Finset (Fin n × Fin n)) (label : Fin n × Fin n → Fin (n+n))

theorem label_lt_iff (rule : ∀ x, (label x).val=if x∈S then x.1.val else n+x.2.val)
    (x : Fin n × Fin n) : (label x).val < n ↔ x∈S := by
  by_cases h : x∈S <;> simp [rule,h]

theorem ordered_iff (rule : ∀ x, (label x).val=if x∈S then x.1.val else n+x.2.val) {k : ℕ} (hs : S.card=k)
    (p : Fin (n*n) ≃ Fin n × Fin n) :
    Monotone (label ∘ p) ↔ (admissible k p ∧ ∀ i : Fin (n*n), p i ∈ S ↔ i.val<k) := by
  constructor
  · intro h
    let f := fun i : Fin (n*n) => (label (p i)).val
    have hf : Monotone f := fun _ _ hij => h hij
    have maps : (Finset.univ.filter (fun i : Fin (n*n) => f i<n)).map p.toEmbedding=S := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact (label_lt_iff S label rule _).mp (Finset.mem_filter.mp hi).2
      · intro hx
        apply Finset.mem_map.mpr
        have small : f (p.symm x)<n := by simpa [f] using ((label_lt_iff S label rule x).mpr hx)
        exact ⟨p.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,small⟩, p.apply_symm_apply _⟩
    have hcard : (Finset.univ.filter (fun i : Fin (n*n) => f i<n)).card=k :=
      (Finset.card_map _).symm.trans ((congrArg Finset.card maps).trans hs)
    have mem (i : Fin (n*n)) : p i∈S ↔ i.val<k := by
      rw [← label_lt_iff S label rule, ← hcard]
      exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone hf).symm
    refine ⟨⟨?_,?_⟩,mem⟩
    · intro i j hij hj
      have hi := (mem i).mpr (lt_trans hij hj)
      have hh := (mem j).mpr hj
      have hv : (label (p i)).val ≤ (label (p j)).val := h hij.le
      simpa [rule,hi,hh] using hv
    · intro i j hij hi
      have ii : p i∉S := fun v => (Nat.not_lt.mpr hi) ((mem i).mp v)
      have jj : p j∉S := fun v => (Nat.not_lt.mpr (hi.trans hij.le)) ((mem j).mp v)
      have hv : (label (p i)).val ≤ (label (p j)).val := h hij.le
      simpa [rule,ii,jj] using hv
  · rintro ⟨hp, mem⟩
    apply monotone_iff_forall_lt.mpr
    intro i j hij
    change (label (p i)).val ≤ (label (p j)).val
    by_cases hj : j.val<k
    · have ii := (mem i).mpr (lt_trans hij hj)
      have jj := (mem j).mpr hj
      simpa [rule,ii,jj] using (show (p i).1.val ≤ (p j).1.val from hp.1 i j hij hj)
    · have jj : p j∉S := fun v => hj ((mem j).mp v)
      by_cases hi : i.val<k
      · have ii := (mem i).mpr hi
        simp only [rule,if_pos ii,if_neg jj]
        have := (p i).1.isLt
        omega
      · have ii : p i∉S := fun v => hi ((mem i).mp v)
        simpa [rule,ii,jj] using (show (p i).2.val ≤ (p j).2.val from hp.2 i j hij (Nat.le_of_not_gt hi))

theorem fixed_subset_card (rule : ∀ x, (label x).val=if x∈S then x.1.val else n+x.2.val) {k : ℕ} (hs : S.card=k) :
    {p : Fin (n*n) ≃ Fin n × Fin n | admissible k p ∧ ∀ i : Fin (n*n), p i∈S ↔ i.val<k}.ncard =
    ∏ g : Fin (n+n), (Nat.card {x : Fin n × Fin n // label x=g}).factorial := by
  simpa only [(ordered_iff S label rule hs _).symm] using sorted_card finProdFinEquiv.symm label

end Labels

theorem block_weight {n k : ℕ} (S : Finset (Fin n × Fin n)) (hs : S.card=k) :
    {p : Fin (n*n) ≃ Fin n × Fin n | admissible k p ∧ ∀ i : Fin (n*n), p i∈S ↔ i.val<k}.ncard =
    (∏ i : Fin n, (S.filter fun x => x.1=i).card.factorial) *
    (∏ j : Fin n, (Sᶜ.filter fun x => x.2=j).card.factorial) := by
  let label (x : Fin n × Fin n) : Fin (n+n) :=
    if x∈S then ⟨x.1.val,by have := x.1.isLt; omega⟩
    else ⟨n+x.2.val,by have := x.2.isLt; omega⟩
  have rule (x) : (label x).val=if x∈S then x.1.val else n+x.2.val := by
    by_cases h : x∈S <;> simp [label,h]
  have size (g : Fin (n+n)) (T : Finset (Fin n × Fin n)) (ht : ∀ x, label x=g ↔ x∈T) :
      Nat.card {x : Fin n × Fin n // label x=g}=T.card := by
    have id : {x | label x=g}=(T : Set (Fin n × Fin n)) := Set.ext ht
    change {x | label x=g}.ncard=T.card
    rw [id]; simp
  rw [fixed_subset_card S label rule hs,Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    apply congrArg Nat.factorial
    apply size
    intro x
    rw [Fin.ext_iff, rule, Finset.mem_filter]
    by_cases h : x∈S
    · simp [h, Fin.ext_iff]
    · simp only [h,if_false,false_and,iff_false]
      change n+x.2.val≠i.val
      have := i.isLt
      omega
  · apply Finset.prod_congr rfl
    intro j _
    apply congrArg Nat.factorial
    apply size
    intro x
    rw [Fin.ext_iff, rule, Finset.mem_filter, Finset.mem_compl]
    by_cases h : x∈S
    · simp only [h,if_true,not_true_eq_false,false_and,iff_false]
      change x.1.val≠n+j.val
      have := x.1.isLt
      omega
    · simp [h, Fin.ext_iff, Nat.add_comm]

end OrderedPairs

namespace A261602
open OMA.S_oeis_a261602

theorem count_partition {n k : ℕ} (hk : k ≤ n*n) :
    count n k = ∑ S ∈ (Finset.univ : Finset (Fin n × Fin n)).powersetCard k,
      Set.ncard {p : Fin (n*n) ≃ Fin n × Fin n |
        admissible k p ∧ ∀ i, p i ∈ S ↔ i.val < k} := by
  classical
  let first (p : Fin (n*n) ≃ Fin n × Fin n) : Finset (Fin n × Fin n) :=
    Finset.univ.map
      { toFun := fun i : Fin k => p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin (n*n) => i.val) (p.injective h)) }
  have in_first (p : Fin (n*n) ≃ Fin n × Fin n) (i : Fin (n*n)) :
      p i ∈ first p ↔ i.val < k := by
    simp only [first, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j,hj⟩
      have h := congrArg (fun i : Fin (n*n) => i.val) (p.injective hj)
      exact h ▸ j.isLt
    · intro hi
      exact ⟨⟨i.val,hi⟩,rfl⟩
  have first_eq (p : Fin (n*n) ≃ Fin n × Fin n) (S : Finset (Fin n × Fin n)) :
      first p = S ↔ ∀ i, p i ∈ S ↔ i.val < k := by
    constructor
    · rintro rfl i
      exact in_first p i
    · intro h
      ext x
      obtain ⟨i,rfl⟩ := p.surjective x
      exact (in_first p i).trans (h i).symm
  let U : Finset (Fin (n*n) ≃ Fin n × Fin n) := Finset.univ.filter (admissible k)
  have extU : (U : Set (Fin (n*n) ≃ Fin n × Fin n)) = {p | admissible k p} := by
    ext p
    simp [U]
  have ht : ∀ p ∈ U, first p ∈
      (Finset.univ : Finset (Fin n × Fin n)).powersetCard k := by
    intro p _
    simp [first]
  rw [count, ← extU, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise ht]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [U, first_eq]

end A261602

namespace A261602
open OMA.S_oeis_a261602

theorem count_symmetry {n k : ℕ} (hk : k ≤ n*n) : count n k = count n (n*n-k) := by
  let reflect (p : Fin (n*n) ≃ Fin n × Fin n) : Fin (n*n) ≃ Fin n × Fin n :=
    ((Fin.revPerm.trans p).trans (Equiv.prodComm _ _)).trans
      (Fin.revPerm.prodCongr Fin.revPerm)
  have reflect_twice (p : Fin (n*n) ≃ Fin n × Fin n) : reflect (reflect p) = p := by
    ext i <;> simp [reflect, Fin.revPerm]
  have reflect_ok {j : ℕ} (hj : j ≤ n*n) {p : Fin (n*n) ≃ Fin n × Fin n}
      (hp : admissible j p) : admissible (n*n-j) (reflect p) := by
    constructor
    · intro i j hij hj
      change (p i.rev).2.rev ≤ (p j.rev).2.rev
      apply Fin.rev_le_rev.mpr
      apply hp.2 j.rev i.rev (Fin.rev_lt_rev.mpr hij)
      simp only [Fin.val_rev]
      omega
    · intro i j hij hi
      change (p i.rev).1.rev ≤ (p j.rev).1.rev
      apply Fin.rev_le_rev.mpr
      apply hp.1 j.rev i.rev (Fin.rev_lt_rev.mpr hij)
      simp only [Fin.val_rev]
      omega
  apply Set.ncard_congr'
  exact
    { toFun := fun p => ⟨reflect p.val, reflect_ok hk p.property⟩
      invFun := fun p => ⟨reflect p.val, by
        have h := reflect_ok (Nat.sub_le (n*n) k) p.property
        change admissible k (reflect p.val)
        simpa only [Nat.sub_sub_self hk] using h⟩
      left_inv := fun p => Subtype.ext (reflect_twice p.val)
      right_inv := fun p => Subtype.ext (reflect_twice p.val) }

theorem count_positive {n k : ℕ} (hk : k ≤ n*n) : 0 < count n k := by
  classical
  let M := n*n
  have bound : k ≤ M := hk
  let e : Fin k ⊕ Fin (M-k) ≃ Fin M :=
    { toFun
        | .inl i => ⟨i.val, by omega⟩
        | .inr i => ⟨k+i.val, by omega⟩
      invFun i := if h : i.val < k then .inl ⟨i.val,h⟩ else .inr ⟨i.val-k,by omega⟩
      left_inv := by
        intro v
        cases v with
        | inl i => simp [i.isLt]
        | inr i => simp
      right_inv := by
        intro i
        by_cases hi : i.val < k
        · simp [hi]
        · simp [hi, Nat.add_sub_of_le (Nat.le_of_not_gt hi)] }
  let base : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm
  let row (i : Fin k) := (base (e (.inl i))).1
  let col (i : Fin (n*n-k)) := (base (e (.inr i))).2
  let σ := Equiv.sumCongr (Tuple.sort row) (Tuple.sort col)
  let p : Fin (n*n) ≃ Fin n × Fin n := ((e.symm.trans σ).trans e).trans base
  unfold count
  apply (Set.ncard_pos (Set.toFinite _)).mpr
  refine ⟨p, ?_, ?_⟩
  · intro i j hij hj
    have hi : i.val < k := lt_trans hij hj
    let ii : Fin k := ⟨i.val,hi⟩
    let jj : Fin k := ⟨j.val,hj⟩
    have ei : i = e (.inl ii) := rfl
    have ej : j = e (.inl jj) := rfl
    rw [ei, ej]
    simpa [p, σ, row, Function.comp_def] using
      (Tuple.monotone_sort row (show ii ≤ jj from hij.le))
  · intro i j hij hi
    have hj : k ≤ j.val := hi.trans hij.le
    let ii : Fin (n*n-k) := ⟨i.val-k,by omega⟩
    let jj : Fin (n*n-k) := ⟨j.val-k,by omega⟩
    have ei : i = e (.inr ii) := Fin.ext (by change i.val = k + (i.val-k); omega)
    have ej : j = e (.inr jj) := Fin.ext (by change j.val = k + (j.val-k); omega)
    rw [ei, ej]
    have idx : ii ≤ jj := Nat.sub_le_sub_right hij.le k
    simpa [p, σ, col, Function.comp_def] using (Tuple.monotone_sort col idx)

/-- If a positive log-concave sequence ever decreases weakly, it continues to do so. -/
private theorem propagate {A : ℕ → ℕ} {k m : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (hp : ∀ j, k ≤ j → j ≤ m → 0 < A j)
    (hl : ∀ j, k ≤ j → j < m → A (j-1) * A (j+1) ≤ A j ^ 2)
    (hf : A k ≤ A (k-1)) : A m ≤ A (m-1) := by
  suffices ∀ j, k ≤ j → j ≤ m → A j ≤ A (j-1) from this m hkm le_rfl
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hkj hjm
    rcases eq_or_lt_of_le hkj with eq | gt
    · simpa only [← eq] using hf
    · have kj : k ≤ j := by omega
      have jm : j < m := by omega
      have drop := ih kj jm.le
      have chain := (Nat.mul_le_mul_right (A (j+1)) drop).trans (hl j kj jm)
      rw [pow_two] at chain
      simpa using (Nat.le_of_mul_le_mul_left chain (hp j kj jm.le))

theorem reduction
    (hl : ∀ n j : ℕ, 0<j → j<n*n → count n (j-1)*count n (j+1)≤count n j^2)
    (hc : ∀ n : ℕ, 2≤n → let m:=n*n/2
      count n (m-1)*count n (m+1)<count n m^2) : type_of% @OMA.S_oeis_a261602.main := by
  intro n k hn hk hkm
  have n2 : 2 ≤ n := by
    by_contra! e
    have : n = 1 := by omega
    subst n
    simp only [Nat.one_mul] at hkm
    omega
  let N := n*n
  let m := N/2
  have km : k ≤ m := by dsimp [m,N]; omega
  have mpos : 0 < m := by omega
  have mm : m < N := by dsimp [m] at *; omega
  have strict : count n (m-1) * count n (m+1) < count n m ^ 2 := hc n n2
  have center : count n (m-1) < count n m := by
    have sym := count_symmetry (n:=n) (k:=m+1) (show m+1 ≤ N by omega)
    have cases : N-(m+1) = m-1 ∨ N-(m+1) = m := by dsimp [m] at *; omega
    change count n (m+1) = count n (N-(m+1)) at sym
    rcases cases with h | h <;> rw [h] at sym <;> rw [sym,pow_two] at strict
    · by_contra! bad
      exact (not_lt_of_ge (Nat.mul_le_mul bad bad)) strict
    · by_contra! bad
      exact (not_lt_of_ge (Nat.mul_le_mul_right _ bad)) strict
  by_contra! drop
  exact center.not_ge (propagate hk km
    (fun j _ hj => count_positive (hj.trans mm.le))
    (fun j hj hm => hl n j (hk.trans_le hj) (hm.trans mm))
    drop)

end A261602


namespace OMA.R_oeis_a261602_R1
open OMA.S_oeis_a261602

theorem count_formula {n t : ℕ} (ht : t≤n*n) : count n t = ∑ S ∈ (Finset.univ : Finset (Fin n × Fin n)).powersetCard t,
      (∏ i : Fin n, (S.filter fun x => x.1=i).card.factorial) *
      (∏ j : Fin n, (Sᶜ.filter fun x => x.2=j).card.factorial) := by
  rw [A261602.count_partition ht]
  apply Finset.sum_congr rfl
  intro S hS
  exact OrderedPairs.block_weight S (Finset.mem_powersetCard.mp hS).2

/-- Log concavity for the factorial-weighted subset counts. -/
def H1 : Prop := ∀ n j : ℕ, 0<j → j<n*n →
  let A := fun t : ℕ => ∑ S ∈ (Finset.univ : Finset (Fin n × Fin n)).powersetCard t,
      (∏ i : Fin n, (S.filter fun x => x.1=i).card.factorial) *
      (∏ j : Fin n, (Sᶜ.filter fun x => x.2=j).card.factorial)
  A (j-1)*A (j+1)≤A j^2

/-- Strict log concavity at the middle subset size. -/
def H2 : Prop := ∀ n : ℕ, 2≤n →
  let A := fun t : ℕ => ∑ S ∈ (Finset.univ : Finset (Fin n × Fin n)).powersetCard t,
      (∏ i : Fin n, (S.filter fun x => x.1=i).card.factorial) *
      (∏ j : Fin n, (Sᶜ.filter fun x => x.2=j).card.factorial)
  let m:=n*n/2
  A (m-1)*A (m+1)<A m^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261602.main := by
  intro hl hc
  apply A261602.reduction
  · intro n j hj small
    rw [count_formula (n:=n) (t:=j-1) (by omega),count_formula (n:=n) (t:=j+1) (by omega),
      count_formula small.le]
    exact hl n j hj small
  · intro n hn
    let m := n*n/2
    change count n (m-1)*count n (m+1)<count n m^2
    have twice : 4≤n*n := Nat.mul_le_mul hn hn
    rw [count_formula (n:=n) (t:=m-1) (by dsimp [m]; omega),
      count_formula (n:=n) (t:=m+1) (by dsimp [m]; omega),
      count_formula (n:=n) (t:=m) (by dsimp [m]; omega)]
    exact hc n hn

end OMA.R_oeis_a261602_R1
