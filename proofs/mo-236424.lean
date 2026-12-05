import OMAStatements.S_mo_236424
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
open Filter

namespace OMA.S_mo_236424

-- The Bernoulli mass of a graph depends only on its number of edges.
private noncomputable def weight (N : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  p ^ i * (1 - p) ^ (N - i)

private lemma weight_antitone {N i j : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hij : i ≤ j) (hj : j ≤ N) :
    weight N p j ≤ weight N p i := by
  have h₁ : i + (j - i) = j := by omega
  have h₂ : (N - j) + (j - i) = N - i := by omega
  unfold weight
  nth_rw 1 [← h₁, pow_add]
  rw [← h₂, pow_add]
  calc
    p ^ i * p ^ (j - i) * (1 - p) ^ (N - j)
        = p ^ i * (1 - p) ^ (N - j) * p ^ (j - i) := by ring
    _ ≤ p ^ i * (1 - p) ^ (N - j) * (1 - p) ^ (j - i) := by
      apply mul_le_mul_of_nonneg_left
      · exact pow_le_pow_left₀ hp (by linarith) _
      · have : 0 ≤ 1 - p := by linarith
        positivity
    _ = _ := by ring

private lemma binomial_mode {N m : ℕ} {p : ℝ} (hm : m ≤ N) (hp : 0 ≤ p)
    (hq : p < 1) (he : p * (N : ℝ) = m) :
    1 ≤ (N + 1 : ℝ) * ((N.choose m : ℝ) * weight N p m) := by
  let w : ℕ → ℝ := fun i ↦ (N.choose i : ℝ) * weight N p i
  have nonneg (i : ℕ) : 0 ≤ w i := by dsimp [w, weight]; positivity
  have step (i : ℕ) (hi : i < N) :
      ((i : ℝ) + 1) * (1 - p) * w (i+1) = ((N : ℝ) - i) * p * w i := by
    have hcast : (N.choose (i+1) : ℝ) * ((i : ℝ)+1) =
        (N.choose i : ℝ) * ((N : ℝ)-i) := by
      have h := congrArg (fun x : ℕ ↦ (x : ℝ)) (Nat.choose_succ_right_eq N i)
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi.le] using h
    have hsub : N-i = (N-(i+1))+1 := by omega
    dsimp [w, weight]
    rw [hsub, pow_succ p i, pow_succ (1-p)]
    linear_combination (1-p)^(N-(i+1)) * (1-p) * p^i * p * hcast
  have cmp (i : ℕ) : ((N : ℝ)-i)*p - ((i : ℝ)+1)*(1-p) = (m : ℝ)-i-1+p := by
    linear_combination he
  have ascend (i : ℕ) (hi : i < m) : w i ≤ w (i+1) := by
    apply le_of_mul_le_mul_left _ (show 0 < ((i : ℝ)+1)*(1-p) by positivity)
    rw [step i (hi.trans_le hm)]
    apply mul_le_mul_of_nonneg_right _ (nonneg i)
    have : (i : ℝ)+1 ≤ m := by exact_mod_cast hi
    linarith [cmp i]
  have descend (i : ℕ) (hi : m ≤ i) (hiN : i < N) : w (i+1) ≤ w i := by
    apply le_of_mul_le_mul_left _ (show 0 < ((i : ℝ)+1)*(1-p) by positivity)
    rw [step i hiN]
    apply mul_le_mul_of_nonneg_right _ (nonneg i)
    have : (m : ℝ) ≤ i := by exact_mod_cast hi
    linarith [cmp i]
  have bound (i : ℕ) (hiN : i ≤ N) : w i ≤ w m := by
    rcases le_total i m with hi | hi
    · exact Nat.decreasingInduction (motive := fun j _ ↦ w j ≤ w m)
        (fun j hj ih ↦ (ascend j (by omega)).trans ih) le_rfl hi
    · clear ascend
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ j hj ih => exact (descend j hj (by omega)).trans (ih (by omega))
  have total : ∑ i ∈ Finset.range (N+1), w i = 1 := by
    simpa [w, weight, mul_comm (N.choose _ : ℝ), add_sub_cancel, mul_assoc]
      using (add_pow p (1-p) N).symm
  calc
    1 = ∑ i ∈ Finset.range (N+1), w i := total.symm
    _ ≤ ∑ _i ∈ Finset.range (N+1), w m :=
      Finset.sum_le_sum (fun i hi ↦ bound i (by simpa using hi))
    _ = _ := by simp [w]

private noncomputable def mass {E : Type*} [Finite E] (p : ℝ) (S : Set (Set E)) : ℝ :=
  ∑ g ∈ S.toFinite.toFinset, weight (Nat.card E) p g.ncard

private lemma weight_nonneg {N i : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ weight N p i := by
  have : 0 ≤ 1 - p := by linarith
  unfold weight
  positivity

private lemma mass_mono {E : Type*} [Finite E] {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {S T : Set (Set E)} (h : S ⊆ T) : mass p S ≤ mass p T := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro g hg
    simpa using h (by simpa using hg)
  · intro _ _ _
    exact weight_nonneg hp hp'

open scoped Classical in
private lemma mass_indicator {E : Type*} [Fintype E] (p : ℝ) (S : Set (Set E)) :
    mass p S = ∑ g : Set E, if g ∈ S then weight (Nat.card E) p g.ncard else 0 := by
  classical
  rw [← Finset.sum_filter]
  unfold mass
  congr 1
  ext
  simp

private lemma mass_iUnion_le {E J : Type*} [Fintype E] [Fintype J] {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (S : J → Set (Set E)) :
    mass p (⋃ j, S j) ≤ ∑ j, mass p (S j) := by
  classical
  simp_rw [mass_indicator]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro g _
  split_ifs with h
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    have hsingle := Finset.single_le_sum (f := fun i ↦
      if g ∈ S i then weight (Nat.card E) p g.ncard else (0 : ℝ))
      (fun i _ ↦ by split_ifs <;> first | exact weight_nonneg hp hp' | exact le_rfl)
      (Finset.mem_univ j)
    simpa only [if_pos hj] using hsingle
  · exact Finset.sum_nonneg (fun j _ ↦ by
      split_ifs <;> first | exact weight_nonneg hp hp' | exact le_rfl)

-- A graph under the cap has at least the mass of a graph at the cap.
-- The binomial mode gives a polynomial bound on the cost of changing models.
private lemma cap_transfer {E : Type*} [Finite E] (p : ℝ) (m : ℕ)
    (hp₀ : 0 ≤ p) (hp : p ≤ 1 / 2) (hm : m ≤ Nat.card E) (he : p * (Nat.card E : ℝ) = m)
    (S : Set (Set E)) :
    let C : Set (Set E) := {g | g.ncard ≤ m}
    ((C ∩ S).ncard : ℝ) / (C.ncard : ℝ) ≤
      (Nat.card E + 1 : ℝ) * mass p S := by
  classical
  let N := Nat.card E
  let C : Set (Set E) := {g | g.ncard ≤ m}
  change ((C ∩ S).ncard : ℝ) / (C.ncard : ℝ) ≤
    (N + 1 : ℝ) * mass p S
  have hC : (N.choose m : ℝ) ≤ (C.ncard : ℝ) := by
    have ht := Set.ncard_powerset_ncard (Set.finite_univ (α := E)) m
    rw [Set.ncard_univ] at ht
    exact_mod_cast ht ▸ Set.ncard_le_ncard
      (show {t ⊆ (Set.univ : Set E) | t.ncard = m} ⊆ C from fun t ht ↦ ht.2.le)
  have hCpos : 0 < (C.ncard : ℝ) :=
    (Nat.cast_pos.mpr (Nat.choose_pos hm)).trans_le hC
  have hw : 0 ≤ weight N p m := by
    exact weight_nonneg hp₀ (by linarith)
  have lower : ((C ∩ S).ncard : ℝ) * weight N p m ≤
      mass p S := by
    refine le_trans ?_ (mass_mono hp₀ (by linarith) (Set.inter_subset_right (s := C)))
    unfold mass
    rw [Set.ncard_eq_toFinset_card (C ∩ S), ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro g hg
    have hg' : g ∈ C ∩ S := (Set.Finite.mem_toFinset _).mp hg
    exact weight_antitone hp₀ hp hg'.1 hm
  have hmode := binomial_mode hm hp₀ (show (p : ℝ) < 1 by linarith) he
  apply (div_le_iff₀ hCpos).mpr
  calc
    ((C ∩ S).ncard : ℝ) = ((C ∩ S).ncard : ℝ) * 1 := by ring
    _ ≤ ((C ∩ S).ncard : ℝ) * ((N + 1 : ℝ) * ((N.choose m : ℝ) * weight N p m)) := by
      gcongr
    _ ≤ ((C ∩ S).ncard : ℝ) * ((N + 1 : ℝ) * ((C.ncard : ℝ) * weight N p m)) := by
      gcongr
    _ = ((C.ncard : ℝ) * (N + 1 : ℝ)) * (((C ∩ S).ncard : ℝ) * weight N p m) := by ring
    _ ≤ ((C.ncard : ℝ) * (N + 1 : ℝ)) * mass p S := by
      gcongr
    _ = _ := by ring

-- An empty rectangle of these sizes would obstruct Hall's condition
-- after fixing at most q pairs of a partial matching.
private def robust {n : ℕ} (g : Graph n) (q : ℕ) : Prop :=
  ∀ A B : Set (Fin n), A.Nonempty → B.Nonempty → n < A.ncard + B.ncard + q →
    ∃ i ∈ A, ∃ j ∈ B, (i, j) ∈ g

private noncomputable def neighbors {n : ℕ} (g : Graph n) (i : Fin n) : Finset (Fin n) :=
  open scoped Classical in
  Finset.univ.filter (fun j ↦ (i, j) ∈ g)

private lemma neighbors_card {n q : ℕ} {g : Graph n} (h : robust g q) (hq : q ≤ n)
    (i : Fin n) : q ≤ (neighbors g i).card := by
  classical
  by_contra! hd
  let B := (↑(neighbors g i) : Set (Fin n))ᶜ
  have hc : B.ncard + (neighbors g i).card = n := by
    simpa [B, Nat.card_eq_fintype_card] using
      Set.ncard_compl_add_ncard (↑(neighbors g i) : Set (Fin n))
  have hb : B.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := h {i} B (Set.singleton_nonempty _) hb
    (by simp only [Set.ncard_singleton]; omega)
  have hxi : x = i := hx
  exact hy (by simp [neighbors, ← hxi, hxy])

private lemma extend_matching {n q : ℕ} {g : Graph n} (h : robust g q)
    (u : Finset (Fin n)) (hu : u.card ≤ q) (f : u ↪ Fin n)
    (hf : ∀ i : u, (i.1, f i) ∈ g) :
    ∃ e : Equiv.Perm (Fin n), (∀ i, (i, e i) ∈ g) ∧ ∀ i : u, e i.1 = f i := by
  classical
  let used : Finset (Fin n) := Finset.univ.map f
  have hused : used.card = u.card := by simp [used]
  let t : {i : Fin n // i ∉ u} → Finset (Fin n) :=
    fun i ↦ neighbors g i.1 \ used
  have hall (s : Finset {i : Fin n // i ∉ u}) : s.card ≤ (s.biUnion t).card := by
    by_contra! hs
    let A := s.image Subtype.val
    let Y := s.biUnion t
    let B := (↑(Y ∪ used) : Set (Fin n))ᶜ
    have ha' : A.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
    have ha : (↑A : Set (Fin n)).Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by simpa using
      (show 0 < A.card by omega))
    have hA : A.card + used.card ≤ n := by
      have hd : Disjoint A u := by
        apply Finset.disjoint_left.mpr
        intro _ hx hu'
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
        exact x.2 hu'
      have hb := Finset.card_le_univ (A ∪ u)
      rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at hb
      omega
    have hc : B.ncard + (Y ∪ used).card = n := by
      have hc' := Set.ncard_compl_add_ncard (↑(Y ∪ used) : Set (Fin n))
      rw [Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin] at hc'
      exact hc'
    have hUnion := Finset.card_union_le Y used
    have hY : Y.card < s.card := hs
    have hb : B.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    obtain ⟨i, hi, j, hj, hij⟩ := h (↑A) B ha hb
      (by simp only [Set.ncard_coe_finset]; omega)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    have hnot_used : j ∉ used := fun hm ↦ hj (Finset.mem_union_right _ hm)
    have hjY : j ∈ Y := Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_sdiff.mpr ⟨by simpa [neighbors] using hij, hnot_used⟩⟩
    exact hj (Finset.mem_union_left _ hjY)
  obtain ⟨f', hf', hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let e : Fin n → Fin n := fun i ↦ if hi : i ∈ u then f ⟨i, hi⟩ else f' ⟨i, hi⟩
  have hused' (i : u) : f i ∈ used :=
    Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hnot' (i : {i : Fin n // i ∉ u}) : f' i ∉ used :=
    (Finset.mem_sdiff.mp (hmem i)).2
  have he : Function.Injective e := by
    intro i j hij
    by_cases hi : i ∈ u <;> by_cases hj : j ∈ u
    · have hff : f ⟨i, hi⟩ = f ⟨j, hj⟩ := by simpa only [e, dif_pos hi, dif_pos hj] using hij
      exact congrArg Subtype.val (f.injective hff)
    · have hff : f ⟨i, hi⟩ = f' ⟨j, hj⟩ := by simpa only [e, dif_pos hi, dif_neg hj] using hij
      exact (hnot' ⟨j, hj⟩ (hff ▸ hused' ⟨i, hi⟩)).elim
    · have hff : f' ⟨i, hi⟩ = f ⟨j, hj⟩ := by simpa only [e, dif_neg hi, dif_pos hj] using hij
      exact (hnot' ⟨i, hi⟩ (hff.symm ▸ hused' ⟨j, hj⟩)).elim
    · have hff : f' ⟨i, hi⟩ = f' ⟨j, hj⟩ := by simpa only [e, dif_neg hi, dif_neg hj] using hij
      exact congrArg Subtype.val (hf' hff)
  refine ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp he), ?_, ?_⟩
  · change ∀ i, (i, e i) ∈ g
    intro i
    by_cases hi : i ∈ u
    · simpa [e, hi] using hf ⟨i, hi⟩
    · have hm := (Finset.mem_sdiff.mp (hmem ⟨i, hi⟩)).1
      simpa [neighbors, e, hi] using hm
  · intro i
    change e i.1 = f i
    simp [e, i.2]

private lemma disjoint_options {R : Type*} [DecidableEq R] {k t : ℕ}
    (row : Fin k → Finset R) (hrow : ∀ i, k * t ≤ (row i).card) :
    ∃ b : Fin k → Finset R, (∀ i, b i ⊆ row i ∧ (b i).card = t) ∧
      Pairwise (fun i j ↦ Disjoint (b i) (b j)) := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨b, hb, hd⟩ := ih (fun i ↦ row i.succ)
      (fun i ↦ (Nat.mul_le_mul_right t (Nat.le_succ _)).trans (hrow i.succ))
    let used := Finset.univ.biUnion b
    have hu : used.card ≤ k * t := by
      calc
        used.card ≤ ∑ i : Fin k, (b i).card := Finset.card_biUnion_le
        _ = _ := by simp [fun i ↦ (hb i).2]
    have hrem := Finset.card_le_card_sdiff_add_card (s := row 0) (t := used)
    have hs : t ≤ ((row 0) \ used).card := by
      have h0 := hrow 0
      rw [Nat.succ_mul] at h0
      omega
    obtain ⟨z, hz, hzc⟩ := Finset.exists_subset_card_eq hs
    refine ⟨Fin.cons z b, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using And.intro (hz.trans Finset.sdiff_subset) hzc
      · simpa using hb j
    · have hz' (j : Fin k) : Disjoint z (b j) := by
        apply Finset.disjoint_left.mpr
        intro x hx hxb
        exact (Finset.mem_sdiff.mp (hz hx)).2
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxb⟩)
      intro i j
      refine Fin.cases (motive := fun x ↦ x ≠ j → Disjoint (Fin.cons (α := fun _ ↦ Finset R) z b x) (Fin.cons (α := fun _ ↦ Finset R) z b j))
        ?_ (fun i' ↦ ?_) i
      · refine Fin.cases (motive := fun y ↦ 0 ≠ y → Disjoint z (Fin.cons (α := fun _ ↦ Finset R) z b y))
          (fun hn ↦ (hn rfl).elim) (fun j' _ ↦ ?_) j
        simpa using hz' j'
      · refine Fin.cases (motive := fun y ↦ i'.succ ≠ y → Disjoint (b i') (Fin.cons (α := fun _ ↦ Finset R) z b y))
          (fun _ ↦ ?_) (fun j' hn ↦ ?_) j
        · simpa using (hz' i').symm
        · simpa using hd (fun he ↦ hn (congrArg Fin.succ he))

-- Disjoint neighbor choices on k designated rows give t^k partial matchings.
-- Each extends to a full matching, and its restriction recovers those choices.
private lemma matching_count_lower {n q k t : ℕ} {g : Graph n} (h : robust g q)
    (hqn : q ≤ n) (hk : k ≤ q) (ht : k * t ≤ q) :
    t ^ k ≤ matchingCount g := by
  classical
  obtain ⟨u, _, hu⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (by simpa using hk.trans hqn)
  let e : u ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hu)
  obtain ⟨b, hb, hd⟩ := disjoint_options (k := k) (t := t)
    (fun i ↦ neighbors g (e.symm i).1) (fun i ↦ ht.trans (neighbors_card h hqn _))
  let pick (a : (i : Fin k) → b i) (i : u) : Fin n := (a (e i)).1
  have hp (a : (i : Fin k) → b i) : Function.Injective (pick a) := by
    intro i j h'
    apply e.injective
    by_contra hne
    change (a (e i)).1 = (a (e j)).1 at h'
    exact Finset.disjoint_left.mp (hd hne) (a (e i)).2 (h'.symm ▸ (a (e j)).2)
  have hm (a : (i : Fin k) → b i) : ∃ p : Equiv.Perm (Fin n),
      (∀ i, (i, p i) ∈ g) ∧ ∀ i : u, p i.1 = pick a i := by
    apply extend_matching h u (hu ▸ hk) ⟨pick a, hp a⟩
    intro i
    have hi := (hb (e i)).1 (a (e i)).2
    simpa [neighbors, pick] using hi
  let lift (a : (i : Fin k) → b i) : {p : Equiv.Perm (Fin n) // ∀ i, (i, p i) ∈ g} :=
    ⟨(hm a).choose, (hm a).choose_spec.1⟩
  have hl : Function.Injective lift := by
    intro a a' he
    funext i
    apply Subtype.ext
    have he' := congrArg (fun p : {p : Equiv.Perm (Fin n) // ∀ i, (i, p i) ∈ g} ↦
      p.1 (e.symm i).1) he
    change (hm a).choose (e.symm i).1 = (hm a').choose (e.symm i).1 at he'
    rw [(hm a).choose_spec.2 (e.symm i), (hm a').choose_spec.2 (e.symm i)] at he'
    change (fun j ↦ (a j).1) (e (e.symm i)) = (fun j ↦ (a' j).1) (e (e.symm i)) at he'
    rw [e.apply_symm_apply] at he'
    exact he'
  have hc := Nat.card_le_card_of_injective lift hl
  have hca : Nat.card ((i : Fin k) → b i) = t^k := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_pi, Fintype.card_coe, fun i ↦ (hb i).2,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hca] at hc
  unfold matchingCount
  rwa [← Nat.card_coe_set_eq]

private def emptyRectangle {n : ℕ} (A B : Set (Fin n)) : Set (Graph n) :=
  {g | ∀ i ∈ A, ∀ j ∈ B, (i, j) ∉ g}

private lemma mass_subsets {E : Type*} [Fintype E] (p : ℝ) (D : Set E) :
    mass p {g | g ⊆ D} = (1-p) ^ (Nat.card E - D.ncard) := by
  classical
  let d := D.toFinite.toFinset
  have hd : d.card = D.ncard := (Set.ncard_eq_toFinset_card D).symm
  have hsum : mass p {g | g ⊆ D} =
      ∑ t ∈ d.powerset, weight (Nat.card E) p t.card := by
    unfold mass
    apply Finset.sum_nbij (fun g : Set E ↦ g.toFinite.toFinset)
    · intro a ha
      have h : a ⊆ D := by simpa using ha
      exact Finset.mem_powerset.mpr (fun x hx ↦ by simpa [d] using h (by simpa using hx))
    · intro a _ b _ h
      simpa using congrArg (fun t : Finset E ↦ (↑t : Set E)) h
    · intro t ht
      refine ⟨(↑t : Set E), ?_, by ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_coe]⟩
      apply (Set.Finite.mem_toFinset _).mpr
      intro x hx
      exact (Set.Finite.mem_toFinset _).mp (Finset.mem_powerset.mp ht hx)
    · intro a _
      rw [Set.ncard_eq_toFinset_card a]
  have hs : ∑ t ∈ d.powerset, p^t.card * (1-p)^(d.card-t.card) = 1 := by
    have h := Finset.prod_add (fun _ : E ↦ p) (fun _ ↦ 1-p) d
    have he : ∀ t ∈ d.powerset, (d \ t).card = d.card - t.card :=
      fun t ht ↦ Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht)
    simp only [add_sub_cancel, Finset.prod_const, one_pow] at h
    exact (Finset.sum_congr rfl (fun t ht ↦ by rw [he t ht])).symm.trans h.symm
  rw [hsum, ← hd]
  calc
    _ = ∑ t ∈ d.powerset, (1-p)^(Nat.card E - d.card) *
          (p^t.card * (1-p)^(d.card-t.card)) := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.card_le_card (Finset.mem_powerset.mp ht)
      have hdc : d.card ≤ Nat.card E := hd ▸ Set.ncard_le_card D
      have hsub : Nat.card E - t.card = (Nat.card E - d.card) + (d.card - t.card) := by omega
      unfold weight
      rw [hsub, pow_add]
      ring
    _ = _ := by rw [← Finset.mul_sum, hs, mul_one]

open scoped Classical in
private lemma weight_product {E : Type*} [Fintype E] (p : ℝ) (g : Set E) :
    weight (Nat.card E) p g.ncard = ∏ e : E, if e ∈ g then p else 1-p := by
  classical
  rw [Finset.prod_ite]
  have h₁ : Finset.univ.filter (fun x ↦ x ∈ g) = g.toFinite.toFinset := by ext; simp
  have h₂ : Finset.univ.filter (fun x ↦ x ∉ g) = gᶜ.toFinite.toFinset := by ext; simp
  rw [h₁, h₂]
  simp only [Finset.prod_const, ← Set.ncard_eq_toFinset_card]
  rw [Set.ncard_compl]
  rfl

private lemma all_rows_probability (n : ℕ) (p : ℝ) :
    mass p {g : Graph n | ∀ i, ∃ j, (i, j) ∈ g} = (1 - (1-p)^n)^n := by
  classical
  let V : Set (Graph n) := {g | ∀ i, ∃ j, (i, j) ∈ g}
  let T : Set (Set (Fin n)) := {s | s.Nonempty}
  let row (g : Graph n) (i : Fin n) : Set (Fin n) := {j | (i,j) ∈ g}
  let e : V ≃ (Fin n → T) :=
    { toFun := fun g i ↦ ⟨row g.1 i, g.2 i⟩
      invFun := fun f ↦ ⟨{x | x.2 ∈ (f x.1).1}, fun i ↦ (f i).2⟩
      left_inv := fun g ↦ Subtype.ext rfl
      right_inv := fun f ↦ funext fun i ↦ Subtype.ext rfl }
  have htotal : mass p (Set.univ : Set (Set (Fin n))) = 1 := by
    simpa using mass_subsets p (Set.univ : Set (Fin n))
  have hsplit : mass p T + (1-p)^n = mass p (Set.univ : Set (Set (Fin n))) := by
    unfold mass
    have huniv : (Set.univ : Set (Set (Fin n))).toFinite.toFinset = Finset.univ := by ext; simp
    have hv : T.toFinite.toFinset = Finset.univ \ {∅} := by ext g; simp [T, Set.nonempty_iff_ne_empty]
    rw [huniv, hv]
    have h := Finset.sum_sdiff (f := fun g : Set (Fin n) ↦ weight (Nat.card (Fin n)) p g.ncard)
      (Finset.subset_univ ({∅} : Finset (Set (Fin n))))
    simpa only [Finset.sum_singleton, Set.ncard_empty, weight, pow_zero, Nat.sub_zero,
      one_mul, Nat.card_eq_fintype_card, Fintype.card_fin] using h
  have hone : (∑ s : T, weight (Nat.card (Fin n)) p s.1.ncard) = 1 - (1-p)^n := by
    have he : mass p T = ∑ s : T, weight (Nat.card (Fin n)) p s.1.ncard :=
      Finset.sum_subtype _ (by intro x; exact Set.Finite.mem_toFinset _) _
    linarith
  change mass p V = _
  unfold mass
  rw [Finset.sum_subtype (p := fun g ↦ g ∈ V) _ (by intro x; exact Set.Finite.mem_toFinset _)]
  calc
    _ = ∑ f : Fin n → T, ∏ i : Fin n, weight (Nat.card (Fin n)) p (f i).1.ncard := by
      apply Fintype.sum_equiv e
      intro g
      rw [weight_product, Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i _
      rw [weight_product]
      rfl
    _ = ∏ _i : Fin n, ∑ s : T, weight (Nat.card (Fin n)) p s.1.ncard :=
      (Fintype.prod_sum (fun (_i : Fin n) (s : T) ↦ weight (Nat.card (Fin n)) p s.1.ncard)).symm
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hone]

private lemma rectangle_probability {n : ℕ} (p : ℝ) (A B : Set (Fin n)) :
    mass p (emptyRectangle A B) = (1-p)^(A.ncard*B.ncard) := by
  have h : emptyRectangle A B = {g | g ⊆ (A ×ˢ B)ᶜ} := by
    ext g
    constructor
    · intro hg x hx h
      exact hg x.1 h.1 x.2 h.2 hx
    · intro hg i hi j hj hij
      exact hg hij ⟨hi,hj⟩
  rw [h, mass_subsets]
  have hc := Set.ncard_add_ncard_compl (A ×ˢ B)
  rw [Set.ncard_prod] at hc
  have he : Nat.card (Fin n × Fin n) - (A ×ˢ B)ᶜ.ncard = A.ncard * B.ncard := by omega
  rw [he]

-- Group empty rectangles by their two side sizes. After ordering the sizes,
-- the smaller side bounds how many vertices the larger side can omit.
private lemma rectangle_term_bound {n q a b : ℕ} {p : ℝ}
    (hn : 1 ≤ n) (hq : 2 * q ≤ n) (ha : 0 < a) (hb : 0 < b)
    (ha' : a ≤ n) (hb' : b ≤ n) (hab : n < a + b + q)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hlog : 2 * Real.log n ≤ p * n / 8)
    (hlogq : (q : ℝ) * Real.log n ≤ p * n / 16) :
    (n.choose a : ℝ) * (n.choose b : ℝ) * (1 - p) ^ (a * b) ≤
      Real.exp (-(p * n / 16)) := by
  wlog horder : a ≤ b generalizing a b
  · rw [mul_comm (n.choose a : ℝ) _, Nat.mul_comm]
    exact this hb ha hb' ha' (by omega) (by omega)
  have hb4 : n ≤ 4 * b := by omega
  have hsub : n - b ≤ a + q := by omega
  have hchoose : (n.choose a : ℝ) * (n.choose b : ℝ) ≤ (n : ℝ) ^ (2*a+q) := by
    rw [← Nat.choose_symm hb']
    calc
      _ ≤ (n : ℝ) ^ a * (n : ℝ) ^ (n-b) := by
        gcongr <;> exact_mod_cast Nat.choose_le_pow _ _
      _ = (n : ℝ) ^ (a + (n-b)) := (pow_add _ _ _).symm
      _ ≤ (n : ℝ) ^ (2*a+q) := pow_le_pow_right₀ (by exact_mod_cast hn) (by omega)
  have hbase : (1 - p) ^ (a*b) ≤ Real.exp (-(p * (a*b : ℕ))) := by
    rw [show -(p * (a*b : ℕ)) = ((a*b : ℕ) : ℝ) * (-p) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (sub_nonneg.mpr hp')
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb4R : (n : ℝ) ≤ 4 * b := by exact_mod_cast hb4
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  calc
    _ ≤ (n : ℝ) ^ (2*a+q) * Real.exp (-(p * (a*b : ℕ))) := by gcongr
    _ = Real.exp (((2*a+q : ℕ) : ℝ) * Real.log n - p * (a*b : ℕ)) := by
      rw [← Real.exp_log hnR, ← Real.exp_nat_mul, ← Real.exp_add]
      ring_nf
      simp [Real.exp_log hnR]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      push_cast
      have hmul := mul_le_mul_of_nonneg_left hb4R (show 0 ≤ p * (a : ℝ) by positivity)
      have hlg := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ a by positivity)
      have ham := mul_le_mul_of_nonneg_left haR (show 0 ≤ p * (n : ℝ) / 8 by positivity)
      linarith

private lemma size_layer {n : ℕ} (a : ℕ) :
    Fintype.card {A : Set (Fin n) // A.ncard = a} = n.choose a := by
  classical
  have he := Set.ncard_powerset_ncard (Set.finite_univ (α := Fin n)) a
  have h' : {t ⊆ (Set.univ : Set (Fin n)) | t.ncard = a} = {t | t.ncard = a} := by ext; simp
  rw [h', ← Nat.card_coe_set_eq] at he
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (↑{t : Set (Fin n) | t.ncard = a}) = n.choose a
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] using he

private lemma not_robust_probability {n q : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hn : 1 ≤ n) (hq : 2 * q ≤ n)
    (hlog : 2 * Real.log n ≤ p * n / 8)
    (hlogq : (q : ℝ) * Real.log n ≤ p * n / 16) :
    mass p {g : Graph n | ¬ robust g q} ≤
      ((n : ℝ) + 1) ^ 2 * Real.exp (-(p * n / 16)) := by
  classical
  let W (a b : Fin (n+1)) : Set (Graph n) :=
    if 0 < a.val ∧ 0 < b.val ∧ n < a.val + b.val + q then
      ⋃ A : {A : Set (Fin n) // A.ncard = a.val},
        ⋃ B : {B : Set (Fin n) // B.ncard = b.val}, emptyRectangle A.1 B.1
    else ∅
  have hs : {g : Graph n | ¬ robust g q} ⊆ ⋃ a, ⋃ b, W a b := by
    intro g hg
    have hg' : ¬ robust g q := hg
    unfold robust at hg'
    push Not at hg'
    obtain ⟨A, B, hA, hB, hab, hno⟩ := hg'
    let a : Fin (n+1) := ⟨A.ncard, Nat.lt_succ_of_le (by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card A)⟩
    let b : Fin (n+1) := ⟨B.ncard, Nat.lt_succ_of_le (by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_card B)⟩
    refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, ?_⟩⟩
    have h : 0 < a.val ∧ 0 < b.val ∧ n < a.val + b.val + q :=
      ⟨(Set.ncard_pos (Set.toFinite _)).mpr hA, (Set.ncard_pos (Set.toFinite _)).mpr hB, hab⟩
    simp only [W, if_pos h]
    exact Set.mem_iUnion.mpr ⟨⟨A, rfl⟩, Set.mem_iUnion.mpr ⟨⟨B, rfl⟩, hno⟩⟩
  have hw (a b : Fin (n+1)) : mass p (W a b) ≤ Real.exp (-(p*n/16)) := by
    dsimp only [W]
    split_ifs with h
    · calc
        _ ≤ ∑ A : {A : Set (Fin n) // A.ncard = a.val},
              ∑ B : {B : Set (Fin n) // B.ncard = b.val}, mass p (emptyRectangle A.1 B.1) := by
          apply (mass_iUnion_le hp hp' _).trans
          exact Finset.sum_le_sum (fun _ _ ↦ mass_iUnion_le hp hp' _)
        _ = (n.choose a.val : ℝ) * (n.choose b.val : ℝ) *
              (1-p) ^ (a.val * b.val) := by
          have hsum :
              (∑ A : {A : Set (Fin n) // A.ncard = a.val},
                ∑ B : {B : Set (Fin n) // B.ncard = b.val}, mass p (emptyRectangle A.1 B.1)) =
              ∑ _A : {A : Set (Fin n) // A.ncard = a.val},
                ∑ _B : {B : Set (Fin n) // B.ncard = b.val}, (1-p)^(a.val*b.val) := by
            apply Finset.sum_congr rfl
            intro A _
            apply Finset.sum_congr rfl
            intro B _
            rw [rectangle_probability, A.2, B.2]
          rw [hsum]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, size_layer, mul_assoc]
        _ ≤ _ := rectangle_term_bound hn hq h.1 h.2.1 (Nat.le_of_lt_succ a.isLt)
          (Nat.le_of_lt_succ b.isLt) h.2.2 hp hp' hlog hlogq
    · simp [mass, Real.exp_nonneg]
  apply (mass_mono hp hp' hs).trans
  calc
    _ ≤ ∑ a : Fin (n+1), ∑ b : Fin (n+1), mass p (W a b) := by
      apply (mass_iUnion_le hp hp' _).trans
      exact Finset.sum_le_sum (fun _ _ ↦ mass_iUnion_le hp hp' _)
    _ ≤ ∑ _a : Fin (n+1), ∑ _b : Fin (n+1), Real.exp (-(p * n / 16)) := by
      exact Finset.sum_le_sum (fun a _ ↦ Finset.sum_le_sum (fun b _ ↦ hw a b))
    _ = _ := by simp; ring

private noncomputable def edgeCap (c β : ℝ) (n : ℕ) : ℕ := ⌊c * (n : ℝ)^β⌋₊

private noncomputable def density (c β : ℝ) (n : ℕ) : ℝ :=
  (edgeCap c β n : ℝ) / (n : ℝ)^2

private lemma capped_eq {c β : ℝ} {n : ℕ} (hc : 0 ≤ c) :
    cappedGraphs n (c*(n : ℝ)^β) = {g | g.ncard ≤ edgeCap c β n} := by
  ext g
  constructor
  · intro h
    exact Nat.le_floor (show (g.ncard : ℝ) ≤ c*(n : ℝ)^β from h)
  · intro h
    have h' : g.ncard ≤ edgeCap c β n := h
    exact (Nat.cast_le.mpr h').trans (Nat.floor_le (by positivity : 0 ≤ c * (n : ℝ)^β))

private lemma nat_rpow_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

private lemma eventually_power {a b : ℝ} (hab : a < b) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K * (n : ℝ)^a ≤ (n : ℝ)^b := by
  have h := (nat_rpow_tendsto (sub_pos.mpr hab)).eventually (eventually_ge_atTop K)
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hn'
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hv : (n : ℝ)^a * (n : ℝ)^(b-a) = (n : ℝ)^b := by
    rw [← Real.rpow_add hnR]
    ring_nf
  calc
    K * (n : ℝ)^a ≤ (n : ℝ)^a * (n : ℝ)^(b-a) := by
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := hv

private lemma density_eventually {c β : ℝ} (hc : 0 < c) (hβ : 1 ≤ β)
    (hβ' : β ≤ 3 / 2) :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ density c β n ∧ density c β n ≤ 1/2 ∧ edgeCap c β n ≤ n^2 ∧
      density c β n * (n : ℝ)^2 = edgeCap c β n ∧
      c/2 * (n : ℝ)^(β-1) ≤ density c β n * n ∧
      density c β n * n ≤ c * (n : ℝ)^(β-1) := by
  filter_upwards [eventually_power (show β < 2 by linarith) (2*c),
    eventually_power (show 0 < β by linarith) (2/c), eventually_ge_atTop (1 : ℕ)]
      with n hupper hlower hn
  let x : ℝ := n
  have hx : 0 < x := by
    change (0 : ℝ) < n
    exact_mod_cast (show 0 < n by omega)
  have hfloor_le : (edgeCap c β n : ℝ) ≤ c*x^β := Nat.floor_le (by positivity)
  have htwo : 2 ≤ c*x^β := by
    have h : 2/c ≤ x^β := by simpa using hlower
    have hm := (div_le_iff₀ hc).mp h
    simpa [mul_comm] using hm
  have hfloor_lt := Nat.lt_floor_add_one (c*x^β)
  have hfloor_ge : c/2*x^β ≤ (edgeCap c β n : ℝ) := by
    change c*x^β < (edgeCap c β n : ℝ) + 1 at hfloor_lt
    linarith
  have hu : (2*c) * x^β ≤ x^2 := by
    simpa [Real.rpow_natCast] using hupper
  have hx2 : 0 < x^2 := by positivity
  have p_le : density c β n ≤ 1/2 := by
    unfold density
    exact (div_le_iff₀ hx2).mpr (by nlinarith only [hfloor_le, hu])
  have he : density c β n * x^2 = (edgeCap c β n : ℝ) := by
    unfold density
    exact div_mul_cancel₀ _ hx2.ne'
  have hs : x^(β-1) * x = x^β := by
    calc
      x^(β-1) * x = x^(β-1) * x^(1 : ℝ) := by rw [Real.rpow_one]
      _ = x^β := by rw [← Real.rpow_add hx, sub_add_cancel]
  have hpq : density c β n * x * x = (edgeCap c β n : ℝ) := by
    rw [mul_assoc, ← pow_two, he]
  refine ⟨by unfold density; positivity, p_le, ?_, he, ?_, ?_⟩
  · have hh : (edgeCap c β n : ℝ) ≤ x^2 := by nlinarith only [hfloor_le, hu, hx2]
    change (edgeCap c β n : ℝ) ≤ (n : ℝ)^2 at hh
    exact_mod_cast hh
  · apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc (c/2), hs, hpq]
    exact hfloor_ge
  · apply le_of_mul_le_mul_right _ hx
    rw [mul_assoc c, hs, hpq]
    exact hfloor_le

private lemma tendsto_power_mul_stretched (a d s : ℝ) (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)^s * Real.exp (-a * (n : ℝ)^d)) atTop (nhds 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s/d) a ha).comp
    (nat_rpow_tendsto hd)).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, ← Real.rpow_mul (Nat.cast_nonneg n)]
  rw [show d * (s/d) = s by field_simp]

private lemma one_sub_pow_le_exp (x : ℝ) (hx : x ≤ 1) (n : ℕ) :
    (1-x)^n ≤ Real.exp (-(x*n)) := by
  rw [show -(x*n) = (n : ℝ)*(-x) by ring, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr hx)
  simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)

private lemma sparse_bound (n : ℕ) {p c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hpc : p*n ≤ c) :
    mass p {g : Graph n | ∀ i, ∃ j, (i,j) ∈ g} ≤ Real.exp (-Real.exp (-2*c) * n) := by
  have hq : 0 < 1-p := by linarith
  have hq' : (1-p)^n ≤ 1 := pow_le_one₀ hq.le (by linarith)
  have hi : (1-p)⁻¹ - 1 ≤ 2*p := by
    have h := mul_nonneg hp (show 0 ≤ 1-2*p by linarith)
    apply le_of_mul_le_mul_right _ hq
    calc
      ((1-p)⁻¹ - 1) * (1-p) = p := by field_simp; ring
      _ ≤ 2*p*(1-p) := by nlinarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at hl
  have he : Real.exp (-2*c) ≤ (1-p)^n := by
    rw [← Real.exp_log hq, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left (show -2*p ≤ Real.log (1-p) by linarith)
      (Nat.cast_nonneg (α := ℝ) n)
    linarith
  rw [all_rows_probability]
  refine (one_sub_pow_le_exp ((1-p)^n) hq' n).trans ?_
  apply Real.exp_le_exp.mpr
  have hmul := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) n)
  linarith

private def fewMatchings (α : ℝ) (n : ℕ) : Set (Graph n) :=
  {g | (matchingCount g : ℝ) ≤ (n : ℝ)^α}

private lemma fraction_nonneg (c α β : ℝ) (n : ℕ) : 0 ≤ fraction c α β n := by
  unfold fraction
  positivity

private lemma fraction_compl {c α β : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    1 - fraction c α β n =
      ((cappedGraphs n (c*(n : ℝ)^β) ∩ (fewMatchings α n)ᶜ).ncard : ℝ) /
        ((cappedGraphs n (c*(n : ℝ)^β)).ncard : ℝ) := by
  let C := cappedGraphs n (c*(n : ℝ)^β)
  let S := fewMatchings α n
  change 1 - ((C ∩ S).ncard : ℝ) / (C.ncard : ℝ) = ((C ∩ Sᶜ).ncard : ℝ) / (C.ncard : ℝ)
  have hC : (∅ : Graph n) ∈ C := by
    change ((∅ : Graph n).ncard : ℝ) ≤ c*(n : ℝ)^β
    simp [mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg n) β)]
  have hnC : C.Nonempty := ⟨∅, hC⟩
  have hCpos : 0 < (C.ncard : ℝ) := by exact_mod_cast hnC.ncard_pos
  have hs : (C ∩ S).ncard + (C ∩ Sᶜ).ncard = C.ncard := by
    rw [← Set.sdiff_eq, Set.ncard_inter_add_ncard_sdiff_eq_ncard]
  have hs' : ((C ∩ S).ncard : ℝ) + ((C ∩ Sᶜ).ncard : ℝ) = (C.ncard : ℝ) := by exact_mod_cast hs
  field_simp
  linarith

private lemma transfer_edges {c β : ℝ} (hc : 0 ≤ c) {n : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hm : edgeCap c β n ≤ n^2)
    (he : p*(n : ℝ)^2 = edgeCap c β n) (S : Set (Graph n)) :
    ((cappedGraphs n (c*(n : ℝ)^β) ∩ S).ncard : ℝ) /
        ((cappedGraphs n (c*(n : ℝ)^β)).ncard : ℝ) ≤ ((n : ℝ)^2+1)*mass p S := by
  rw [capped_eq hc]
  have hn : Nat.card (Fin n × Fin n) = n^2 := by simp [Nat.card_eq_fintype_card, pow_two]
  have hm' : edgeCap c β n ≤ Nat.card (Fin n × Fin n) := hn ▸ hm
  have he' : p * (Nat.card (Fin n × Fin n) : ℝ) = (edgeCap c β n : ℝ) := by
    rw [hn, Nat.cast_pow]
    exact he
  simpa only [hn, Nat.cast_pow] using cap_transfer p (edgeCap c β n) hp hp' hm' he' S

private lemma tendsto_sparse {c α : ℝ} (hc : 0 < c) :
    Tendsto (fraction c α 1) atTop (nhds 1) := by
  have hn := density_eventually hc (by rfl : (1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3/2)
  let a := Real.exp (-2*c)
  have ht : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ)^2 * Real.exp (-a * n))) atTop (nhds 0) := by
    have h := tendsto_power_mul_stretched a 1 2 (Real.exp_pos _) (by norm_num)
    simpa [Real.rpow_one, Real.rpow_natCast] using h.const_mul 2
  have hn0 : ∀ᶠ n : ℕ in atTop, 0 ≤ 1 - fraction c α 1 n := by
    filter_upwards with n
    rw [fraction_compl hc.le]
    positivity
  have hb : ∀ᶠ n : ℕ in atTop,
      1 - fraction c α 1 n ≤ 2 * ((n : ℝ)^2 * Real.exp (-a*n)) := by
    filter_upwards [hn, eventually_ge_atTop (1 : ℕ)] with n hn hn'
    obtain ⟨hp, hp', hm, he, _, hpc⟩ := hn
    let p := density c 1 n
    have hpc' : p*n ≤ c := by simpa [p] using hpc
    have hS : (fewMatchings α n)ᶜ ⊆ {g : Graph n | ∀ i, ∃ j, (i,j) ∈ g} := by
      intro g hg
      have hpos : 0 < matchingCount g := by
        by_contra! h
        apply hg
        change (matchingCount g : ℝ) ≤ (n : ℝ)^α
        have hz : matchingCount g = 0 := by omega
        simp [hz, Real.rpow_nonneg]
      obtain ⟨e, he⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      exact fun i ↦ ⟨e i, he i⟩
    rw [fraction_compl hc.le]
    refine (transfer_edges hc.le hp hp' hm he _).trans ?_
    have hmass := (mass_mono hp (by linarith) hS).trans (sparse_bound n hp hp' hpc')
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn'
    have hn2 : (n : ℝ)^2+1 ≤ 2*(n : ℝ)^2 := by nlinarith
    calc
      _ ≤ ((n : ℝ)^2 + 1) * Real.exp (-a*n) :=
        mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ _ := by rw [← mul_assoc 2]; exact mul_le_mul_of_nonneg_right hn2 (Real.exp_pos _).le
  have hs : Tendsto (fun n ↦ 1 - fraction c α 1 n) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht hn0 hb
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hs

-- Choose a robustness scale that grows faster than the number of choices
-- per designated row and slower than the average degree divided by log n.
private lemma dense_parameters {c β α : ℝ} (hc : 0 < c) (hβ : 1 < β)
    (hβ' : β ≤ 3/2) (_hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, ∃ q k t : ℕ,
      1 ≤ n ∧ 2*q ≤ n ∧ k ≤ q ∧ k*t ≤ q ∧
      (n : ℝ)^α < (t : ℝ)^k ∧
      2 * Real.log n ≤ density c β n * n / 8 ∧
      (q : ℝ) * Real.log n ≤ density c β n * n / 16 := by
  let δ := (β-1)/4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ' : δ < 1 := by dsimp [δ]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (α / (δ/4))
  have hka : α < (k : ℝ)*(δ/4) := (div_lt_iff₀ (by positivity)).mp hk
  have hq₀ := (nat_rpow_tendsto hδ).eventually (eventually_ge_atTop (2 : ℝ))
  have hqt := eventually_power (show δ/2 < δ by linarith) (2*(k : ℝ))
  have hlarge := eventually_power (show δ/4 < δ/2 by linarith) 2
  have hsmall := eventually_power hδ' 2
  have hscale := eventually_power (show 2*δ < β-1 by dsimp [δ]; linarith) (32/(c*δ))
  filter_upwards [hq₀, hqt, hlarge, hsmall, hscale,
    density_eventually hc hβ.le hβ', eventually_ge_atTop (2 : ℕ)] with n hq₀ hqt hlarge hsmall hscale hden hn
  let x : ℝ := n
  let q := ⌊x^δ⌋₊
  let t := ⌊x^(δ/2)⌋₊
  have hx : 1 < x := by
    change (1 : ℝ) < n
    exact_mod_cast (show 1 < n by omega)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hq₀' : 2 ≤ x^δ := hq₀
  have hq_hi : (q : ℝ) ≤ x^δ := Nat.floor_le (by positivity)
  have hq_lo : x^δ/2 ≤ q := by
    have h := Nat.lt_floor_add_one (x^δ)
    change x^δ < (q : ℝ) + 1 at h
    linarith
  have ht_hi : (t : ℝ) ≤ x^(δ/2) := Nat.floor_le (by positivity)
  have ht_lo : x^(δ/4) ≤ t := by
    have h := Nat.lt_floor_add_one (x^(δ/2))
    change x^(δ/2) < (t : ℝ) + 1 at h
    have hl : 2*x^(δ/4) ≤ x^(δ/2) := hlarge
    have hl' : 1 ≤ x^(δ/4) := Real.one_le_rpow hx.le (by positivity)
    linarith
  have ht₁ : 1 ≤ t := by
    have h : (1 : ℝ) ≤ t := (Real.one_le_rpow hx.le (show 0 ≤ δ/4 by positivity)).trans ht_lo
    exact_mod_cast h
  have hkt : k*t ≤ q := by
    have hqt' : 2*(k : ℝ)*x^(δ/2) ≤ x^δ := hqt
    have hmul := mul_le_mul_of_nonneg_left ht_hi (Nat.cast_nonneg (α := ℝ) k)
    have h : (k : ℝ)*(t : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast h
  have hkn : k ≤ q := by
    exact (Nat.le_mul_of_pos_right k (by omega : 0 < t)).trans hkt
  have hqsmall : 2*q ≤ n := by
    have hs : 2*x^δ ≤ x := by simpa using hsmall
    have h : 2*(q : ℝ) ≤ x := by linarith only [hs, hq_hi]
    change 2*(q : ℝ) ≤ (n : ℝ) at h
    exact_mod_cast h
  have hmatch : x^α < (t : ℝ)^k := by
    calc
      x^α < x^((k : ℝ)*(δ/4)) := Real.rpow_lt_rpow_of_exponent_lt hx hka
      _ = (x^(δ/4))^k := by
        rw [mul_comm, Real.rpow_mul hx0.le, Real.rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) ht_lo _
  have hlogs : (q : ℝ)*Real.log x ≤ density c β n * x / 16 := by
    calc
      _ ≤ x^δ * (x^δ/δ) := by
        exact mul_le_mul hq_hi (Real.log_le_rpow_div hx0.le hδ)
          (Real.log_nonneg hx.le) (by positivity)
      _ = x^(2*δ)/δ := by
        rw [← mul_div_assoc, ← Real.rpow_add hx0]
        ring_nf
      _ = (c/32) * ((32/(c*δ))*x^(2*δ)) := by field_simp
      _ ≤ (c/32)*x^(β-1) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ ≤ density c β n * x / 16 := by linarith [hden.2.2.2.2.1]
  have hlog : 2*Real.log x ≤ density c β n * x / 8 := by
    have hq₁ : (1 : ℝ) ≤ q := by linarith
    have hh := mul_le_mul_of_nonneg_right hq₁ (Real.log_nonneg hx.le)
    linarith
  exact ⟨q, k, t, by omega, hqsmall, hkn, hkt, hmatch, hlog, hlogs⟩

private lemma tendsto_dense {c α β : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hβ : 1 < β) (hβ' : β ≤ 3/2) :
    Tendsto (fraction c α β) atTop (nhds 0) := by
  let a := c/32
  have ht : Tendsto (fun n : ℕ ↦ 8 * ((n : ℝ)^(4 : ℕ) * Real.exp (-a * (n : ℝ)^(β-1))))
      atTop (nhds 0) := by
    have h := tendsto_power_mul_stretched a (β-1) 4 (by dsimp [a]; positivity) (by linarith)
    simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_zero]
      using h.const_mul 8
  have hb : ∀ᶠ n : ℕ in atTop,
      fraction c α β n ≤ 8*((n : ℝ)^4 * Real.exp (-a * (n : ℝ)^(β-1))) := by
    filter_upwards [dense_parameters hc hβ hβ' hα, density_eventually hc hβ.le hβ'] with n hp' hden
    obtain ⟨q,k,t,hn,hqn,hk,hkt,hcount,hlog,hlogq⟩ := hp'
    obtain ⟨hp,hp',hm,he,hp_low,_⟩ := hden
    let p := density c β n
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hS : fewMatchings α n ⊆ {g : Graph n | ¬ robust g q} := by
      intro g hg hrob
      have hb' := matching_count_lower hrob (by omega : q ≤ n) hk hkt
      have hbR : (t : ℝ)^k ≤ (matchingCount g : ℝ) := by exact_mod_cast hb'
      exact (not_lt_of_ge (show (matchingCount g : ℝ) ≤ (n : ℝ)^α from hg)) (hcount.trans_le hbR)
    change ((cappedGraphs n (c*(n : ℝ)^β) ∩ fewMatchings α n).ncard : ℝ) /
      ((cappedGraphs n (c*(n : ℝ)^β)).ncard : ℝ) ≤ _
    refine (transfer_edges hc.le hp hp' hm he _).trans ?_
    have hb₀ := (mass_mono hp (by linarith) hS).trans
      (not_robust_probability p hp (by linarith) hn hqn hlog hlogq)
    have hb₁ : Real.exp (-(p * n / 16)) ≤ Real.exp (-a * (n : ℝ)^(β-1)) := by
      apply Real.exp_le_exp.mpr
      dsimp [a]
      linarith
    have h₁ : (n : ℝ)^2+1 ≤ 2*(n : ℝ)^2 := by nlinarith
    have h₂ : ((n : ℝ)+1)^2 ≤ 4*(n : ℝ)^2 := by
      have hh := pow_le_pow_left₀ (show 0 ≤ (n : ℝ)+1 by positivity)
        (show (n : ℝ)+1 ≤ 2*n by linarith) 2
      nlinarith
    calc
      _ ≤ ((n : ℝ)^2+1) * (((n : ℝ)+1)^2 * Real.exp (-(p*n/16))) :=
        mul_le_mul_of_nonneg_left hb₀ (by positivity)
      _ ≤ (2*(n : ℝ)^2) * ((4*(n : ℝ)^2) * Real.exp (-a*(n : ℝ)^(β-1))) := by
        gcongr
      _ = _ := by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fraction_nonneg c α β)) hb

end OMA.S_mo_236424

open OMA.S_mo_236424 in
theorem OMA.solution : type_of% @OMA.S_mo_236424.main := by
  intro c α β hc hα hβ hβ'
  rcases hβ.eq_or_lt with rfl | hβ
  · simpa using (tendsto_sparse (α := α) hc)
  · simpa [hβ.ne'] using (tendsto_dense hc hα hβ hβ')
