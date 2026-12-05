import OMAStatements.S_oeis_a227250

-- Ported from the merged proof of oeis-a258969 (upstream proofs/oeis-a258969.lean), which proves the same
-- conjecture; only the statement namespace is renamed.

/- Trees on fixed label sets and ordered partitions of the ordinary labels. -/

open OMA.S_oeis_a227250

namespace A258969Proof

abbrev On (s : Finset ℕ) :=
  {t : Tree // t.admissible ∧ t.labels.Nodup ∧ t.labels.toFinset = s}

abbrev Part3 (s : Finset ℕ) :=
  {p : Finset ℕ × Finset ℕ × Finset ℕ //
    Disjoint p.1 p.2.1 ∧ Disjoint p.1 p.2.2 ∧ Disjoint p.2.1 p.2.2 ∧
    p.1 ∪ p.2.1 ∪ p.2.2 = s}

abbrev Pieces (s : Finset ℕ) :=
  Σ p : Part3 s, On (insert 0 p.1.1) × On (insert 1 p.1.2.1) × On (insert 0 p.1.2.2)

end A258969Proof

/- There is exactly one admissible tree with a single leaf. -/

open OMA.S_oeis_a227250

namespace A258969Proof

lemma least_mem_labels (t : Tree) : t.least ∈ t.labels := by
  induction t with
  | leaf => simp [Tree.least, Tree.labels]
  | fork c l r hl hr =>
    unfold Tree.least Tree.labels
    rcases le_total l.least r.least with h | h
    · simp [min_eq_left h, hl]
    · simp [min_eq_right h, hr]

lemma card_single_label (k : ℕ) : Nat.card (On {k}) = 1 := by
  let only : On {k} := ⟨Tree.leaf k, by simp [Tree.admissible, Tree.labels]⟩
  have h : ∀ t : On {k}, t = only := by
    rintro ⟨t, ht, _, hs⟩
    apply Subtype.ext
    cases t with
    | leaf j =>
      have hj : j = k := by simpa [Tree.labels] using hs
      subst j
      rfl
    | fork c l r =>
      have hl : l.least ∈ (Tree.fork c l r).labels.toFinset := by
        simp [Tree.labels, least_mem_labels l]
      have hr : r.least ∈ (Tree.fork c l r).labels.toFinset := by
        simp [Tree.labels, least_mem_labels r]
      rw [hs, Finset.mem_singleton] at hl hr
      exact False.elim ((ne_of_lt ht.1) (hl.trans hr.symm))
  letI : Unique (On {k}) := ⟨⟨only⟩, h⟩
  exact Nat.card_unique

end A258969Proof

/- Multiplication of exponential generating functions gives binomial convolution. -/

namespace A258969Proof

open PowerSeries

noncomputable def expCoeff (F : PowerSeries ℚ) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * coeff n F

def binConv {R : Type*} [Semiring R] (f g : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : R) * f i * g (n - i)

lemma expCoeff_mul (F G : PowerSeries ℚ) (n : ℕ) :
    expCoeff (F * G) n = binConv (expCoeff F) (expCoeff G) n := by
  unfold expCoeff binConv
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using hi
  have fac : (n.choose i : ℚ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [← fac]
  ring

lemma expCoeff_succ (F : PowerSeries ℚ) (h : derivative ℚ F = 1 + F ^ 3) (n : ℕ) :
    expCoeff F (n + 1) = (if n = 0 then 1 else 0) +
      binConv (expCoeff F) (binConv (expCoeff F) (expCoeff F)) n := by
  have hD : expCoeff F (n + 1) = expCoeff (derivative ℚ F) n := by
    simp only [expCoeff, coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    ring
  have h1 : expCoeff 1 n = if n = 0 then 1 else 0 := by
    cases n <;> simp [expCoeff, coeff_one]
  have h3 : F ^ 3 = F * (F * F) := by ring
  rw [hD, h, show expCoeff (1 + F ^ 3) n = expCoeff 1 n + expCoeff (F ^ 3) n by
    simp [expCoeff, mul_add], h1, h3, expCoeff_mul]
  congr 2
  funext i
  exact expCoeff_mul F F i

lemma binConv_congr_le {R : Type*} [Semiring R] {f f' g g' : ℕ → R} {n : ℕ}
    (hf : ∀ i ≤ n, f i = f' i) (hg : ∀ i ≤ n, g i = g' i) :
    binConv f g n = binConv f' g' n := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [hf i (by simpa using hi), hg _ (Nat.sub_le ..)]

lemma cast_binConv (f g : ℕ → ℕ) (n : ℕ) :
    ((binConv f g n : ℕ) : ℚ) =
      binConv (fun k => (f k : ℚ)) (fun k => (g k : ℚ)) n := by
  simp [binConv]

lemma coeffs_from_count {f : ℕ → ℕ} (h₀ : f 0 = 1)
    (hstep : ∀ n, f (n + 1) = (if n = 0 then 1 else 0) + binConv f (binConv f f) n)
    (F : PowerSeries ℚ) (hF₀ : coeff 0 F = 1) (hF : derivative ℚ F = 1 + F ^ 3) :
    ∀ n, (f n : ℚ) = expCoeff F n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [h₀, expCoeff, hF₀]
    | succ n =>
      rw [hstep, expCoeff_succ F hF, Nat.cast_add, Nat.cast_ite]
      simp only [Nat.cast_one, Nat.cast_zero, cast_binConv]
      apply congrArg (fun z : ℚ => (if n = 0 then 1 else 0) + z)
      apply binConv_congr_le (fun i hi => ih i (by omega))
      intro j hj
      exact binConv_congr_le (fun i hi => ih i (by omega)) (fun i hi => ih i (by omega))

end A258969Proof

/- The three-piece bijection gives the cubic differential equation. -/

open OMA.S_oeis_a227250

namespace A258969Proof

lemma card_exception (s : Finset ℕ) :
    Nat.card (PLift (s = ∅)) = if s = ∅ then 1 else 0 := by
  classical
  by_cases h : s = ∅
  · letI : Nonempty (PLift (s = ∅)) := ⟨⟨h⟩⟩
    simp [h, Nat.card_unique]
  · letI : IsEmpty (PLift (s = ∅)) := ⟨fun e => h e.down⟩
    simp [h]

lemma assemble [∀ s : Finset ℕ, Finite (On s)] [∀ s : Finset ℕ, Fintype (Part3 s)]
    (hcard : ∀ s : Finset ℕ, Nat.card (On s) = a227250 s.card)
    (hsplit : ∀ (s : Finset ℕ) (_ : ∀ i ∈ s, 2 ≤ i),
      On (insert 0 (insert 1 s)) ≃ Pieces s ⊕ PLift (s = ∅))
    (hsum : ∀ (s : Finset ℕ) (f : ℕ → ℕ),
      (∑ p : Part3 s, f p.1.1.card * f p.1.2.1.card * f p.1.2.2.card) =
        binConv f (binConv f f) s.card) :
    type_of% @OMA.S_oeis_a227250.main := by
  classical
  intro A hA₀ hA
  let f := fun n => a227250 (n+1)
  apply coeffs_from_count (f := f) ?_ ?_ A hA₀ hA
  · simpa [f] using (hcard {0}).symm.trans (card_single_label 0)
  · intro n
    let s := (Finset.range n).image (fun x => x + 2)
    have sc : s.card = n := by
      simpa [s] using Finset.card_image_of_injective (Finset.range n)
        (show Function.Injective (fun x : ℕ => x + 2) from fun _ _ h => Nat.add_right_cancel h)
    have hs : ∀ i ∈ s, 2 ≤ i := by
      intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      omega
    have h0 : 0 ∉ s := fun h => by have := hs 0 h; omega
    have h1 : 1 ∉ s := fun h => by have := hs 1 h; omega
    have sc' : (insert 0 (insert 1 s)).card = n + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [h0]), Finset.card_insert_of_notMem h1, sc]
    have he : s = ∅ ↔ n = 0 := by rw [← sc, Finset.card_eq_zero]
    have hc := Nat.card_congr (hsplit s hs)
    rw [hcard, sc', Nat.card_sum, card_exception, if_congr he rfl rfl] at hc
    have hp : Nat.card (Pieces s) = binConv f (binConv f f) n := by
      change Nat.card (Σ p : Part3 s, _) = _
      rw [Nat.card_sigma, ← sc, ← hsum]
      apply Finset.sum_congr rfl
      intro p _
      have member {x : ℕ} (hx : x ∈ p.1.1 ∪ p.1.2.1 ∪ p.1.2.2) : x ∈ s :=
        (congrArg (fun b : Finset ℕ => x ∈ b) p.2.2.2.2).mp hx
      have sub : p.1.1 ⊆ s ∧ p.1.2.1 ⊆ s ∧ p.1.2.2 ⊆ s :=
        ⟨fun _ hx => member (by simp [hx]), fun _ hx => member (by simp [hx]),
          fun _ hx => member (by simp [hx])⟩
      have ha : 0 ∉ p.1.1 := fun h => h0 (sub.1 h)
      have hb : 1 ∉ p.1.2.1 := fun h => h1 (sub.2.1 h)
      have hd : 0 ∉ p.1.2.2 := fun h => h0 (sub.2.2 h)
      simp only [Nat.card_prod, hcard, Finset.card_insert_of_notMem ha,
        Finset.card_insert_of_notMem hb, Finset.card_insert_of_notMem hd, f, Nat.mul_assoc]
    exact hc.trans ((congrArg (· + (if n = 0 then 1 else 0)) hp).trans (Nat.add_comm ..))

end A258969Proof

/- Increasing relabeling identifies trees on any finite support with the OEIS count. -/

open OMA.S_oeis_a227250

namespace A258969Proof

noncomputable def treesBounded (s : Finset ℕ) : ℕ → List Tree
  | 0 => s.toList.map Tree.leaf
  | k + 1 => s.toList.map Tree.leaf ++ (treesBounded s k).flatMap fun l =>
      (treesBounded s k).flatMap fun r => [Tree.fork .black l r, Tree.fork .white l r]

lemma treeLabelsLengthPos (t : Tree) : 0 < t.labels.length := by
  induction t with
  | leaf i => simp [Tree.labels]
  | fork c l r hl hr => simp [Tree.labels]; omega

lemma memTreesBounded (s : Finset ℕ) (k : ℕ) (t : Tree)
    (hs : ∀ i ∈ t.labels, i ∈ s) (hk : t.labels.length ≤ k) : t ∈ treesBounded s k := by
  induction k generalizing t with
  | zero => have := treeLabelsLengthPos t; omega
  | succ k ih =>
    cases t with
    | leaf i =>
      have hi := hs i (by simp [Tree.labels])
      simp [treesBounded, hi]
    | fork c l r =>
      have hl := treeLabelsLengthPos l
      have hr := treeLabelsLengthPos r
      simp only [Tree.labels, List.length_append] at hk
      have hL := ih l (fun i hi => hs i (by simp [Tree.labels, hi])) (by omega)
      have hR := ih r (fun i hi => hs i (by simp [Tree.labels, hi])) (by omega)
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨l, hL, List.mem_flatMap.mpr ⟨r, hR, ?_⟩⟩
      cases c <;> simp

instance (s : Finset ℕ) : Finite (On s) := by
  classical
  let entries := (treesBounded s s.card).toFinset
  let incl (t : On s) : entries := ⟨t.1, by
    apply List.mem_toFinset.mpr
    apply memTreesBounded
    · intro i hi
      rw [← t.property.2.2]
      exact List.mem_toFinset.mpr hi
    · exact ((List.toFinset_card_of_nodup t.property.2.1).symm.trans
        (congrArg Finset.card t.property.2.2)).le⟩
  exact Finite.of_injective incl fun a b h => Subtype.ext (congrArg (fun k : entries => k.val) h)

def relabelTree (f : ℕ → ℕ) : Tree → Tree
  | .leaf i => .leaf (f i)
  | .fork c l r => .fork c (relabelTree f l) (relabelTree f r)

lemma relabelLabels (f : ℕ → ℕ) (t : Tree) : (relabelTree f t).labels = t.labels.map f := by
  induction t <;> simp_all [relabelTree, Tree.labels]

lemma relabelLeast (f : ℕ → ℕ) (hf : StrictMono f) (t : Tree) :
    (relabelTree f t).least = f t.least := by
  induction t <;> simp_all [relabelTree, Tree.least, hf.monotone.map_min]

lemma relabelBadLeft (f : ℕ → ℕ) (hf : StrictMono f) (c : Color) (l r : Tree) :
    badLeft c (relabelTree f l) (relabelTree f r) ↔ badLeft c l r := by
  cases l with
  | leaf i => cases c <;> rfl
  | fork d u v => cases d <;> cases c <;> simp [relabelTree, badLeft, relabelLeast f hf, hf.lt_iff_lt]

lemma relabelBadRight (f : ℕ → ℕ) (c : Color) (r : Tree) :
    badRight c (relabelTree f r) ↔ badRight c r := by
  cases c <;> cases r <;> rfl

lemma relabelAdmissible (f : ℕ → ℕ) (hf : StrictMono f) (t : Tree) :
    (relabelTree f t).admissible ↔ t.admissible := by
  induction t with
  | leaf i => rfl
  | fork c l r hl hr => simp [relabelTree, Tree.admissible, relabelLeast f hf,
      hf.lt_iff_lt, relabelBadLeft f hf, relabelBadRight, hl, hr]

lemma relabelBack (f g : ℕ → ℕ) (t : Tree) (h : ∀ i ∈ t.labels, f (g i) = i) :
    relabelTree f (relabelTree g t) = t := by
  induction t with
  | leaf i => simp [relabelTree, h i (by simp [Tree.labels])]
  | fork c l r hl hr =>
    rw [relabelTree, relabelTree, hl (fun i hi => h i (by simp [Tree.labels, hi])),
      hr (fun i hi => h i (by simp [Tree.labels, hi]))]

noncomputable def onImage (f : ℕ → ℕ) (hf : StrictMono f) (s : Finset ℕ) :
    On s ≃ On (s.image f) := by
  classical
  let g := Function.invFun f
  have hgf : Function.LeftInverse g f := Function.leftInverse_invFun hf.injective
  have imageLabels (g' : ℕ → ℕ) (t : Tree) :
      (relabelTree g' t).labels.toFinset = t.labels.toFinset.image g' := by
    ext i
    simp [relabelLabels]
  have hfg (t : On (s.image f)) (i : ℕ) (hi : i ∈ t.val.labels) : f (g i) = i := by
    have ht := t.property.2.2 ▸ List.mem_toFinset.mpr hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    rw [hgf]
  refine {
    toFun := fun t => ⟨relabelTree f t, (relabelAdmissible f hf _).mpr t.property.1,
      by simpa only [relabelLabels] using t.property.2.1.map hf.injective,
      by rw [imageLabels, t.property.2.2]⟩
    invFun := fun t => ⟨relabelTree g t, ?_, ?_, ?_⟩
    left_inv := fun t => Subtype.ext (relabelBack g f _ (fun i _ => hgf i))
    right_inv := fun t => Subtype.ext (relabelBack f g _ (hfg t)) }
  · apply (relabelAdmissible f hf _).mp
    rw [relabelBack f g t.val (hfg t)]
    exact t.property.1
  · rw [relabelLabels]
    apply t.property.2.1.map_on
    intro i hi j hj hij
    rw [← hfg t i hi, ← hfg t j hj, hij]
  · rw [imageLabels, t.property.2.2, Finset.image_image]
    change s.image (g ∘ f) = s
    rw [hgf.comp_eq_id, Finset.image_id]

def expandLabel (s : Finset ℕ) (i : ℕ) : ℕ :=
  if h : i < s.card then s.orderEmbOfFin rfl ⟨i, h⟩ else s.sup id + i + 1

lemma expandStrict (s : Finset ℕ) : StrictMono (expandLabel s) := by
  intro i j hij
  by_cases hi : i < s.card <;> by_cases hj : j < s.card
  · simpa [expandLabel, hi, hj] using (s.orderEmbOfFin rfl).strictMono (show (⟨i, hi⟩ : Fin s.card) < ⟨j, hj⟩ from hij)
  · simp [expandLabel, hi, hj]
    have hmem := s.orderEmbOfFin_mem rfl ⟨i, hi⟩
    have hle := Finset.le_sup (f := id) hmem
    dsimp at hle
    omega
  · omega
  · simp [expandLabel, hi, hj, hij]

lemma expandRange (s : Finset ℕ) : (Finset.range s.card).image (expandLabel s) = s := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have h := Finset.mem_range.mp hi
    simpa [expandLabel, h] using s.orderEmbOfFin_mem rfl ⟨i, h⟩
  · intro ha
    let x := (s.orderIsoOfFin rfl).symm ⟨a, ha⟩
    refine Finset.mem_image.mpr ⟨x.val, Finset.mem_range.mpr x.isLt, ?_⟩
    simpa [expandLabel, x.isLt, ← Finset.coe_orderIsoOfFin_apply, x] using
      congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨a, ha⟩)

lemma card_on (s : Finset ℕ) : Nat.card (On s) = a227250 s.card := by
  have h := Nat.card_congr (onImage (expandLabel s) (expandStrict s) (Finset.range s.card))
  rw [expandRange] at h
  rw [← h, a227250]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro t
  have hr : (List.range s.card).toFinset = Finset.range s.card := by ext i; simp
  constructor
  · rintro ⟨ha, hn, hs⟩
    exact ⟨List.perm_of_nodup_nodup_toFinset_eq hn List.nodup_range (hs.trans hr.symm), ha⟩
  · rintro ⟨hp, ha⟩
    exact ⟨ha, hp.nodup_iff.mpr List.nodup_range, (List.toFinset_eq_of_perm _ _ hp).trans hr⟩

end A258969Proof

/- Choose the first and second parts successively to count ordered partitions. -/

namespace A258969Proof

abbrev PartChoices (s : Finset ℕ) := (a : s.powerset) × (s \ a.val).powerset

def partOfChoices (s : Finset ℕ) (p : PartChoices s) : Part3 s := by
  rcases p with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have ha' := Finset.mem_powerset.mp ha
  have hb' := Finset.mem_powerset.mp hb
  refine ⟨(a, b, (s \ a) \ b), ?_, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun x hxa hxb => (Finset.mem_sdiff.mp (hb' hxb)).2 hxa
  · exact Finset.disjoint_left.mpr fun x hxa hxc =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxc).1).2 hxa
  · exact Finset.disjoint_left.mpr fun x hxb hxc => (Finset.mem_sdiff.mp hxc).2 hxb
  · ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    have hb'' : x ∈ b → x ∈ s := fun hx => (Finset.mem_sdiff.mp (hb' hx)).1
    have ha'' : x ∈ a → x ∈ s := fun hx => ha' hx
    tauto

def partChoiceEquiv (s : Finset ℕ) : PartChoices s ≃ Part3 s where
  toFun := partOfChoices s
  invFun p := by
    refine ⟨⟨p.1.1, Finset.mem_powerset.mpr ?_⟩, ⟨p.1.2.1, Finset.mem_powerset.mpr ?_⟩⟩
    · intro x hx
      rw [← p.2.2.2.2]
      simp [hx]
    ·
      intro x hxb
      apply Finset.mem_sdiff.mpr
      exact ⟨by rw [← p.2.2.2.2]; simp [hxb], fun hxa => Finset.disjoint_left.mp p.2.1 hxa hxb⟩
  left_inv := by
    rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    rfl
  right_inv := by
    rintro ⟨⟨a,b,c⟩, hab, hac, hbc, rfl⟩
    apply Subtype.ext
    change (a, b, ((a ∪ b ∪ c) \ a) \ b) = (a, b, c)
    congr 2
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    have ha : x ∈ c → x ∉ a := fun hxc hxa => Finset.disjoint_left.mp hac hxa hxc
    have hb : x ∈ c → x ∉ b := fun hxc hxb => Finset.disjoint_left.mp hbc hxb hxc
    tauto

instance (s : Finset ℕ) : Fintype (Part3 s) :=
  Fintype.ofEquiv (PartChoices s) (partChoiceEquiv s)

lemma sum_powerset_binConv (s : Finset ℕ) (f g : ℕ → ℕ) :
    (∑ a : s.powerset, f a.val.card * g (s \ a.val).card) = binConv f g s.card := by
  calc
    _ = ∑ a : s.powerset, f a.val.card * g (s.card - a.val.card) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp a.property)]
    _ = ∑ a ∈ s.powerset, f a.card * g (s.card - a.card) := by
      rw [Finset.sum_coe_sort (f := fun a : Finset ℕ => f a.card * g (s.card - a.card))]
    _ = binConv f g s.card := by
      simpa [binConv, Nat.nsmul_eq_mul, Nat.mul_assoc] using
        (Finset.sum_powerset_apply_card (x := s) (fun i => f i * g (s.card - i)))

theorem sum_part3 (s : Finset ℕ) (f : ℕ → ℕ) :
    (∑ p : Part3 s, f p.val.1.card * f p.val.2.1.card * f p.val.2.2.card) =
      binConv f (binConv f f) s.card := by
  classical
  rw [← sum_powerset_binConv]
  calc
    _ = ∑ p : PartChoices s, f p.1.val.card * f p.2.val.card *
        f ((s \ p.1.val) \ p.2.val).card := by
      symm
      apply Fintype.sum_equiv (partChoiceEquiv s)
      rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      rfl
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro a _
      rw [← sum_powerset_binConv, Finset.mul_sum]
      simp only [Nat.mul_assoc]

end A258969Proof

/- The lowest common ancestor of 0 and 1 is white except in the black two-leaf tree. -/

open OMA.S_oeis_a227250

namespace A258969Proof

def blackTwo : Tree := .fork .black (.leaf 0) (.leaf 1)

def cutTriple : Tree → Option (Tree × Tree × Tree)
  | .leaf _ => none
  | .fork c l r =>
    if r.least = 1 then
      match c with
      | .white => some (l, r, .leaf 0)
      | .black => none
    else (cutTriple l).map fun p => (p.1, p.2.1, .fork c p.2.2 r)

inductive CutAt (l r : Tree) : Tree → Tree → Prop where
  | here : CutAt l r (.leaf 0) (.fork .white l r)
  | step {u t : Tree} (c : Color) (v : Tree) :
      CutAt l r u t → CutAt l r (.fork c u v) (.fork c t v)

def cutGap (t : Tree) : Prop := ∀ i ∈ t.labels, i = 0 ∨ 2 ≤ i

lemma cutLeastMem (t : Tree) : t.least ∈ t.labels := by
  induction t with
  | leaf => simp [Tree.least, Tree.labels]
  | fork c l r hl hr =>
    unfold Tree.least Tree.labels
    rcases le_total l.least r.least with h | h
    · simp [min_eq_left h, hl]
    · simp [min_eq_right h, hr]

lemma cutLeastLe {t : Tree} {i : ℕ} (hi : i ∈ t.labels) : t.least ≤ i := by
  induction t with
  | leaf => simpa [Tree.labels, Tree.least] using le_of_eq (List.mem_singleton.mp hi).symm
  | fork c l r hl hr =>
    rcases List.mem_append.mp hi with h | h
    · exact le_trans (min_le_left _ _) (hl h)
    · exact le_trans (min_le_right _ _) (hr h)

lemma cutShape (t : Tree) (ht : t.admissible) (hn : t.labels.Nodup)
    (h0 : t.least = 0) (h1 : 1 ∈ t.labels) :
    t = blackTwo ∨ ∃ l r u, CutAt l r u t ∧
      u.least = 0 ∧ cutGap u ∧ l.least = 0 ∧ r.least = 1 := by
  induction t with
  | leaf i => simp [Tree.least] at h0; simp [Tree.labels, h0] at h1
  | fork c a b ia ib =>
    obtain ⟨hab, hleft, hright, ha, hb⟩ := ht
    rw [Tree.least, min_eq_left hab.le] at h0
    obtain ⟨hna, hnb, sep⟩ := List.nodup_append.mp hn
    by_cases hbr : b.least = 1
    · cases c with
      | white =>
        exact Or.inr ⟨a, b, .leaf 0, .here, rfl, fun i hi => Or.inl (List.mem_singleton.mp hi), h0, hbr⟩
      | black =>
        left
        cases b with
        | fork => exact False.elim (hright trivial)
        | leaf j =>
          change j = 1 at hbr
          subst j
          cases a with
          | leaf i =>
            change i = 0 at h0
            subst i
            rfl
          | fork d v w =>
            cases d with
            | black => exact False.elim (hleft trivial)
            | white =>
              have hwpos : 0 < w.least := lt_of_le_of_lt (Nat.zero_le _) ha.1
              have hwne : w.least ≠ 1 := by
                intro he
                have hw := cutLeastMem w
                exact sep _ (List.mem_append_right _ hw) 1 (by simp [Tree.labels]) he
              apply False.elim
              apply hleft
              change 1 < w.least
              omega
    · have hbig : 2 ≤ b.least := by omega
      have h1a : 1 ∈ a.labels := by
        rcases List.mem_append.mp h1 with h | h
        · exact h
        · have := cutLeastLe h; omega
      rcases ia ha hna h0 h1a with hex | ⟨l, r, u, hcut, hu, hgu, hl, hr⟩
      · subst a
        cases c with
        | black => exact False.elim (hleft trivial)
        | white => exact False.elim (hleft (show 1 < b.least by omega))
      · right
        refine ⟨l, r, .fork c u b, .step c b hcut, ?_, ?_, hl, hr⟩
        · simp [Tree.least, hu]
        · intro i hi
          rcases List.mem_append.mp hi with hi | hi
          · exact hgu i hi
          · exact Or.inr (hbig.trans (cutLeastLe hi))

end A258969Proof

/- Replacing the outside tree's smallest leaf by the white fork preserves avoidance. -/

open OMA.S_oeis_a227250

namespace A258969Proof

def graft (u t : Tree) : Tree :=
  match u with
  | .leaf _ => t
  | .fork c a b => .fork c (graft a t) b

lemma graft_least_zero (u t : Tree) (h : t.least = 0) : (graft u t).least = 0 := by
  induction u with
  | leaf _ => exact h
  | fork c a b ih _ => simp [graft, Tree.least, ih]

lemma badLeft_graft_white (c : Color) (a b l r : Tree) (hr : r.least = 1)
    (hb : 2 ≤ b.least) :
    badLeft c (graft a (.fork .white l r)) b ↔ badLeft c a b := by
  cases a with
  | leaf j => cases c <;> simp [badLeft, graft, hr] <;> omega
  | fork d p q => cases c <;> cases d <;> rfl

lemma central_white_iff (l r : Tree) (hl : l.least = 0) (hr : r.least = 1) :
    (Tree.fork .white l r).admissible ↔ l.admissible ∧ r.admissible := by
  constructor
  · intro h
    exact h.2.2.2
  · rintro ⟨ha, hb⟩
    refine ⟨by omega, ?_, by cases r <;> simp [badRight], ha, hb⟩
    cases l with
    | leaf => simp [badLeft]
    | fork d p q =>
      have hpq : p.least < q.least := ha.1
      cases d <;> simp [badLeft, hr] <;> omega

lemma graft_white_iff (u l r : Tree) (hu : u.least = 0) (hl : l.least = 0)
    (hr : r.least = 1) (hgap : ∀ i ∈ u.labels, i = 0 ∨ 2 ≤ i) :
    (graft u (.fork .white l r)).admissible ↔
      u.admissible ∧ l.admissible ∧ r.admissible := by
  have hc : (Tree.fork .white l r).least = 0 := by simp [Tree.least, hl]
  induction u with
  | leaf k => simpa [graft, Tree.admissible] using central_white_iff l r hl hr
  | fork c a b ih _ =>
    have huz : min a.least b.least = 0 := hu
    by_cases hb : b.least = 0
    · constructor
      · intro h
        exact False.elim (by have hlt : (graft a (.fork .white l r)).least < b.least := h.1; omega)
      · intro h
        exact False.elim (by have hlt : a.least < b.least := h.1.1; omega)
    · have ha : a.least = 0 := by omega
      have hag : ∀ i ∈ a.labels, i = 0 ∨ 2 ≤ i := fun i hi =>
        hgap i (by simp [Tree.labels, hi])
      have hbg : 2 ≤ b.least := (hgap b.least (by simp [Tree.labels, least_mem_labels b])).resolve_left hb
      have heq : (graft a (.fork .white l r)).least = a.least :=
        (graft_least_zero a _ hc).trans ha.symm
      simp only [graft, Tree.admissible, heq, badLeft_graft_white c a b l r hr hbg,
        ih ha hag]
      tauto

end A258969Proof

/- Removing the two distinguished leaves identifies the three disjoint label sets. -/

open OMA.S_oeis_a227250

namespace A258969Proof

def spineTail : Tree → List ℕ
  | .leaf _ => []
  | .fork _ l r => spineTail l ++ r.labels

lemma labelsConsLeast (t : Tree) (ha : t.admissible) :
    t.labels = t.least :: spineTail t := by
  induction t with
  | leaf i => rfl
  | fork c l r hl _ =>
    simp [Tree.labels, Tree.least, spineTail, min_eq_left ha.1.le, hl ha.2.2.2.1]

lemma graftLabels (u t : Tree) : (graft u t).labels = t.labels ++ spineTail u := by
  induction u with
  | leaf => simp [graft, spineTail]
  | fork c a b ha _ => simp [graft, Tree.labels, spineTail, ha, List.append_assoc]

def wordOn (s : Finset ℕ) (xs : List ℕ) := xs.Nodup ∧ xs.toFinset = s

lemma consWordOn {s : Finset ℕ} {x : ℕ} {xs : List ℕ} (hx : x ∉ s) :
    wordOn (insert x s) (x :: xs) ↔ wordOn s xs := by
  constructor
  · rintro ⟨hnd, hset⟩
    have hd := List.nodup_cons.mp hnd
    refine ⟨hd.2, ?_⟩
    ext i
    by_cases hi : i = x
    · subst i; simp [hx, hd.1]
    · simpa [hi] using (Finset.ext_iff.mp hset i)
  · rintro ⟨hn, he⟩
    have hnot : x ∉ xs := fun h => hx (he ▸ List.mem_toFinset.mpr h)
    exact ⟨List.nodup_cons.mpr ⟨hnot, hn⟩, by simp [he]⟩

lemma disjointWords (a b : List ℕ) : a.Disjoint b ↔ Disjoint a.toFinset b.toFinset := by
  simp only [List.disjoint_left, Finset.disjoint_left, List.mem_toFinset]

lemma splitNodup (a b c : List ℕ) : (a ++ b ++ c).Nodup ↔
    a.Nodup ∧ b.Nodup ∧ c.Nodup ∧ Disjoint a.toFinset b.toFinset ∧
    Disjoint a.toFinset c.toFinset ∧ Disjoint b.toFinset c.toFinset := by
  simp only [List.nodup_append', disjointWords, List.toFinset_append, Finset.disjoint_union_left]
  tauto

lemma pieceSupports (s : Finset ℕ) (hs : ∀ i ∈ s, 2 ≤ i) (l r u : Tree)
    (ha : l.admissible) (hb : r.admissible) (hl : l.least = 0) (hr : r.least = 1) :
    wordOn (insert 0 (insert 1 s)) (graft u (.fork .white l r)).labels ↔
    (spineTail l).Nodup ∧ (spineTail r).Nodup ∧ (spineTail u).Nodup ∧
      Disjoint (spineTail l).toFinset (spineTail r).toFinset ∧
      Disjoint (spineTail l).toFinset (spineTail u).toFinset ∧
      Disjoint (spineTail r).toFinset (spineTail u).toFinset ∧
      (spineTail l).toFinset ∪ (spineTail r).toFinset ∪ (spineTail u).toFinset = s := by
  let a := spineTail l
  let b := spineTail r
  let c := spineTail u
  have hp : (graft u (.fork .white l r)).labels.Perm (0 :: 1 :: (a ++ b ++ c)) := by
    rw [graftLabels, Tree.labels, labelsConsLeast l ha, labelsConsLeast r hb, hl, hr]
    change ((0 :: a) ++ (1 :: b) ++ c).Perm (0 :: 1 :: (a ++ b ++ c))
    simp only [List.cons_append, List.append_assoc]
    exact List.Perm.cons _ List.perm_middle
  have he := List.toFinset_eq_of_perm _ _ hp
  have hw : wordOn (insert 0 (insert 1 s)) (graft u (.fork .white l r)).labels ↔
      wordOn (insert 0 (insert 1 s)) (0 :: 1 :: (a ++ b ++ c)) := by
    simp only [wordOn, hp.nodup_iff, he]
  have h0 : 0 ∉ s := fun h => by have := hs 0 h; omega
  have h1 : 1 ∉ s := fun h => by have := hs 1 h; omega
  rw [hw, consWordOn (by simp [h0]), consWordOn h1]
  unfold wordOn
  simp only [splitNodup, List.toFinset_append, a, b, c]
  tauto

lemma partSubset (s : Finset ℕ) (p : Part3 s) :
    p.val.1 ⊆ s ∧ p.val.2.1 ⊆ s ∧ p.val.2.2 ⊆ s := by
  have he := p.property.2.2.2
  refine ⟨fun i hi => he ▸ (by simp [hi]), fun i hi => he ▸ (by simp [hi]),
    fun i hi => he ▸ (by simp [hi])⟩

lemma anchorLeast {k : ℕ} {q : Finset ℕ} (t : On (insert k q))
    (hq : ∀ i ∈ q, k ≤ i) : t.val.least = k := by
  have hlab (i : ℕ) : i ∈ t.val.labels ↔ i ∈ insert k q := by
    exact List.mem_toFinset.symm.trans (Finset.ext_iff.mp t.property.2.2 i)
  apply le_antisymm
  · exact cutLeastLe ((hlab k).mpr (Finset.mem_insert_self _ _))
  · rcases Finset.mem_insert.mp ((hlab _).mp (cutLeastMem t.val)) with he | hi
    · exact he.ge
    · exact hq _ hi

lemma anchorTail {k : ℕ} {q : Finset ℕ} (t : On (insert k q))
    (hk : k ∉ q) (hleast : t.val.least = k) : wordOn q (spineTail t.val) := by
  apply (consWordOn hk).mp
  have he := labelsConsLeast _ t.property.1
  rw [hleast] at he
  exact he ▸ t.property.2

end A258969Proof

/- The three trees at a cut remember their minimum labels and their combined support. -/

open OMA.S_oeis_a227250

namespace A258969Proof

def ValidPieces (s : Finset ℕ) (p : Tree × Tree × Tree) : Prop :=
  p.1.admissible ∧ p.2.1.admissible ∧ p.2.2.admissible ∧
  p.1.least = 0 ∧ p.2.1.least = 1 ∧ p.2.2.least = 0 ∧ cutGap p.2.2 ∧
  (graft p.2.2 (.fork .white p.1 p.2.1)).labels.Nodup ∧
  (graft p.2.2 (.fork .white p.1 p.2.1)).labels.toFinset = insert 0 (insert 1 s)

end A258969Proof

/- The leaf labels of the trees recover the partition uniquely. -/

open OMA.S_oeis_a227250

namespace A258969Proof

def forgetPieces {s : Finset ℕ} (z : Pieces s) : Tree × Tree × Tree :=
  (z.2.1.val, z.2.2.1.val, z.2.2.2.val)

lemma support_eq_of_tree_eq {k : ℕ} {a b : Finset ℕ}
    {t : On (insert k a)} {u : On (insert k b)}
    (ha : k ∉ a) (hb : k ∉ b) (h : t.val = u.val) : a = b := by
  have eq : insert k a = insert k b :=
    t.property.2.2.symm.trans ((congrArg (fun x : Tree => x.labels.toFinset) h).trans u.property.2.2)
  simpa [ha, hb] using congrArg (fun d : Finset ℕ => d.erase k) eq

lemma forgetPieces_injective (s : Finset ℕ) (hs : ∀ i ∈ s, 2 ≤ i) :
    Function.Injective (@forgetPieces s) := by
  rintro ⟨p, l, r, u⟩ ⟨q, l', r', u'⟩ h
  change (l.val, r.val, u.val) = (l'.val, r'.val, u'.val) at h
  simp only [Prod.mk.injEq] at h
  have outside (z : Part3 s) (k : ℕ) (hk : k < 2) :
      k ∉ z.val.1 ∧ k ∉ z.val.2.1 ∧ k ∉ z.val.2.2 := by
    have hnot : k ∉ z.val.1 ∪ z.val.2.1 ∪ z.val.2.2 := by
      rw [z.property.2.2.2]
      exact fun hi => (Nat.not_le.mpr hk) (hs k hi)
    simpa using hnot
  have h0p := outside p 0 (by decide)
  have h1p := outside p 1 (by decide)
  have h0q := outside q 0 (by decide)
  have h1q := outside q 1 (by decide)
  have ep : p = q := Subtype.ext (Prod.ext
    (support_eq_of_tree_eq h0p.1 h0q.1 h.1)
    (Prod.ext (support_eq_of_tree_eq h1p.2.1 h1q.2.1 h.2.1)
      (support_eq_of_tree_eq h0p.2.2 h0q.2.2 h.2.2)))
  subst q
  obtain rfl : l = l' := Subtype.ext h.1
  obtain rfl : r = r' := Subtype.ext h.2.1
  obtain rfl : u = u' := Subtype.ext h.2.2
  rfl

end A258969Proof

/- Each valid triple is equivalent to three trees on the parts of a partition. -/

open OMA.S_oeis_a227250

namespace A258969Proof

lemma forgottenValid (s : Finset ℕ) (hs : ∀ i ∈ s, 2 ≤ i) (z : Pieces s) :
    ValidPieces s (forgetPieces z) := by
  obtain ⟨p, l, r, u⟩ := z
  obtain ⟨sa, sb, sc⟩ := partSubset s p
  have hla : ∀ i ∈ p.val.1, 2 ≤ i := fun i hi => hs i (sa hi)
  have hra : ∀ i ∈ p.val.2.1, 2 ≤ i := fun i hi => hs i (sb hi)
  have hua : ∀ i ∈ p.val.2.2, 2 ≤ i := fun i hi => hs i (sc hi)
  have hl := anchorLeast l (fun _ _ => Nat.zero_le _)
  have hr := anchorLeast r (fun i hi => by have := hra i hi; omega)
  have hu := anchorLeast u (fun _ _ => Nat.zero_le _)
  have wl := anchorTail l (fun h => by have := hla 0 h; omega) hl
  have wr := anchorTail r (fun h => by have := hra 1 h; omega) hr
  have wu := anchorTail u (fun h => by have := hua 0 h; omega) hu
  refine ⟨l.property.1, r.property.1, u.property.1, hl, hr, hu, ?_, ?_⟩
  · intro i hi
    have h := List.mem_toFinset.mpr hi
    change i ∈ u.val.labels.toFinset at h
    rw [u.property.2.2, Finset.mem_insert] at h
    exact h.imp_right (hua i)
  · apply (pieceSupports s hs l.val r.val u.val l.property.1 r.property.1 hl hr).mpr
    refine ⟨wl.1, wr.1, wu.1, ?_⟩
    rw [wl.2, wr.2, wu.2]
    exact p.property

lemma treeOfTail {k : ℕ} {q : Finset ℕ} {t : Tree} (ha : t.admissible)
    (hl : t.least = k) (ht : wordOn q (spineTail t)) (hk : k ∉ q) :
    t.labels.Nodup ∧ t.labels.toFinset = insert k q := by
  have he := (consWordOn hk).mpr ht
  rwa [labelsConsLeast t ha, hl]

lemma rawComesFromPieces (s : Finset ℕ) (hs : ∀ i ∈ s, 2 ≤ i)
    (v : Tree × Tree × Tree) (hv : ValidPieces s v) :
    ∃ z : Pieces s, forgetPieces z = v := by
  obtain ⟨l, r, u⟩ := v
  obtain ⟨ha, hb, hc, hl, hr, hu, _, hn, he⟩ := hv
  obtain ⟨wl, wr, wu, hab, hac, hbc, htotal⟩ :=
    (pieceSupports s hs l r u ha hb hl hr).mp ⟨hn, he⟩
  let p : Part3 s := ⟨((spineTail l).toFinset, (spineTail r).toFinset, (spineTail u).toFinset),
    hab, hac, hbc, htotal⟩
  obtain ⟨sa, sb, sc⟩ := partSubset s p
  have h₀ : 0 ∉ s := fun h => by have := hs 0 h; omega
  have h₁ : 1 ∉ s := fun h => by have := hs 1 h; omega
  let L : On (insert 0 p.val.1) := ⟨l, ha, treeOfTail ha hl ⟨wl, rfl⟩ (fun h => h₀ (sa h))⟩
  let R : On (insert 1 p.val.2.1) := ⟨r, hb, treeOfTail hb hr ⟨wr, rfl⟩ (fun h => h₁ (sb h))⟩
  let U : On (insert 0 p.val.2.2) := ⟨u, hc, treeOfTail hc hu ⟨wu, rfl⟩ (fun h => h₀ (sc h))⟩
  exact ⟨⟨p, L, R, U⟩, rfl⟩

noncomputable def piecesRawEquiv (s : Finset ℕ) (hs : ∀ i ∈ s, 2 ≤ i) :
    Pieces s ≃ {p // ValidPieces s p} :=
  Equiv.ofBijective (fun z => ⟨forgetPieces z, forgottenValid s hs z⟩) ⟨
    fun _ _ h => forgetPieces_injective s hs (congrArg Subtype.val h), by
      intro v
      obtain ⟨z, hz⟩ := rawComesFromPieces s hs v.val v.property
      exact ⟨z, Subtype.ext hz⟩⟩

end A258969Proof

/- Grafting and cutting recover one another, with the black tree as the exceptional case. -/

open OMA.S_oeis_a227250

namespace A258969Proof

lemma cutAt_graft {l r u t : Tree} (h : CutAt l r u t) :
    graft u (.fork .white l r) = t := by
  induction h with
  | here => rfl
  | step c v h ih => simp [graft, ih]

lemma cutGraft (u l r : Tree) (hu : u.admissible) (hu0 : u.least = 0) (hg : cutGap u)
    (hr1 : r.least = 1) : cutTriple (graft u (.fork .white l r)) = some (l,r,u) := by
  induction u with
  | leaf i =>
    change i = 0 at hu0
    subst i
    simp [graft, cutTriple, hr1]
  | fork c a b ih _ =>
    have hlt := hu.1
    rw [Tree.least, min_eq_left hlt.le] at hu0
    have hbig := hg b.least (List.mem_append_right _ (cutLeastMem b))
    have hne : b.least ≠ 1 := by omega
    have hga : cutGap a := fun i hi => hg i (List.mem_append_left _ hi)
    simp [graft, cutTriple, hne, ih hu.2.2.2.1 hu0 hga]

def rawTree (s : Finset ℕ) :
    {p // ValidPieces s p} ⊕ PLift (s = ∅) → On (insert 0 (insert 1 s))
  | .inl ⟨⟨l,r,u⟩, ⟨hl, hr, hu, hl0, hr1, hu0, hg, hn, hs⟩⟩ =>
    ⟨graft u (.fork .white l r),
      (graft_white_iff _ _ _ hu0 hl0 hr1 hg).mpr ⟨hu, hl, hr⟩, hn, hs⟩
  | .inr h => ⟨blackTwo, by simp [blackTwo, Tree.admissible, Tree.least, badRight, badLeft],
      by simp [blackTwo, Tree.labels], by simp [blackTwo, Tree.labels, h.down]⟩

lemma rawRecover (s : Finset ℕ) (q : {p // ValidPieces s p} ⊕ PLift (s = ∅)) :
    cutTriple (rawTree s q).1 = Sum.elim (fun p => some p.val) (fun _ => none) q := by
  rcases q with ⟨⟨l,r,u⟩, ⟨hl,hr,hu,hl0,hr1,hu0,hg,hn,hs⟩⟩ | h
  · exact cutGraft u l r hu hu0 hg hr1
  · rfl

lemma rawTree_inj (s : Finset ℕ) : Function.Injective (rawTree s) := by
  intro a b h
  have he := congrArg (fun t : On (insert 0 (insert 1 s)) => cutTriple t.val) h
  change cutTriple (rawTree s a).val = cutTriple (rawTree s b).val at he
  rw [rawRecover, rawRecover] at he
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (Subtype.ext (Option.some.inj he))
  · cases he
  · cases he
  · exact congrArg Sum.inr (Subsingleton.elim a b)

lemma rawTree_surj (s : Finset ℕ) (hs : ∀ i ∈ s, 2 ≤ i) : Function.Surjective (rawTree s) := by
  rintro ⟨t, ht, hn, he⟩
  have h0 : 0 ∈ t.labels := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
  have h1 : 1 ∈ t.labels := by
    apply List.mem_toFinset.mp
    rw [he]
    simp
  rcases cutShape t ht hn (Nat.eq_zero_of_le_zero (cutLeastLe h0)) h1 with
    hblack | ⟨l,r,u,hcut,hu0,hg,hl0,hr1⟩
  · subst t
    have hempty : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hmem : i ∈ blackTwo.labels.toFinset := by rw [he]; simp [hi]
      simp [blackTwo, Tree.labels] at hmem
      have := hs i hi
      omega
    exact ⟨.inr ⟨hempty⟩, rfl⟩
  · have heq := cutAt_graft hcut
    subst t
    obtain ⟨hu,hl,hr⟩ := (graft_white_iff _ _ _ hu0 hl0 hr1 hg).mp ht
    exact ⟨.inl ⟨(l,r,u), hl,hr,hu,hl0,hr1,hu0,hg,hn,he⟩, rfl⟩

noncomputable def rawSplitEquiv (s : Finset ℕ) (hs : ∀ i ∈ s, 2 ≤ i) :
    On (insert 0 (insert 1 s)) ≃ {p // ValidPieces s p} ⊕ PLift (s = ∅) :=
  (Equiv.ofBijective (rawTree s) ⟨rawTree_inj s, rawTree_surj s hs⟩).symm

end A258969Proof

/- The full bijection counts every admissible tree exactly once. -/

open OMA.S_oeis_a227250

namespace A258969Proof

noncomputable def splitEquiv (s : Finset ℕ) (hs : ∀ i ∈ s, 2 ≤ i) :
    On (insert 0 (insert 1 s)) ≃ Pieces s ⊕ PLift (s = ∅) :=
  (rawSplitEquiv s hs).trans (Equiv.sumCongr (piecesRawEquiv s hs).symm (Equiv.refl _))

end A258969Proof

open A258969Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a227250.main := by
  exact assemble card_on splitEquiv sum_part3
