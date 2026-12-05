import OMAStatements.S_mo_503435

/-!
# Almost every oracle is a cipher

Source: https://mathoverflow.net/questions/503435
Credit: @lozeio

Under independent fair-coin sampling, almost every set of naturals encrypts every
message with no positive common lower bound on the degrees of its encodings.

The null-cone theorem follows by finding a cylinder on which a fixed oracle program
has success probability greater than one half. Finite witnesses identify the unique
majority output effectively. Fubini and compact inner regularity then yield a
positive-measure compact set of pairs of streams with only computable common lower
bounds.

At each level of an encoding, the two streams specify a prefix rectangle. Many
descendant rectangles retain enough mass. Their pairs of coordinate prefixes form
a dense bipartite graph, which has a large matching. With independent fair labels
on the two sides, the chance that none of the matching edges carries a prescribed
bit at both ends is exactly (3/4) to the matching size. The level lengths are
computable and make the sum of failure probabilities less than one. Accordingly,
with positive probability one table realizes every bit of every possible message.
Disjoint columns of an oracle are independent, so almost every oracle contains
such a table. Reading either coordinate prefix is computable from the corresponding
stream. Each message has two encodings with no noncomputable common lower bound.
-/

section
namespace DegreeCipher

abbrev Stream := ℕ → Bool

def realOracle (x : Stream) (n : ℕ) : Part ℕ := Part.some (x n).toNat

def GoodPair (p : Stream × Stream) : Prop :=
  ∀ h : ℕ → ℕ, ComputableIn {realOracle p.1} h → ComputableIn {realOracle p.2} h → Computable h

noncomputable def coin : MeasureTheory.Measure Stream :=
  MeasureTheory.Measure.infinitePi fun _ : ℕ =>
    ProbabilityTheory.bernoulliMeasure true false (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)

instance : MeasureTheory.IsProbabilityMeasure coin := by unfold coin; infer_instance

end DegreeCipher
end

section
namespace DegreeCipher
open Filter
open scoped Topology

inductive OCode
  | zero | succ | left | right | query
  | pair (a b : OCode) | comp (a b : OCode) | prec (a b : OCode) | rfind (a : OCode)
  deriving Countable

def OCode.eval (q : ℕ →. ℕ) : OCode → ℕ →. ℕ
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun n => n.unpair.1
  | .right => fun n => n.unpair.2
  | .query => q
  | .pair a b => fun n => Nat.pair <$> a.eval q n <*> b.eval q n
  | .comp a b => fun n => (b.eval q n).bind (a.eval q)
  | .prec a b => fun p =>
      p.unpair.2.rec (a.eval q p.unpair.1) fun i ih => ih.bind fun u =>
        b.eval q (Nat.pair p.unpair.1 (Nat.pair i u))
  | .rfind a => fun n => Nat.rfind fun i => (fun m => m = 0) <$> a.eval q (Nat.pair n i)

theorem computableIn_iff_code (q : ℕ →. ℕ) (h : ℕ → ℕ) :
    ComputableIn {q} h ↔ ∃ c : OCode, c.eval q = fun n => Part.some (h n) := by
  change RecursiveIn _ _ ↔ _
  change RecursiveIn {q} (show ℕ →. ℕ from fun n => Part.some (h n)) ↔ _
  rw [@RecursiveIn.iff_nat (fun n => Part.some (h n)) {q}]
  constructor
  · generalize (fun n => Part.some (h n)) = f
    intro hf
    induction hf with
    | zero => exact ⟨.zero, rfl⟩
    | succ => exact ⟨.succ, rfl⟩
    | left => exact ⟨.left, rfl⟩
    | right => exact ⟨.right, rfl⟩
    | oracle g hg => exact ⟨.query, (Set.mem_singleton_iff.mp hg).symm⟩
    | pair _ _ i j => obtain ⟨a,rfl⟩ := i; obtain ⟨b,rfl⟩ := j; exact ⟨.pair a b,rfl⟩
    | comp _ _ i j => obtain ⟨a,rfl⟩ := i; obtain ⟨b,rfl⟩ := j; exact ⟨.comp a b,rfl⟩
    | prec _ _ i j => obtain ⟨a,rfl⟩ := i; obtain ⟨b,rfl⟩ := j; exact ⟨.prec a b,rfl⟩
    | rfind _ i => obtain ⟨a,rfl⟩ := i; exact ⟨.rfind a,rfl⟩
  · rintro ⟨c,hc⟩
    rw [← hc]
    clear hc
    induction c with
    | zero => exact .zero
    | succ => exact .succ
    | left => exact .left
    | right => exact .right
    | query => exact .oracle q (Set.mem_singleton _)
    | pair _ _ i j => exact .pair i j
    | comp _ _ i j => exact .comp i j
    | prec _ _ i j => exact .prec i j
    | rfind _ i => exact .rfind i

/-- An oracle program preserves eventual agreement of defined answers. -/
theorem OCode.eventually_eval {I : Type*} (l : Filter I) {q : ℕ →. ℕ} {p : I → ℕ →. ℕ}
    (hp : ∀ n a, a ∈ q n → ∀ᶠ i in l, a ∈ p i n) (c : OCode) :
    ∀ n a, a ∈ c.eval q n → ∀ᶠ i in l, a ∈ c.eval (p i) n := by
  induction c with
  | zero | succ | left | right => exact fun _ _ h => Eventually.of_forall (fun _ => h)
  | query => exact hp
  | pair a b ia ib =>
    intro n r h
    change r ∈ ((a.eval q n).map Nat.pair).bind (fun f => (b.eval q n).map f) at h
    obtain ⟨_,hh,hb⟩ := Part.mem_bind_iff.mp h
    obtain ⟨u,hu,rfl⟩ := (Part.mem_map_iff _).mp hh
    obtain ⟨v,hv,rfl⟩ := (Part.mem_map_iff _).mp hb
    filter_upwards [ia n u hu, ib n v hv] with i hi hj
    exact Part.mem_bind_iff.mpr ⟨_, Part.mem_map _ hi, Part.mem_map _ hj⟩
  | comp a b ia ib =>
    intro n r h
    obtain ⟨u,hu,hr⟩ := Part.mem_bind_iff.mp h
    filter_upwards [ib n u hu, ia u r hr] with i hi hj
    exact Part.mem_bind_iff.mpr ⟨u,hi,hj⟩
  | prec a b ia ib =>
    intro n
    unfold eval
    induction n.unpair.2 with
    | zero => exact ia _
    | succ k ih =>
      intro r h
      obtain ⟨u,hu,hr⟩ := Part.mem_bind_iff.mp h
      filter_upwards [ih u hu, ib _ r hr] with i hi hj
      exact Part.mem_bind_iff.mpr ⟨u,hi,hj⟩
  | rfind a ia =>
    intro n r h
    have he (m : ℕ) (v : Bool) :
        v ∈ ((a.eval q (Nat.pair n m)).map (fun i => decide (i=0))) →
        ∀ᶠ k in l, v ∈ ((a.eval (p k) (Nat.pair n m)).map (fun i => decide (i=0))) := by
      intro hm
      obtain ⟨v',hv',rfl⟩ := (Part.mem_map_iff _).mp hm
      filter_upwards [ia _ v' hv'] with k hk
      exact Part.mem_map _ hk
    have ht := he r true (Nat.rfind_spec h)
    have hf := eventually_all.mpr fun i : Fin r => he i false (Nat.rfind_min h i.isLt)
    filter_upwards [ht,hf] with k h₁ h₂
    exact Nat.mem_rfind.mpr ⟨h₁,fun {m} hm => h₂ ⟨m,hm⟩⟩

def wordOracle (w : List Bool) (n : ℕ) : Part ℕ := (Part.ofOption w[n]?).map Bool.toNat

def initial (x : Stream) (k : ℕ) := List.ofFn fun i : Fin k => x i

@[simp] theorem initial_length (x : Stream) (k : ℕ) : (initial x k).length = k := by simp [initial]

theorem wordOracle_sound {w : List Bool} {x : Stream}
    (hw : ∀ i : Fin w.length, x i = w[i]) :
    ∀ n a, a ∈ wordOracle w n → a ∈ realOracle x n := by
  intro n a ha
  by_cases hn : n < w.length
  · simpa [wordOracle, List.getElem?_eq_getElem hn, realOracle, hw ⟨n,hn⟩] using ha
  · simp [wordOracle, List.getElem?_eq_none (by omega : w.length ≤ n)] at ha

theorem eval_word_sound (c : OCode) {w : List Bool} {x : Stream}
    (hw : ∀ i : Fin w.length, x i = w[i]) {n a : ℕ} :
    a ∈ c.eval (wordOracle w) n → a ∈ c.eval (realOracle x) n := by
  apply c.eventually_eval (pure ()) (p := fun _ => realOracle x)
  exact fun n a ha => Eventually.of_forall (fun _ => wordOracle_sound hw n a ha)

theorem eval_initial_eventually (c : OCode) (x : Stream) {n a : ℕ} :
    a ∈ c.eval (realOracle x) n → ∀ᶠ k : ℕ in atTop, a ∈ c.eval (wordOracle (initial x k)) n := by
  refine c.eventually_eval atTop (p := fun k : ℕ => wordOracle (initial x k)) ?_ n a
  intro m r hr
  filter_upwards [eventually_gt_atTop m] with k hk
  simpa [wordOracle, initial, List.getElem?_eq_getElem (by simpa : m < (List.ofFn fun i : Fin k => x i).length), realOracle] using hr


open Computable in
theorem OCode.word_partrec (c : OCode) : Partrec₂ (fun w n => c.eval (wordOracle w) n) := by
  let unp : Computable Nat.unpair := Primrec.unpair.to_comp
  let np : Computable₂ Nat.pair := Primrec₂.natPair.to_comp
  induction c with
  | zero => exact (Computable.const 0).partrec
  | succ => exact (Computable.succ.comp snd).partrec
  | left => exact (fst.comp (unp.comp snd)).partrec
  | right => exact (snd.comp (unp.comp snd)).partrec
  | query => exact (Computable.ofOption list_getElem?).map ((Primrec.dom_bool Bool.toNat).to_comp.comp snd).to₂
  | pair a b ia ib =>
    have h : Partrec (fun s : List Bool × ℕ => (a.eval (wordOracle s.1) s.2).bind (fun u =>
        (b.eval (wordOracle s.1) s.2).map (Nat.pair u))) :=
      ia.bind (((ib.comp (fst.comp fst) (snd.comp fst)).map
        ((np.comp (snd.comp fst) snd).to₂)).to₂)
    exact h.of_eq fun s => by
      apply Part.ext
      intro r
      simp [OCode.eval, Seq.seq, Part.mem_bind_iff, Part.mem_map_iff]
  | comp a b ia ib =>
    exact ib.bind (ia.comp (fst.comp fst) snd).to₂
  | prec a b ia ib =>
    exact Partrec.nat_rec (snd.comp (unp.comp snd)) (ia.comp fst (fst.comp (unp.comp snd)))
      (ib.comp (fst.comp fst) (np.comp (fst.comp (unp.comp (snd.comp fst))) (np.comp
        (fst.comp snd) (snd.comp snd)))).to₂
  | rfind a ia =>
    apply Partrec.rfind
    apply Partrec.map (ia.comp (fst.comp fst) (np.comp (snd.comp fst) snd))
    exact (Primrec.eq.comp Primrec.snd (Primrec.const (0:ℕ))).decide.to₂.to_comp


theorem eval_word_append (c : OCode) {u : List Bool} (v : List Bool) {n a : ℕ} :
    a ∈ c.eval (wordOracle u) n → a ∈ c.eval (wordOracle (u++v)) n := by
  apply c.eventually_eval (pure ()) (p := fun _ => wordOracle (u++v))
  intro i r hi
  apply Eventually.of_forall
  intro _
  by_cases h : i < u.length
  · simpa [wordOracle, List.getElem?_append_left h] using hi
  · simp [wordOracle, List.getElem?_eq_none (by omega : u.length ≤ i)] at hi

theorem eval_initial_iff (c : OCode) (x : Stream) (n a : ℕ) :
    a ∈ c.eval (realOracle x) n ↔ ∃ k, a ∈ c.eval (wordOracle (initial x k)) n := by
  constructor
  · exact fun h => (eval_initial_eventually c x h).exists
  · rintro ⟨k,h⟩
    apply eval_word_sound c _ h
    intro i
    exact (List.get_ofFn (fun j : Fin k => x j) i).symm

theorem oracle_eval_open (c : OCode) (n v : ℕ) :
    IsOpen {x : Stream | v ∈ c.eval (realOracle x) n} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨k,hk⟩ := (eval_initial_iff c x n v).mp hx
  refine ⟨PiNat.cylinder x k, ?_, PiNat.isOpen_cylinder (fun _ => Bool) x k, PiNat.self_mem_cylinder _ _⟩
  intro y hy
  apply eval_word_sound c _ hk
  intro i
  have h := PiNat.mem_cylinder_iff.mp hy i.val (by simpa using i.isLt)
  exact h.trans (List.get_ofFn (fun j : Fin k => x j) i).symm

theorem eval_word_code (c : OCode) : ∃ e : Nat.Partrec.Code, ∀ w n,
    Nat.Partrec.Code.eval e (Encodable.encode (w,n)) = c.eval (wordOracle w) n := by
  obtain ⟨e,he⟩ := Nat.Partrec.Code.exists_code.mp c.word_partrec
  refine ⟨e, fun w n => ?_⟩
  simp [he, Encodable.encodek, Part.map_id']

end DegreeCipher
end

section
namespace DegreeCipher

open MeasureTheory Set
open scoped ENNReal

/-- An oracle extends the given finite word. -/
def wordPrefix (w : List Bool) (x : Stream) : Prop :=
  ∀ i : Fin w.length, x i = w[i]

private def wordCell {n : ℕ} (b : Fin n → Bool) : Set Stream :=
  {x | ∀ i : Fin n, x i = b i}

private theorem cell_list {n : ℕ} (b : Fin n → Bool) :
    wordCell b = {x | wordPrefix (List.ofFn b) x} := by
  ext x
  simp [wordPrefix, wordCell]
  constructor
  · intro h i
    exact h ⟨i, by simpa using i.isLt⟩
  · intro h i
    exact h ⟨i, by simp⟩

private theorem cell_cylinder (x : Stream) (n : ℕ) :
    wordCell (fun i : Fin n => x i) = PiNat.cylinder x n := by
  ext y
  simp only [wordCell, Set.mem_ofPred_eq, PiNat.mem_cylinder_iff]
  exact ⟨fun h i hi => h ⟨i,hi⟩, fun h i => h i i.isLt⟩

private theorem cell_measurable {n : ℕ} (b : Fin n → Bool) : MeasurableSet (wordCell b) := by
  have h : wordCell b = ⋂ i : Fin n, {x : Stream | x i = b i} := by ext; simp [wordCell]
  rw [h]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_eq_fun (measurable_pi_apply (i : ℕ)) measurable_const

private theorem cell_disjoint {n : ℕ} {b c : Fin n → Bool} (hne : b ≠ c) :
    Disjoint (wordCell b) (wordCell c) := by
  apply Set.disjoint_left.mpr
  intro x hb hc
  exact hne (funext fun i => (hb i).symm.trans (hc i))

theorem exists_prefix_majority (S : Set Stream) (_hS : MeasurableSet S) (hp : 0 < coin S) :
    ∃ w : List Bool, coin {x | wordPrefix w x} < 2 * coin (S ∩ {x | wordPrefix w x}) := by
  classical
  by_contra! h
  have htwice : coin S < 2 * coin S := by
    rw [two_mul]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hp.ne'
  obtain ⟨U, hSU, hU, hsmall⟩ := S.exists_isOpen_lt_of_lt (μ := coin) _ htwice
  let W (n : ℕ) := Finset.univ.filter (fun b : Fin n → Bool => wordCell b ⊆ U)
  let L (n : ℕ) : Set Stream := ⋃ b ∈ W n, wordCell b
  have hL (n : ℕ) (x : Stream) : x ∈ L n ↔ PiNat.cylinder x n ⊆ U := by
    constructor
    · intro hx
      obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hx
      have heq : (fun i : Fin n => x i) = b := funext hxb
      rw [← cell_cylinder, heq]
      exact (Finset.mem_filter.mp hb).2
    · intro hx
      refine Set.mem_iUnion₂.mpr ⟨(fun i : Fin n => x i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun _ => rfl⟩
      rwa [cell_cylinder]
  have hmono : Monotone L := by
    intro m n hmn x hx
    exact (hL n x).mpr ((PiNat.cylinder_anti x hmn).trans ((hL m x).mp hx))
  have hcov : (⋃ n, L n) = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact (hL n x).mp hn (PiNat.self_mem_cylinder _ _)
    · intro hx
      obtain ⟨v, ⟨y, n, rfl⟩, hxy, hyU⟩ :=
        (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx hU
      exact Set.mem_iUnion.mpr ⟨n, (hL n x).mpr ((PiNat.mem_cylinder_iff_eq.mp hxy) ▸ hyU)⟩
  have hloc (n : ℕ) : 2 * (coin.restrict S) (L n) ≤ coin (L n) := by
    have hd : (W n : Set (Fin n → Bool)).PairwiseDisjoint wordCell :=
      fun _ _ _ _ hne => cell_disjoint hne
    unfold L
    rw [measure_biUnion_finset hd (fun b _ => cell_measurable b),
      measure_biUnion_finset hd (fun b _ => cell_measurable b), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    rw [Measure.restrict_apply (cell_measurable _), Set.inter_comm, cell_list]
    exact h _
  have hfin : 2 * (coin.restrict S) U ≤ coin U := by
    rw [← hcov, hmono.measure_iUnion, hmono.measure_iUnion, ENNReal.mul_iSup]
    exact iSup_mono hloc
  have hrest : (coin.restrict S) U = coin S := by
    rw [Measure.restrict_apply hU.measurableSet, Set.inter_eq_right.mpr hSU]
  rw [hrest] at hfin
  exact hsmall.not_ge hfin

end DegreeCipher
end

section
namespace DegreeCipher

open Set MeasureTheory
open scoped ENNReal

def sampledWord (x : Stream) (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => x i)

def wordCylinder (w : List Bool) : Set Stream := {x | wordPrefix w x}

theorem sampledWord_eq_iff (x : Stream) (w : List Bool) :
    sampledWord x w.length = w ↔ wordPrefix w x := by
  change List.ofFn (fun i : Fin w.length => x i) = w ↔ _
  conv_lhs => rhs; rw [← List.ofFn_get w]
  rw [List.ofFn_inj]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

private theorem sampledWord_add (x : Stream) (m n : ℕ) :
    sampledWord x (m+n) = sampledWord x m ++ sampledWord (fun j => x (m+j)) n := by
  unfold sampledWord
  rw [List.ofFn_add]
  rfl

private theorem sampledWord_extend (x : Stream) {i j : ℕ} (hij : i ≤ j) :
    ∃ u, sampledWord x j = sampledWord x i ++ u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact ⟨_, sampledWord_add x i d⟩

theorem wordCylinder_measurable (w : List Bool) : MeasurableSet (wordCylinder w) := by
  exact cell_measurable w.get

theorem wordCylinder_mass (w : List Bool) : coin.real (wordCylinder w) = (1/2 : ℝ)^w.length := by
  classical
  let bit (i : ℕ) : Bool := w[i]?.getD false
  let t (i : ℕ) : Set Bool := {bit i}
  have eq : wordCylinder w = Set.pi ((Finset.range w.length : Finset ℕ) : Set ℕ) t := by
    ext x
    change wordPrefix w x ↔ ∀i∈(Finset.range w.length : Finset ℕ), x i ∈ t i
    simp only [Finset.mem_range, t, Set.mem_singleton_iff]
    constructor
    · intro h i hi
      simpa [bit, List.getElem?_eq_getElem hi] using h ⟨i,hi⟩
    · intro h i
      simpa [bit, List.getElem?_eq_getElem i.isLt] using h i i.isLt
  rw [eq,measureReal_def,coin,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  have hbit (i : ℕ) :
      ((ProbabilityTheory.bernoulliMeasure true false
        (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)) (t i)).toReal = 1/2 := by
    change (ProbabilityTheory.bernoulliMeasure true false _).real {bit i} = 1/2
    cases bit i <;> norm_num [ProbabilityTheory.bernoulliMeasure_real_apply, unitInterval.toNNReal]
  calc
    _ = ∏ _i ∈ Finset.range w.length, (1/2 : ℝ) := Finset.prod_congr rfl (fun i _ => hbit i)
    _ = _ := by simp

private noncomputable def goodWords (P : List Bool → Prop) (w : List Bool) (d : ℕ) : Finset (List Bool) := by
  classical
  exact ((Finset.univ : Finset (Fin d → Bool)).image List.ofFn).filter (fun u => P (w++u))

private theorem mem_goodWords {P : List Bool → Prop} {w u : List Bool} {d : ℕ} :
    u ∈ goodWords P w d ↔ u.length = d ∧ P (w++u) := by
  classical
  unfold goodWords
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨b, rfl⟩, hp⟩
    exact ⟨List.length_ofFn, hp⟩
  · rintro ⟨rfl, hp⟩
    exact ⟨⟨u.get, List.ofFn_get u⟩, hp⟩

private noncomputable def witnessLevel (P : List Bool → Prop) (w : List Bool) (d : ℕ) : Set Stream :=
  ⋃ u ∈ goodWords P w d, wordCylinder (w++u)

private theorem level_iff (P : List Bool → Prop) (w : List Bool) (d : ℕ) (x : Stream) :
    x ∈ witnessLevel P w d ↔ wordPrefix w x ∧ P (sampledWord x (w.length+d)) := by
  constructor
  · intro h
    obtain ⟨u,hu,hx⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨hlen,hp⟩ := mem_goodWords.mp hu
    have he := (sampledWord_eq_iff x (w++u)).mpr hx
    rw [List.length_append, hlen] at he
    refine ⟨?_, he ▸ hp⟩
    apply (sampledWord_eq_iff x w).mp
    rw [sampledWord_add] at he
    have htake := congrArg (List.take w.length) he
    simpa [sampledWord, List.take_append] using htake
  · rintro ⟨hw,hp⟩
    let u := sampledWord (fun j => x (w.length+j)) d
    have he : sampledWord x (w.length+d) = w++u := by
      rw [sampledWord_add, (sampledWord_eq_iff x w).mpr hw]
    have hlen : u.length = d := List.length_ofFn
    refine Set.mem_iUnion₂.mpr ⟨u, mem_goodWords.mpr ⟨hlen,he ▸ hp⟩, ?_⟩
    apply (sampledWord_eq_iff x (w++u)).mp
    rwa [List.length_append, hlen]

private theorem level_mass (P : List Bool → Prop) (w : List Bool) (d : ℕ) :
    coin.real (witnessLevel P w d) = (goodWords P w d).card * (1/2 : ℝ)^(w.length+d) := by
  classical
  let W := goodWords P w d
  have hdis : (W : Set (List Bool)).PairwiseDisjoint (fun u => wordCylinder (w++u)) := by
    intro u hu v hv huv
    apply Set.disjoint_left.mpr
    intro x hxu hxv
    have he := (sampledWord_eq_iff x (w++u)).mpr hxu
    have hf := (sampledWord_eq_iff x (w++v)).mpr hxv
    rw [List.length_append, (mem_goodWords.mp hu).1] at he
    rw [List.length_append, (mem_goodWords.mp hv).1] at hf
    exact huv (List.append_cancel_left (he.symm.trans hf))
  unfold witnessLevel
  rw [measureReal_biUnion_finset hdis (fun u _ => wordCylinder_measurable (w++u))]
  calc
    _ = ∑ _u ∈ W, (1/2 : ℝ)^(w.length+d) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [wordCylinder_mass, List.length_append, (mem_goodWords.mp hu).1]
    _ = _ := by simp [W]


/-- A strict conditional majority of an increasing union of finite-prefix events
has a finite certificate consisting of distinct suffixes of one common length. -/
theorem majority_iff_finite_witness (P : List Bool → Prop)
    (hP : ∀ v z, P v → P (v++z)) (w : List Bool) :
    coin (wordCylinder w) < 2 * coin (wordCylinder w ∩ {x | ∃ k, P (sampledWord x k)}) ↔
      ∃ (d : ℕ) (L : List (List Bool)), L.Nodup ∧
        (∀ u ∈ L, u.length = d ∧ P (w++u)) ∧ 2^d < 2*L.length := by
  classical
  have hlong {i j : ℕ} (x : Stream) (h : i ≤ j) : P (sampledWord x i) → P (sampledWord x j) := by
    obtain ⟨z, he⟩ := sampledWord_extend x h
    rw [he]
    apply hP
  have hmono : Monotone (witnessLevel P w) := by
    intro m n hmn x hx
    obtain ⟨hp, hm⟩ := (level_iff P w m x).mp hx
    exact (level_iff P w n x).mpr ⟨hp, hlong x (by omega) hm⟩
  have hcov : (⋃ d, witnessLevel P w d) = wordCylinder w ∩ {x | ∃ k, P (sampledWord x k)} := by
    ext x
    constructor
    · intro h
      obtain ⟨d,hd⟩ := Set.mem_iUnion.mp h
      obtain ⟨hw,hp⟩ := (level_iff P w d x).mp hd
      exact ⟨hw,_,hp⟩
    · rintro ⟨hw,k,hk⟩
      exact Set.mem_iUnion.mpr ⟨k, (level_iff P w k x).mpr ⟨hw, hlong x (by omega) hk⟩⟩
  have hstep (d : ℕ) :
      coin (wordCylinder w) < 2 * coin (witnessLevel P w d) ↔
        2^d < 2*(goodWords P w d).card := by
    rw [← ENNReal.toReal_lt_toReal (measure_ne_top _ _) (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def, ← measureReal_def,
      wordCylinder_mass, level_mass, pow_add]
    let a := (1/2 : ℝ)^w.length
    have ha : 0 < a := by dsimp [a]; positivity
    have hr : (1/2 : ℝ)^d = (2^d : ℝ)⁻¹ := by simp [one_div]
    rw [hr]
    change a < 2 * ((goodWords P w d).card * (a * (2 ^ d : ℝ)⁻¹)) ↔ _
    rw [show 2 * ((goodWords P w d).card * (a * (2 ^ d : ℝ)⁻¹)) =
        a * (2 * (goodWords P w d).card / (2 ^ d : ℝ)) by ring]
    nth_rw 1 [← mul_one a]
    rw [mul_lt_mul_iff_right₀ ha, lt_div_iff₀ (by positivity)]
    simp only [one_mul]
    exact_mod_cast Iff.rfl
  rw [← hcov, hmono.measure_iUnion, ENNReal.mul_iSup, lt_iSup_iff]
  constructor
  · rintro ⟨d,hd⟩
    let W := goodWords P w d
    refine ⟨d, W.toList, W.nodup_toList, ?_, ?_⟩
    · intro u hu
      exact mem_goodWords.mp (Finset.mem_toList.mp hu)
    · simpa [W] using (hstep d).mp hd
  · rintro ⟨d,L,hdup,hmem,hlen⟩
    have hsub : L.toFinset ⊆ goodWords P w d := fun u hu =>
      mem_goodWords.mpr (hmem u (List.mem_toFinset.mp hu))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hdup] at hcard
    exact ⟨d, (hstep d).mpr (by omega)⟩

end DegreeCipher
end

section
namespace DegreeCipher

/-- A strict majority of distinct equal-length extensions certifies one output. -/
def MajorityWitness (F : List Bool → ℕ →. ℕ) (w : List Bool) (n b : ℕ) : Prop :=
  ∃ (d : ℕ) (L : List (List Bool)), L.Nodup ∧ (∀ u ∈ L, u.length = d ∧ b ∈ F (w++u) n) ∧
    2^d < 2*L.length

private abbrev Data := ℕ × ℕ × ℕ × List (List Bool)
private abbrev Arg := ℕ × Data

private def certified (e : Nat.Partrec.Code) (w : List Bool) (n : ℕ) (p : Data) : Prop :=
  p.2.2.2.Nodup ∧ (∀ u ∈ p.2.2.2, u.length = p.2.1 ∧
    Nat.Partrec.Code.evaln p.2.2.1 e (Encodable.encode (w++u,n)) = some p.1) ∧
    2^p.2.1 < 2*p.2.2.2.length

private theorem primrec_nodup : PrimrecPred (fun L : List (List Bool) => L.Nodup) := by
  have hcount : PrimrecRel (fun (u : List Bool) (L : List (List Bool)) => L.count u = 1) := by
    have hf : Primrec₂ (fun (L : List (List Bool)) (u : List Bool) => L.filter (fun v => decide (v=u))) :=
      Primrec.eq.listFilter
    apply (Primrec.eq.comp (Primrec.list_length.comp (hf.comp Primrec.snd Primrec.fst)) (Primrec.const 1)).of_eq
    intro p
    dsimp
    simp only [List.count_eq_length_filter,Bool.beq_eq_decide_eq]
  apply (hcount.forall_mem_list.comp Primrec.id Primrec.id).of_eq
  intro L
  exact List.nodup_iff_count_eq_one.symm

private theorem certified_primrec (e : Nat.Partrec.Code) (w : List Bool) :
    PrimrecRel (certified e w) := by
  have b : Primrec (fun x : Arg => x.2.1) := Primrec.fst.comp Primrec.snd
  have d : Primrec (fun x : Arg => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have tl : Primrec (fun x : Arg => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have tm := Primrec.fst.comp tl
  have list := Primrec.snd.comp tl
  have power : Primrec₂ (fun a b : ℕ => a^b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have each : PrimrecRel (fun (u : List Bool) (x : Arg) => u.length = x.2.2.1 ∧
      Nat.Partrec.Code.evaln x.2.2.2.1 e (Encodable.encode (w++u,x.1)) = some x.2.1) := by
    apply (Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (d.comp Primrec.snd)).and
    apply Primrec.eq.comp _ (Primrec.option_some.comp (b.comp Primrec.snd))
    exact Nat.Partrec.Code.primrec_evaln.comp (((tm.comp Primrec.snd).pair (Primrec.const e)).pair
      (Primrec.encode.comp ((Primrec.list_append.comp (Primrec.const w) Primrec.fst).pair
        (Primrec.fst.comp Primrec.snd))))
  exact (primrec_nodup.comp list).and ((each.forall_mem_list.comp list Primrec.id).and
    (Primrec.nat_lt.comp (power.comp (Primrec.const 2) d)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.list_length.comp list))))

private def decodeData (k : ℕ) : Data := (Encodable.decode k).getD default

private theorem decodeData_primrec : Primrec decodeData :=
  Primrec.option_getD_default.comp Primrec.decode

private theorem certified_iff {F : List Bool → ℕ →. ℕ} (e : Nat.Partrec.Code)
    (he : ∀ w n, Nat.Partrec.Code.eval e (Encodable.encode (w,n)) = F w n)
    (w : List Bool) (n b : ℕ) :
    MajorityWitness F w n b ↔ ∃ p : Data, p.1 = b ∧ certified e w n p := by
  constructor
  · rintro ⟨d,L,hN,hL,hM⟩
    have bound (A : List (List Bool)) (ha : ∀ u ∈ A, b ∈ F (w++u) n) :
        ∃ t, ∀ u∈A, b ∈ Nat.Partrec.Code.evaln t e (Encodable.encode (w++u,n)) := by
      induction A with
      | nil => exact ⟨0,by simp⟩
      | cons u A ih =>
        have hx := ha u (by simp)
        rw [← he] at hx
        obtain ⟨k,hk⟩ := Nat.Partrec.Code.evaln_complete.mp hx
        obtain ⟨j,hj⟩ := ih (fun v hv => ha v (List.mem_cons_of_mem _ hv))
        refine ⟨max k j,?_⟩
        intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact Nat.Partrec.Code.evaln_mono (le_max_left _ _) hk
        · exact Nat.Partrec.Code.evaln_mono (le_max_right _ _) (hj v hv)
    obtain ⟨t,ht⟩ := bound L (fun u hu => (hL u hu).2)
    exact ⟨(b,d,t,L),rfl,hN,fun u hu => ⟨(hL u hu).1,ht u hu⟩,hM⟩
  · rintro ⟨⟨v,d,t,L⟩,rfl,hN,hL,hM⟩
    refine ⟨d,L,hN,?_,hM⟩
    intro u hu
    obtain ⟨hlen,heval⟩ := hL u hu
    refine ⟨hlen,?_⟩
    rw [← he]
    exact Nat.Partrec.Code.evaln_complete.mpr ⟨t,heval⟩

theorem computable_of_majority {F : List Bool → ℕ →. ℕ} (e : Nat.Partrec.Code)
    (he : ∀ w n, Nat.Partrec.Code.eval e (Encodable.encode (w,n)) = F w n)
    (w : List Bool) (h : ℕ → ℕ) (hh : ∀ n b, MajorityWitness F w n b ↔ b = h n) :
    Computable h := by
  classical
  let good (n k : ℕ) := certified e w n (decodeData k)
  have hp : PrimrecRel good :=
    (certified_primrec e w).comp Primrec.fst (decodeData_primrec.comp Primrec.snd)
  have ex (n : ℕ) : ∃ k, good n k := by
    obtain ⟨p,_,hgood⟩ := (certified_iff e he w n (h n)).mp ((hh n _).mpr rfl)
    exact ⟨Encodable.encode p,by simpa only [good,decodeData,Encodable.encodek,Option.getD_some] using hgood⟩
  have search := Computable.find hp.computablePred ex
  apply (Computable.fst.comp (decodeData_primrec.to_comp.comp search)).of_eq
  intro n
  apply (hh n _).mp ((certified_iff e he w n _).mpr _)
  exact ⟨decodeData (Nat.find (ex n)),rfl,Nat.find_spec (ex n)⟩

end DegreeCipher
end

section
namespace DegreeCipher

open MeasureTheory Set
open scoped ENNReal

private theorem no_double_majority (S U V : Set Stream)
    (hS : MeasurableSet S) (hV : MeasurableSet V) (hd : Disjoint U V)
    (hu : coin S < 2 * coin (S ∩ U)) (hv : coin S < 2*coin (S ∩ V)) : False := by
  have h₁ : coin.real S < 2 * coin.real (S ∩ U) := by
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)).mpr hu
    simpa [measureReal_def, ENNReal.toReal_mul] using this
  have h₂ : coin.real S < 2 * coin.real (S ∩ V) := by
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (by finiteness)).mpr hv
    simpa [measureReal_def, ENNReal.toReal_mul] using this
  have h₃ : coin.real (S ∩ U) + coin.real (S ∩ V) ≤ coin.real S := by
    rw [← measureReal_union (hd.mono inter_subset_right inter_subset_right) (hS.inter hV)]
    exact measureReal_mono (union_subset inter_subset_left inter_subset_left)
  linarith

theorem cone_null
    (h : ℕ → ℕ) (hnc : ¬ Computable h) :
    coin {x | ComputableIn {realOracle x} h} = 0 := by
  let S (c : OCode) : Set Stream := {x | ∀ n, h n ∈ c.eval (realOracle x) n}
  have heq : {x | ComputableIn {realOracle x} h} = ⋃ c, S c := by
    ext x
    rw [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine (computableIn_iff_code (realOracle x) h).trans ?_
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨c, fun n => hc ▸ Part.mem_some (h n)⟩
    · rintro ⟨c,hc⟩
      exact ⟨c, funext (fun n => Part.eq_some_iff.mpr (hc n))⟩
  rw [heq]
  apply measure_iUnion_null
  intro c
  by_contra hnon
  have hmeas : MeasurableSet (S c) := by
    simp only [S, Set.ofPred_forall]
    exact MeasurableSet.iInter (fun n => (oracle_eval_open c n (h n)).measurableSet)
  obtain ⟨w,hw⟩ := exists_prefix_majority (S c) hmeas (pos_iff_ne_zero.mpr hnon)
  let C : Set Stream := {x | wordPrefix w x}
  have hC : MeasurableSet C := by
    simp only [C,wordPrefix,Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i : Fin w.length =>
      measurableSet_eq_fun (measurable_pi_apply i.val) measurable_const)
  obtain ⟨e,he⟩ := eval_word_code c
  apply hnc
  apply computable_of_majority e he w h
  intro n b
  let T (b : ℕ) : Set Stream := {x | b ∈ c.eval (realOracle x) n}
  have hT (a : ℕ) : {x | ∃ k, a ∈ c.eval (wordOracle (initial x k)) n} = T a :=
    Set.ext (fun x => (eval_initial_iff c x n a).symm)
  have hkey (a : ℕ) : (coin C < 2*coin (C ∩ {x | ∃ k, a ∈ c.eval (wordOracle (initial x k)) n})) ↔
      MajorityWitness (fun u n => c.eval (wordOracle u) n) w n a :=
    majority_iff_finite_witness (fun u => a ∈ c.eval (wordOracle u) n)
      (fun _ v => eval_word_append c v) w
  simp only [hT] at hkey
  have hright : coin C < 2*coin (C ∩ T (h n)) := by
    apply hw.trans_le
    have hsub : S c ∩ {x | wordPrefix w x} ⊆ C ∩ T (h n) := fun _ hx => ⟨hx.2,hx.1 n⟩
    gcongr
  constructor
  · intro hb
    by_contra hne
    have hd : Disjoint (T b) (T (h n)) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact hne (Part.mem_unique hx hy)
    exact no_double_majority C (T b) (T (h n)) hC (oracle_eval_open c n (h n)).measurableSet
      hd ((hkey b).mpr hb) hright
  · rintro rfl
    exact (hkey (h n)).mp hright

end DegreeCipher
end

section
namespace DegreeCipher

open MeasureTheory

private noncomputable def totalize (a : ℕ →. ℕ) (n : ℕ) : ℕ :=
  Classical.epsilon (fun k => k ∈ a n)

private theorem totalize_mem {a : ℕ →. ℕ} {n k : ℕ} (h : k ∈ a n) :
    totalize a n = k := Part.mem_unique (Classical.epsilon_spec ⟨k,h⟩) h

private def agreeTotal (a b : ℕ →. ℕ) : Prop := ∀ n, ∃ v, v ∈ a n ∧ v ∈ b n

private def included (a b : ℕ →. ℕ) : Prop := ∀ n v, v ∈ a n → v ∈ b n

private theorem zero_iff (f : ℕ → ℕ) : ComputableIn {realOracle (fun _ => false)} f ↔ Computable f := by
  constructor
  · intro h
    exact RecursiveIn.partrec_of_const h
  · exact Computable.computableIn

theorem compact_good_of_cones {ι : Type} [Countable ι] (E : ι → Stream → ℕ →. ℕ)
    (hcode : ∀ x h, ComputableIn {realOracle x} h ↔ ∃ i, E i x = fun n => Part.some (h n))
    (hmeas : ∀ i n v, MeasurableSet {x | v ∈ E i x n})
    (hcones : ∀ h : ℕ → ℕ, ¬ Computable h → coin {x | ComputableIn {realOracle x} h} = 0) :
    ∃ K : Set (Stream × Stream), IsCompact K ∧ 0 < (coin.prod coin) K ∧ ∀ p ∈ K, GoodPair p := by
  classical
  let z : Stream := fun _ => false
  have charac (p : Stream × Stream) : GoodPair p ↔
      ∀ i j, agreeTotal (E i p.1) (E j p.2) → ∃ k, included (E i p.1) (E k z) := by
    constructor
    · intro hg i j hij
      let d := totalize (E i p.1)
      have hn (n : ℕ) : d n ∈ E i p.1 n ∧ d n ∈ E j p.2 n := by
        obtain ⟨v,ha,hb⟩ := hij n
        rw [show d n = v from totalize_mem ha]
        exact ⟨ha,hb⟩
      have hl := (hcode p.1 d).mpr ⟨i, funext (fun n => Part.eq_some_iff.mpr (hn n).1)⟩
      have hr := (hcode p.2 d).mpr ⟨j, funext (fun n => Part.eq_some_iff.mpr (hn n).2)⟩
      obtain ⟨k,hk⟩ := (hcode z d).mp ((zero_iff d).mpr (hg d hl hr))
      refine ⟨k, fun n v hv => ?_⟩
      rw [hk, ← (totalize_mem hv : d n = v)]
      exact Part.mem_some _
    · intro hg h hl hr
      obtain ⟨i,hi⟩ := (hcode p.1 h).mp hl
      obtain ⟨j,hj⟩ := (hcode p.2 h).mp hr
      obtain ⟨k,hk⟩ := hg i j (fun n => ⟨h n, by rw [hi]; exact Part.mem_some _, by rw [hj]; exact Part.mem_some _⟩)
      apply (zero_iff h).mp
      apply (hcode z h).mpr
      refine ⟨k, funext (fun n => Part.eq_some_iff.mpr (hk n (h n) ?_))⟩
      rw [hi]; exact Part.mem_some _
  have hG : MeasurableSet {p | GoodPair p} := by
    simp only [charac, imp_iff_not_or, Set.ofPred_forall, Set.ofPred_or, Set.ofPred_exists,
      included]
    apply MeasurableSet.iInter; intro i
    apply MeasurableSet.iInter; intro j
    apply MeasurableSet.union
    · apply MeasurableSet.compl
      change MeasurableSet {p : Stream × Stream | ∀ n, ∃ v, v ∈ E i p.1 n ∧ v ∈ E j p.2 n}
      simp only [Set.ofPred_forall,Set.ofPred_exists,Set.ofPred_and]
      apply MeasurableSet.iInter; intro n
      apply MeasurableSet.iUnion; intro v
      exact (measurable_fst (hmeas i n v)).inter (measurable_snd (hmeas j n v))
    · apply MeasurableSet.iUnion; intro k
      apply MeasurableSet.iInter; intro n
      apply MeasurableSet.iInter; intro v
      exact (measurable_fst (hmeas i n v)).compl.union (by by_cases hv : v ∈ E k z n <;> simp [hv])
  have hsection (x : Stream) : coin (Prod.mk x ⁻¹' {p | GoodPair p}ᶜ) = 0 := by
    let T (i : ι) : Set Stream := if Computable (totalize (E i x)) then ∅
      else {y | ComputableIn {realOracle y} (totalize (E i x))}
    have hT (i : ι) : coin (T i) = 0 := by
      dsimp [T]
      split <;> rename_i h
      · simp
      · exact hcones _ h
    apply measure_mono_null (t := ⋃ i, T i) _ (measure_iUnion_null hT)
    intro y hb
    change ¬ GoodPair (x,y) at hb
    simp only [GoodPair, not_forall] at hb
    obtain ⟨h,hx,hy,hn⟩ := hb
    obtain ⟨i,hi⟩ := (hcode x h).mp hx
    have heq : totalize (E i x) = h := funext (fun n => totalize_mem (hi ▸ Part.mem_some _))
    exact Set.mem_iUnion.mpr ⟨i,by simp [T,heq,hn,hy]⟩
  have hnull : (coin.prod coin) {p | GoodPair p}ᶜ = 0 := by
    rw [Measure.prod_apply hG.compl]
    simp only [hsection, lintegral_zero]
  have hfull : (coin.prod coin) {p | GoodPair p} = 1 := (prob_compl_eq_zero_iff hG).mp hnull
  obtain ⟨K,hsub,hK,hpos⟩ := hG.exists_lt_isCompact_of_ne_top (μ := coin.prod coin)
    (by rw [hfull]; norm_num) (show 0 < _ by rw [hfull]; norm_num)
  exact ⟨K,hK,hpos,hsub⟩

end DegreeCipher
end

section
namespace DegreeCipher

abbrev Word (n : ℕ) := Fin n → Bool

def restrictBits (s : Stream) (n : ℕ) : Word n := fun i => s i.val

def Extends {n m : ℕ} (u : Word n) (v : Word m) : Prop :=
  n ≤ m ∧ ∀ i : Fin n, ∀ j : Fin m, i.val = j.val → u i = v j

structure SplitSystem (K : Set (Stream × Stream)) where
  len : ℕ → ℕ
  computable_len : Computable len
  ready : (n : ℕ) → Word (len n) → Word (len n) → Prop
  initial : ∃ u v, ready 0 u v
  meets : ∀ n u v, ready n u v → ∃ p ∈ K,
    restrictBits p.1 (len n) = u ∧ restrictBits p.2 (len n) = v
  split : ∀ n u v, ready n u v →
    ∃ a b : Bool → Word (len (n + 1)), a false ≠ a true ∧ b false ≠ b true ∧
      ∀ z, Extends u (a z) ∧ Extends v (b z) ∧ ready (n + 1) (a z) (b z)

end DegreeCipher
end

section
namespace DegreeCipher

def prefixNumber (x : Stream) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.pair (prefixNumber x n) (x n).toNat

theorem prefixNumber_eq {x y : Stream} (n : ℕ) :
    prefixNumber x n = prefixNumber y n ↔ restrictBits x n = restrictBits y n := by
  induction n with
  | zero => simp [prefixNumber, restrictBits, funext_iff]
  | succ n ih =>
    simp only [prefixNumber, Nat.pair_eq_pair, ih, funext_iff, restrictBits]
    constructor
    · rintro ⟨h, hlast⟩ i
      by_cases hi : i.val < n
      · exact h ⟨i.val,hi⟩
      · have : i.val = n := by omega
        rw [this]
        cases hx : x n <;> cases hy : y n <;> simp_all
    · intro h
      exact ⟨fun i => h i.castSucc, congrArg Bool.toNat (h (Fin.last n))⟩

private abbrev RelComp (O : Set (ℕ →. ℕ)) (f : ℕ → ℕ) :=
  Nat.RecursiveIn O (fun n => Part.some (f n))

private theorem rel_comp {O} {f g : ℕ → ℕ} (hf : RelComp O f) (hg : RelComp O g) :
    RelComp O (fun n => f (g n)) := (hf.comp hg).of_eq (by intro n; apply Part.bind_some)

private theorem rel_pair {O} {f g : ℕ → ℕ} (hf : RelComp O f) (hg : RelComp O g) :
    RelComp O (fun n => Nat.pair (f n) (g n)) := (hf.pair hg).of_eq (by intro n; change ((Part.map Nat.pair (Part.some (f n))).bind (fun k => Part.map k (Part.some (g n)))) = _; rw [Part.map_some, Part.bind_some, Part.map_some])

private theorem rel_of_comp {O} {f : ℕ → ℕ} (hf : Computable f) : RelComp O f :=
  RecursiveIn.iff_nat.mp hf.computableIn

theorem prefixNumber_computable (x : Stream) : RelComp {realOracle x} (prefixNumber x) := by
  let O : Set (ℕ →. ℕ) := {realOracle x}
  have hx : RelComp O (fun n => (x n).toNat) := .oracle _ (by rfl)
  have hleft : RelComp O (fun n => (Nat.unpair n).1) := .left
  have hright : RelComp O (fun n => (Nat.unpair n).2) := .right
  have hz : RelComp O (fun _ => 0) := .zero
  have hstep := rel_pair (rel_comp hright hright) (rel_comp hx (rel_comp hleft hright))
  have hrec := Nat.RecursiveIn.prec hz hstep
  have hrec' : RelComp O (fun p => prefixNumber x p.unpair.2) := by
    apply hrec.of_eq
    rintro p
    obtain ⟨⟨a,n⟩,rfl⟩ := Nat.pairEquiv.surjective p
    change (match (Nat.pair a n).unpair with | (b,k) => Nat.rec (Part.some 0) _ k) = Part.some (prefixNumber x (Nat.pair a n).unpair.2)
    simp only [Nat.unpair_pair]
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [ih, prefixNumber]
      apply Part.bind_some
  have hid : RelComp O id := rel_of_comp Computable.id
  exact (rel_comp hrec' (rel_pair hz hid)).of_eq (by intro n; simp)


end DegreeCipher
end

section
namespace DegreeCipher

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

def cipherBits (x : Stream) : Prop := OMA.S_mo_503435.IsCipher {n | x n = true}

theorem cipher_of_preimage {A B : Set ℕ} (g : ℕ → ℕ) (hg : Computable g)
    (he : g ⁻¹' B = A) (ha : OMA.S_mo_503435.IsCipher A) : OMA.S_mo_503435.IsCipher B := by
  intro M h hh
  obtain ⟨f,hf,havoid⟩ := ha M h hh
  refine ⟨g ∘ f, by rw [Set.preimage_comp,he,hf], fun hcomp => havoid ?_⟩
  apply RecursiveIn.subst hcomp
  intro q hq
  obtain rfl := Set.mem_singleton_iff.mp hq
  apply RecursiveIn.iff_nat.mpr
  have h₁ := RecursiveIn.iff_nat.mp (hg.computableIn (O := {OMA.S_mo_503435.oracleOf f}))
  have h₂ : Nat.RecursiveIn {OMA.S_mo_503435.oracleOf f} (OMA.S_mo_503435.oracleOf f) := .oracle _ rfl
  exact (h₁.comp h₂).of_eq (fun n => Part.bind_some _ _)

private def column (j : ℕ) (x : Stream) : Stream := fun n => x (Nat.pair j n)

private theorem column_cipher (j : ℕ) (x : Stream) (h : cipherBits (column j x)) :
    cipherBits x := cipher_of_preimage _ ((Primrec₂.natPair.comp (Primrec.const j) Primrec.id).to_comp) rfl h

private noncomputable abbrev coinBit := ProbabilityTheory.bernoulliMeasure true false (⟨1/2, by constructor <;> norm_num⟩ : unitInterval)

private theorem distrib_columns :
    coin.map (fun x j => column j x) = Measure.infinitePi (fun _ : ℕ => coin) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : ℕ × ℕ => Bool) Nat.pairEquiv.symm
  let g := MeasurableEquiv.curry ℕ ℕ Bool
  have h : (fun x j => column j x) = g ∘ e := by
    funext x j n
    change x (Nat.pair j n) = e x (j,n)
    have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ × ℕ => Bool) Nat.pairEquiv.symm x (Nat.pair j n)
    rw [show Nat.pairEquiv.symm (Nat.pair j n) = (j,n) from Nat.unpair_pair j n] at he
    exact he.symm
  rw [h, ← Measure.map_map g.measurable e.measurable]
  have he : coin.map e = Measure.infinitePi (fun _ : ℕ × ℕ => coinBit) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ × ℕ => coinBit) Nat.pairEquiv.symm
  rw [he]
  exact Measure.infinitePi_map_curry (fun _ _ : ℕ => coinBit)

theorem ae_cipher_of_positive_class (P : Set Stream) (hm : MeasurableSet P) (hp : 0 < coin P)
    (hgood : ∀ x ∈ P, cipherBits x) : ∀ᵐ x ∂coin, cipherBits x := by
  let Q := Measure.infinitePi fun _ : ℕ => coin
  have hq : coin Pᶜ < 1 := by simpa using prob_compl_lt_one_sub_of_lt_prob hp hm
  have hn (n : ℕ) : Q {x | ∀ i : ℕ, x i ∉ P} ≤ (coin Pᶜ)^n := by
    let S : Set (ℕ → Stream) := (Finset.range n : Set ℕ).pi (fun _ => Pᶜ)
    refine (measure_mono (s := {x : ℕ → Stream | ∀ i, x i ∉ P}) (t := S) (fun x hx i _ => hx i)).trans_eq ?_
    change Measure.infinitePi _ ((Finset.range n : Set ℕ).pi (fun _ => Pᶜ)) = _
    rw [Measure.infinitePi_pi _ (fun _ _ => hm.compl)]
    simp
  have hzero : Q {x | ∀ i : ℕ, x i ∉ P} = 0 := by
    apply le_antisymm _ (by positivity)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) hn
  have hmeas : MeasurableSet {x : ℕ → Stream | ∃ i, x i ∈ P} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun i => measurable_pi_apply i hm)
  have hAE : ∀ᵐ u ∂Q, ∃ i, u i ∈ P := by simpa [ae_iff] using hzero
  have hmap : ∀ᵐ x ∂coin.map (fun x j => column j x), ∃ i, x i ∈ P := by
    rw [distrib_columns]
    exact hAE
  have hcol : Measurable (fun (x : Stream) j => column j x) :=
    measurable_pi_lambda _ (fun j => measurable_pi_lambda _ (fun n => measurable_pi_apply _))
  filter_upwards [(ae_map_iff hcol.aemeasurable hmeas).mp hmap] with x hx
  obtain ⟨j,hj⟩ := hx
  exact column_cipher j x (hgood _ hj)

end DegreeCipher
end

section
namespace DegreeCipher

namespace RandomCells

def fillWord {m : ℕ} (w : Word m) : Stream := fun n => if h : n < m then w ⟨n,h⟩ else false

theorem restrict_fillWord {m} (w : Word m) : restrictBits (fillWord w) m = w := by
  funext i
  simp [restrictBits,fillWord]

def prefixIndex (side : Bool) (n m : ℕ) (x : Stream) :=
  Nat.pair side.toNat (Nat.pair n (prefixNumber x m))

def wordIndex (side : Bool) (n : ℕ) {m : ℕ} (w : Word m) := prefixIndex side n m (fillWord w)

theorem wordIndex_restrict (side : Bool) (n m : ℕ) (x : Stream) :
    wordIndex side n (restrictBits x m) = prefixIndex side n m x := by
  simp only [wordIndex,prefixIndex,Nat.pair_eq_pair,true_and]
  exact (prefixNumber_eq _).mpr (restrict_fillWord _)

theorem wordIndex_injective (side : Bool) (n m : ℕ) : Function.Injective (wordIndex side n (m := m)) := by
  intro u v h
  simp only [wordIndex,prefixIndex,Nat.pair_eq_pair,true_and] at h
  simpa [restrict_fillWord] using (prefixNumber_eq _).mp h

def indexEmbedding (n m : ℕ) : (Word m ⊕ Word m) ↪ ℕ where
  toFun := Sum.elim (wordIndex false n) (wordIndex true n)
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (wordIndex_injective _ _ _ h)
      | inr b => simp [wordIndex,prefixIndex,Nat.pair_eq_pair] at h
    | inr a =>
      cases b with
      | inl b => simp [wordIndex,prefixIndex,Nat.pair_eq_pair] at h
      | inr b => exact congrArg Sum.inr (wordIndex_injective _ _ _ h)

private theorem indices_computable (side : Bool) (len : ℕ → ℕ) (hlen : Computable len) (x : Stream) :
    ComputableIn {realOracle x} (fun n => prefixIndex side n (len (n + 1)) x) := by
  let O : Set (ℕ →. ℕ) := {realOracle x}
  let R (f : ℕ → ℕ) := Nat.RecursiveIn O (fun n => Part.some (f n))
  have pairF {f g : ℕ → ℕ} (hf : R f) (hg : R g) : R (fun n => Nat.pair (f n) (g n)) := by
    apply (hf.pair hg).of_eq
    intro n
    change ((Part.map Nat.pair (Part.some (f n))).bind (fun k => Part.map k (Part.some (g n)))) = _
    rw [Part.map_some,Part.bind_some,Part.map_some]
  have hl : R (fun n => len (n+1)) := RecursiveIn.iff_nat.mp (hlen.comp Computable.succ).computableIn
  have hp := (prefixNumber_computable x).comp hl
  apply RecursiveIn.iff_nat.mpr
  apply pairF (RecursiveIn.iff_nat.mp (Computable.const side.toNat).computableIn)
  exact pairF (RecursiveIn.iff_nat.mp Computable.id.computableIn) (hp.of_eq (fun n => Part.bind_some _ _))

structure LabelSystem (K : Set (Stream × Stream)) (C : Stream) where
  len : ℕ → ℕ
  computable_len : Computable len
  ready : (n : ℕ) → Word (len n) → Word (len n) → Prop
  start : ∃ a b, ready 0 a b
  meets : ∀ n a b, ready n a b → ∃ p ∈ K,
    restrictBits p.1 (len n) = a ∧ restrictBits p.2 (len n) = b
  step : ∀ n a b, ready n a b → ∀ z : Bool, ∃ u v : Word (len (n+1)),
    Extends a u ∧ Extends b v ∧ ready (n+1) u v ∧ C (wordIndex false n u) = z ∧ C (wordIndex true n v) = z

private abbrev State {K C} (L : LabelSystem K C) (n : ℕ) :=
  {p : Word (L.len n) × Word (L.len n) // L.ready n p.1 p.2}

private noncomputable def step {K C} (L : LabelSystem K C) {n : ℕ} (p : State L n) (b : Bool) :
    {q : State L (n+1) // Extends p.val.1 q.val.1 ∧ Extends p.val.2 q.val.2 ∧
      C (wordIndex false n q.val.1) = b ∧ C (wordIndex true n q.val.2) = b} := by
  classical
  choose u hu using L.step n p.val.1 p.val.2 p.property b
  choose v hv using hu
  exact ⟨⟨(u,v),hv.2.2.1⟩,hv.1,hv.2.1,hv.2.2.2⟩

private noncomputable def states {K C} (L : LabelSystem K C) (m : Stream) : ∀ n, State L n
  | 0 => ⟨(L.start.choose,L.start.choose_spec.choose),L.start.choose_spec.choose_spec⟩
  | n+1 => (step L (states L m n) (m n)).val

private theorem ext_restrict {n m} {a : Word n} {b : Word m} (h : Extends a b) {x : Stream}
    (hx : restrictBits x m = b) : restrictBits x n = a := by
  funext i
  exact (congrFun hx (i.castLE h.1)).trans (h.2 i (i.castLE h.1) rfl).symm

theorem cipher_of_labelSystem {K : Set (Stream × Stream)} {C}
    (hK : IsCompact K) (hg : ∀ p ∈ K, GoodPair p) (L : LabelSystem K C) : cipherBits C := by
  classical
  intro M d hd
  let m : Stream := fun n => decide (n∈M)
  let B := states L m
  let V (n : ℕ) : Set (Stream × Stream) := {p |
    restrictBits p.1 (L.len n) = (B n).val.1 ∧ restrictBits p.2 (L.len n) = (B n).val.2}
  have hclosed (n) : IsClosed (V n) := by
    apply IsClosed.inter
    · apply isClosed_eq _ continuous_const
      exact continuous_pi (fun i => (continuous_apply i.val).comp continuous_fst)
    · apply isClosed_eq _ continuous_const
      exact continuous_pi (fun i => (continuous_apply i.val).comp continuous_snd)
  have hdecr (n) : K ∩ V (n+1) ⊆ K ∩ V n := by
    rintro p ⟨h,h₁,h₂⟩
    exact ⟨h,ext_restrict (step L (B n) (m n)).property.1 h₁,
      ext_restrict (step L (B n) (m n)).property.2.1 h₂⟩
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => K ∩ V n) hdecr (fun n => L.meets n _ _ (B n).property)
    (hK.inter_right (hclosed 0)) (fun n => hK.isClosed.inter (hclosed n))
  have hk n := Set.mem_iInter.mp hp n
  have encode (s : Bool) : (fun n => prefixIndex s n (L.len (n+1)) (if s then p.2 else p.1))
      ⁻¹' {x | C x = true} = M := by
    ext n
    change C (prefixIndex s n _ _) = true ↔ n∈M
    rw [← wordIndex_restrict]
    have h := (step L (B n) (m n)).property.2.2
    have hstate : B (n+1) = (step L (B n) (m n)).val := rfl
    cases s
    · change C (wordIndex false n (restrictBits p.1 _)) = true ↔ n ∈ M
      rw [(hk (n+1)).2.1]
      rw [hstate,h.1]
      simp [m]
    · change C (wordIndex true n (restrictBits p.2 _)) = true ↔ n ∈ M
      rw [(hk (n+1)).2.2]
      rw [hstate,h.2]
      simp [m]
  by_contra! h
  have hc (side : Bool) : ComputableIn {realOracle (if side then p.2 else p.1)} d := by
    apply RecursiveIn.subst (h _ (encode side))
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact indices_computable side L.len L.computable_len _
  exact hd (hg p (hk 0).1 d (hc false) (hc true))

end RandomCells
end DegreeCipher
end

section
namespace DegreeCipher.RandomCells

open MeasureTheory Set
open scoped ENNReal
noncomputable abbrev mu := coin.prod coin

def cylinder {n : ℕ} (u : Word n) : Set Stream := {x | restrictBits x n = u}

noncomputable def delta (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem cylinder_mass {n} (u : Word n) : coin.real (cylinder u) = delta n := by
  classical
  let bit (i : ℕ) : Bool := if h : i<n then u ⟨i,h⟩ else false
  let t (i : ℕ) : Set Bool := {bit i}
  have eq : cylinder u = Set.pi ((Finset.range n : Finset ℕ) : Set ℕ) t := by
    ext x
    change (restrictBits x n = u) ↔ ∀i∈(Finset.range n : Finset ℕ), x i ∈ t i
    simp only [Finset.mem_range, t, Set.mem_singleton_iff]
    constructor
    · intro h i hi
      simpa [restrictBits, bit, hi] using congrFun h ⟨i,hi⟩
    · intro h
      funext i
      simpa [restrictBits,bit,i.isLt] using h i.val i.isLt
  rw [eq,measureReal_def,coin,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  rw [ENNReal.toReal_prod]
  have hbit (i : ℕ) :
      ((ProbabilityTheory.bernoulliMeasure true false
        (⟨1 / 2, by constructor <;> norm_num⟩ : unitInterval)) (t i)).toReal = 1/2 := by
    change (ProbabilityTheory.bernoulliMeasure true false _).real {bit i} = 1/2
    cases bit i <;> norm_num [ProbabilityTheory.bernoulliMeasure_real_apply,unitInterval.toNNReal]
  calc
    _ = ∏ _i ∈ Finset.range n, (1/2:ℝ) := Finset.prod_congr rfl (fun i _ => hbit i)
    _ = _ := by simp [delta]

def rect {n} (a b : Word n) : Set (Stream × Stream) := cylinder a ×ˢ cylinder b

theorem thin_cells (P : Set (Stream × Stream)) (m q : ℕ) :
    let eps := delta (2*m+q+2)
    let bad (z : Word m × Word m) :=
      if mu.real (P ∩ rect z.1 z.2) < eps then P ∩ rect z.1 z.2 else ∅
    mu.real (⋃ z, bad z) ≤ delta q /4 := by
  classical
  dsimp only
  let eps := delta (2*m+q+2)
  let bad (z : Word m × Word m) :=
    if mu.real (P ∩ rect z.1 z.2) < eps then P ∩ rect z.1 z.2 else ∅
  have hb (z) : mu.real (bad z) ≤ eps := by
    dsimp only [bad]
    split_ifs with h
    · exact h.le
    · simp [eps,delta]
  calc
    mu.real (⋃ z, bad z) ≤ ∑ z, mu.real (bad z) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _z : Word m × Word m, eps := Finset.sum_le_sum (fun z _ => hb z)
    _ = delta q /4 := by
      simp only [Finset.sum_const, Finset.card_univ,Fintype.card_prod, Word, Fintype.card_fun,
        Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      unfold eps delta
      rw [show 2*m+q+2=m+m+q+2 by omega]
      simp only [pow_add]
      have h : (2:ℝ)^m*(1/2:ℝ)^m=1 := by rw [← mul_pow]; norm_num
      linear_combination ((1/2:ℝ)^q/4) * ((2:ℝ)^m * (1/2:ℝ)^m+1) * h


end DegreeCipher.RandomCells
end

section
namespace DegreeCipher

/-- Both endpoint maps of a bipartite matching are injective. -/
def IsMatching {A B : Type*} (M : Finset (A × B)) : Prop :=
  (M : Set (A × B)).InjOn Prod.fst ∧ (M : Set (A × B)).InjOn Prod.snd

/-- A maximal matching covers every edge by its rows and columns. -/
theorem exists_large_matching {A B : Type*} [Fintype A] [Fintype B] (E : Finset (A × B)) :
    ∃ M ⊆ E, IsMatching M ∧ E.card ≤ (Fintype.card A + Fintype.card B)*M.card := by
  classical
  let T := E.powerset.filter IsMatching
  have hn : T.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    by simp [IsMatching]⟩⟩
  obtain ⟨M,hM,maximal⟩ := T.exists_max_image Finset.card hn
  obtain ⟨hME,hmatch⟩ := Finset.mem_filter.mp hM
  have hsub := Finset.mem_powerset.mp hME
  refine ⟨M,hsub,hmatch,?_⟩
  let R := M.image Prod.fst
  let C := M.image Prod.snd
  have cover : E ⊆ (R ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ C) := by
    intro x hx
    by_contra! hn
    have hr : x.1 ∉ R := fun h => hn (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩))
    have hc : x.2 ∉ C := fun h => hn (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩))
    have hni : x ∉ M := fun h => hr (Finset.mem_image_of_mem _ h)
    have hfirst : (↑(insert x M) : Set (A × B)).InjOn Prod.fst := by
      rw [Finset.coe_insert,Set.injOn_insert hni]
      exact ⟨hmatch.1,fun ⟨z,hz,he⟩ => hr (Finset.mem_image.mpr ⟨z,hz,he⟩)⟩
    have hsecond : (↑(insert x M) : Set (A × B)).InjOn Prod.snd := by
      rw [Finset.coe_insert,Set.injOn_insert hni]
      exact ⟨hmatch.2,fun ⟨z,hz,he⟩ => hc (Finset.mem_image.mpr ⟨z,hz,he⟩)⟩
    have hi : insert x M ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset hx hsub),hfirst,hsecond⟩
    have hh := maximal _ hi
    rw [Finset.card_insert_of_notMem hni] at hh
    omega
  calc
    E.card ≤ ((R ×ˢ Finset.univ) ∪ (Finset.univ ×ˢ C)).card := Finset.card_le_card cover
    _ ≤ (R ×ˢ (Finset.univ : Finset B)).card + ((Finset.univ : Finset A) ×ˢ C).card :=
      Finset.card_union_le _ _
    _ = R.card * Fintype.card B + Fintype.card A * C.card := by simp
    _ ≤ M.card * Fintype.card B + Fintype.card A * M.card :=
      Nat.add_le_add (Nat.mul_le_mul_right _ Finset.card_image_le) (Nat.mul_le_mul_left _ Finset.card_image_le)
    _ = _ := by ring

private abbrev outside {I V : Type*} (f : I ↪ V) := {v : V // v ∉ Set.range f} → Bool

private noncomputable def splitLabels {I V : Type*} (f : I ↪ V) :
    (V → Bool) ≃ (I → Bool) × outside f := by
  classical
  let er := Equiv.ofInjective f f.injective
  exact (Equiv.piEquivPiSubtypeProd (fun v => v ∈ Set.range f) (fun _ => Bool)).trans
    (Equiv.prodCongr (er.symm.arrowCongr (Equiv.refl _)) (Equiv.refl _))

private noncomputable def packed {I A B : Type*} (f : I ↪ A) (g : I ↪ B) :
    ((A → Bool) × (B → Bool)) ≃ (I → (Bool × Bool)) × (outside f × outside g) :=
  ((Equiv.prodCongr (splitLabels f) (splitLabels g)).trans (Equiv.prodProdProdComm _ _ _ _)).trans
    (Equiv.prodCongr (Equiv.arrowProdEquivProdArrow I (fun _ => Bool) (fun _ => Bool)).symm (Equiv.refl _))

private theorem packed_apply {I A B : Type*} (f : I ↪ A) (g : I ↪ B)
    (x : (A → Bool) × (B → Bool)) (i : I) : (packed f g x).1 i = (x.1 (f i),x.2 (g i)) := rfl

private noncomputable def packedMiss {I A B : Type*} (f : I ↪ A) (g : I ↪ B) (v : Bool) :
    {x : (A → Bool) × (B → Bool) // ∀ i, ¬(x.1 (f i)=v ∧ x.2 (g i)=v)} ≃
      (I → {p : Bool × Bool // ¬(p.1=v ∧ p.2=v)}) × (outside f × outside g) where
  toFun x := (fun i => ⟨(packed f g x.val).1 i, x.prop i⟩,(packed f g x.val).2)
  invFun y := ⟨(packed f g).symm ((fun i => (y.1 i).val),y.2),by
    intro i
    have hi := y.1 i |>.prop
    change ¬((((packed f g) ((packed f g).symm ((fun i => (y.1 i).val),y.2))).1 i).1=v ∧
      (((packed f g) ((packed f g).symm ((fun i => (y.1 i).val),y.2))).1 i).2=v)
    simpa using hi⟩
  left_inv x := by
    apply Subtype.ext
    exact (packed f g).symm_apply_apply x.val
  right_inv y := by
    apply Prod.ext
    · funext i
      apply Subtype.ext
      exact congrArg (fun t => t.1 i) ((packed f g).apply_symm_apply ((fun i => (y.1 i).val),y.2))
    · have h := congrArg Prod.snd ((packed f g).apply_symm_apply ((fun i => (y.1 i).val),y.2))
      exact h

/-- The exact failure probability for independent uniform vertex labels along disjoint pairs. -/
theorem matching_failure_probability {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (f : I ↪ A) (g : I ↪ B) (v : Bool) :
    (Nat.card {x : (A → Bool) × (B → Bool) // ∀ i, ¬(x.1 (f i)=v ∧ x.2 (g i)=v)} : ℝ) /
      (Nat.card ((A → Bool) × (B → Bool)) : ℝ) = (3/4:ℝ)^Fintype.card I := by
  classical
  let U := outside f × outside g
  let J := {p : Bool × Bool // ¬(p.1=v ∧ p.2=v)}
  have hJ : Fintype.card J = 3 := by cases v <;> decide
  have hU : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  rw [Nat.card_congr (packedMiss f g v),Nat.card_congr (packed f g)]
  change (Nat.card ((I → J) × U) : ℝ) / (Nat.card ((I → Bool × Bool) × U) : ℝ) = _
  simp only [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,hJ,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [div_pow]
  norm_num
  field_simp

/-- The proportion of all two-sided labelings with no edge carrying the prescribed bit twice. -/
noncomputable def failureFraction {A B : Type*} (E : Finset (A × B)) (v : Bool) : ℝ :=
  (Nat.card {x : (A → Bool) × (B → Bool) // ∀ z∈E, ¬(x.1 z.1=v ∧ x.2 z.2=v)} : ℝ) /
    (Nat.card ((A → Bool) × (B → Bool)) : ℝ)

/-- A graph with many edges has exponentially small probability of missing a prescribed bit. -/
theorem graph_failure_bound {A B : Type*} [Fintype A] [Fintype B] (E : Finset (A × B)) (v : Bool) :
    ∃ m : ℕ, E.card ≤ (Fintype.card A + Fintype.card B)*m ∧ failureFraction E v ≤ (3/4:ℝ)^m := by
  classical
  obtain ⟨M,hsub,hm,hlarge⟩ := exists_large_matching E
  refine ⟨M.card,hlarge,?_⟩
  let f : M ↪ A := ⟨fun z => z.val.1,fun x y h => Subtype.ext (hm.1 x.prop y.prop h)⟩
  let g : M ↪ B := ⟨fun z => z.val.2,fun x y h => Subtype.ext (hm.2 x.prop y.prop h)⟩
  have h := matching_failure_probability f g v
  rw [Fintype.card_coe] at h
  rw [←h]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.card_le_card_of_injective
    (fun p : {x : (A → Bool) × (B → Bool) // ∀ z∈E, ¬(x.1 z.1=v ∧ x.2 z.2=v)} =>
      (⟨p.val,fun i => p.prop i.val (hsub i.prop)⟩ :
          {x : (A → Bool) × (B → Bool) // ∀ i, ¬(x.1 (f i)=v ∧ x.2 (g i)=v)}))
    (fun _ _ hxy => Subtype.ext (Subtype.mk.inj hxy))

/-- Density at least d/2 on an N by N bipartite graph gives failure at most (3/4)^(dN/4). -/
theorem dense_graph_failure {A B : Type*} [Fintype A] [Fintype B] {N : ℕ} (hN : 0<N)
    (ha : Fintype.card A=N) (hb : Fintype.card B=N) (E : Finset (A × B)) (d : ℝ)
    (hd : d*(N:ℝ)^2/2 ≤ E.card) (v : Bool) : failureFraction E v ≤ (3/4:ℝ)^(d*N/4) := by
  obtain ⟨m,hm,hf⟩ := graph_failure_bound E v
  rw [ha,hb] at hm
  have hc : (E.card:ℝ) ≤ ((N:ℝ)+N)*m := by exact_mod_cast hm
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hm' : d*(N:ℝ)/4 ≤ m := by
    apply (le_of_mul_le_mul_right _ hn)
    linarith [hd]
  apply hf.trans
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hm'

end DegreeCipher
end

section
namespace DegreeCipher.RandomCells
open MeasureTheory Set

noncomputable def childEdges (P : Set (Stream × Stream)) (m q : ℕ) : Finset (Word m × Word m) := by
  classical
  exact Finset.univ.filter (fun z => delta (2*m+q+2) ≤ mu.real (P ∩ rect z.1 z.2))

@[simp] theorem mem_childEdges {P m q} {z : Word m × Word m} :
    z ∈ childEdges P m q ↔ delta (2*m+q+2) ≤ mu.real (P ∩ rect z.1 z.2) := by
  simp [childEdges]

theorem dense_children {P : Set (Stream × Stream)} {q : ℕ} (hp : delta q ≤ mu.real P) (m : ℕ) :
    delta q * ((2:ℝ)^m)^2 / 2 ≤ (childEdges P m q).card := by
  classical
  let bad (z : Word m × Word m) : Set (Stream × Stream) := if
    mu.real (P ∩ rect z.1 z.2) < delta (2*m+q+2) then P ∩ rect z.1 z.2 else ∅
  let E := childEdges P m q
  let G : Set (Stream × Stream) := ⋃ e : E, rect e.val.1 e.val.2
  have hcov : P ⊆ (⋃ z, bad z) ∪ G := by
    intro p h
    let z := (restrictBits p.1 m, restrictBits p.2 m)
    have hz : p ∈ rect z.1 z.2 := ⟨rfl,rfl⟩
    by_cases he : z ∈ E
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨z,he⟩,hz⟩)
    · have hh := lt_of_not_ge (fun h => he (mem_childEdges.mpr h))
      exact Or.inl (Set.mem_iUnion.mpr ⟨z,by simpa [bad,hh] using And.intro h hz⟩)
  have hB := thin_cells P m q
  have hG : mu.real G ≤ (E.card : ℝ) * ((1/2:ℝ)^m)^2 := by
    calc
      _ ≤ ∑ e : E, mu.real (rect e.val.1 e.val.2) := measureReal_iUnion_fintype_le _
      _ = _ := by simp [rect, measureReal_prod_prod,cylinder_mass,delta,pow_two]
  have h1 := measureReal_mono (μ := mu) hcov
  have h2 := measureReal_union_le (μ:=mu) (⋃ z, bad z) G
  change mu.real (⋃ z, bad z) ≤ delta q/4 at hB
  have hnonneg : 0 ≤ delta q := by unfold delta; positivity
  have hc : delta q / 2 ≤ (E.card : ℝ) * ((1/2:ℝ)^m)^2 := by linarith
  have hx : (2:ℝ)^m * (1/2:ℝ)^m = 1 := by rw [←mul_pow]; norm_num
  calc
    delta q * ((2:ℝ)^m)^2/2 = (delta q /2)*((2:ℝ)^m)^2 := by ring
    _ ≤ ((E.card:ℝ)*((1/2:ℝ)^m)^2)*((2:ℝ)^m)^2 := by gcongr
    _ = _ := by rw [mul_assoc,←mul_pow,mul_comm ((1/2:ℝ)^m),hx]; simp [E]

end DegreeCipher.RandomCells
end

section
namespace DegreeCipher.RandomCells

def gap (n q : ℕ) := 3 * (2*q+n+4)
def depth (n q : ℕ) := q+gap n q+2
def budget (c : ℕ) : ℕ → ℕ := Nat.rec c (fun n q => 2*depth n q+q+2)
def width (c : ℕ) : ℕ → ℕ := Nat.rec 0 (fun n _ => depth n (budget c n))

theorem width_le (c n : ℕ) : width c n ≤ budget c n := by
  cases n with
  | zero => simp [width,budget]
  | succ n => change depth n (budget c n) ≤ 2*depth n (budget c n) + budget c n + 2; omega

theorem width_mono (c n : ℕ) : width c n ≤ width c (n+1) := by
  have h := width_le c n
  change _ ≤ depth n (budget c n)
  unfold depth
  omega

private theorem depth_prim : Primrec₂ depth := by
  have hg : Primrec₂ gap := Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) Primrec.fst) (Primrec.const 4))
  exact Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd hg) (Primrec.const 2)

theorem width_prim (c : ℕ) : Primrec (width c) := by
  have hq : Primrec (budget c) := by
    apply Primrec.nat_rec₁
    exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) depth_prim)
      Primrec.snd) (Primrec.const 2)
  apply Primrec.nat_rec₁
  exact depth_prim.comp Primrec.fst (hq.comp Primrec.fst)

theorem failure_bound {P : Set (Stream × Stream)} {c n : ℕ}
    (hp : delta (budget c n) ≤ mu.real P) (v : Bool) :
    failureFraction (childEdges P (width c (n+1)) (budget c n)) v ≤ delta (2*width c n+n+4) := by
  let q := budget c n
  let m := depth n q
  let a := 2*width c n+n+4
  let t := gap n q
  have hcard : Fintype.card (Word m) = 2^m := by simp [Word]
  have hden := dense_children hp m
  have h := dense_graph_failure (N := 2^m) (by positivity) hcard hcard _ (delta q)
    (by simpa using hden) v
  have he : delta q * ((2^m : ℕ):ℝ) / 4 = (2:ℝ)^t := by
    rw [show ((2^m : ℕ):ℝ) = (2:ℝ)^m by norm_cast]
    dsimp only [delta,m,depth,t]
    simp only [pow_add]
    have hp : (1/2:ℝ)^q*2^q=1 := by rw [←mul_pow]; norm_num
    linear_combination (2:ℝ)^(gap n q) * hp
  have hnat : 3*a ≤ 2^t := by
    have hl := width_le c n
    have hup : t ≤ 2^t := Nat.le_of_lt Nat.lt_two_pow_self
    apply le_trans _ hup
    dsimp [t,gap,a,q]
    omega
  have hr : (3*a : ℕ) ≤ (2:ℝ)^t := by exact_mod_cast hnat
  change failureFraction (childEdges P m q) v ≤ (1/2:ℝ)^a
  calc
    _ ≤ (3/4:ℝ)^(delta q * ((2^m:ℕ):ℝ)/4) := h
    _ ≤ (3/4:ℝ)^(3*a) := by
      rw [he,←Real.rpow_natCast (3/4:ℝ) (3*a)]
      exact Real.rpow_le_rpow_of_exponent_ge (x := (3/4:ℝ)) (by norm_num) (by norm_num) hr
    _ = ((3/4:ℝ)^3)^a := pow_mul _ _ _
    _ ≤ (1/2:ℝ)^a := pow_le_pow_left₀ (by norm_num) (by norm_num) a

end DegreeCipher.RandomCells
end

section
namespace DegreeCipher

open MeasureTheory Set
open scoped ENNReal Function

/-- The instantaneous finite observation of a stream at an arbitrary injection of coordinates. -/
def observe {I : Type*} (f : I ↪ ℕ) (x : Stream) : I → Bool := fun i => x (f i)

private theorem observe_cell_measurable {I : Type*} [Fintype I] (f : I ↪ ℕ) (u : I → Bool) :
    MeasurableSet {x : Stream | observe f x = u} := by
  have he : {x : Stream | observe f x = u} = ⋂ i, {x : Stream | x (f i) = u i} := by
    ext x; simp [observe,funext_iff]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurableSet_eq_fun (measurable_pi_apply (f i)) measurable_const)

private theorem observe_cell_mass {I : Type*} [Fintype I] (f : I ↪ ℕ) (u : I → Bool) :
    coin.real {x : Stream | observe f x = u} = (1/2:ℝ)^Fintype.card I := by
  classical
  let bit := Function.extend f u (fun _ => false)
  let t (i : ℕ) : Set Bool := {bit i}
  let S := Finset.univ.map f
  have he : {x : Stream | observe f x = u} = Set.pi (↑S : Set ℕ) t := by
    ext x
    change observe f x = u ↔ ∀ i ∈ S, x i ∈ t i
    constructor
    · intro hx i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      change x (f j) = Function.extend f u _ (f j)
      rw [f.injective.extend_apply]
      exact congrFun hx j
    · intro h
      funext j
      have hj := h (f j) (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      change x (f j)=u j
      simpa only [t,Set.mem_singleton_iff,bit,f.injective.extend_apply] using hj
  rw [he,measureReal_def,coin,Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.toReal_prod]
  have hm (i : ℕ) :
      ((ProbabilityTheory.bernoulliMeasure true false
        (⟨1/2, by constructor <;> norm_num⟩ : unitInterval)) (t i)).toReal = 1/2 := by
    change (ProbabilityTheory.bernoulliMeasure true false _).real {bit i} = 1/2
    cases bit i <;> norm_num [ProbabilityTheory.bernoulliMeasure_real_apply,unitInterval.toNNReal]
  calc
    _ = ∏ _i ∈ S, (1/2:ℝ) := Finset.prod_congr rfl (fun i _ => hm i)
    _ = _ := by simp [S]

/-- Any event on a finite set of distinct query bits has its uniform counting probability. -/
theorem coin_projected_event {I X : Type*} [Fintype I] [Fintype X] (f : I ↪ ℕ)
    (e : (I → Bool) ≃ X) (P : X → Prop) :
    coin.real {x : Stream | P (e (observe f x))} = (Nat.card {a : X // P a} : ℝ) / Nat.card X := by
  classical
  let cell (a : {a : X // P a}) : Set Stream := {x | observe f x = e.symm a.val}
  have cover : {x : Stream | P (e (observe f x))} = ⋃ a, cell a := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨⟨e (observe f x),hx⟩,(e.symm_apply_apply _).symm⟩
    · intro hx
      obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
      change observe f x = e.symm a.val at ha
      simpa [ha] using a.prop
  have hd : Pairwise (Disjoint on cell) := by
    intro a b h
    apply Set.disjoint_left.mpr
    intro x ha hb
    exact h (Subtype.ext (e.symm.injective (ha.symm.trans hb)))
  rw [cover,measureReal_iUnion_fintype hd (fun a => observe_cell_measurable _ _)]
  have hx : Nat.card X = 2^Fintype.card I := by
    rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool]
  rw [hx]
  calc
    _ = ∑ _a : {a : X // P a}, (1/2:ℝ)^Fintype.card I :=
      Finset.sum_congr rfl (fun a _ => observe_cell_mass f (e.symm a.val))
    _ = _ := by simp [Nat.card_eq_fintype_card,inv_pow,div_eq_mul_inv]

/-- Infinite independent random bits at arbitrary distinct coordinates realize the exact finite
failure probability for every bipartite graph. -/
theorem coin_graph_failure {A B : Type*} [Fintype A] [Fintype B] (f : A ⊕ B ↪ ℕ)
    (E : Finset (A × B)) (v : Bool) :
    coin.real {x : Stream | ∀ z∈E, ¬(x (f (.inl z.1))=v ∧ x (f (.inr z.2))=v)} =
      failureFraction E v := by
  classical
  exact coin_projected_event f (Equiv.sumArrowEquivProdArrow A B Bool)
    (fun l => ∀ z∈E, ¬(l.1 z.1=v ∧ l.2 z.2=v))

end DegreeCipher
end

section
namespace DegreeCipher.RandomCells
open MeasureTheory Set
open scoped ENNReal

private def misses (n m : ℕ) (E : Finset (Word m × Word m)) (v : Bool) : Set Stream :=
  {x | ∀ z∈E, ¬(x (wordIndex false n z.1) = v ∧ x (wordIndex true n z.2) = v)}

private theorem misses_meas (n m : ℕ) (E : Finset (Word m × Word m)) (v : Bool) :
    MeasurableSet (misses n m E v) := by
  unfold misses
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter; intro e
  apply MeasurableSet.iInter; intro _
  apply MeasurableSet.compl
  exact ((isClosed_eq (continuous_apply _) continuous_const).measurableSet).inter
    (isClosed_eq (continuous_apply _) continuous_const).measurableSet

private def readyAt (K : Set (Stream × Stream)) (c n : ℕ) (u v : Word (width c n)) :=
  delta (budget c n) ≤ mu.real (K ∩ rect u v)

private noncomputable def fail (K : Set (Stream × Stream)) (c n : ℕ)
    (t : (Word (width c n) × Word (width c n)) × Bool) : Set Stream := by
  classical
  exact if readyAt K c n t.1.1 t.1.2 then misses n (width c (n+1))
    (childEdges (K ∩ rect t.1.1 t.1.2) (width c (n+1)) (budget c n)) t.2 else ∅

private theorem fail_meas (K c n t) : MeasurableSet (fail K c n t) := by
  dsimp only [fail]
  split <;> first | apply misses_meas | exact MeasurableSet.empty

set_option maxHeartbeats 1400000 in
private theorem fail_bound (K c n t) : coin.real (fail K c n t) ≤ delta (2*width c n+n+4) := by
  classical
  dsimp only [fail]
  split <;> rename_i h
  · have eq := coin_graph_failure (indexEmbedding n (width c (n+1)))
      (childEdges (K ∩ rect t.1.1 t.1.2) (width c (n+1)) (budget c n)) t.2
    exact eq.trans_le (failure_bound (P := K ∩ rect t.1.1 t.1.2) (c := c) (n := n) h t.2)
  · simp [delta]

private def badStage (K c n) := ⋃ t, fail K c n t

private theorem stage_bound (K c n) : coin.real (badStage K c n) ≤ delta (n+3) := by
  classical
  calc
    _ ≤ ∑ t, coin.real (fail K c n t) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _t : (Word (width c n) × Word (width c n)) × Bool, delta (2*width c n+n+4) :=
      Finset.sum_le_sum (fun t _ => fail_bound K c n t)
    _ = _ := by
      let l := width c n
      have h : (2:ℝ)^l*(1/2:ℝ)^l=1 := by rw [←mul_pow]; norm_num
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,
        Word,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,delta]
      change ((2:ℝ)^l * 2^l * 2) * (1/2)^(2*l+n+4) = (1/2)^(n+3)
      rw [show 2*l+n+4 = l+l+n+4 by omega]
      simp only [pow_add]
      linear_combination ((1/2:ℝ)^n/8)*((2:ℝ)^l*(1/2:ℝ)^l+1)*h

private def goodTables (K c) := (⋃ n, badStage K c n)ᶜ

private theorem goodTables_meas (K c) : MeasurableSet (goodTables K c) :=
  (MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fail_meas K c n))).compl

private theorem positive_goodTables (K c) : 0 < coin (goodTables K c) := by
  classical
  have hstage (n) : coin (badStage K c n) ≤ (1/2:ℝ≥0∞)^(n+3) := by
    calc
      _ = ENNReal.ofReal (coin.real (badStage K c n)) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (delta (n+3)) := ENNReal.ofReal_le_ofReal (stage_bound K c n)
      _ = _ := by rw [delta,ENNReal.ofReal_pow (by norm_num),show ENNReal.ofReal (1/2:ℝ) = 1/2 by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
  have htotal : coin (⋃ n, badStage K c n) < 1 := calc
    _ ≤ ∑' n, coin (badStage K c n) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, (1/2:ℝ≥0∞)^(n+3) := ENNReal.tsum_le_tsum hstage
    _ = (1/4:ℝ≥0∞) := by
      simp only [pow_add,ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
      norm_num
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow]
    _ < 1 := by norm_num
  apply pos_iff_ne_zero.mpr
  intro hn
  have hab := (prob_compl_eq_zero_iff
    (MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fail_meas K c n)))).mp hn
  exact htotal.ne hab

private theorem meet_nonempty {P : Set (Stream × Stream)} {q : ℕ} (h : delta q ≤ mu.real P) : P.Nonempty := by
  by_contra! he
  rw [he] at h
  have hd : 0 < delta q := by unfold delta; positivity
  simpa using hd.trans_le h

private theorem shared_ext {l m : ℕ} (h : l ≤ m) (x : Stream) {u : Word l} {v : Word m}
    (hu : restrictBits x l = u) (hv : restrictBits x m = v) : Extends u v :=
  ⟨h,fun i j hij => by rw [←hu,←hv]; exact congrArg x hij⟩

private theorem table_isCipher {K : Set (Stream × Stream)} (hK : IsCompact K)
    (hg : ∀ p ∈ K, GoodPair p) {c} (hstart : delta c ≤ mu.real K) {C : Stream} (hc : C∈goodTables K c) :
    cipherBits C := by
  apply cipher_of_labelSystem hK hg
  refine ⟨width c,(width_prim c).to_comp, readyAt K c, ?_, ?_, ?_⟩
  · let w : Word (width c 0) := fun _ => false
    refine ⟨w,w,?_⟩
    have hrect : rect w w = univ := by
      ext p
      simp [rect,cylinder,restrictBits,w,width,funext_iff]
    simpa [readyAt,hrect,budget] using hstart
  · intro n u v h
    obtain ⟨p,hp,hu,hv⟩ := meet_nonempty h
    exact ⟨p,hp,hu,hv⟩
  · intro n u v hr b
    let E := childEdges (K ∩ rect u v) (width c (n+1)) (budget c n)
    have ha : C ∉ fail K c n ((u,v),b) := fun h =>
      hc (Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨((u,v),b),h⟩⟩)
    have hx : C ∉ misses n (width c (n+1)) E b := by simpa [fail,hr,E] using ha
    change ¬ ∀ z∈E, ¬(C (wordIndex false n z.1)=b ∧ C (wordIndex true n z.2)=b) at hx
    push Not at hx
    obtain ⟨⟨a,d⟩,hedge,ha,hd⟩ := hx
    have hmass := mem_childEdges.mp hedge
    obtain ⟨p,⟨_,hu,hv⟩,hu',hv'⟩ := meet_nonempty hmass
    refine ⟨a,d,shared_ext (width_mono c n) p.1 hu hu',shared_ext (width_mono c n) p.2 hv hv',?_,ha,hd⟩
    exact hmass.trans (measureReal_mono (fun x hx => ⟨hx.1.1,hx.2⟩))

theorem almost_every_cipher_of_good_compact {K : Set (Stream × Stream)} (hK : IsCompact K)
    (hp : 0 < (coin.prod coin) K) (hg : ∀ p ∈ K, GoodPair p) : ∀ᵐ C ∂coin, cipherBits C := by
  have hr : 0 < mu.real K := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  obtain ⟨c,hc⟩ : ∃ c : ℕ, (1/2:ℝ)^c < mu.real K := exists_pow_lt_of_lt_one hr (by norm_num)
  exact ae_cipher_of_positive_class _ (goodTables_meas K c) (positive_goodTables K c)
    (fun _ h => table_isCipher hK hg hc.le h)

end DegreeCipher.RandomCells
end

namespace DegreeCipher

/-- An independent fair choice of all oracle bits gives a cipher almost surely. -/
theorem fair_coin_ciphers : ∀ᵐ C ∂coin, OMA.S_mo_503435.IsCipher {n | C n = true} := by
  obtain ⟨K, hcompact, hmass, hgood⟩ := compact_good_of_cones
    (fun c x => OCode.eval (realOracle x) c)
    (fun x h => computableIn_iff_code (realOracle x) h)
    (fun c n v => (oracle_eval_open c n v).measurableSet) cone_null
  exact RandomCells.almost_every_cipher_of_good_compact hcompact hmass hgood

end DegreeCipher

theorem OMA.solution : type_of% @OMA.S_mo_503435.main := by
  obtain ⟨x,hx⟩ := DegreeCipher.fair_coin_ciphers.exists
  exact ⟨{n | x n = true},hx⟩
