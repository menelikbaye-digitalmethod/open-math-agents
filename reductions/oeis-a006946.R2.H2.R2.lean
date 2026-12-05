import OMAReductions.R_oeis_a006946_R2

/-!
# The middle-weight boundary in the binary de Bruijn graph

The successive XORs of an odd word give an even word. Of the two
complementary lifts, exactly one has weight at most h at length 2h+1.
Among these canonical lifts all the extra directed edges have the form
0t → (complement t)0, where t has exactly h ones. All other edges are
ordinary de Bruijn shifts. Thus the entire lower-weight interior embeds
as an induced subgraph. The exceptional edges form paths after loops are
discarded: the length of the initial alternating run decreases along each
nonloop edge, and the successor and predecessor are each unique.

The lemma low_cardinality_iff gives an exact correspondence for every
independent-set size, in both directions. H1 asks for an independent family of the target
size in the ordinary graph on low words. H2 asks whether a maximum of that
graph can be chosen to avoid simultaneous endpoints of every nonloop boundary
edge. This separates a construction on ordinary rotation necklaces from the
compatibility condition on balanced words.
The odd maximum appearing in the size threshold is the known quantity
(2^(2h+1) − binaryNecklaces(2h+1))/2 + 1.

Source: https://oeis.org/A006946.
The conversion from the sharp numerical bound to the complement-symmetric
maximum reuses @BulletproofXXII's proof in PR #118654, note #491667.
-- Credit: @liquidk
-/
-- uses note #491667

namespace DeBruijnXorScout

open OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2

private theorem eq_if_fixed_off {n : ℕ} (j : Fin n) {u v : Fin n → Bool}
    (hu : u ≠ fun _ => true) (hv : v ≠ fun _ => true)
    (fu : ∀ i ≠ j, u i = true) (fv : ∀ i ≠ j, v i = true) : u = v := by
  have at_spot (w : Fin n → Bool) (nonconstant : w ≠ fun _ => true)
      (h : ∀ i ≠ j, w i = true) : w j = false := by
    cases value : w j
    · rfl
    · exfalso
      apply nonconstant
      funext i
      by_cases equal : i = j
      · simpa only [equal] using value
      · exact h i equal
  funext i
  by_cases eq : i = j
  · rw [eq, at_spot u hu fu, at_spot v hv fv]
  · rw [fu i eq, fv i eq]

private theorem constant_neighbors_adjacent {n : ℕ} (hn : 0 < n) {u v : Fin n → Bool}
    (hu : deBruijnAdj u (fun _ => true)) (hv : deBruijnAdj v (fun _ => true))
    (different : u ≠ v) : deBruijnAdj u v := by
  let first : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have fixed_after {w : Fin n → Bool} (h : shiftsTo w (fun _ => true))
      (i : Fin n) (hi : i ≠ first) : w i = true := by
    have nonzero : i.val ≠ 0 := fun eq => hi (Fin.ext eq)
    have within : i.val - 1 + 1 < n := by have := i.isLt; omega
    have eq : (⟨i.val - 1 + 1, within⟩ : Fin n) = i := by
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    exact (congrArg w eq).symm.trans (h (i.val - 1) within)
  have fixed_before {w : Fin n → Bool} (h : shiftsTo (fun _ => true) w)
      (i : Fin n) (hi : i ≠ last) : w i = true := by
    have not_last : i.val ≠ n - 1 := fun eq => hi (Fin.ext eq)
    have within : i.val + 1 < n := by have := i.isLt; omega
    exact (h i.val within).symm
  have across {x y : Fin n → Bool} (h₁ : shiftsTo x (fun _ => true))
      (h₂ : shiftsTo (fun _ => true) y) : shiftsTo x y := by
    intro i hi
    exact (h₁ i hi).trans (h₂ i hi)
  rcases hu.2 with a | a <;> rcases hv.2 with b | b
  · exact (different (eq_if_fixed_off first hu.1 hv.1 (fixed_after a) (fixed_after b))).elim
  · exact ⟨different, Or.inl (across a b)⟩
  · exact ⟨different, Or.inr (across b a)⟩
  · exact (different (eq_if_fixed_off last hu.1 hv.1 (fixed_before a) (fixed_before b))).elim

private theorem insert_independent_of_no_neighbor {n : ℕ} {S : Finset (Fin n → Bool)}
    (independent : isIndependent S) (c : Fin n → Bool)
    (no_neighbor : ∀ w ∈ S, ¬ deBruijnAdj w c) : isIndependent (insert c S) := by
  classical
  intro u hu v hv adj
  rcases Finset.mem_insert.mp hu with ueq | umem
  · subst u
    rcases Finset.mem_insert.mp hv with veq | vmem
    · subst v
      exact adj.1 rfl
    · exact no_neighbor v vmem ⟨adj.1.symm, adj.2.symm⟩
  · rcases Finset.mem_insert.mp hv with veq | vmem
    · subst v
      exact no_neighbor u umem adj
    · exact independent u umem v vmem adj

theorem maximum_contains_constant {n : ℕ} (hn : 0 < n) :
    ∃ S : Finset (Fin n → Bool), isIndependent S ∧ S.card = indepNum n ∧
      (fun _ => true) ∈ S := by
  classical
  let c : Fin n → Bool := fun _ => true
  obtain ⟨S, independent, largest⟩ := maximum_exists n
  by_cases present : c ∈ S
  · exact ⟨S, independent, largest, present⟩
  by_cases conflict : ∃ w ∈ S, deBruijnAdj w c
  · obtain ⟨w, hw, neighbor⟩ := conflict
    have remaining : ∀ v ∈ S.erase w, ¬ deBruijnAdj v c := by
      intro v hv adj
      have data := Finset.mem_erase.mp hv
      exact independent v data.2 w hw (constant_neighbors_adjacent hn adj neighbor data.1)
    have independent' : isIndependent (S.erase w) :=
      fun v hv u hu => independent v (Finset.mem_of_mem_erase hv) u (Finset.mem_of_mem_erase hu)
    have outside : c ∉ S.erase w := fun h => present (Finset.mem_of_mem_erase h)
    have positive : 0 < S.card := Finset.card_pos.mpr ⟨w, hw⟩
    refine ⟨insert c (S.erase w), insert_independent_of_no_neighbor independent' c remaining,
      ?_, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem outside, Finset.card_erase_of_mem hw]
    omega
  · have independent' := insert_independent_of_no_neighbor independent c
      (fun w hw adj => conflict ⟨w, hw, adj⟩)
    have bound := le_independence independent'
    rw [Finset.card_insert_of_notMem present, largest] at bound
    omega

theorem symmetric_maximum_of_sharp_count {n : ℕ} (hn : 0 < n)
    (sharp : indepNum (n + 1) + 1 ≤ 2 * indepNum n) :
    ∃ T : Finset (Fin (n + 1) → Bool), isIndependent T ∧ T.card = indepNum (n + 1) ∧
      (∀ u ∈ T, (fun i : Fin n => u i.castSucc ^^ u i.succ) ≠ (fun _ => true) →
        (fun i => !(u i)) ∈ T) ∧
      (∃ u ∈ T, (fun i : Fin n => u i.castSucc ^^ u i.succ) = (fun _ => true) ∧
        (fun i => !(u i)) ∉ T) := by
  classical
  obtain ⟨S, independent, maximum, constant_mem⟩ := maximum_contains_constant hn
  let d (u : Fin (n + 1) → Bool) (i : Fin n) := Bool.xor (u i.castSucc) (u i.succ)
  let lift (x : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
    Fin.induction b (fun j previous => Bool.xor previous (x j))
  let c : Fin n → Bool := fun _ => true
  let removed := lift c false
  let kept := lift c true
  let U := S.biUnion fun x => {lift x false, lift x true}
  let T := U.erase removed
  have head (x : Fin n → Bool) (b : Bool) : lift x b 0 = b := by simp [lift]
  have next (x : Fin n → Bool) (b : Bool) (i : Fin n) :
      lift x b i.succ = Bool.xor (lift x b i.castSucc) (x i) := by simp [lift]
  have cancel (a b c : Bool) (eq : Bool.xor a b = Bool.xor a c) : b = c := by
    cases a <;> cases b <;> cases c <;> simp_all
  have inv (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by cases a <;> cases b <;> decide
  have d_lift (x : Fin n → Bool) (b : Bool) : d (lift x b) = x := by
    funext i
    change (lift x b i.castSucc ^^ lift x b i.succ) = x i
    rw [next, inv]
  have same_head {u v : Fin (n + 1) → Bool} (words : d u = d v) (heads : u 0 = v 0) : u = v := by
    funext i
    induction i using Fin.induction with
    | zero => exact heads
    | succ i previous =>
      have word := congrFun words i
      change (u i.castSucc ^^ u i.succ) = (v i.castSucc ^^ v i.succ) at word
      rw [previous] at word
      exact cancel _ _ _ word
  have representative (u : Fin (n + 1) → Bool) : u = lift (d u) (u 0) :=
    (same_head (d_lift _ _) (head _ _)).symm
  have complement (u : Fin (n + 1) → Bool) : d (fun i => !(u i)) = d u := by
    funext i
    change ((!u i.castSucc) ^^ (!u i.succ)) = (u i.castSucc ^^ u i.succ)
    cases u i.castSucc <;> cases u i.succ <;> rfl
  have d_shift {u v : Fin (n + 1) → Bool} (hs : shiftsTo u v) : shiftsTo (d u) (d v) := by
    intro i hi
    exact congrArg₂ Bool.xor (hs i (by omega)) (hs (i + 1) (by omega))
  have only_alternating {u v : Fin (n + 1) → Bool} (hne : u ≠ v)
      (eq : d u = d v) (hs : shiftsTo u v) : d u = c := by
    have difference : u 0 ≠ v 0 := fun h => hne (same_head eq h)
    have opposite (a b : Bool) (different : a ≠ b) : b = !a := by
      cases a <;> cases b <;> first | rfl | exact (different rfl).elim
    have swap : v = fun i => !(u i) := by
      apply same_head (eq.symm.trans (complement u).symm)
      exact opposite _ _ difference
    subst v
    funext i
    have hi := hs i.val (by have := i.isLt; omega)
    change u i.succ = !(u i.castSucc) at hi
    change (u i.castSucc ^^ u i.succ) = true
    rw [hi]
    cases u i.castSucc <;> rfl
  have different (x : Fin n → Bool) : lift x false ≠ lift x true := by
    intro eq
    exact Bool.false_ne_true (by simpa only [head] using congrFun eq 0)
  have mem_lift (u : Fin (n + 1) → Bool) : u ∈ U ↔ d u ∈ S := by
    constructor
    · intro hu
      obtain ⟨x, hx, member⟩ := Finset.mem_biUnion.mp hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl <;> rwa [d_lift]
    · intro h
      apply Finset.mem_biUnion.mpr
      refine ⟨d u, h, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have repr := representative u
      cases eq : u 0
      · exact Or.inl (by simpa only [eq] using repr)
      · exact Or.inr (by simpa only [eq] using repr)
  have present : removed ∈ U := (mem_lift _).mpr (by rwa [d_lift])
  have kept_in : kept ∈ T := Finset.mem_erase.mpr
    ⟨(different c).symm, (mem_lift _).mpr (by rwa [d_lift])⟩
  have unique_alt {u : Fin (n + 1) → Bool} (hu : u ∈ T) (alt : d u = c) : u = kept := by
    have repr := representative u
    rw [alt] at repr
    cases eq : u 0
    · exact ((Finset.mem_erase.mp hu).1 (by simpa only [eq] using repr)).elim
    · simpa only [eq] using repr
  have excludes_shift {u v : Fin (n + 1) → Bool} (hu : u ∈ T) (hv : v ∈ T)
      (different : u ≠ v) (edge : shiftsTo u v) : False := by
    by_cases same : d u = d v
    · have alt := only_alternating different same edge
      exact different ((unique_alt hu alt).trans (unique_alt hv (same.symm.trans alt)).symm)
    · have u_base := (mem_lift _).mp (Finset.mem_of_mem_erase hu)
      have v_base := (mem_lift _).mp (Finset.mem_of_mem_erase hv)
      exact independent _ u_base _ v_base ⟨same, Or.inl (d_shift edge)⟩
  have T_independent : isIndependent T := by
    intro u hu v hv adjacency
    rcases adjacency.2 with edge | edge
    · exact excludes_shift hu hv adjacency.1 edge
    · exact excludes_shift hv hu adjacency.1.symm edge
  have cover_card : U.card = 2 * indepNum n := by
    rw [← maximum]
    exact card_double S d lift d_lift different
  have T_card : T.card + 1 = 2 * indepNum n := by
    change (U.erase removed).card + 1 = 2 * indepNum n
    exact (Finset.card_erase_add_one present).trans cover_card
  have at_most := le_independence T_independent
  refine ⟨T, T_independent, by omega, ?_, ?_⟩
  · intro u hu nonalt
    apply Finset.mem_erase.mpr
    constructor
    · intro eq
      apply nonalt
      change d u = c
      rw [← complement u, eq]
      exact d_lift c false
    · apply (mem_lift _).mpr
      rw [complement]
      exact (mem_lift _).mp (Finset.mem_of_mem_erase hu)
  · refine ⟨kept, kept_in, d_lift c true, ?_⟩
    have eq : (fun i => !(kept i)) = removed := by
      apply same_head
      · rw [complement]
        exact (d_lift c true).trans (d_lift c false).symm
      · simp only [kept, removed, head]
        rfl
    rw [eq]
    exact Finset.notMem_erase _ _

theorem h2_iff_sharp_count : OMA.R_oeis_a006946_R2.H2 ↔
    ∀ n : ℕ, 1 ≤ n → Even n → indepNum (n + 1) + 1 ≤ 2 * indepNum n := by
  constructor
  · intro h n hn even
    exact (cover_equation h hn even).symm.le
  · intro h n hn even
    exact symmetric_maximum_of_sharp_count hn (h n hn even)

end DeBruijnXorScout

namespace OMA.R_oeis_a006946_R2_H2_R2

open OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2

/-- Every attainable size is preserved by taking the unique lower-weight XOR lift. -/
lemma low_cardinality_iff {h k : ℕ} :
    (∃ S : Finset (Fin (2*h+1) → Bool), (∀ w ∈ S, (∑ i, (w i).toNat) ≤ h) ∧ isIndependent S ∧
    (∀ t : Fin (2*h) → Bool, (∑ i, (t i).toNat) = h →
      Fin.cons false t ∈ S → Fin.snoc (fun i => !(t i)) false ∈ S →
      (Fin.cons false t : Fin (2*h+1) → Bool) = Fin.snoc (fun i => !(t i)) false) ∧ S.card = k) ↔
    (∃ T : Finset (Fin (2*h) → Bool), isIndependent T ∧ T.card = k) := by
  classical
  let Word (n : ℕ) := Fin n → Bool

  let flip {n : ℕ} (w : Word n) : Word n := fun i => !(w i)
  let headless {n : ℕ} (w : Word (n+1)) : Word n := fun i => w i.succ
  let lastless {n : ℕ} (w : Word (n+1)) : Word n := fun i => w i.castSucc
  let xorDiff {n : ℕ} (u : Word (n+1)) : Word n := fun i => u i.castSucc ^^ u i.succ
  let weight {n : ℕ} (w : Word n) : ℕ := ∑ i, (w i).toNat

  have weight_flip {n : ℕ} (w : Word n) : weight w + weight (flip w) = n := by
    calc
      _ = ∑ i : Fin n, ((w i).toNat + (!(w i)).toNat) := (Finset.sum_add_distrib).symm
      _ = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ => by cases w i <;> rfl
      _ = _ := by simp

  have weight_headless {n : ℕ} (w : Word (n+1)) :
      weight w = (w 0).toNat + weight (headless w) := Fin.sum_univ_succ _

  have weight_lastless {n : ℕ} (w : Word (n+1)) :
      weight w = weight (lastless w) + (w (Fin.last n)).toNat := Fin.sum_univ_castSucc _

  have low_flip {h : ℕ} (w : Word (2*h+1)) : weight (flip w) ≤ h ↔ h < weight w := by
    have := weight_flip w
    omega

  have shift_iff {n : ℕ} {u v : Word (n+1)} : shiftsTo u v ↔ headless u = lastless v := by
    constructor
    · intro h
      funext i
      exact h i.val (by have := i.isLt; omega)
    · intro h i hi
      exact congrFun h ⟨i,by omega⟩

  /- Two binary words have identical successive differences exactly if they are
  identical or bitwise complementary; the first bit determines the remainder. -/
  have xorDiff_eq {n : ℕ} {u v : Word (n+1)} :
      xorDiff u = xorDiff v ↔ u = v ∨ u = flip v := by
    have same {u v : Word (n+1)} (hd : xorDiff u = xorDiff v) (he : u 0 = v 0) : u = v := by
      funext i
      induction i using Fin.induction with
      | zero => exact he
      | succ i ih =>
        have e := congrFun hd i
        change (u i.castSucc ^^ u i.succ) = (v i.castSucc ^^ v i.succ) at e
        rw [ih] at e
        cases eb : v i.castSucc <;> simpa [eb] using e
    have flip_unchanged (w : Word (n+1)) : xorDiff (flip w) = xorDiff w := by
      funext i
      change ((!w i.castSucc) ^^ (!w i.succ)) = (w i.castSucc ^^ w i.succ)
      cases w i.castSucc <;> cases w i.succ <;> rfl
    constructor
    · intro hd
      by_cases he : u 0 = v 0
      · exact Or.inl (same hd he)
      · apply Or.inr
        apply same (hd.trans (flip_unchanged v).symm)
        cases hu : u 0 <;> cases hv : v 0 <;> simp_all [flip]
    · rintro (rfl | rfl)
      · rfl
      · apply flip_unchanged

  /- Directed de Bruijn edges lift to the two complement sheets. -/
  have xor_shift_iff {n : ℕ} {u v : Word (n+1)} :
      shiftsTo (xorDiff u) (xorDiff v) ↔ shiftsTo u v ∨ shiftsTo u (flip v) := by
    cases n with
    | zero => simp [shiftsTo]
    | succ m =>
      rw [shift_iff, shift_iff, shift_iff]
      change xorDiff (headless u) = xorDiff (lastless v) ↔
        headless u = lastless v ∨ headless u = flip (lastless v)
      exact xorDiff_eq

  /- A shift across the two sheets, restricted to the lighter odd words, is
  forced to use exactly half the coordinates of the overlapping even word. -/
  have boundary_iff {h : ℕ} {u v : Word (2*h+1)}
      (hu : weight u ≤ h) (hv : weight v ≤ h) :
      shiftsTo u (flip v) ↔ ∃ t : Word (2*h), weight t = h ∧
        u = Fin.cons false t ∧ v = Fin.snoc (flip t) false := by
    rw [shift_iff]
    constructor
    · intro eq
      have eq' : headless u = flip (lastless v) := eq
      have hv' : lastless v = flip (headless u) := by
        rw [eq']
        funext i
        exact (Bool.not_not _).symm
      have huW := weight_headless u
      have hvW := weight_lastless v
      have sumW := weight_flip (headless u)
      rw [← hv'] at sumW
      have hw : weight (headless u) = h := by omega
      have u0 : u 0 = false := by
        cases e : u 0 with
        | false => rfl
        | true => rw [e] at huW; simp only [Bool.toNat_true] at huW; omega
      have vl : v (Fin.last (2*h)) = false := by
        cases e : v (Fin.last (2*h)) with
        | false => rfl
        | true => rw [e] at hvW; simp only [Bool.toNat_true] at hvW; omega
      refine ⟨headless u,hw,?_,?_⟩
      · funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [u0, headless]
      · funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using vl
        · simpa [lastless] using congrFun hv' j
    · rintro ⟨t,_,rfl,rfl⟩
      funext i
      simp [headless,lastless,flip]

  have low_shift_iff {h : ℕ} {u v : Word (2*h+1)}
      (hu : weight u ≤ h) (hv : weight v ≤ h) :
      shiftsTo (xorDiff u) (xorDiff v) ↔ shiftsTo u v ∨
        ∃ t : Word (2*h), weight t = h ∧ u = Fin.cons false t ∧ v = Fin.snoc (flip t) false := by
    rw [xor_shift_iff, boundary_iff hu hv]

  have low_inj {h : ℕ} {u v : Word (2*h+1)} (hu : weight u ≤ h) (hv : weight v ≤ h)
      (hd : xorDiff u = xorDiff v) : u = v := by
    rcases xorDiff_eq.mp hd with e | e
    · exact e
    · rw [e] at hu
      have := (low_flip v).mp hu
      omega

  /- Every even word has exactly one odd lift with at most h ones. -/
  have has_unique_low_lift {h : ℕ} (t : Word (2*h)) :
      ∃! u : Word (2*h+1), weight u ≤ h ∧ xorDiff u = t := by
    let w : Word (2*h+1) := fun i => Fin.induction false (fun j b => b ^^ t j) i
    have dx : xorDiff w = t := by
      funext j
      change (w j.castSucc ^^ w j.succ) = t j
      have es : w j.succ = (w j.castSucc ^^ t j) := by simp [w]
      rw [es]
      cases w j.castSucc <;> cases t j <;> rfl
    have ex : ∃ u : Word (2*h+1), weight u ≤ h ∧ xorDiff u = t := by
      by_cases hw : weight w ≤ h
      · exact ⟨w,hw,dx⟩
      · exact ⟨flip w, (low_flip w).mpr (by omega), (xorDiff_eq.mpr (Or.inr rfl)).trans dx⟩
    obtain ⟨u,hu⟩ := ex
    exact ⟨u,hu,fun v hv => low_inj hv.1 hu.1 (hv.2.trans hu.2.symm)⟩

  let lowWordEquiv (h : ℕ) : {u : Word (2*h+1) // weight u ≤ h} ≃ Word (2*h) :=
    Equiv.ofBijective (fun u => xorDiff u.val) ⟨
      fun u v e => Subtype.ext (low_inj u.property v.property e),
      fun t => let ⟨v,hv,_⟩ := has_unique_low_lift t; ⟨⟨v,hv.1⟩,hv.2⟩⟩
  /- A selected pair of endpoints of a balanced extra edge must be the same
  vertex. This convention discards loops, just as in the project graph. -/
  let BoundarySafe {h : ℕ} (S : Finset (Word (2*h+1))) : Prop :=
    ∀ t : Word (2*h), weight t = h → Fin.cons false t ∈ S → Fin.snoc (flip t) false ∈ S →
      (Fin.cons false t : Word (2*h+1)) = Fin.snoc (flip t) false

  let Admissible {h : ℕ} (S : Finset (Word (2*h+1))) : Prop :=
    (∀ w ∈ S, weight w ≤ h) ∧ isIndependent S ∧ BoundarySafe S

  have independent_iff_directed {n : ℕ} {S : Finset (Word n)} :
      isIndependent S ↔ ∀ x ∈ S, ∀ y ∈ S, shiftsTo x y → x = y := by
    constructor
    · intro ind x hx y hy sh
      by_contra ne
      exact ind x hx y hy ⟨ne,Or.inl sh⟩
    · intro prop x hx y hy ⟨ne, sh⟩
      rcases sh with sh | sh
      · exact ne (prop x hx y hy sh)
      · exact ne (prop y hy x hx sh).symm

  /- XOR projection preserves and reflects independence after exactly the
  balanced boundary edges have been added to the lighter odd-word graph. -/
  have independent_image_iff {h : ℕ} {S : Finset (Word (2*h+1))}
      (low : ∀ w ∈ S, weight w ≤ h) :
      isIndependent (S.image xorDiff) ↔ isIndependent S ∧ BoundarySafe S := by
    rw [independent_iff_directed, independent_iff_directed]
    constructor
    · intro H
      have same {x y} (hx : x ∈ S) (hy : y ∈ S) (hs : shiftsTo (xorDiff x) (xorDiff y)) : x = y :=
        low_inj (low x hx) (low y hy) (H _ (Finset.mem_image_of_mem _ hx)
          _ (Finset.mem_image_of_mem _ hy) hs)
      refine ⟨fun x hx y hy sh => same hx hy (xor_shift_iff.mpr (Or.inl sh)),?_⟩
      intro t wt hx hy
      exact same hx hy ((low_shift_iff (low _ hx) (low _ hy)).mpr (Or.inr ⟨t,wt,rfl,rfl⟩))
    · rintro ⟨H,B⟩ a ha b hb hs
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
      apply congrArg xorDiff
      rcases (low_shift_iff (low _ hx) (low _ hy)).mp hs with sh | ⟨t,wt,rfl,rfl⟩
      · exact H x hx y hy sh
      · exact B t wt hx hy

  /- All feasible cardinalities agree in the two models, including extremizers. -/
  have feasible_card_iff {h k : ℕ} :
      (∃ S : Finset (Word (2*h+1)), Admissible S ∧ S.card = k) ↔
      (∃ T : Finset (Word (2*h)), isIndependent T ∧ T.card = k) := by
    classical
    constructor
    · rintro ⟨S,⟨lo,ind,safe⟩,card⟩
      refine ⟨S.image xorDiff,(independent_image_iff lo).mpr ⟨ind,safe⟩,?_⟩
      rwa [Finset.card_image_of_injOn (fun x hx y hy => low_inj (lo x hx) (lo y hy))]
    · rintro ⟨T,ind,card⟩
      let lift (v : Word (2*h)) := ((lowWordEquiv h).symm v).val
      let S := T.image lift
      have back (v) : xorDiff (lift v) = v := (lowWordEquiv h).apply_symm_apply v
      have low (w) (hw : w ∈ S) : weight w ≤ h := by
        obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hw
        exact ((lowWordEquiv h).symm t).property
      have proj : S.image xorDiff = T := by
        ext t
        constructor
        · intro ht
          obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ht
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
          rwa [back]
        · intro ht
          exact Finset.mem_image.mpr ⟨lift t,Finset.mem_image_of_mem _ ht,back t⟩
      refine ⟨S,⟨low,(independent_image_iff low).mp (proj ▸ ind)⟩,?_⟩
      have inj : Function.Injective lift := fun a b hab =>
        (back a).symm.trans ((congrArg xorDiff hab).trans (back b))
      exact (Finset.card_image_of_injective _ inj).trans card
  constructor
  · rintro ⟨S,lo,ind,safe,size⟩
    exact feasible_card_iff.mp ⟨S,⟨lo,ind,safe⟩,size⟩
  · intro ht
    obtain ⟨S,⟨lo,ind,safe⟩,size⟩ := feasible_card_iff.mpr ht
    exact ⟨S,lo,ind,safe,size⟩


/-- Every nonloop boundary step strictly decreases a common integer rank. -/
lemma boundary_has_rank (n : ℕ) : ∃ f : (Fin (n+1) → Bool) → ℕ, ∀ t : Fin n → Bool,
    (Fin.cons false t : Fin (n+1) → Bool) ≠ Fin.snoc (fun i => !(t i)) false →
    f (Fin.snoc (fun i => !(t i)) false) < f (Fin.cons false t) := by
  let run (b : Bool) (xs : List Bool) : ℕ :=
    (xs.foldr (fun x f b => if b = x then 1 + f (!b) else 0) (fun _ => 0)) b
  have run_nil (b : Bool) : run b [] = 0 := by cases b <;> rfl
  have run_cons (b x : Bool) (xs : List Bool) :
      run b (x :: xs) = if b = x then 1 + run (!b) xs else 0 := rfl
  have run_le_length (b : Bool) (xs : List Bool) : run b xs ≤ xs.length := by
    induction xs generalizing b with
    | nil => simp [run_cons, run_nil]
    | cons x xs ih =>
      simp only [run_cons, run_nil, List.length_cons]
      split <;> specialize ih (!b) <;> omega

  /- Appending a bit after the first mismatch does not change the run. -/
  have run_append (b : Bool) (xs : List Bool) (tail : List Bool)
      (short : run b xs < xs.length) : run b (xs ++ tail) = run b xs := by
    induction xs generalizing b with
    | nil => simp [run_cons, run_nil] at short
    | cons x xs ih =>
      by_cases eq : b = x
      · subst x
        simp only [run_cons, run_nil, ite_true, List.cons_append, List.length_cons] at short ⊢
        rw [ih (!b) (by omega)]
      · simp [run_cons, run_nil, eq]

  have run_neg (b : Bool) (xs : List Bool) :
      run (!b) (xs.map (!·)) = run b xs := by
    induction xs generalizing b with
    | nil => rfl
    | cons x xs ih =>
      cases b <;> cases x <;> simp [run_cons, run_nil, ← ih]


  have full_unique {b : Bool} {xs ys : List Bool}
      (hlen : xs.length = ys.length) (fx : run b xs = xs.length)
      (fy : run b ys = ys.length) : xs = ys := by
    induction xs generalizing b ys with
    | nil => simpa using hlen.symm
    | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have ex : b = x := by
          by_contra ne
          simp [run_cons, run_nil, ne] at fx
        have ey : b = y := by
          by_contra ne
          simp [run_cons, run_nil, ne] at fy
        subst x
        subst y
        simp only [run_cons, run_nil, ite_true, List.length_cons] at fx fy
        exact congrArg (List.cons b) (ih hlen (by omega : run (!b) xs = xs.length) (by omega))

  /- The additional directed edges in the low-weight XOR section after deleting loops. -/
  let twistEdge (xs ys : List Bool) : Prop :=
    xs ≠ ys ∧ ∃ tail : List Bool, xs = false :: tail ∧ ys = tail.map (!·) ++ [false]

  /- At a nonloop boundary edge the alternating initial run strictly decreases.
  In particular no additional directed cycle can survive removing loops. -/
  have twist_decreases {xs ys : List Bool} (edge : twistEdge xs ys) :
      run false ys < run false xs := by
    obtain ⟨hne,t,rfl,rfl⟩ := edge
    have len : (t.map (!·) ++ [false]).length = t.length + 1 := by simp
    have neg : run false (t.map (!·)) = run true t := run_neg true t
    have st : run false (false :: t) = 1 + run true t := by simp [run_cons, run_nil]
    by_cases h : run true t < t.length
    · rw [run_append false _ _ (by simpa [neg] using h),neg,st]
      omega
    · have ft := run_le_length true t
      have fv := run_le_length false (t.map (!·) ++ [false])
      rw [len] at fv
      by_contra! opposite
      apply hne
      exact full_unique (b := false) (by simp) (by simp only [st, List.length_cons]; omega)
        (by rw [len]; omega)
  refine ⟨fun w => run false (List.ofFn w), ?_⟩
  intro t hne
  apply twist_decreases
  refine ⟨fun e => hne (List.ofFn_injective e), List.ofFn t, ?_, ?_⟩
  · rw [List.ofFn_succ]
    simp
  · rw [List.ofFn_succ']
    simp [List.concat_eq_append,Function.comp_def]


/-- Construct a sufficiently large independent set before adding the boundary edges. -/
def H1 : Prop := ∀ h : ℕ, 0 < h →
  ∃ S : Finset (Fin (2*h+1) → Bool),
    (∀ w ∈ S, (∑ i, (w i).toNat) ≤ h) ∧ isIndependent S ∧
    indepNum (2*h+1) + 1 ≤ 2*S.card

/-- Can a maximum on the lighter half be chosen to avoid the balanced boundary edges? -/
def H2 : Prop := ∀ h : ℕ, 0 < h →
  ∃ S : Finset (Fin (2*h+1) → Bool), (∀ w ∈ S, (∑ i, (w i).toNat) ≤ h) ∧ isIndependent S ∧
    (∀ t : Fin (2*h) → Bool, (∑ i, (t i).toNat) = h →
      Fin.cons false t ∈ S → Fin.snoc (fun i => !(t i)) false ∈ S →
      (Fin.cons false t : Fin (2*h+1) → Bool) = Fin.snoc (fun i => !(t i)) false) ∧
    ∀ T : Finset (Fin (2*h+1) → Bool),
      (∀ w ∈ T, (∑ i, (w i).toNat) ≤ h) → isIndependent T → T.card ≤ S.card

theorem main : H1 → H2 → OMA.R_oeis_a006946_R2.H2 := by
  intro construction boundary
  apply DeBruijnXorScout.h2_iff_sharp_count.mpr
  intro n hn he
  obtain ⟨h,hh⟩ := he
  have en : n = 2*h := by omega
  rw [en]
  have hp : 0 < h := by omega
  obtain ⟨A,alow,ai,sz⟩ := construction h hp
  obtain ⟨S,low,ind,safe,top⟩ := boundary h hp
  obtain ⟨T,it,card⟩ := (low_cardinality_iff (h := h) (k := S.card)).mp ⟨S,low,ind,safe,rfl⟩
  have bound := OMA.R_oeis_a006946_R2.le_independence it
  have base := top A alow ai
  omega


end OMA.R_oeis_a006946_R2_H2_R2
