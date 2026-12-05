import OMAReductions.R_oeis_a006946_R2

/-! Choosing an independent maximum with the constant word, then lifting it by XOR. -/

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

namespace DeBruijnBitCertificate

private def chosen {n : ℕ} (mask : ℕ) (w : BitVec n) : Bool := mask.testBit w.toNat

private def successor {n : ℕ} (w : BitVec n) (b : Bool) : BitVec n :=
  BitVec.ofNat n (2 * w.toNat + b.toNat)

private def safeShift {n : ℕ} (mask : ℕ) (w : BitVec n) (b : Bool) : Bool :=
  successor w b == w || !chosen mask (successor w b)

private def edgeCheck {n : ℕ} (mask : ℕ) (w : BitVec n) : Bool :=
  !chosen mask w || (safeShift mask w false && safeShift mask w true)

private abbrev Certificate {n : ℕ} (mask : ℕ) (good : BitVec n → Bool) (start width count : ℕ) : Prop :=
  ((List.range' start width).all (fun i => good (BitVec.ofNat n i)) = true) ∧
  ((List.range' start width).countP mask.testBit = count)

theorem join {n mask : ℕ} {good : BitVec n → Bool} {start a b c d : ℕ}
    (left : Certificate mask good start a c) (right : Certificate mask good (start + a) b d) :
    Certificate mask good start (a + b) (c + d) := by
  constructor
  · rw [← List.range'_append_1, List.all_append, left.1, right.1]
    rfl
  · rw [← List.range'_append_1, List.countP_append, left.2, right.2]

theorem good_at {n mask count : ℕ} {good : BitVec n → Bool}
    (h : Certificate mask good 0 (2 ^ n) count) (w : BitVec n) : good w = true := by
  have hmem : w.toNat ∈ List.range' 0 (2 ^ n) := by simp [w.isLt]
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using (List.all_eq_true.mp h.1) w.toNat hmem

private def witness (n mask : ℕ) : Finset (BitVec n) :=
  (((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset).image (BitVec.ofNat n)

theorem mem_witness {n mask : ℕ} {w : BitVec n} :
    w ∈ witness n mask ↔ chosen mask w = true := by
  constructor
  · intro hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hirange, hchoice⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    have hlt : i < 2 ^ n := by simpa using hirange
    simpa [chosen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using hchoice
  · intro hw
    exact Finset.mem_image.mpr
      ⟨w.toNat, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨by simp [w.isLt], hw⟩),
       by simp [BitVec.ofNat_toNat]⟩

theorem witness_card {n mask count : ℕ} {good : BitVec n → Bool}
    (h : Certificate mask good 0 (2 ^ n) count) : (witness n mask).card = count := by
  have inj : Set.InjOn (BitVec.ofNat n)
      (↑(((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have lt {i} (hi : i ∈ ((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset) :
        i < 2 ^ n := by
      simpa using (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt hx), Nat.mod_eq_of_lt (lt hy)] using
      congrArg BitVec.toNat hxy
  rw [witness, Finset.card_image_of_injOn inj,
    List.toFinset_card_of_nodup ((List.nodup_range').filter _)]
  exact List.countP_eq_length_filter.symm.trans h.2

theorem witness_safe {n mask : ℕ} (h : ∀ w : BitVec n, edgeCheck mask w = true)
    (w : BitVec n) (hw : w ∈ witness n mask) (b : Bool) :
    successor w b = w ∨ successor w b ∉ witness n mask := by
  have both : (safeShift mask w false && safeShift mask w true) = true := by
    simpa only [edgeCheck, mem_witness.mp hw, Bool.not_true, Bool.false_or] using h w
  cases b
  · simpa [safeShift, mem_witness] using (Bool.and_eq_true_iff.mp both).1
  · simpa [safeShift, mem_witness] using (Bool.and_eq_true_iff.mp both).2

end DeBruijnBitCertificate

namespace DeBruijnProjectModel

open OMA.S_oeis_a006946 DeBruijnBitCertificate

private def readWord {n : ℕ} (w : BitVec n) (i : Fin n) : Bool := w.getMsbD i

theorem readWord_injective (n : ℕ) : Function.Injective (@readWord n) := by
  intro u v h
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  exact congrFun h ⟨i, hi⟩

private theorem successor_getMsbD {n : ℕ} (w : BitVec n) (b : Bool) (i : ℕ) :
    (successor w b).getMsbD i =
      if i + 1 < n then w.getMsbD (i + 1) else decide (i + 1 = n) && b := by
  have h : successor w b = (w.concat b).setWidth n := by
    apply BitVec.eq_of_toNat_eq
    simp [successor, BitVec.toNat_setWidth, Nat.mul_comm]
  rw [h, BitVec.getMsbD_setWidth]
  have hi : i + (n + 1) - n = i + 1 := by omega
  rw [hi]
  simp [BitVec.getMsbD_concat, show n - (n + 1) = 0 by omega]

private theorem shift_as_successor {n : ℕ} {u v : BitVec n}
    (h : shiftsTo (readWord u) (readWord v)) :
    successor u (v.getMsbD (n - 1)) = v := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [successor_getMsbD]
  by_cases hip : i + 1 < n
  · simpa [hip, readWord] using h i hip
  · have hlast : i + 1 = n := by omega
    have hi' : i = n - 1 := by omega
    rw [if_neg hip, hlast]
    simp [hi']

private def transported {n : ℕ} (S : Finset (BitVec n)) : Finset (Fin n → Bool) :=
  S.map ⟨readWord, readWord_injective n⟩

theorem independent_transported {n : ℕ} {S : Finset (BitVec n)}
    (h : ∀ w ∈ S, ∀ b, successor w b = w ∨ successor w b ∉ S) :
    isIndependent (transported S) := by
  intro a ha b hb hadj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
  have noShift {x y : BitVec n} (hx : x ∈ S) (hy : y ∈ S)
      (hne : readWord x ≠ readWord y) (hs : shiftsTo (readWord x) (readWord y)) : False := by
    have eq := shift_as_successor hs
    rcases h x hx (y.getMsbD (n - 1)) with he | hn
    · exact hne (congrArg readWord (he.symm.trans eq))
    · rw [eq] at hn
      exact hn hy
  rcases hadj.2 with hs | hs
  · exact noShift hu hv hadj.1 hs
  · exact noShift hv hu hadj.1.symm hs

theorem indepNum_lower {n count : ℕ} {S : Finset (BitVec n)}
    (h : ∀ w ∈ S, ∀ b, successor w b = w ∨ successor w b ∉ S)
    (card : S.card = count) : count ≤ indepNum n := by
  have bound := OMA.R_oeis_a006946_R2.le_independence (independent_transported h)
  simpa only [transported, Finset.card_map, card] using bound

end DeBruijnProjectModel

/- SHA-256 of 15-symmetric.json:
9fbfbcd00a0a444b8eba1d370d3f8679cdd9800345c3f1c7be743e645731ed84. -/
namespace DeBruijnLower14

open DeBruijnBitCertificate

private def mask14 : ℕ := 0xb0bf3000f0ffffff00bf000000000000ffff3000feffffffffffbabcffffffff00000000f0ffffff0003000000000000000000003033300f0000000000000000feff7abdfeffffff00ff000000000000ffff3000ffffffffffffbefefefffffffaff3030feffffff30ff303030ff3000ffff3030ffffffffffffbefbffffffff00030000c033300c0003000000000000ffff0000f0ffffffffffbeb0ffffffff00000000f0ffffff00000000000000000000000030030003000300000000000000330000f0bfb0bf0003000000000000b0ff0000f0fff0ffb0ff0000f0ffffff00000000f0bff0ff000000000000000000000000300300300000000000000000b9bf3000fcffffff00ff300030bb3000ffff3810fffffffffafffff8ffffffff00000000f0fffeff00bf00000000000000000000300330bf0000000000000000feffbefeffffffff00ff000000000000ffffbeb0fefffffffffffabafffffffffbffbff8feffffffb0ff3030f0ff3000ffffff30fffffffffffffffcfffffffff9bf3000f8ffffff00ff300030bb3000ffff3890faffffffffffffffffffffff30bb0000faffffff00bf000000fb000030fb0000f0ffbaff00bf000000000000fabf3fb8f9fffbff00bf300000bb0000beff7910fcfffefffffffebaffffffffbfff3df8fabfffffb0bf7130b0bbb000fabfbbbafcfffbffbeffbab9fbffbeff303c3000f0ffffff000f000000000000ffff0000f0fffffff0ff3030f0ffffff00000000f03ffcff0000000000000000003300000000003f0000000000000000ffffbbfeffffffff00ff000000030000ffff3000feffffffffffffbefefffffffeff38fffeffffffb0ff3030b0ff3000ffffbb30fefffffffffffebaffffffff00030000300300030000000000000000ffff0000f0ffffffffffbef0ffffffff00000000300330ff000300000000000000000000003330330000000000000000003000003000003f000300000000000030ff0000f0fff0ff00ff0000f0ffffff000000000000f0ff0000000000000000000000000000000f0000000000000000003c3000f0ffffff003f000000000000ffff0000f0fffffff0ff3030f0ffffff00000000f03f3cff003300000000000000000000000000000000000000000000f0ff3030feffffff0033000000000000ffff3000ffffffffffff0030fefffffff0ff0030feffffff00ff000030330000ffff3000feffffffffffbfbdffffffff00333000f000303f003c000000300000ffff3000f0ffffffffff3030ffffffff30030000c03cfcff000f0000000300000000000000033033000000000000000030000000f00c003f003330000000000030ff3000c0fcf0ff30ff303030ffffff0033300030303033000f000000300000300300003033303c003000003003000030bf3000f0ffffff00bf000000000000ffff3000feffffffffffbabcffffffff00000000f0ffffff00bf00000000000000bb0000b0bbb0bf00bb000000000000feff7abdfeffffff00ff300000030000ffff3000ffffffffffffbefefefffffffaff3030feffffff30ff303030ff3000ffff3030ffffffffffffbefbffffffff00000000303000030000000000000000ffff0000f0ffffffffffbeb0ffffffff00000000f0ffffff00030000000000000000000000003003000300000000000000030000f03f0000000300000000000030ff0000f0fff0ff30ff0000f0ffffff000000003030f0ff000300000000000000000000000330330000000000000000b9bf3000fcffffff00ff300030bb3000ffff3810fffffffffafffff8ffffffff00000000f0fffeff00bf00000000000000000000300300bf0000000000000000feffbefeffffffff00ff300000030000ffffbeb0fefffffffffffabafffffffffbffbff8feffffffb0ff3030f0ff3000ffffff30fffffffffffffffcfffffffff9bf3000f8ffffff00ff300030bb3000ffff3890faffffffffffffffffffffff30bb0000faffffff00bf000000fb000030fb0000f0ffbaff00bf000000000000fabf3fb8f9fffbff00bf300000bb0000beff7910fcfffefffffffebaffffffffbfff3df8fabfffffb0bf7130b0bbb000fabfbbbafcfffbffbeffbab9fbffbeffb0bf3000f0ffffff00bf000000000000ffff3000f0fffffff0ff3030f0ffffff00000000f0bffeff00bf00000000000000bb0000b0bbb0bf00bb000000000000ffffbbfeffffffff00ff300000030000ffff3000feffffffffffffbefefffffffeff38fffeffffffb0ff3030b0ff3000ffffbb30fefffffffffffebaffffffff00bf0000f0bfb0bf0003000000000000ffff3000f0ffffffffffbef0ffffffff00000000f0bffeff00000000000000000000000030bb30bf000300000000000000bf0000f0bfb0bf0003000000000000b0ff0000f0fff0ffb0ff3000f0ffffff00000000f0bff0ff0003000000000000000000003000300c000000000000000030bf3000f0ffffff00bf300030bb3000ffff3000f0fffffff0ff3030f0ffffff00000000f0bffeff00bf0000000000000000000030bb30bf0000000000000000f0ff3030feffffff00bf300000030000ffff3000ffffffffffffb0b0fefffffff0ff3030feffffff30ff303030bf3000ffff3030feffffffffffbfbdffffffffb0bf3000f0bfb0bf00bf300030bb3000ffff3000f0ffffffffffb0b0ffffffff30bb0000f0bffeff00bf00000033000030bb0000b0bbb0bf00bb00000000000030bf3030f0bfb0bf00bf300000330000b0ff3000f0fffaffb0ff3030f0ffffffb0bb3030f0bffaff30bf300030bb300030bb3000b0bfb0bfb0bf303030bbb039

private def valid14 (w : BitVec 14) : Bool := edgeCheck mask14 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_0 : Certificate mask14 valid14 0 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_1 : Certificate mask14 valid14 128 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_2 : Certificate mask14 valid14 256 128 82 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_3 : Certificate mask14 valid14 384 128 47 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_4 : Certificate mask14 valid14 512 128 33 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_5 : Certificate mask14 valid14 640 128 45 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_6 : Certificate mask14 valid14 768 128 100 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_7 : Certificate mask14 valid14 896 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_8 : Certificate mask14 valid14 1024 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_9 : Certificate mask14 valid14 1152 128 72 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_10 : Certificate mask14 valid14 1280 128 103 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_11 : Certificate mask14 valid14 1408 128 58 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_12 : Certificate mask14 valid14 1536 128 17 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_13 : Certificate mask14 valid14 1664 128 33 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_14 : Certificate mask14 valid14 1792 128 90 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_15 : Certificate mask14 valid14 1920 128 58 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_16 : Certificate mask14 valid14 2048 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_17 : Certificate mask14 valid14 2176 128 25 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_18 : Certificate mask14 valid14 2304 128 76 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_19 : Certificate mask14 valid14 2432 128 30 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_20 : Certificate mask14 valid14 2560 128 19 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_21 : Certificate mask14 valid14 2688 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_22 : Certificate mask14 valid14 2816 128 104 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_23 : Certificate mask14 valid14 2944 128 30 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_24 : Certificate mask14 valid14 3072 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_25 : Certificate mask14 valid14 3200 128 85 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_26 : Certificate mask14 valid14 3328 128 110 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_27 : Certificate mask14 valid14 3456 128 73 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_28 : Certificate mask14 valid14 3584 128 31 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_29 : Certificate mask14 valid14 3712 128 33 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_30 : Certificate mask14 valid14 3840 128 90 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_31 : Certificate mask14 valid14 3968 128 47 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_32 : Certificate mask14 valid14 4096 128 106 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_33 : Certificate mask14 valid14 4224 128 82 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_34 : Certificate mask14 valid14 4352 128 109 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_35 : Certificate mask14 valid14 4480 128 67 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_36 : Certificate mask14 valid14 4608 128 41 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_37 : Certificate mask14 valid14 4736 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_38 : Certificate mask14 valid14 4864 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_39 : Certificate mask14 valid14 4992 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_40 : Certificate mask14 valid14 5120 128 120 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_41 : Certificate mask14 valid14 5248 128 87 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_42 : Certificate mask14 valid14 5376 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_43 : Certificate mask14 valid14 5504 128 72 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_44 : Certificate mask14 valid14 5632 128 11 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_45 : Certificate mask14 valid14 5760 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_46 : Certificate mask14 valid14 5888 128 111 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_47 : Certificate mask14 valid14 6016 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_48 : Certificate mask14 valid14 6144 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_49 : Certificate mask14 valid14 6272 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_50 : Certificate mask14 valid14 6400 128 72 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_51 : Certificate mask14 valid14 6528 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_52 : Certificate mask14 valid14 6656 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_53 : Certificate mask14 valid14 6784 128 30 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_54 : Certificate mask14 valid14 6912 128 101 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_55 : Certificate mask14 valid14 7040 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_56 : Certificate mask14 valid14 7168 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_57 : Certificate mask14 valid14 7296 128 75 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_58 : Certificate mask14 valid14 7424 128 110 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_59 : Certificate mask14 valid14 7552 128 69 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_60 : Certificate mask14 valid14 7680 128 31 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_61 : Certificate mask14 valid14 7808 128 35 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_62 : Certificate mask14 valid14 7936 128 107 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_63 : Certificate mask14 valid14 8064 128 46 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_64 : Certificate mask14 valid14 8192 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_65 : Certificate mask14 valid14 8320 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_66 : Certificate mask14 valid14 8448 128 72 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_67 : Certificate mask14 valid14 8576 128 20 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_68 : Certificate mask14 valid14 8704 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_69 : Certificate mask14 valid14 8832 128 30 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_70 : Certificate mask14 valid14 8960 128 98 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_71 : Certificate mask14 valid14 9088 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_72 : Certificate mask14 valid14 9216 128 110 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_73 : Certificate mask14 valid14 9344 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_74 : Certificate mask14 valid14 9472 128 99 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_75 : Certificate mask14 valid14 9600 128 51 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_76 : Certificate mask14 valid14 9728 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_77 : Certificate mask14 valid14 9856 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_78 : Certificate mask14 valid14 9984 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_79 : Certificate mask14 valid14 10112 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_80 : Certificate mask14 valid14 10240 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_81 : Certificate mask14 valid14 10368 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_82 : Certificate mask14 valid14 10496 128 70 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_83 : Certificate mask14 valid14 10624 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_84 : Certificate mask14 valid14 10752 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_85 : Certificate mask14 valid14 10880 128 16 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_86 : Certificate mask14 valid14 11008 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_87 : Certificate mask14 valid14 11136 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_88 : Certificate mask14 valid14 11264 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_89 : Certificate mask14 valid14 11392 128 85 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_90 : Certificate mask14 valid14 11520 128 110 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_91 : Certificate mask14 valid14 11648 128 71 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_92 : Certificate mask14 valid14 11776 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_93 : Certificate mask14 valid14 11904 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_94 : Certificate mask14 valid14 12032 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_95 : Certificate mask14 valid14 12160 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_96 : Certificate mask14 valid14 12288 128 106 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_97 : Certificate mask14 valid14 12416 128 82 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_98 : Certificate mask14 valid14 12544 128 109 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_99 : Certificate mask14 valid14 12672 128 67 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_100 : Certificate mask14 valid14 12800 128 41 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_101 : Certificate mask14 valid14 12928 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_102 : Certificate mask14 valid14 13056 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_103 : Certificate mask14 valid14 13184 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_104 : Certificate mask14 valid14 13312 128 120 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_105 : Certificate mask14 valid14 13440 128 87 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_106 : Certificate mask14 valid14 13568 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_107 : Certificate mask14 valid14 13696 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_108 : Certificate mask14 valid14 13824 128 13 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_109 : Certificate mask14 valid14 13952 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_110 : Certificate mask14 valid14 14080 128 111 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_111 : Certificate mask14 valid14 14208 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_112 : Certificate mask14 valid14 14336 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_113 : Certificate mask14 valid14 14464 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_114 : Certificate mask14 valid14 14592 128 74 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_115 : Certificate mask14 valid14 14720 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_116 : Certificate mask14 valid14 14848 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_117 : Certificate mask14 valid14 14976 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_118 : Certificate mask14 valid14 15104 128 101 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_119 : Certificate mask14 valid14 15232 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_120 : Certificate mask14 valid14 15360 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_121 : Certificate mask14 valid14 15488 128 75 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_122 : Certificate mask14 valid14 15616 128 110 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_123 : Certificate mask14 valid14 15744 128 65 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_124 : Certificate mask14 valid14 15872 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_125 : Certificate mask14 valid14 16000 128 30 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_126 : Certificate mask14 valid14 16128 128 107 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_127 : Certificate mask14 valid14 16256 128 47 := by decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem certificate14 : Certificate mask14 valid14 0 (2 ^ 14) 7645 :=
  (join (join (join (join (join (join (join block14_0 block14_1) (join block14_2 block14_3))
          (join (join block14_4 block14_5) (join block14_6 block14_7)))
        (join (join (join block14_8 block14_9) (join block14_10 block14_11))
          (join (join block14_12 block14_13) (join block14_14 block14_15))))
      (join (join (join (join block14_16 block14_17) (join block14_18 block14_19))
          (join (join block14_20 block14_21) (join block14_22 block14_23)))
        (join (join (join block14_24 block14_25) (join block14_26 block14_27))
          (join (join block14_28 block14_29) (join block14_30 block14_31)))))
    (join (join (join (join (join block14_32 block14_33) (join block14_34 block14_35))
          (join (join block14_36 block14_37) (join block14_38 block14_39)))
        (join (join (join block14_40 block14_41) (join block14_42 block14_43))
          (join (join block14_44 block14_45) (join block14_46 block14_47))))
      (join (join (join (join block14_48 block14_49) (join block14_50 block14_51))
          (join (join block14_52 block14_53) (join block14_54 block14_55)))
        (join (join (join block14_56 block14_57) (join block14_58 block14_59))
          (join (join block14_60 block14_61) (join block14_62 block14_63))))))
  (join (join (join (join (join (join block14_64 block14_65) (join block14_66 block14_67))
          (join (join block14_68 block14_69) (join block14_70 block14_71)))
        (join (join (join block14_72 block14_73) (join block14_74 block14_75))
          (join (join block14_76 block14_77) (join block14_78 block14_79))))
      (join (join (join (join block14_80 block14_81) (join block14_82 block14_83))
          (join (join block14_84 block14_85) (join block14_86 block14_87)))
        (join (join (join block14_88 block14_89) (join block14_90 block14_91))
          (join (join block14_92 block14_93) (join block14_94 block14_95)))))
    (join (join (join (join (join block14_96 block14_97) (join block14_98 block14_99))
          (join (join block14_100 block14_101) (join block14_102 block14_103)))
        (join (join (join block14_104 block14_105) (join block14_106 block14_107))
          (join (join block14_108 block14_109) (join block14_110 block14_111))))
      (join (join (join (join block14_112 block14_113) (join block14_114 block14_115))
          (join (join block14_116 block14_117) (join block14_118 block14_119)))
        (join (join (join block14_120 block14_121) (join block14_122 block14_123))
          (join (join block14_124 block14_125) (join block14_126 block14_127)))))))

private def lowerSet : Finset (BitVec 14) := witness 14 mask14

private theorem lower_card : lowerSet.card = 7645 :=
  witness_card certificate14

private theorem lower_safe (w : BitVec 14) (hw : w ∈ lowerSet) (b : Bool) :
    successor w b = w ∨ successor w b ∉ lowerSet :=
  witness_safe (good_at certificate14) w hw b

theorem indepNum14_lower : 7645 ≤ OMA.S_oeis_a006946.indepNum 14 :=
  DeBruijnProjectModel.indepNum_lower lower_safe lower_card

end DeBruijnLower14

/- SHA-256 of 17-symmetric.json: 4f2a279bec331b29e2bcb8568c8571b3eb894c67ec485de1ae51bb64f2a3bcc1.
This mask is the consecutive-XOR projection of the order-17 SAT witness. -/

namespace DeBruijnOrder16

open DeBruijnBitCertificate

private def mask : ℕ := 0xb0ff0000ffffffff0000000000000000fefffba8fffffffffffffeffffffffff000300000030333f000000000000000000000000000300000000000000000000fbffb000ffffffff30ff300030303000ffffbabaffffffffffffffffffffffffffffb000ffffffffbbffb000bfffffffffffb000ffffffffffffffffffffffff0030000030ffffff0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000303330330000000000000000000000000000000000000000000000000000000030ffffff00000000000000003030000030ffffff30000000000000000000000030ffffff000000000000000000000000000000000000000000000000f0fff0aaffffffff30ff000000000000fffffbbffffffffffaffffffffffffff00ff0000f8ffffff00bf00000000000000ff000000ff000000ff000000000000fffffbf8ffffffff30ff300030303000fffff9fafffffffffffffffffffffffffbfff8fffffffffffffffbf0fbffbefefffffffbfffffffffffffffffffffffff0fff0acffffffff30ff000000000000ffffbefffffffffffffffefffffffffff0ffb0abfaffffff30bf000000000000b0fffcfabbfffbffb6ff7ce2b6ffb4a2baffb8a9ffffffff30ff000000000000fffffbfffffffffffffffeffffffffffbcfff8faffffffffb8bff8b8fcfff8bcffffbcbffffffffffffffeffffffffff00ff000000ff33330000000000000000f0ff0000fffffffff8fffffffaffffff0000000000303000000000000000000000330000000000000000000000000000ffff0000ffffffff003f000000000000ffff3000ffffffffffffffffffffffffbbff0000fffffffffbff0000bffffffeffff0000ffffffffffffffffffffffff000000000030003f0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000003c003300000000000000000000000000000000000000000000000000300000003f0000000000000000000000000000003000ff0030000030030003000000000000003000000000000000000000000000000000000000000000000000ff000000ff330f0000000000000000f0ff0000fffffffff8fffefffaffffff000000003003000000000000000000000000000000030000000000000000000000ff000030ff33300033000000000000f0ff3000fefffffff9fffaffffffffff30ff0000000f0033303000000030000030c30000c00f03f330c3000030cf33f330330000303f333c0000000000000000f0ff0000f8fffffff8fff8fffeffffff0000000000300000000000000000000000000000000300000000000000000000300f0000003f00330000000000000000303f3000003f303f000f0000003f300f00000000300f3000000000000000000000000000000300000000000000000000b0ff0000ffffffff30bf000030303000fcfffffcfffffffffffffbffffffffff00ff0000f0ffffff0000000000000000003f0000000000000033000000000000bffff000ffffffff30ff300030303000fffffabbfffffffffffffeffffffffffffffb000ffffffffbffff000ffffffffffffb000ffffffffffffffffffffffff00000000faffffff0000000000000000f0ffb000fffffffff8fffefffcffffff00000000f0bffbff00000000000000000000000000000000000000000000000030300000f0ffffff000000000000000000300000f0ffffff300000000000000300000000b0ffffff000000000000000000000000000000000000000000000000beffb8a8ffffffff30ff300030303000fefffbebffffffffffffffffffffffff00ff0000f8ffffff00bf00000000000000bf000000bf000000ff000000000000ffffbfaaffffffff30ff300030303000fffff8faffffffffffffffffffffffffbfffbdfdfffffffffffffff0bfffbefffffffffafffffffffffffffffffffffff0ffb0beffffffff30ff300030303000ffffb8ebfffffffffffffefffffffffff0fff8acfeffffff30bf300030330000f0fff0babffffffbb0ff3000b7ff3000baffbab8ffffffffb0ff30abf33bb000ffffffbafffffffffffffdfffffffffffafffcfafffffffffabfbabcbafbb8baffffb9aeffffffffffffffffffffffffb0ff0000ffffffff30ff000030303000ffffbffefdfffffffffffaffffffffff00bf0000b0fffbbf0000000000000000003f0000000300000033000000000000bfffb000ffffffff30ff300030303000fffffebcfffffffffffffefffffffffffbfff000fffffffffbffb000bfffbbbffffff000ffffffffffffffffffffffffb0bf0000bdbfffff30ff000030303000f0ffb000f9fffffffffffefff9ffffff00bf0000b0fffbff0003000000000000003c0000003300000000000000000000b0ff0000f9ffffff30bf000030303000b0ffb000feffffffb0fff0bbb0bff0fff0ff0000b9ffbfff00bf000000100000b0ff0000f9bffeff00ff000000100000f0ff3000fbffffff30bf300030303000fcfff8effffffffffbfffbfffbffffff00ff0000b0bfffff003f000000000000003f0000003f00000003000000000000b9fff8bcf8ffffff30ff300030303000fbfff8a8fefffffffcfffafaffffffffbbffb8a8fdfffffff9fff800b8ffb8faf9fff8b8fafffffffbfffffbfbffffffb0ff3000ffffbfff30bf300030303000f8ffb9fbfefffffff8fff9fffaffffffb0ff3000b0fffbff30bf300030330000b0bf3000b0bff0bbb0bf3000b0bb3000b8ffb8a8f9fffbff30bf300030303000b8fff9a8bdfffffff8bfb9bff8bffffffeffb8a8ffffffffb8ffb800b8bbbca8b8bfb8b8b8bfffffb9ffb8acb8fff8bf30ff0000ffffffff0000000000000000f0ff3000fffffffff0fff0fff0ffffff000f00000000000f000000000000000000000000003000000000000000000000fbff0000ffffffff00ff000000000000ffff3000ffffffffffffffffffffffffbbff3000fffffffffbff3000bfffffffffff3000ffffffffffffffffffffffff3000000000ffffff0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000003330300000000000000000000000000003000000000000000000000000000030ffffff00000000000000003000000000ffffff00000000000000000000000030ffffff000000000000000000000000000000000000000000000000b0fff8a8ffffffff0033000000000000fefff8eefffffffffafffcffffffffff00ff000030ffffff0000000000000000003f000000030000000f000000000000ffffb9b9ffffffff00ff300000300000ffffbbeafffffffffffffeffffffffffbbffb8bbffffffffbffff8f0bbffbffdffffbffbffffffffffffffffffffffffb0ffb0aaffffffff00bf000000000000ffffbdedfffffffffefffafffdfffffff0ffb0a8b9ffffff00ff000000000000f0ffbbfaf9ffbfbff0ffb020b0ff3020b8ffb8a8ffffffff30ff000000000000ffffbabeffffffffffffffffffffffffb8ffb8a8ffffffffb8ffbcb8babbb8fcffffb8a8fffffffffffffeffffffffff30030000303f333f0000000000000000f0ff0000f0fffffff0fff0fff0ffffff0003000000300330000000000000000000000000000000000000000000000000bfff0000ffffffff003f000000000000ffff3000fffffffffffffeffffffffffffff3000ffffffffbbff3000fffffabaffff0000ffffffffffffffffffffffff00000000300033330000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000003f003300000000000000000000000000000000000000000000000030000000300c000c000000000000000000000000000000ff3000000030030000000000000000003300000000000000000000000000000000000000000000000000ff000030ff30030000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000303f033000000000000000000000000000030000000000000000000000ff0000003f330f0003000000000000f0ff3000f0fffffff0fff0f0ffffffff00ff000000ff3033300000000000003030ff0000f0ffffff30c00000f0ffffff303300003033303f000000000000000030ff0000f0ff333000f0f03030ffffff0000000000003033000000000000000000000000000c0000000000000000000000330000000f00330000000000000000003330003033300f30330030303f303300000000303c330300000000000000000000000000000000000000000000000030ff0000ffffffff0000000000000000f0ff0000fffffffff0fff0fff0ffffff0000000030000003000c00000000000000000000003300000000000000000000ffff3000ffffffff30ff000000303000ffff3000fffffffffffffeffffffffffbbff3000ffffffffbbff3000bfffffffffff3000ffffffffffffffffffffffff3000000030ffffff0000000000000000f0ff0000f0fffffff0fff0fff0ffffff000000000003300f0000000000000000000000000003000000000000000000000030000000ffffff00000000000000000030000030ffffff30000000303030000000000000ffffff00000000000000000000000000000000000000000000000030ff3000ffffffff300c300000000000f0ff0000fffffffff0fff0fff0ffffff00ff000030ffffff003c0000000000000000000000030000003c000000000000ffff3000ffffffff30ff000000300000ffff3000fffffffffffffefffffffffffbffb000ffffffffffffb0b0bbffb0f0fffffbf8ffffffffffffffffffffffff30ff0000ffffffff003c000000000000f0ff3000fffffffff0fff0fff0ffffff30ff000030ffffff000300000000000030ff000000ff303030ff300000ff000000ff0000ffffffff303c000030000000ffff3000fffffffffffffcffffffffff30ff0000ffffffff003c300000030000ffff0000fffffffffffffcffffffffff00ff0000f0ffffff0030000000000000f0ff3000f0fffffff0fff0fff0ffffff000f0000003f0300000000000000000000300000003000000030000000000000ffff0000ffffffff30ff300000000000ffff3000ffffffffffffffffffffffffffff3000ffffffffffff3000bfffbebaffff3000ffffffffffffffffffffffff303c0000003f300f003f000000000000f0ff0000f0fffffff0fff0fff0ffffff00300000003f333f0003000000000000000f000000330033000000000000000030300000303f333f000c000000000000003c0000003fffff303f0000303f0033003c0000003f303f00330000000000000030000000000030003000000000000030ff0000f0ffffff0000000030000000f0ff3000f0fffffff0fff0fff0ffffff003f0000303c00300003000000000000003f0000003c0000003300000000000030ff0000f0ffffff30ff000000300000f0ff3000f0fffffff0fff0f0ffffffff30ff3000f0ffffff30ff300000ff303030ff3000f0ffffff30ff3030f0ffffff303f0000303f333f003c000000300000f0ff3000f0fffffff0fff0fff0ffffff303f0000003c333f300c000000000000003f3000303c3000003f30000000000000030000303f333f0000000000000000303f0000303fffff303f3030300f333f303f3000303f303f303f300000000000303c0000303f330f303f0000003f300030ff0000ffffffff0000000000000000fefffba8fffffffffffffeffffffffff003f0000b0bfbbbf0000000000000000003f0000003f0000003f000000000000fbffb000ffffffff30ff300030303000ffffbabaffffffffffffffffffffffffffffb000ffffffffbbffb000bfffffffffffb000ffffffffffffffffffffffff00300000b0ffffff0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000b0bfbbbf00000000000000000000000000000000000000000000000030300000b0ffffff000000000000000000300000b0ffffff300000000000000000000000b0ffffff000000000000000000000000000000000000000000000000f0fff0aaffffffff30ff000000000000fffffbbffffffffffaffffffffffffff00ff0000f8ffffff00bf00000000000000ff000000ff000000ff000000000000fffffbf8ffffffff30ff300030303000fffff9fafffffffffffffffffffffffffbfff8fffffffffffffffbf0fbffbefefffffffbfffffffffffffffffffffffff0fff0acffffffff30ff000000000000ffffbefffffffffffffffefffffffffff0ffb0abfaffffff30bf000000000000b0fffcfabbfffbffb6ff7ce2b6ffb4a2baffb8a9ffffffff30ff000000000000fffffbfffffffffffffffeffffffffffbcfff8faffffffffb8bff8b8fcfff8bcffffbcbffffffffffffffeffffffffff30ff0000003f333f0000000000000000f0ff3000fffffffff8fffffffaffffff00030000003f0303000000000000000000330000000f00000000000000000000ffff0000ffffffff303f000000000000ffff3000ffffffffffffffffffffffffbbff3000fffffffffbff3000bffffffeffff3000ffffffffffffffffffffffff00000000303c303c0000000000000000f0ff0000f0fffffff0fff0fff0ffffff000000003030033300000000000000000000000000030000000000000000000030300000303f3030000000000000000030000000003f00ff303000003000000c000000003000003000000000000000000000000000000000000000000000000030ff000030ff33330000000000000000f0ff3000fffffffff8fffefffaffffff00000000300c030c00000000000000000003000000330000000c00000000000000ff000030ff333f303c000000000000f0ff0000fefffffff9fffaffffffffff00ff000030300033003c00003000300000ff000030fff3ff30ff0000f0fff3ff303f0000303f333f0000000000000000f0ff0000f8fffffff8fff8fffeffffff0000000030333003000000000000000000000000000000000000000000000000303f0000303f333f0000000000000000303f0000300f303f30333030303f000f00000000303f333f000000000000000000000000000300000000000000000000b0ff0000ffffffff30bf000030303000fcfffffcfffffffffffffbffffffffff00ff0000f0ffffff00bf00000000000000bf000000bf000000bf000000000000bffff000ffffffff30ff300030303000fffffabbfffffffffffffeffffffffffffffb000ffffffffbffff000ffffffffffffb000ffffffffffffffffffffffff30000000faffffff0000000000000000f0ffb000fffffffff8fffefffcffffff00000000f0bffbff00000000000000000000000000030000000000000000000000000000f0ffffff000000000000000030300000f0ffffff000000000033303300000000b0ffffff000000000000000000000000000000000000000000000000beffb8a8ffffffff30ff300030303000fefffbebffffffffffffffffffffffff00ff0000f8ffffff00bf00000000000000bf000000bf000000ff000000000000ffffbfaaffffffff30ff300030303000fffff8faffffffffffffffffffffffffbfffbdfdfffffffffffffff0bfffbefffffffffafffffffffffffffffffffffff0ffb0beffffffff30ff300030303000ffffb8ebfffffffffffffefffffffffff0fff8acfeffffff30bf300030330000f0fff0babffffffbb0ff3000b7ff3000baffbab8ffffffffb0ff30abf33bb000ffffffbafffffffffffffdfffffffffffafffcfafffffffffabfbabcbafbb8baffffb9aeffffffffffffffffffffffffb0ff0000ffffffff30ff000030303000ffffbffefdfffffffffffaffffffffff00bf0000b0fffbbf00bf00000000000000bf000000bf000000bf000000000000bfffb000ffffffff30ff300030303000fffffebcfffffffffffffefffffffffffbfff000fffffffffbffb000bfffbbbffffff000ffffffffffffffffffffffffb0bf0000bdbfffff30ff000030303000f0ffb000f9fffffffffffefff9ffffff00bf0000b0fffbff00bf000000000000003f0000003300330000000000000000b0ff0000f9ffffff30bf000030303000b0ffb000feffffffb0fff0bbb0bff0fff0ff0000b9ffbfff00bf000000000000b0ff0000f9bffeff00ff000000000000f0ff3000fbffffff30bf300030303000fcfff8effffffffffbfffbfffbffffff00ff0000b0bfffff00bf00000000000000bf000000bf000000bf000000000000b9fff8bcf8ffffff30ff300030303000fbfff8a8fefffffffcfffafaffffffffbbffb8a8fdfffffff9fff800b8ffb8faf9fff8b8fafffffffbfffffbfbffffffb0ff3000ffffbfff30bf300030303000f8ffb9fbfefffffff8fff9fffaffffffb0ff3000b0fffbff30bf300030330000b0bf3000b0bff0bbb0bf3000b0bb3000b8ffb8a8f9fffbff30bf300030303000b8fff9a8bdfffffff8bfb9bff8bffffffeffb8a8ffffffffb8ffb800b8bbbca8b8bfb8b8b8bfffffb9ffb8acb8fff8bfb0ff0000ffffffff0000000000000000f8ff3000fffffffff8fff8fff8ffffff003f0000b0bfbbbf0000000000000000003f0000003f0000003f000000000000fbff3000ffffffff30ff300030303000ffff3000ffffffffffffffffffffffffbbff3000fffffffffbff3000bfffffffffff3000ffffffffffffffffffffffff00000000b0ffffff0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000b0bfbbbf00000000000000000000000000030000000000000000000030300000b0ffffff000000000000000030300000b0ffffff300000000000000000000000b0ffffff000000000000000000000000000000000000000000000000b0fff8a8ffffffff30bf000000000000fefff8eefffffffffafffcffffffffff00ff0000b8ffffff00bf00000000000000bf000000bf000000bf000000000000ffffb9b9ffffffff30ff300030303000ffffbbeafffffffffffffeffffffffffbbffb8bbffffffffbffff8f0bbffbffdffffbffbffffffffffffffffffffffffb0ffb0aaffffffff30bf000000000000ffffbdedfffffffffefffafffdfffffff0ffb0a8b9ffffff30ff000000000000f0ffbbfaf9ffbfbff0ffb020b0ff3020b8ffb8a8ffffffff30ff000000000000ffffbabeffffffffffffffffffffffffb8ffb8a8ffffffffb8ffbcb8babbb8fcffffb8a8fffffffffffffeffffffffff30ff0000b0ffbbbf0000000000000000f0ff3000f0fffffff0fff0fff0ffffff003f0000b0bfbbbf0000000000000000003f0000003f0000003f000000000000bfff0000ffffffff303f000000000000ffff3000fffffffffffffeffffffffffffff3000ffffffffbbff3000fffffabaffff3000ffffffffffffffffffffffff00000000b0bfbbbf0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000b0bfbbbf0000000000000000000000000003000000000000000000000030000030bfbbbf00000000000000000000000030bf30ff3030000030bf00bf000000000030003f00000000000000000000000000000000000000000000000030ff0000b0ffbbbf0000000000000000f0ff3000f0fffffff0fff0fff0ffffff003f0000b0bfbbbf0000000000000000003f0000003f0000003f00000000000030ff0000b0ffbbbf303f000000000000f0ff3000f0fffffff8fffafaffffffff30ff0000b0ffbbbf303f00003030303030ff0000f0ffffff30ff0000f0ffffff30bf0000b0bfbbbf0000000000000000f0ff3000f0fffffff0fff0fff0ffffff00000000b0bfbbbf000000000000000000000000000f0000000000000000000030bf0000b0bfbbbf000000000000000030bf3000b0bfbaff30bf303030bf30bf00000000b0bfbbbf000000000000000000000000000f0000000000000000000030ff0000ffffffff00bf000000000000f8ff3000fffffffff8fff8fff8ffffff00bf0000b0bfbbbf00bf00000000000000bf000000bf000000bf000000000000ffff3000ffffffff30ff300030303000ffff3000fffffffffffffeffffffffffbbff3000ffffffffbbff3000bfffffffffff3000ffffffffffffffffffffffff00000000b0ffffff0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000b0bfbbbf00000000000000000000000000000000000000000000000000000000b0ffffff000000000000000000000000b0ffffff300000003003303300000000b0ffffff000000000000000000000000000000000000000000000000b0ff3000ffffffff30bf300030303000f8ff3000fffffffff8fff8fff8ffffff00ff0000b8ffffff00bf00000000000000bf000000bf000000bf000000000000ffff3000ffffffff30ff300030303000ffff3000fffffffffffffefffffffffffbffb000ffffffffffffb0b0bbffb0f0fffffbf8ffffffffffffffffffffffffb0ff3000ffffffff30bf300030303000f8ff3000fffffffff8fff8fff8ffffffb0ff3000b8ffffff30bf300000000000b0ff3000b8ffbbbbb0ff3000b0ff3000b0ff3000ffffffff30bf300030303000ffff3000fffffffffffffcffffffffffb0ff3000ffffffffb0bf3000b0bbb0b0ffff3000fffffffffffffcffffffffffb0ff0000f0ffffff00bf000000000000f0ff3000f0fffffff0fff0fff0ffffff00bf0000b0bfbbbf00bf00000000000000bf000000bf000000bf000000000000ffff3000ffffffff30ff300030303000ffff3000ffffffffffffffffffffffffffff3000ffffffffffff3000bfffbebaffff3000ffffffffffffffffffffffff30bf0000b0bfbbbf00bf000000000000f0ff0000f0fffffff0fff0fff0ffffff00bf0000b0bfbbbf00bf000000000000003f000000330033000000000000000030bf0000b0bfbbbf00bf00000000000030bf0000b0bfffff30bf000030bf30bf30bf0000b0bfbbbf00bf00000000000030bf000030bf303300bf00000000000030ff3000f0ffffff30bf300030303000f0ff3000f0fffffff0fff0fff0ffffff00bf0000b0bfbbbf00bf00000000000000bf000000bf000000bf000000000000b0ff3000f0ffffff30ff300030303000f0ff3000f0fffffff8fffafaffffffffb0ff3000f0ffffffb0ff3000b0ffb0b0b0ff3000f0ffffffb0ffb0baf0ffffffb0bf3000b0bfbbbf30bf300030303000f0ff3000f0fffffff0fff0fff0ffffff30bf3000b0bfbbbf30bf30000000000030bf300030bf303330bf30003030300030bf3000b0bfbbbf30bf300030303000b0bf3000b0bfffffb0bfb0bab0bfbbbfb0bf3000b0bfbbbf30bf30003030300030bf3000b0bfbbbfb0bf300030bfb039

private def good (w : BitVec 16) : Bool := edgeCheck mask w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block0 : Certificate mask good 0 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block1 : Certificate mask good 128 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block2 : Certificate mask good 256 128 79 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block3 : Certificate mask good 384 128 51 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block4 : Certificate mask good 512 128 43 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block5 : Certificate mask good 640 128 45 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block6 : Certificate mask good 768 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block7 : Certificate mask good 896 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block8 : Certificate mask good 1024 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block9 : Certificate mask good 1152 128 71 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10 : Certificate mask good 1280 128 99 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block11 : Certificate mask good 1408 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12 : Certificate mask good 1536 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block13 : Certificate mask good 1664 128 37 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14 : Certificate mask good 1792 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block15 : Certificate mask good 1920 128 57 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block16 : Certificate mask good 2048 128 31 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block17 : Certificate mask good 2176 128 39 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block18 : Certificate mask good 2304 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block19 : Certificate mask good 2432 128 39 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block20 : Certificate mask good 2560 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block21 : Certificate mask good 2688 128 37 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block22 : Certificate mask good 2816 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block23 : Certificate mask good 2944 128 39 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block24 : Certificate mask good 3072 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block25 : Certificate mask good 3200 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block26 : Certificate mask good 3328 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block27 : Certificate mask good 3456 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block28 : Certificate mask good 3584 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block29 : Certificate mask good 3712 128 37 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block30 : Certificate mask good 3840 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block31 : Certificate mask good 3968 128 46 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block32 : Certificate mask good 4096 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block33 : Certificate mask good 4224 128 72 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block34 : Certificate mask good 4352 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block35 : Certificate mask good 4480 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block36 : Certificate mask good 4608 128 63 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block37 : Certificate mask good 4736 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block38 : Certificate mask good 4864 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block39 : Certificate mask good 4992 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block40 : Certificate mask good 5120 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block41 : Certificate mask good 5248 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block42 : Certificate mask good 5376 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block43 : Certificate mask good 5504 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block44 : Certificate mask good 5632 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block45 : Certificate mask good 5760 128 43 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block46 : Certificate mask good 5888 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block47 : Certificate mask good 6016 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block48 : Certificate mask good 6144 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block49 : Certificate mask good 6272 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block50 : Certificate mask good 6400 128 39 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block51 : Certificate mask good 6528 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block52 : Certificate mask good 6656 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block53 : Certificate mask good 6784 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block54 : Certificate mask good 6912 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block55 : Certificate mask good 7040 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block56 : Certificate mask good 7168 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block57 : Certificate mask good 7296 128 95 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block58 : Certificate mask good 7424 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block59 : Certificate mask good 7552 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block60 : Certificate mask good 7680 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block61 : Certificate mask good 7808 128 37 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block62 : Certificate mask good 7936 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block63 : Certificate mask good 8064 128 49 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block64 : Certificate mask good 8192 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block65 : Certificate mask good 8320 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block66 : Certificate mask good 8448 128 65 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block67 : Certificate mask good 8576 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block68 : Certificate mask good 8704 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block69 : Certificate mask good 8832 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block70 : Certificate mask good 8960 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block71 : Certificate mask good 9088 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block72 : Certificate mask good 9216 128 76 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block73 : Certificate mask good 9344 128 50 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block74 : Certificate mask good 9472 128 99 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block75 : Certificate mask good 9600 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block76 : Certificate mask good 9728 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block77 : Certificate mask good 9856 128 29 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block78 : Certificate mask good 9984 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block79 : Certificate mask good 10112 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block80 : Certificate mask good 10240 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block81 : Certificate mask good 10368 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block82 : Certificate mask good 10496 128 39 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block83 : Certificate mask good 10624 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block84 : Certificate mask good 10752 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block85 : Certificate mask good 10880 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block86 : Certificate mask good 11008 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block87 : Certificate mask good 11136 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block88 : Certificate mask good 11264 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block89 : Certificate mask good 11392 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block90 : Certificate mask good 11520 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block91 : Certificate mask good 11648 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block92 : Certificate mask good 11776 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block93 : Certificate mask good 11904 128 29 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block94 : Certificate mask good 12032 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block95 : Certificate mask good 12160 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block96 : Certificate mask good 12288 128 118 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block97 : Certificate mask good 12416 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block98 : Certificate mask good 12544 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block99 : Certificate mask good 12672 128 61 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block100 : Certificate mask good 12800 128 82 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block101 : Certificate mask good 12928 128 57 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block102 : Certificate mask good 13056 128 120 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block103 : Certificate mask good 13184 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block104 : Certificate mask good 13312 128 126 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block105 : Certificate mask good 13440 128 108 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block106 : Certificate mask good 13568 128 122 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block107 : Certificate mask good 13696 128 76 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block108 : Certificate mask good 13824 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block109 : Certificate mask good 13952 128 43 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block110 : Certificate mask good 14080 128 118 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block111 : Certificate mask good 14208 128 60 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block112 : Certificate mask good 14336 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block113 : Certificate mask good 14464 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block114 : Certificate mask good 14592 128 33 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block115 : Certificate mask good 14720 128 31 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block116 : Certificate mask good 14848 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block117 : Certificate mask good 14976 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block118 : Certificate mask good 15104 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block119 : Certificate mask good 15232 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block120 : Certificate mask good 15360 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block121 : Certificate mask good 15488 128 96 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block122 : Certificate mask good 15616 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block123 : Certificate mask good 15744 128 67 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block124 : Certificate mask good 15872 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block125 : Certificate mask good 16000 128 29 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block126 : Certificate mask good 16128 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block127 : Certificate mask good 16256 128 43 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block128 : Certificate mask good 16384 128 91 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block129 : Certificate mask good 16512 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block130 : Certificate mask good 16640 128 103 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block131 : Certificate mask good 16768 128 65 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block132 : Certificate mask good 16896 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block133 : Certificate mask good 17024 128 56 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block134 : Certificate mask good 17152 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block135 : Certificate mask good 17280 128 61 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block136 : Certificate mask good 17408 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block137 : Certificate mask good 17536 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block138 : Certificate mask good 17664 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block139 : Certificate mask good 17792 128 70 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block140 : Certificate mask good 17920 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block141 : Certificate mask good 18048 128 41 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block142 : Certificate mask good 18176 128 119 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block143 : Certificate mask good 18304 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block144 : Certificate mask good 18432 128 47 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block145 : Certificate mask good 18560 128 47 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block146 : Certificate mask good 18688 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block147 : Certificate mask good 18816 128 56 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block148 : Certificate mask good 18944 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block149 : Certificate mask good 19072 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block150 : Certificate mask good 19200 128 106 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block151 : Certificate mask good 19328 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block152 : Certificate mask good 19456 128 116 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block153 : Certificate mask good 19584 128 97 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block154 : Certificate mask good 19712 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block155 : Certificate mask good 19840 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block156 : Certificate mask good 19968 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block157 : Certificate mask good 20096 128 39 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block158 : Certificate mask good 20224 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block159 : Certificate mask good 20352 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block160 : Certificate mask good 20480 128 122 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block161 : Certificate mask good 20608 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block162 : Certificate mask good 20736 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block163 : Certificate mask good 20864 128 86 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block164 : Certificate mask good 20992 128 80 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block165 : Certificate mask good 21120 128 69 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block166 : Certificate mask good 21248 128 121 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block167 : Certificate mask good 21376 128 71 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block168 : Certificate mask good 21504 128 126 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block169 : Certificate mask good 21632 128 117 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block170 : Certificate mask good 21760 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block171 : Certificate mask good 21888 128 77 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block172 : Certificate mask good 22016 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block173 : Certificate mask good 22144 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block174 : Certificate mask good 22272 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block175 : Certificate mask good 22400 128 71 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block176 : Certificate mask good 22528 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block177 : Certificate mask good 22656 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block178 : Certificate mask good 22784 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block179 : Certificate mask good 22912 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block180 : Certificate mask good 23040 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block181 : Certificate mask good 23168 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block182 : Certificate mask good 23296 128 105 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block183 : Certificate mask good 23424 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block184 : Certificate mask good 23552 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block185 : Certificate mask good 23680 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block186 : Certificate mask good 23808 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block187 : Certificate mask good 23936 128 69 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block188 : Certificate mask good 24064 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block189 : Certificate mask good 24192 128 43 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block190 : Certificate mask good 24320 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block191 : Certificate mask good 24448 128 58 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block192 : Certificate mask good 24576 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block193 : Certificate mask good 24704 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block194 : Certificate mask good 24832 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block195 : Certificate mask good 24960 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block196 : Certificate mask good 25088 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block197 : Certificate mask good 25216 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block198 : Certificate mask good 25344 128 98 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block199 : Certificate mask good 25472 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block200 : Certificate mask good 25600 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block201 : Certificate mask good 25728 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block202 : Certificate mask good 25856 128 103 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block203 : Certificate mask good 25984 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block204 : Certificate mask good 26112 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block205 : Certificate mask good 26240 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block206 : Certificate mask good 26368 128 104 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block207 : Certificate mask good 26496 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block208 : Certificate mask good 26624 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block209 : Certificate mask good 26752 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block210 : Certificate mask good 26880 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block211 : Certificate mask good 27008 128 16 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block212 : Certificate mask good 27136 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block213 : Certificate mask good 27264 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block214 : Certificate mask good 27392 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block215 : Certificate mask good 27520 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block216 : Certificate mask good 27648 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block217 : Certificate mask good 27776 128 95 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block218 : Certificate mask good 27904 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block219 : Certificate mask good 28032 128 56 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block220 : Certificate mask good 28160 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block221 : Certificate mask good 28288 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block222 : Certificate mask good 28416 128 105 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block223 : Certificate mask good 28544 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block224 : Certificate mask good 28672 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block225 : Certificate mask good 28800 128 100 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block226 : Certificate mask good 28928 128 126 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block227 : Certificate mask good 29056 128 63 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block228 : Certificate mask good 29184 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block229 : Certificate mask good 29312 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block230 : Certificate mask good 29440 128 125 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block231 : Certificate mask good 29568 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block232 : Certificate mask good 29696 128 127 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block233 : Certificate mask good 29824 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block234 : Certificate mask good 29952 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block235 : Certificate mask good 30080 128 78 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block236 : Certificate mask good 30208 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block237 : Certificate mask good 30336 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block238 : Certificate mask good 30464 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block239 : Certificate mask good 30592 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block240 : Certificate mask good 30720 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block241 : Certificate mask good 30848 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block242 : Certificate mask good 30976 128 31 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block243 : Certificate mask good 31104 128 31 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block244 : Certificate mask good 31232 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block245 : Certificate mask good 31360 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block246 : Certificate mask good 31488 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block247 : Certificate mask good 31616 128 29 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block248 : Certificate mask good 31744 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block249 : Certificate mask good 31872 128 99 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block250 : Certificate mask good 32000 128 122 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block251 : Certificate mask good 32128 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block252 : Certificate mask good 32256 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block253 : Certificate mask good 32384 128 29 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block254 : Certificate mask good 32512 128 120 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block255 : Certificate mask good 32640 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block256 : Certificate mask good 32768 128 38 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block257 : Certificate mask good 32896 128 36 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block258 : Certificate mask good 33024 128 60 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block259 : Certificate mask good 33152 128 20 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block260 : Certificate mask good 33280 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block261 : Certificate mask good 33408 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block262 : Certificate mask good 33536 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block263 : Certificate mask good 33664 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block264 : Certificate mask good 33792 128 82 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block265 : Certificate mask good 33920 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block266 : Certificate mask good 34048 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block267 : Certificate mask good 34176 128 50 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block268 : Certificate mask good 34304 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block269 : Certificate mask good 34432 128 16 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block270 : Certificate mask good 34560 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block271 : Certificate mask good 34688 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block272 : Certificate mask good 34816 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block273 : Certificate mask good 34944 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block274 : Certificate mask good 35072 128 46 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block275 : Certificate mask good 35200 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block276 : Certificate mask good 35328 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block277 : Certificate mask good 35456 128 20 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block278 : Certificate mask good 35584 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block279 : Certificate mask good 35712 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block280 : Certificate mask good 35840 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block281 : Certificate mask good 35968 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block282 : Certificate mask good 36096 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block283 : Certificate mask good 36224 128 60 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block284 : Certificate mask good 36352 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block285 : Certificate mask good 36480 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block286 : Certificate mask good 36608 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block287 : Certificate mask good 36736 128 38 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block288 : Certificate mask good 36864 128 110 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block289 : Certificate mask good 36992 128 50 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block290 : Certificate mask good 37120 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block291 : Certificate mask good 37248 128 48 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block292 : Certificate mask good 37376 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block293 : Certificate mask good 37504 128 38 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block294 : Certificate mask good 37632 128 98 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block295 : Certificate mask good 37760 128 46 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block296 : Certificate mask good 37888 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block297 : Certificate mask good 38016 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block298 : Certificate mask good 38144 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block299 : Certificate mask good 38272 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block300 : Certificate mask good 38400 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block301 : Certificate mask good 38528 128 38 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block302 : Certificate mask good 38656 128 96 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block303 : Certificate mask good 38784 128 50 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block304 : Certificate mask good 38912 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block305 : Certificate mask good 39040 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block306 : Certificate mask good 39168 128 36 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block307 : Certificate mask good 39296 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block308 : Certificate mask good 39424 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block309 : Certificate mask good 39552 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block310 : Certificate mask good 39680 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block311 : Certificate mask good 39808 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block312 : Certificate mask good 39936 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block313 : Certificate mask good 40064 128 95 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block314 : Certificate mask good 40192 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block315 : Certificate mask good 40320 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block316 : Certificate mask good 40448 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block317 : Certificate mask good 40576 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block318 : Certificate mask good 40704 128 96 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block319 : Certificate mask good 40832 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block320 : Certificate mask good 40960 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block321 : Certificate mask good 41088 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block322 : Certificate mask good 41216 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block323 : Certificate mask good 41344 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block324 : Certificate mask good 41472 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block325 : Certificate mask good 41600 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block326 : Certificate mask good 41728 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block327 : Certificate mask good 41856 128 20 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block328 : Certificate mask good 41984 128 70 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block329 : Certificate mask good 42112 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block330 : Certificate mask good 42240 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block331 : Certificate mask good 42368 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block332 : Certificate mask good 42496 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block333 : Certificate mask good 42624 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block334 : Certificate mask good 42752 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block335 : Certificate mask good 42880 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block336 : Certificate mask good 43008 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block337 : Certificate mask good 43136 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block338 : Certificate mask good 43264 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block339 : Certificate mask good 43392 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block340 : Certificate mask good 43520 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block341 : Certificate mask good 43648 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block342 : Certificate mask good 43776 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block343 : Certificate mask good 43904 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block344 : Certificate mask good 44032 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block345 : Certificate mask good 44160 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block346 : Certificate mask good 44288 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block347 : Certificate mask good 44416 128 53 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block348 : Certificate mask good 44544 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block349 : Certificate mask good 44672 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block350 : Certificate mask good 44800 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block351 : Certificate mask good 44928 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block352 : Certificate mask good 45056 128 118 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block353 : Certificate mask good 45184 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block354 : Certificate mask good 45312 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block355 : Certificate mask good 45440 128 61 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block356 : Certificate mask good 45568 128 82 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block357 : Certificate mask good 45696 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block358 : Certificate mask good 45824 128 120 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block359 : Certificate mask good 45952 128 57 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block360 : Certificate mask good 46080 128 126 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block361 : Certificate mask good 46208 128 108 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block362 : Certificate mask good 46336 128 122 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block363 : Certificate mask good 46464 128 70 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block364 : Certificate mask good 46592 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block365 : Certificate mask good 46720 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block366 : Certificate mask good 46848 128 118 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block367 : Certificate mask good 46976 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block368 : Certificate mask good 47104 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block369 : Certificate mask good 47232 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block370 : Certificate mask good 47360 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block371 : Certificate mask good 47488 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block372 : Certificate mask good 47616 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block373 : Certificate mask good 47744 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block374 : Certificate mask good 47872 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block375 : Certificate mask good 48000 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block376 : Certificate mask good 48128 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block377 : Certificate mask good 48256 128 96 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block378 : Certificate mask good 48384 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block379 : Certificate mask good 48512 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block380 : Certificate mask good 48640 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block381 : Certificate mask good 48768 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block382 : Certificate mask good 48896 128 98 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block383 : Certificate mask good 49024 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block384 : Certificate mask good 49152 128 91 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block385 : Certificate mask good 49280 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block386 : Certificate mask good 49408 128 103 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block387 : Certificate mask good 49536 128 65 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block388 : Certificate mask good 49664 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block389 : Certificate mask good 49792 128 56 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block390 : Certificate mask good 49920 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block391 : Certificate mask good 50048 128 61 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block392 : Certificate mask good 50176 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block393 : Certificate mask good 50304 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block394 : Certificate mask good 50432 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block395 : Certificate mask good 50560 128 70 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block396 : Certificate mask good 50688 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block397 : Certificate mask good 50816 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block398 : Certificate mask good 50944 128 119 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block399 : Certificate mask good 51072 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block400 : Certificate mask good 51200 128 48 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block401 : Certificate mask good 51328 128 48 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block402 : Certificate mask good 51456 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block403 : Certificate mask good 51584 128 56 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block404 : Certificate mask good 51712 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block405 : Certificate mask good 51840 128 35 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block406 : Certificate mask good 51968 128 106 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block407 : Certificate mask good 52096 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block408 : Certificate mask good 52224 128 116 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block409 : Certificate mask good 52352 128 97 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block410 : Certificate mask good 52480 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block411 : Certificate mask good 52608 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block412 : Certificate mask good 52736 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block413 : Certificate mask good 52864 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block414 : Certificate mask good 52992 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block415 : Certificate mask good 53120 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block416 : Certificate mask good 53248 128 122 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block417 : Certificate mask good 53376 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block418 : Certificate mask good 53504 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block419 : Certificate mask good 53632 128 86 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block420 : Certificate mask good 53760 128 80 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block421 : Certificate mask good 53888 128 69 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block422 : Certificate mask good 54016 128 121 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block423 : Certificate mask good 54144 128 71 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block424 : Certificate mask good 54272 128 126 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block425 : Certificate mask good 54400 128 117 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block426 : Certificate mask good 54528 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block427 : Certificate mask good 54656 128 77 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block428 : Certificate mask good 54784 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block429 : Certificate mask good 54912 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block430 : Certificate mask good 55040 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block431 : Certificate mask good 55168 128 71 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block432 : Certificate mask good 55296 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block433 : Certificate mask good 55424 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block434 : Certificate mask good 55552 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block435 : Certificate mask good 55680 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block436 : Certificate mask good 55808 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block437 : Certificate mask good 55936 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block438 : Certificate mask good 56064 128 105 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block439 : Certificate mask good 56192 128 30 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block440 : Certificate mask good 56320 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block441 : Certificate mask good 56448 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block442 : Certificate mask good 56576 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block443 : Certificate mask good 56704 128 69 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block444 : Certificate mask good 56832 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block445 : Certificate mask good 56960 128 36 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block446 : Certificate mask good 57088 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block447 : Certificate mask good 57216 128 58 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block448 : Certificate mask good 57344 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block449 : Certificate mask good 57472 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block450 : Certificate mask good 57600 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block451 : Certificate mask good 57728 128 16 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block452 : Certificate mask good 57856 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block453 : Certificate mask good 57984 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block454 : Certificate mask good 58112 128 98 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block455 : Certificate mask good 58240 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block456 : Certificate mask good 58368 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block457 : Certificate mask good 58496 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block458 : Certificate mask good 58624 128 105 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block459 : Certificate mask good 58752 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block460 : Certificate mask good 58880 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block461 : Certificate mask good 59008 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block462 : Certificate mask good 59136 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block463 : Certificate mask good 59264 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block464 : Certificate mask good 59392 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block465 : Certificate mask good 59520 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block466 : Certificate mask good 59648 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block467 : Certificate mask good 59776 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block468 : Certificate mask good 59904 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block469 : Certificate mask good 60032 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block470 : Certificate mask good 60160 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block471 : Certificate mask good 60288 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block472 : Certificate mask good 60416 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block473 : Certificate mask good 60544 128 91 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block474 : Certificate mask good 60672 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block475 : Certificate mask good 60800 128 54 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block476 : Certificate mask good 60928 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block477 : Certificate mask good 61056 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block478 : Certificate mask good 61184 128 103 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block479 : Certificate mask good 61312 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block480 : Certificate mask good 61440 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block481 : Certificate mask good 61568 128 100 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block482 : Certificate mask good 61696 128 126 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block483 : Certificate mask good 61824 128 63 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block484 : Certificate mask good 61952 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block485 : Certificate mask good 62080 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block486 : Certificate mask good 62208 128 125 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block487 : Certificate mask good 62336 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block488 : Certificate mask good 62464 128 127 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block489 : Certificate mask good 62592 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block490 : Certificate mask good 62720 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block491 : Certificate mask good 62848 128 78 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block492 : Certificate mask good 62976 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block493 : Certificate mask good 63104 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block494 : Certificate mask good 63232 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block495 : Certificate mask good 63360 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block496 : Certificate mask good 63488 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block497 : Certificate mask good 63616 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block498 : Certificate mask good 63744 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block499 : Certificate mask good 63872 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block500 : Certificate mask good 64000 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block501 : Certificate mask good 64128 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block502 : Certificate mask good 64256 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block503 : Certificate mask good 64384 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block504 : Certificate mask good 64512 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block505 : Certificate mask good 64640 128 99 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block506 : Certificate mask good 64768 128 122 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block507 : Certificate mask good 64896 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block508 : Certificate mask good 65024 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block509 : Certificate mask good 65152 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block510 : Certificate mask good 65280 128 120 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block511 : Certificate mask good 65408 128 43 := by decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem certificate : Certificate mask good 0 (2 ^ 16) 30841 :=
  (join (join (join (join (join (join (join (join (join block0 block1) (join block2 block3))
              (join (join block4 block5) (join block6 block7)))
            (join (join (join block8 block9) (join block10 block11))
              (join (join block12 block13) (join block14 block15))))
          (join (join (join (join block16 block17) (join block18 block19))
              (join (join block20 block21) (join block22 block23)))
            (join (join (join block24 block25) (join block26 block27))
              (join (join block28 block29) (join block30 block31)))))
        (join (join (join (join (join block32 block33) (join block34 block35))
              (join (join block36 block37) (join block38 block39)))
            (join (join (join block40 block41) (join block42 block43))
              (join (join block44 block45) (join block46 block47))))
          (join (join (join (join block48 block49) (join block50 block51))
              (join (join block52 block53) (join block54 block55)))
            (join (join (join block56 block57) (join block58 block59))
              (join (join block60 block61) (join block62 block63))))))
      (join (join (join (join (join (join block64 block65) (join block66 block67))
              (join (join block68 block69) (join block70 block71)))
            (join (join (join block72 block73) (join block74 block75))
              (join (join block76 block77) (join block78 block79))))
          (join (join (join (join block80 block81) (join block82 block83))
              (join (join block84 block85) (join block86 block87)))
            (join (join (join block88 block89) (join block90 block91))
              (join (join block92 block93) (join block94 block95)))))
        (join (join (join (join (join block96 block97) (join block98 block99))
              (join (join block100 block101) (join block102 block103)))
            (join (join (join block104 block105) (join block106 block107))
              (join (join block108 block109) (join block110 block111))))
          (join (join (join (join block112 block113) (join block114 block115))
              (join (join block116 block117) (join block118 block119)))
            (join (join (join block120 block121) (join block122 block123))
              (join (join block124 block125) (join block126 block127)))))))
    (join (join (join (join (join (join (join block128 block129) (join block130 block131))
              (join (join block132 block133) (join block134 block135)))
            (join (join (join block136 block137) (join block138 block139))
              (join (join block140 block141) (join block142 block143))))
          (join (join (join (join block144 block145) (join block146 block147))
              (join (join block148 block149) (join block150 block151)))
            (join (join (join block152 block153) (join block154 block155))
              (join (join block156 block157) (join block158 block159)))))
        (join (join (join (join (join block160 block161) (join block162 block163))
              (join (join block164 block165) (join block166 block167)))
            (join (join (join block168 block169) (join block170 block171))
              (join (join block172 block173) (join block174 block175))))
          (join (join (join (join block176 block177) (join block178 block179))
              (join (join block180 block181) (join block182 block183)))
            (join (join (join block184 block185) (join block186 block187))
              (join (join block188 block189) (join block190 block191))))))
      (join (join (join (join (join (join block192 block193) (join block194 block195))
              (join (join block196 block197) (join block198 block199)))
            (join (join (join block200 block201) (join block202 block203))
              (join (join block204 block205) (join block206 block207))))
          (join (join (join (join block208 block209) (join block210 block211))
              (join (join block212 block213) (join block214 block215)))
            (join (join (join block216 block217) (join block218 block219))
              (join (join block220 block221) (join block222 block223)))))
        (join (join (join (join (join block224 block225) (join block226 block227))
              (join (join block228 block229) (join block230 block231)))
            (join (join (join block232 block233) (join block234 block235))
              (join (join block236 block237) (join block238 block239))))
          (join (join (join (join block240 block241) (join block242 block243))
              (join (join block244 block245) (join block246 block247)))
            (join (join (join block248 block249) (join block250 block251))
              (join (join block252 block253) (join block254 block255))))))))
  (join (join (join (join (join (join (join (join block256 block257) (join block258 block259))
              (join (join block260 block261) (join block262 block263)))
            (join (join (join block264 block265) (join block266 block267))
              (join (join block268 block269) (join block270 block271))))
          (join (join (join (join block272 block273) (join block274 block275))
              (join (join block276 block277) (join block278 block279)))
            (join (join (join block280 block281) (join block282 block283))
              (join (join block284 block285) (join block286 block287)))))
        (join (join (join (join (join block288 block289) (join block290 block291))
              (join (join block292 block293) (join block294 block295)))
            (join (join (join block296 block297) (join block298 block299))
              (join (join block300 block301) (join block302 block303))))
          (join (join (join (join block304 block305) (join block306 block307))
              (join (join block308 block309) (join block310 block311)))
            (join (join (join block312 block313) (join block314 block315))
              (join (join block316 block317) (join block318 block319))))))
      (join (join (join (join (join (join block320 block321) (join block322 block323))
              (join (join block324 block325) (join block326 block327)))
            (join (join (join block328 block329) (join block330 block331))
              (join (join block332 block333) (join block334 block335))))
          (join (join (join (join block336 block337) (join block338 block339))
              (join (join block340 block341) (join block342 block343)))
            (join (join (join block344 block345) (join block346 block347))
              (join (join block348 block349) (join block350 block351)))))
        (join (join (join (join (join block352 block353) (join block354 block355))
              (join (join block356 block357) (join block358 block359)))
            (join (join (join block360 block361) (join block362 block363))
              (join (join block364 block365) (join block366 block367))))
          (join (join (join (join block368 block369) (join block370 block371))
              (join (join block372 block373) (join block374 block375)))
            (join (join (join block376 block377) (join block378 block379))
              (join (join block380 block381) (join block382 block383)))))))
    (join (join (join (join (join (join (join block384 block385) (join block386 block387))
              (join (join block388 block389) (join block390 block391)))
            (join (join (join block392 block393) (join block394 block395))
              (join (join block396 block397) (join block398 block399))))
          (join (join (join (join block400 block401) (join block402 block403))
              (join (join block404 block405) (join block406 block407)))
            (join (join (join block408 block409) (join block410 block411))
              (join (join block412 block413) (join block414 block415)))))
        (join (join (join (join (join block416 block417) (join block418 block419))
              (join (join block420 block421) (join block422 block423)))
            (join (join (join block424 block425) (join block426 block427))
              (join (join block428 block429) (join block430 block431))))
          (join (join (join (join block432 block433) (join block434 block435))
              (join (join block436 block437) (join block438 block439)))
            (join (join (join block440 block441) (join block442 block443))
              (join (join block444 block445) (join block446 block447))))))
      (join (join (join (join (join (join block448 block449) (join block450 block451))
              (join (join block452 block453) (join block454 block455)))
            (join (join (join block456 block457) (join block458 block459))
              (join (join block460 block461) (join block462 block463))))
          (join (join (join (join block464 block465) (join block466 block467))
              (join (join block468 block469) (join block470 block471)))
            (join (join (join block472 block473) (join block474 block475))
              (join (join block476 block477) (join block478 block479)))))
        (join (join (join (join (join block480 block481) (join block482 block483))
              (join (join block484 block485) (join block486 block487)))
            (join (join (join block488 block489) (join block490 block491))
              (join (join block492 block493) (join block494 block495))))
          (join (join (join (join block496 block497) (join block498 block499))
              (join (join block500 block501) (join block502 block503)))
            (join (join (join block504 block505) (join block506 block507))
              (join (join block508 block509) (join block510 block511)))))))))

private def wordSet : Finset (BitVec 16) := witness 16 mask

private theorem wordSet_card : wordSet.card = 30841 := witness_card certificate

private theorem wordSet_safe (w : BitVec 16) (hw : w ∈ wordSet) (b : Bool) :
    successor w b = w ∨ successor w b ∉ wordSet := witness_safe (good_at certificate) w hw b

theorem indepNum16_lower : 30841 ≤ OMA.S_oeis_a006946.indepNum 16 :=
  DeBruijnProjectModel.indepNum_lower wordSet_safe wordSet_card

end DeBruijnOrder16

namespace DeBruijnSmallLower

open DeBruijnBitCertificate

/- 3-symmetric.json SHA-256: 5c2c5c34ca694578fed8c0068cd8e0e9c2b4e8708daf4817b58d74c938bc9376. -/
private def mask2 : ℕ := 0x9
private def good2 (w : BitVec 2) : Bool := edgeCheck mask2 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block2_0 : Certificate mask2 good2 0 4 2 := by decide

private theorem certificate2 : Certificate mask2 good2 0 (2 ^ 2) 2 :=
  block2_0

theorem indepNum2_lower : 2 ≤ OMA.S_oeis_a006946.indepNum 2 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate2))
    (witness_card certificate2)

/- 5-symmetric.json SHA-256: e95858caf52341658b5f035ea657e2b88e1081e93f0504808ec77cac7d117d2d. -/
private def mask4 : ℕ := 0x9c0d
private def good4 (w : BitVec 4) : Bool := edgeCheck mask4 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block4_0 : Certificate mask4 good4 0 16 7 := by decide

private theorem certificate4 : Certificate mask4 good4 0 (2 ^ 4) 7 :=
  block4_0

theorem indepNum4_lower : 7 ≤ OMA.S_oeis_a006946.indepNum 4 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate4))
    (witness_card certificate4)

/- 7-symmetric.json SHA-256: ac6127963220b2505d49b5ebe6c4b14d9fa136b85d9d46c056c5bd749cebc494. -/
private def mask6 : ℕ := 0x9c0dff0c0000ff0d
private def good6 (w : BitVec 6) : Bool := edgeCheck mask6 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block6_0 : Certificate mask6 good6 0 64 28 := by decide

private theorem certificate6 : Certificate mask6 good6 0 (2 ^ 6) 28 :=
  block6_0

theorem indepNum6_lower : 28 ≤ OMA.S_oeis_a006946.indepNum 6 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate6))
    (witness_card certificate6)

/- 9-symmetric.json SHA-256: 6cedc3b78bac7929bff0673ad93276b29fdc5e81a01d9bc57c589ec4ed189fdf. -/
private def mask8 : ℕ := 0x9c0dfd0c000cfd0dfdfdff0d000cff0c000c000c0000fd0cfdfdff0d0000ff0d
private def good8 (w : BitVec 8) : Bool := edgeCheck mask8 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block8_0 : Certificate mask8 good8 0 128 49 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block8_1 : Certificate mask8 good8 128 128 65 := by decide

private theorem certificate8 : Certificate mask8 good8 0 (2 ^ 8) 114 :=
  (join block8_0 block8_1)

theorem indepNum8_lower : 114 ≤ OMA.S_oeis_a006946.indepNum 8 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate8))
    (witness_card certificate8)

/- 11-symmetric.json SHA-256: 0f278a8fe80eb823a79f434d0ab5a9f1826a8b1f0218d53dcfedd5a02dcf63aa. -/
private def mask10 : ℕ := 0xb0ff0000fdfffbff000c000000300000f0ff3000fffffbfff0bff0f0b8bfbbbb00ff0000f0fffaff000000000030000000ff300000ff00ff303f30003030303030ff0000fdfffbff00bf000000330000f0ff3000fffffbfff0bff0f0b8bfbbbbb0ff0000f0fffaff30bf00003033000030ff3000b0ffbaffb0bf300030bfb039
private def good10 (w : BitVec 10) : Bool := edgeCheck mask10 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_0 : Certificate mask10 good10 0 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_1 : Certificate mask10 good10 128 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_2 : Certificate mask10 good10 256 128 87 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_3 : Certificate mask10 good10 384 128 51 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_4 : Certificate mask10 good10 512 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_5 : Certificate mask10 good10 640 128 36 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_6 : Certificate mask10 good10 768 128 87 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_7 : Certificate mask10 good10 896 128 45 := by decide

private theorem certificate10 : Certificate mask10 good10 0 (2 ^ 10) 466 :=
  (join (join (join block10_0 block10_1) (join block10_2 block10_3))
  (join (join block10_4 block10_5) (join block10_6 block10_7)))

theorem indepNum10_lower : 466 ≤ OMA.S_oeis_a006946.indepNum 10 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate10))
    (witness_card certificate10)

/- 13-symmetric.json SHA-256: 0b23ef2c9cc31db457cafc2cdc07ab32cb1a5d51d93c6346d319bfea1beb0003. -/
private def mask12 : ℕ := 0xb0ff0000fffffaff0000000000330000f2fffab6ffffbeffb0fff0f0ffffffff00f30000003330c3000000003003000030ff000000ff00ff0000000000000000b6ff0000ffffbbff30bf000030bb0030f6fff0fefffffeffb0ffb4f0fefffffff0ff0000befffeff30bf000030bb0000f0fff2f0fffffeffffffb0b0bffffeff30c30000ffffbfff0000000030300000f0ff3000fbffbefff0ff3030befff0ff00c3000000ff0003000000000003000030ff000030cf00ff000300000000000000ff0000ffffbaff3003000000030000f0ff3000ffffbeffb0ff3030bffffeff00ff000000f300ff00000000000300000000000030ff30ff300000000003000030ff0000fffffaff0000000030000000f2fffab6ffffbeffb0fff0f0ffffffff00ff0000b0ffb0fb003000003003000000ff0000b0ffb0ff3003000000330000b6ff0000ffffbbff30bf000030bb0030f6fff0fefffffeffb0ffb4f0fefffffff0ff0000befffeff30bf000030bb0000f0fff2f0fffffeffffffb0b0bffffeffb0ff0000ffffbfff0000000030330000f0ff3030fbffbefff0ff3030befffaff00ff0000b0ffb0fb000000003003000030ff0000b0ffb0ff300000000003000030ff0000ffffbaff30bb000030bb0000f0ff3030ffffbeffb0ff3030bffffeffb0ff0000b0ffb0ff30bb000030bb000030ff3030b0ffb0ffb0bb303030bbb039
private def good12 (w : BitVec 12) : Bool := edgeCheck mask12 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_0 : Certificate mask12 good12 0 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_1 : Certificate mask12 good12 128 128 49 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_2 : Certificate mask12 good12 256 128 91 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_3 : Certificate mask12 good12 384 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_4 : Certificate mask12 good12 512 128 36 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_5 : Certificate mask12 good12 640 128 33 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_6 : Certificate mask12 good12 768 128 89 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_7 : Certificate mask12 good12 896 128 48 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_8 : Certificate mask12 good12 1024 128 104 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_9 : Certificate mask12 good12 1152 128 58 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_10 : Certificate mask12 good12 1280 128 106 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_11 : Certificate mask12 good12 1408 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_12 : Certificate mask12 good12 1536 128 38 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_13 : Certificate mask12 good12 1664 128 35 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_14 : Certificate mask12 good12 1792 128 105 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_15 : Certificate mask12 good12 1920 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_16 : Certificate mask12 good12 2048 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_17 : Certificate mask12 good12 2176 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_18 : Certificate mask12 good12 2304 128 89 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_19 : Certificate mask12 good12 2432 128 43 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_20 : Certificate mask12 good12 2560 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_21 : Certificate mask12 good12 2688 128 16 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_22 : Certificate mask12 good12 2816 128 85 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_23 : Certificate mask12 good12 2944 128 41 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_24 : Certificate mask12 good12 3072 128 104 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_25 : Certificate mask12 good12 3200 128 58 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_26 : Certificate mask12 good12 3328 128 106 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_27 : Certificate mask12 good12 3456 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_28 : Certificate mask12 good12 3584 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_29 : Certificate mask12 good12 3712 128 20 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_30 : Certificate mask12 good12 3840 128 105 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_31 : Certificate mask12 good12 3968 128 45 := by decide

private theorem certificate12 : Certificate mask12 good12 0 (2 ^ 12) 1891 :=
  (join (join (join (join (join block12_0 block12_1) (join block12_2 block12_3))
      (join (join block12_4 block12_5) (join block12_6 block12_7)))
    (join (join (join block12_8 block12_9) (join block12_10 block12_11))
      (join (join block12_12 block12_13) (join block12_14 block12_15))))
  (join (join (join (join block12_16 block12_17) (join block12_18 block12_19))
      (join (join block12_20 block12_21) (join block12_22 block12_23)))
    (join (join (join block12_24 block12_25) (join block12_26 block12_27))
      (join (join block12_28 block12_29) (join block12_30 block12_31)))))

theorem indepNum12_lower : 1891 ≤ OMA.S_oeis_a006946.indepNum 12 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate12))
    (witness_card certificate12)

end DeBruijnSmallLower

namespace OMA.R_oeis_a006946_R2_H2_R1

open OMA.S_oeis_a006946

/-- Odd-order upper bounds to match the checked even-order independent sets. -/
def H1 : Prop :=
  indepNum 3 ≤ 3 ∧ indepNum 5 ≤ 13 ∧ indepNum 7 ≤ 55 ∧ indepNum 9 ≤ 227 ∧
    indepNum 11 ≤ 931 ∧ indepNum 13 ≤ 3781 ∧ indepNum 15 ≤ 15289 ∧ indepNum 17 ≤ 61681

/-- Sharp numerical cover inequality for even orders eighteen and above. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 < n → Even n → indepNum (n + 1) + 1 ≤ 2 * indepNum n

theorem main : H1 → H2 → OMA.R_oeis_a006946_R2.H2 := by
  intro finite tail
  apply DeBruijnXorScout.h2_iff_sharp_count.mpr
  intro n hn even
  by_cases high : 16 < n
  · exact tail n high even
  have cases : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ n = 14 ∨ n = 16 := by
    obtain ⟨d, hd⟩ := even
    omega
  obtain ⟨u3, u5, u7, u9, u11, u13, u15, u17⟩ := finite
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change indepNum 3 + 1 ≤ 2 * indepNum 2
    have := DeBruijnSmallLower.indepNum2_lower
    omega
  · change indepNum 5 + 1 ≤ 2 * indepNum 4
    have := DeBruijnSmallLower.indepNum4_lower
    omega
  · change indepNum 7 + 1 ≤ 2 * indepNum 6
    have := DeBruijnSmallLower.indepNum6_lower
    omega
  · change indepNum 9 + 1 ≤ 2 * indepNum 8
    have := DeBruijnSmallLower.indepNum8_lower
    omega
  · change indepNum 11 + 1 ≤ 2 * indepNum 10
    have := DeBruijnSmallLower.indepNum10_lower
    omega
  · change indepNum 13 + 1 ≤ 2 * indepNum 12
    have := DeBruijnSmallLower.indepNum12_lower
    omega
  · change indepNum 15 + 1 ≤ 2 * indepNum 14
    have := DeBruijnLower14.indepNum14_lower
    omega
  · change indepNum 17 + 1 ≤ 2 * indepNum 16
    have := DeBruijnOrder16.indepNum16_lower
    omega

end OMA.R_oeis_a006946_R2_H2_R1
