import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-!
Among the crossing colorings obtained by automorphisms of the two fixed graphs,
choose the lexicographically largest one in row order. Its first three edges
remain red. The remaining cases are column 3 blue, or column 3 red with either
color at column 5. Each hypothesis refutes the clique-avoidance constraints
together with the corresponding fixed colors and lexicographic constraints.

The clique and symmetry encoding is adapted from the merged reduction
`RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1`.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1

private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
private def symEdge (mask i j : Nat) : Bool :=
  if i < j then edgeBit mask i j else edgeBit mask j i
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private def HasClique (n mask : Nat) (rows : Fin n → Fin 16 → Bool) : Prop :=
  ∃ (c : Bool) (s : Finset (Fin n)) (t : Finset (Fin 16)),
    s.card + t.card = (if c then 4 else 5) ∧
    (∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c) ∧
    (∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c) ∧
    ∀ i ∈ s, ∀ j ∈ t, rows i j = c
private def cliquesAux (mask : Nat) (c : Bool) : Nat → Nat → Nat → List Nat → List (List Nat)
  | 0, _, _, acc => [acc.reverse]
  | _ + 1, 0, _, _ => []
  | k + 1, rem + 1, start, acc =>
    let withStart :=
      if acc.all (fun prev => edgeBit mask prev start == c) then
        cliquesAux mask c k rem (start + 1) (start :: acc)
      else []
    withStart ++ cliquesAux mask c (k + 1) rem (start + 1) acc
private lemma cliquesAux_spec (mask : Nat) (c : Bool) :
    ∀ (rem k start : Nat) (acc : List Nat),
      (∀ x ∈ acc, x < start) →
      acc.Pairwise (· > ·) →
      (∀ a ∈ acc, ∀ b ∈ acc, a < b → edgeBit mask a b = c) →
      ∀ L ∈ cliquesAux mask c k rem start acc,
        L.length = acc.length + k ∧
        L.Pairwise (· < ·) ∧
        (∀ x ∈ L, x < start + rem) ∧
        (∀ a ∈ L, ∀ b ∈ L, a < b → edgeBit mask a b = c)
  | rem, 0, start, acc, hlt, hpw, hedge, L, hL => by
    simp only [cliquesAux, List.mem_singleton] at hL
    subst hL
    refine ⟨by simp, ?_, ?_, ?_⟩
    · exact List.pairwise_reverse.mpr (hpw.imp (fun h => h))
    · intro x hx
      rw [List.mem_reverse] at hx
      exact Nat.lt_of_lt_of_le (hlt x hx) (Nat.le_add_right _ _)
    · intro a ha b hb hab
      rw [List.mem_reverse] at ha hb
      exact hedge a ha b hb hab
  | 0, k + 1, start, acc, _, _, _, L, hL => by
    simp [cliquesAux] at hL
  | rem + 1, k + 1, start, acc, hlt, hpw, hedge, L, hL => by
    unfold cliquesAux at hL
    rw [List.mem_append] at hL
    rcases hL with hL1 | hL2
    · split at hL1
      · rename_i hall
        have hall' : ∀ prev ∈ acc, edgeBit mask prev start = c := by
          intro prev hp
          exact beq_iff_eq.mp (List.all_eq_true.mp hall prev hp)
        have hlt' : ∀ x ∈ start :: acc, x < start + 1 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact Nat.lt_trans (hlt x hx') (Nat.lt_succ_self _)
        have hpw' : (start :: acc).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hpw⟩
        have hedge' : ∀ a ∈ start :: acc, ∀ b ∈ start :: acc, a < b → edgeBit mask a b = c := by
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · omega
          · have := hlt b hb'; omega
          · exact hall' a ha'
          · exact hedge a ha' b hb' hab
        have hres := cliquesAux_spec mask c rem k (start + 1) (start :: acc) hlt' hpw' hedge' L hL1
        refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres.1,
                hres.2.1, ?_, hres.2.2.2⟩
        intro x hx
        have := hres.2.2.1 x hx
        omega
      · cases hL1
    · have hlt' : ∀ x ∈ acc, x < start + 1 := fun x hx => Nat.lt_trans (hlt x hx) (Nat.lt_succ_self _)
      have hres := cliquesAux_spec mask c rem (k + 1) (start + 1) acc hlt' hpw hedge L hL2
      refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2⟩
      intro x hx
      have := hres.2.2.1 x hx
      omega
private def rowBits (i : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => Nat.lor (bit (i * 16 + j)) (rowBits i js)
private def crossBits : List Nat → List Nat → Nat
  | [], _ => 0
  | i :: is, T => Nat.lor (rowBits i T) (crossBits is T)
private lemma testBit_rowBits (i : Nat) (T : List Nat) (w : Nat) :
    (rowBits i T).testBit w = true ↔ ∃ j ∈ T, i * 16 + j = w := by
  induction T with
  | nil => simp [rowBits]
  | cons j js ih =>
    simp [rowBits, Nat.testBit_or, testBit_bit, ih]
private lemma testBit_crossBits (S T : List Nat) (w : Nat) :
    (crossBits S T).testBit w = true ↔ ∃ i ∈ S, ∃ j ∈ T, i * 16 + j = w := by
  induction S with
  | nil => simp [crossBits]
  | cons i is ih =>
    simp [crossBits, Nat.testBit_or, testBit_rowBits, ih]
private def ramseyColorClauses (n mask : Nat) (c : Bool) (sizes : List (Nat × Nat)) : List (Nat × Nat) :=
  sizes.flatMap fun (sl, tl) =>
    let ss := cliquesAux mask c sl n 0 []
    let ts := cliquesAux g16Mask c tl 16 0 []
    ss.flatMap fun S =>
      ts.map fun T =>
        let bits := crossBits S T
        if c then (0, bits) else (bits, 0)
private def ramseyClauses (n mask : Nat) : List (Nat × Nat) :=
  ramseyColorClauses n mask true [(1, 3), (2, 2), (3, 1)] ++
  ramseyColorClauses n mask false [(1, 4), (2, 3), (3, 2), (4, 1)]
private lemma list_to_finset_fin {n : Nat} {L : List Nat}
    (hpw : L.Pairwise (· < ·)) (hlt : ∀ x ∈ L, x < n) :
    ∃ s : Finset (Fin n), s.card = L.length ∧ ∀ x : Fin n, x ∈ s ↔ x.val ∈ L := by
  let Lf : List (Fin n) := L.pmap (fun x hx => ⟨x, hx⟩) hlt
  have hnodupL : L.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hnodupF : Lf.Nodup := by
    refine List.Nodup.pmap (fun a _ b _ h => congrArg Fin.val h) hnodupL
  refine ⟨Lf.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodupF, List.length_pmap]
  · intro x
    simp only [List.mem_toFinset, Lf, List.mem_pmap]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : a = x.val := congrArg Fin.val hax
      exact this ▸ ha
    · intro hx
      exact ⟨x.val, hx, Fin.ext rfl⟩
private lemma ramseyColorClauses_sound {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {a : Nat → Bool} (ha : ∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j)
    (hNo : ¬ HasClique n mask rows) (c : Bool) (sizes : List (Nat × Nat))
    (hsizes : ∀ p ∈ sizes, p.1 + p.2 = if c then 4 else 5) :
    ∀ cl ∈ ramseyColorClauses n mask c sizes, validCl a cl ∧ allBitsBelow (n * 16) cl := by
  intro cl hcl
  unfold ramseyColorClauses at hcl
  rw [List.mem_flatMap] at hcl
  rcases hcl with ⟨⟨sl, tl⟩, hst, hcl1⟩
  rw [List.mem_flatMap] at hcl1
  rcases hcl1 with ⟨S, hS, hcl2⟩
  rw [List.mem_map] at hcl2
  rcases hcl2 with ⟨T, hT, rfl⟩
  have hSspec := cliquesAux_spec mask c n sl 0 [] (by simp) (by simp) (by simp) S hS
  have hTspec := cliquesAux_spec g16Mask c 16 tl 0 [] (by simp) (by simp) (by simp) T hT
  have hSlt : ∀ x ∈ S, x < n := by simpa using hSspec.2.2.1
  have hTlt : ∀ x ∈ T, x < 16 := by simpa using hTspec.2.2.1
  obtain ⟨s, hscard, hsmem⟩ := list_to_finset_fin hSspec.2.1 hSlt
  obtain ⟨t, htcard, htmem⟩ := list_to_finset_fin hTspec.2.1 hTlt
  have hcard : s.card + t.card = if c then 4 else 5 := by
    rw [hscard, htcard, hSspec.1, hTspec.1]
    simpa using hsizes (sl, tl) hst
  have hsEdge : ∀ i ∈ s, ∀ j ∈ s, i < j → edgeBit mask i.val j.val = c := by
    intro i hi j hj hij
    exact hSspec.2.2.2 i.val ((hsmem i).mp hi) j.val ((hsmem j).mp hj) hij
  have htEdge : ∀ i ∈ t, ∀ j ∈ t, i < j → edgeBit g16Mask i.val j.val = c := by
    intro i hi j hj hij
    exact hTspec.2.2.2 i.val ((htmem i).mp hi) j.val ((htmem j).mp hj) hij
  have hNotAll : ¬ (∀ i ∈ s, ∀ j ∈ t, rows i j = c) := fun hcross =>
    hNo ⟨c, s, t, hcard, hsEdge, htEdge, hcross⟩
  push Not at hNotAll
  obtain ⟨i, hi, j, hj, hne⟩ := hNotAll
  have hbit : (crossBits S T).testBit (i.val * 16 + j.val) = true :=
    (testBit_crossBits S T _).mpr ⟨i.val, (hsmem i).mp hi, j.val, (htmem j).mp hj, rfl⟩
  have hbelow : ∀ v, (crossBits S T).testBit v = true → v < n * 16 := by
    intro v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := (testBit_crossBits S T v).mp hv
    have hx' := hSlt x hx
    have hy' := hTlt y hy
    omega
  cases c
  · refine ⟨⟨by simp, ⟨i.val * 16 + j.val, Or.inl ⟨hbit, ?_⟩⟩⟩, ?_⟩
    · rw [ha i j]
      cases h : rows i j
      · exact (hne h).elim
      · rfl
    · intro v hv
      rcases hv with h1 | h2
      · exact hbelow v h1
      · simp at h2
  · refine ⟨⟨by simp, ⟨i.val * 16 + j.val, Or.inr ⟨hbit, ?_⟩⟩⟩, ?_⟩
    · rw [ha i j]
      cases h : rows i j
      · rfl
      · exact (hne h).elim
    · intro v hv
      rcases hv with h1 | h2
      · simp at h1
      · exact hbelow v h2
private lemma ramseyClauses_sound {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {a : Nat → Bool} (ha : ∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j)
    (hNo : ¬ HasClique n mask rows) :
    ∀ cl ∈ ramseyClauses n mask, validCl a cl ∧ allBitsBelow (n * 16) cl := by
  intro cl hcl
  unfold ramseyClauses at hcl
  rw [List.mem_append] at hcl
  rcases hcl with h1 | h2
  · exact ramseyColorClauses_sound ha hNo true _ (by decide) cl h1
  · exact ramseyColorClauses_sound ha hNo false _ (by decide) cl h2
private def IsAuto (n mask : Nat) (p : Fin n → Fin n) : Prop :=
  Function.Injective p ∧
  ∀ i j : Fin n, i ≠ j → symEdge mask (p i).val (p j).val = symEdge mask i.val j.val
private lemma isAuto_id (n mask : Nat) : IsAuto n mask id :=
  ⟨Function.injective_id, fun _ _ _ => rfl⟩
private lemma isAuto_comp {n mask : Nat} {p q : Fin n → Fin n}
    (hp : IsAuto n mask p) (hq : IsAuto n mask q) : IsAuto n mask (p ∘ q) :=
  ⟨hp.1.comp hq.1, fun i j hij => by
    show symEdge mask (p (q i)).val (p (q j)).val = symEdge mask i.val j.val
    rw [hp.2 (q i) (q j) (fun h => hij (hq.1 h)), hq.2 i j hij]⟩
private lemma hasClique_of_auto {n mask : Nat} {rows : Fin n → Fin 16 → Bool}
    {al : Fin n → Fin n} {ag : Fin 16 → Fin 16}
    (hal : IsAuto n mask al) (hag : IsAuto 16 g16Mask ag)
    (h : HasClique n mask (fun i j => rows (al i) (ag j))) :
    HasClique n mask rows := by
  classical
  obtain ⟨c, s, t, hcard, hs, ht, hcross⟩ := h
  refine ⟨c, s.image al, t.image ag, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hal.1, Finset.card_image_of_injective _ hag.1]
    exact hcard
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit mask (al i).val (al j).val = symEdge mask (al i).val (al j).val := by
      simp [symEdge, show (al i).val < (al j).val from hxy]
    rw [h1, hal.2 i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using hs i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using hs j hj i hi hji
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxy
    have h1 : edgeBit g16Mask (ag i).val (ag j).val = symEdge g16Mask (ag i).val (ag j).val := by
      simp [symEdge, show (ag i).val < (ag j).val from hxy]
    rw [h1, hag.2 i j hne]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simpa [symEdge, show i.val < j.val from hij] using ht i hi j hj hij
    · have hnot : ¬ (i.val < j.val) := by omega
      simpa [symEdge, hnot] using ht j hj i hi hji
  · intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    exact hcross i hi j hj
private def colOrderNat (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap (fun i => (List.range 16).map (fun j => (i, j)))
private lemma mem_colOrderNat {n : Nat} {p : Nat × Nat} (hp : p ∈ colOrderNat n) :
    p.1 < n ∧ p.2 < 16 := by
  unfold colOrderNat at hp
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨i, hi, hp1⟩
  rw [List.mem_map] at hp1
  rcases hp1 with ⟨j, hj, rfl⟩
  exact ⟨List.mem_range.mp hi, List.mem_range.mp hj⟩
private def lexValNat (r : Nat → Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: rest => (if r i j then 2 ^ rest.length else 0) + lexValNat r rest
private lemma lexValNat_lt (r : Nat → Nat → Bool) :
    ∀ L : List (Nat × Nat), lexValNat r L < 2 ^ L.length
  | [] => by simp [lexValNat]
  | (i, j) :: rest => by
    have ih := lexValNat_lt r rest
    simp only [lexValNat, List.length_cons, pow_succ']
    cases r i j <;> simp <;> omega
private lemma lexValNat_head_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest)) :
    r2 i j = true → r1 i j = true := by
  intro hr2
  have h1 := lexValNat_lt r1 rest
  cases hr1 : r1 i j
  · simp [lexValNat, hr1, hr2] at hge
    omega
  · rfl
private lemma lexValNat_tail_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest))
    (heq : r1 i j = r2 i j) :
    lexValNat r2 rest ≤ lexValNat r1 rest := by
  simp only [lexValNat, heq] at hge
  omega
private def extendRows (n : Nat) (rows : Fin n → Fin 16 → Bool) (i j : Nat) : Bool :=
  if h : i < n ∧ j < 16 then rows ⟨i, h.1⟩ ⟨j, h.2⟩ else false
private lemma exists_lexmax_orbit (n mask : Nat) (rows : Fin n → Fin 16 → Bool) :
    ∃ rows' : Fin n → Fin 16 → Bool,
      (HasClique n mask rows' → HasClique n mask rows) ∧
      lexValNat (extendRows n rows) (colOrderNat n) ≤ lexValNat (extendRows n rows') (colOrderNat n) ∧
      ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
        IsAuto n mask al → IsAuto 16 g16Mask ag →
        lexValNat (extendRows n (fun i j => rows' (al i) (ag j))) (colOrderNat n) ≤
        lexValNat (extendRows n rows') (colOrderNat n) := by
  classical
  let S : Finset ((Fin n → Fin n) × (Fin 16 → Fin 16)) :=
    Finset.univ.filter (fun p => IsAuto n mask p.1 ∧ IsAuto 16 g16Mask p.2)
  have hne : S.Nonempty := ⟨(id, id), Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAuto_id n mask, isAuto_id 16 g16Mask⟩⟩
  let f : ((Fin n → Fin n) × (Fin 16 → Fin 16)) → Nat :=
    fun p => lexValNat (extendRows n (fun i j => rows (p.1 i) (p.2 j))) (colOrderNat n)
  obtain ⟨⟨al0, ag0⟩, hmem, hmax⟩ := Finset.exists_max_image S f hne
  have hauto0 : IsAuto n mask al0 ∧ IsAuto 16 g16Mask ag0 := (Finset.mem_filter.mp hmem).2
  refine ⟨fun i j => rows (al0 i) (ag0 j), fun hc => hasClique_of_auto hauto0.1 hauto0.2 hc, ?_, ?_⟩
  · simpa only [f, id_eq] using hmax (id, id)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isAuto_id n mask, isAuto_id 16 g16Mask⟩)
  intro al ag hal hag
  have h1 : IsAuto n mask (al0 ∘ al) := isAuto_comp hauto0.1 hal
  have h2 : IsAuto 16 g16Mask (ag0 ∘ ag) := isAuto_comp hauto0.2 hag
  have hmem' : (al0 ∘ al, ag0 ∘ ag) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
  exact hmax (al0 ∘ al, ag0 ∘ ag) hmem'
private def getAt (p : List Nat) (i : Nat) : Nat := p.getD i 0
private def checkAuto (n mask : Nat) (p : List Nat) : Bool :=
  (List.range n).all (fun i =>
    decide (getAt p i < n) &&
    (List.range n).all (fun j =>
      if i == j then true
      else decide (getAt p i != getAt p j) && (symEdge mask (getAt p i) (getAt p j) == symEdge mask i j)))
private lemma checkAuto_lt {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true)
    {i : Nat} (hi : i < n) : getAt p i < n := by
  unfold checkAuto at hc
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h1
  exact of_decide_eq_true h1.1
private lemma checkAuto_isAuto {n mask : Nat} {p : List Nat} (hc : checkAuto n mask p = true) :
    IsAuto n mask (fun i => ⟨getAt p i.val, checkAuto_lt hc i.isLt⟩) := by
  have hpair : ∀ i j : Fin n, i ≠ j →
      getAt p i.val ≠ getAt p j.val ∧
      symEdge mask (getAt p i.val) (getAt p j.val) = symEdge mask i.val j.val := by
    intro i j hij
    unfold checkAuto at hc
    have h1 := List.all_eq_true.mp hc i.val (List.mem_range.mpr i.isLt)
    rw [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 j.val (List.mem_range.mpr j.isLt)
    have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    rw [hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
      beq_iff_eq] at h2
    exact h2
  refine ⟨fun i j hij => ?_, fun i j hij => (hpair i j hij).2⟩
  by_contra hne
  exact (hpair i j hne).1 (congrArg Fin.val hij)
private def diffPairsAux (al ag : List Nat) : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (i, j) :: rest, d =>
    match d with
    | 0 => []
    | d' + 1 =>
      let u := i * 16 + j
      let v := getAt al i * 16 + getAt ag j
      if u == v then diffPairsAux al ag rest (d' + 1)
      else (u, v) :: diffPairsAux al ag rest d'
private def symChainClauses : Option Nat → List (Nat × Nat) → Nat → List (Nat × Nat) × Nat
  | _, [], nv => ([], nv)
  | prev, (u, v) :: rest, nv =>
    let pneg := match prev with | none => 0 | some e => bit e
    let cIneq := (bit u, Nat.lor pneg (bit v))
    match rest with
    | [] => ([cIneq], nv)
    | _ :: _ =>
      let e := nv
      let cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
      let cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
      let (more, nv') := symChainClauses (some e) rest (nv + 1)
      (cIneq :: cEq1 :: cEq2 :: more, nv')
private def symClausesAux (n : Nat) (autsL autsG : List (List Nat)) :
    List (Nat × Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (ai, gi, d) :: specs, nv =>
    let al := autsL.getD ai []
    let ag := autsG.getD gi []
    let pairs := diffPairsAux al ag (colOrderNat n) d
    let (cls, nv') := symChainClauses none pairs nv
    cls ++ symClausesAux n autsL autsG specs nv'
private lemma validCl_agree {a a' : Nat → Bool} {nv : Nat} {c : Nat × Nat}
    (hv : validCl a c) (hb : allBitsBelow nv c) (hagree : ∀ v < nv, a' v = a v) :
    validCl a' c := by
  refine ⟨hv.1, ?_⟩
  obtain ⟨v, hw⟩ := hv.2
  refine ⟨v, ?_⟩
  rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
  · left; exact ⟨hp, by rw [hagree v (hb v (Or.inl hp)), ha]⟩
  · right; exact ⟨hn, by rw [hagree v (hb v (Or.inr hn)), ha]⟩
private lemma land_bit_zero_of_ne {u v : Nat} (hne : u ≠ v) : bit u &&& bit v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  rw [Nat.testBit_and, testBit_bit, testBit_bit, Nat.zero_testBit]
  by_cases hu : u = w
  · subst hu; simp [hne.symm]
  · simp [hu]
private lemma land_bit_lor {x y z : Nat} (h1 : x &&& y = 0) (h2 : x &&& z = 0) :
    x &&& (y ||| z) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro w
  have h1' : (x &&& y).testBit w = false := by rw [h1]; simp
  have h2' : (x &&& z).testBit w = false := by rw [h2]; simp
  rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
  rw [Nat.testBit_and] at h1' h2'
  revert h1' h2'
  cases x.testBit w <;> cases y.testBit w <;> cases z.testBit w <;> simp
private lemma land_lor_bit {x y z : Nat} (h1 : x &&& z = 0) (h2 : y &&& z = 0) :
    (x ||| y) &&& z = 0 := by
  rw [land_comm_local]
  exact land_bit_lor (by rw [land_comm_local]; exact h1) (by rw [land_comm_local]; exact h2)
private lemma symChainClauses_sound {n : Nat} {al ag : List Nat}
    (hal : ∀ i < n, getAt al i < n) (hag : ∀ j < 16, getAt ag j < 16)
    {r1 r2 : Nat → Nat → Bool} :
    ∀ (L : List (Nat × Nat)) (d : Nat) (prev : Option Nat) (nv : Nat)
      (a : Nat → Bool) (prefOk : Bool),
      n * 16 ≤ nv →
      (∀ (i : Nat) (j : Nat), i < n → j < 16 →
        a (i * 16 + j) = r1 i j ∧ a (getAt al i * 16 + getAt ag j) = r2 i j) →
      (∀ p ∈ L, p.1 < n ∧ p.2 < 16) →
      (prev = none → prefOk = true) →
      (∀ p, prev = some p → p < nv ∧ n * 16 ≤ p ∧ a p = prefOk) →
      (prefOk = true → lexValNat r2 L ≤ lexValNat r1 L) →
      let res := symChainClauses prev (diffPairsAux al ag L d) nv
      nv ≤ res.2 ∧
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ res.1, validCl a' cl ∧ allBitsBelow res.2 cl := by
  intro L
  induction L with
  | nil =>
    intro d prev nv a prefOk _ _ _ _ _ _
    simp only [diffPairsAux, symChainClauses]
    exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
  | cons ij rest ih =>
    rcases ij with ⟨i, j⟩
    intro d prev nv a prefOk hnv ha hL hnone hsome hlex
    have hij : i < n ∧ j < 16 := hL (i, j) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1 < n ∧ p.2 < 16 := fun p hp => hL p (List.mem_cons_of_mem _ hp)
    cases d with
    | zero =>
      simp only [diffPairsAux, symChainClauses]
      exact ⟨le_rfl, a, fun _ _ => rfl, by simp⟩
    | succ d' =>
      simp only [diffPairsAux]
      set u := i * 16 + j
      set v := getAt al i * 16 + getAt ag j
      have hu_lt : u < n * 16 := by have := hij.1; have := hij.2; omega
      have hv_lt : v < n * 16 := by
        have := hal i hij.1; have := hag j hij.2; omega
      have hau : a u = r1 i j := (ha i j hij.1 hij.2).1
      have hav : a v = r2 i j := (ha i j hij.1 hij.2).2
      by_cases huv : u = v
      · simp only [beq_iff_eq, huv, ↓reduceIte]
        have hreq : r1 i j = r2 i j := by rw [← hau, ← hav, huv]
        exact ih (d' + 1) prev nv a prefOk hnv ha hrest hnone hsome
          (fun hp => lexValNat_tail_ge (hlex hp) hreq)
      · have hbeq : (u == v) = false := beq_false_of_ne huv
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        unfold symChainClauses
        set pneg := match prev with | none => 0 | some e => bit e
        set cIneq := (bit u, Nat.lor pneg (bit v))
        have hpneg_lt : ∀ w, pneg.testBit w = true → w < nv := by
          intro w hw
          cases prev with
          | none => simp [pneg] at hw
          | some p =>
            simp only [pneg, testBit_bit, decide_eq_true_eq] at hw
            subst hw; exact (hsome p rfl).1
        have hpneg_u : bit u &&& pneg = 0 := by
          cases prev with
          | none => simp [pneg]
          | some p =>
            have hpge := (hsome p rfl).2.1
            exact land_bit_zero_of_ne (by omega)
        have hcIneq_below : allBitsBelow nv cIneq := by
          intro w hw
          rcases hw with h1 | h2
          · simp only [cIneq, testBit_bit, decide_eq_true_eq] at h1; omega
          · simp only [cIneq, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
            rcases h2 with h2a | rfl
            · exact hpneg_lt w h2a
            · omega
        have hcIneq_valid : validCl a cIneq := by
          refine ⟨land_bit_lor hpneg_u (land_bit_zero_of_ne huv), ?_⟩
          cases hpok : prefOk
          · cases prev with
            | none => have := hnone rfl; rw [hpok] at this; cases this
            | some p =>
              refine ⟨p, Or.inr ⟨?_, (hsome p rfl).2.2.trans hpok⟩⟩
              simp [cIneq, pneg, Nat.testBit_or, testBit_bit]
          · have hge := lexValNat_head_ge (hlex hpok)
            cases hrv : a v
            · exact ⟨v, Or.inr ⟨by simp [cIneq, Nat.testBit_or, testBit_bit], hrv⟩⟩
            · have hr2 : r2 i j = true := hav.symm.trans hrv
              have hr1 : r1 i j = true := hge hr2
              exact ⟨u, Or.inl ⟨by simp [cIneq, testBit_bit], hau.trans hr1⟩⟩
        cases htail : diffPairsAux al ag rest d' with
        | nil =>
          dsimp only
          refine ⟨le_rfl, a, fun _ _ => rfl, ?_⟩
          intro cl hcl
          simp only [List.mem_singleton] at hcl
          subst hcl
          exact ⟨hcIneq_valid, hcIneq_below⟩
        | cons hd tl =>
          dsimp only
          set e := nv
          set cEq1 := (bit e, Nat.lor (Nat.lor pneg (bit u)) (bit v))
          set cEq2 := (Nat.lor (Nat.lor (bit u) (bit v)) (bit e), pneg)
          let prefOk' : Bool := prefOk && (a u == a v)
          let a1 : Nat → Bool := fun w => if w = e then prefOk' else a w
          have ha1_lt : ∀ w < nv, a1 w = a w := fun w hw => if_neg (by omega)
          have ha1_e : a1 e = prefOk' := if_pos rfl
          have ha1_rows : ∀ (i' j' : Nat), i' < n → j' < 16 →
              a1 (i' * 16 + j') = r1 i' j' ∧ a1 (getAt al i' * 16 + getAt ag j') = r2 i' j' := by
            intro i' j' hi' hj'
            have h1 : i' * 16 + j' < nv := by omega
            have h2 : getAt al i' * 16 + getAt ag j' < nv := by
              have := hal i' hi'; have := hag j' hj'; omega
            rw [ha1_lt _ h1, ha1_lt _ h2]
            exact ha i' j' hi' hj'
          have hlex' : prefOk' = true → lexValNat r2 rest ≤ lexValNat r1 rest := by
            intro hp'
            simp only [prefOk', Bool.and_eq_true, beq_iff_eq] at hp'
            exact lexValNat_tail_ge (hlex hp'.1) (by rw [← hau, ← hav, hp'.2])
          have hrec := ih d' (some e) (nv + 1) a1 prefOk' (by omega) ha1_rows hrest
            (by intro h; cases h)
            (fun p hp => by
              injection hp with hpe; subst hpe
              exact ⟨Nat.lt_succ_self _, hnv, ha1_e⟩)
            hlex'
          rw [htail] at hrec
          set sub := symChainClauses (some e) (hd :: tl) (nv + 1)
          have hnv_le : nv + 1 ≤ sub.2 := hrec.1
          obtain ⟨a', ha'agree, hsub⟩ := hrec.2
          have ha'_lt : ∀ w < nv, a' w = a w := fun w hw =>
            (ha'agree w (by omega)).trans (ha1_lt w hw)
          have ha'_e : a' e = prefOk' := (ha'agree e (Nat.lt_succ_self _)).trans ha1_e
          have hpneg_e : bit e &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).1; omega)
          have hpneg_v : bit v &&& pneg = 0 := by
            cases prev with
            | none => simp [pneg]
            | some p => exact land_bit_zero_of_ne (by have := (hsome p rfl).2.1; omega)
          have hcEq1_valid : validCl a' cEq1 := by
            refine ⟨land_bit_lor (land_bit_lor hpneg_e (land_bit_zero_of_ne (by omega)))
                     (land_bit_zero_of_ne (by omega)), ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq1, pneg, Nat.testBit_or, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · exact ⟨u, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
              · cases h2 : a v
                · exact ⟨v, Or.inr ⟨by simp [cEq1, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
                · exact ⟨e, Or.inl ⟨by simp [cEq1, testBit_bit], by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
          have hcEq2_valid : validCl a' cEq2 := by
            refine ⟨land_lor_bit (land_lor_bit hpneg_u hpneg_v) hpneg_e, ?_⟩
            cases hpok : prefOk
            · cases prev with
              | none => have := hnone rfl; rw [hpok] at this; cases this
              | some p =>
                refine ⟨p, Or.inr ⟨by simp [cEq2, pneg, testBit_bit],
                  (ha'_lt p (hsome p rfl).1).trans ((hsome p rfl).2.2.trans hpok)⟩⟩
            · cases h1 : a u
              · cases h2 : a v
                · exact ⟨e, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    by simp [ha'_e, prefOk', hpok, h1, h2]⟩⟩
                · exact ⟨v, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                    (ha'_lt v (by omega)).trans h2⟩⟩
              · exact ⟨u, Or.inl ⟨by simp [cEq2, Nat.testBit_or, testBit_bit],
                  (ha'_lt u (by omega)).trans h1⟩⟩
          have hcEq1_below : allBitsBelow sub.2 cEq1 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq1, testBit_bit, decide_eq_true_eq] at h1; omega
            · simp only [cEq1, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h2
              rcases h2 with (h2a | rfl) | rfl
              · have := hpneg_lt w h2a; omega
              · omega
              · omega
          have hcEq2_below : allBitsBelow sub.2 cEq2 := by
            intro w hw
            rcases hw with h1 | h2
            · simp only [cEq2, testBit_lor, testBit_bit, Bool.or_eq_true, decide_eq_true_eq] at h1
              rcases h1 with (rfl | rfl) | rfl <;> omega
            · have := hpneg_lt w h2; omega
          refine ⟨by omega, a', ha'_lt, ?_⟩
          intro cl hcl
          rcases List.mem_cons.mp hcl with rfl | hcl1
          · exact ⟨validCl_agree hcIneq_valid hcIneq_below ha'_lt,
                   fun w hw => Nat.lt_of_lt_of_le (hcIneq_below w hw) (by omega)⟩
          · rcases List.mem_cons.mp hcl1 with rfl | hcl2
            · exact ⟨hcEq1_valid, hcEq1_below⟩
            · rcases List.mem_cons.mp hcl2 with rfl | hcl3
              · exact ⟨hcEq2_valid, hcEq2_below⟩
              · exact hsub cl hcl3
private lemma symClausesAux_sound {n mask : Nat}
    {rows : Fin n → Fin 16 → Bool}
    (hLex : ∀ (al : Fin n → Fin n) (ag : Fin 16 → Fin 16),
      IsAuto n mask al → IsAuto 16 g16Mask ag →
      lexValNat (extendRows n (fun i j => rows (al i) (ag j))) (colOrderNat n) ≤
      lexValNat (extendRows n rows) (colOrderNat n))
    {autsL autsG : List (List Nat)}
    (hAutsL : autsL.all (checkAuto n mask) = true)
    (hAutsG : autsG.all (checkAuto 16 g16Mask) = true) :
    ∀ (specs : List (Nat × Nat × Nat)) (nv : Nat) (a : Nat → Bool),
      n * 16 ≤ nv →
      (∀ (i : Fin n) (j : Fin 16), a (i.val * 16 + j.val) = rows i j) →
      (∀ sp ∈ specs, sp.1 < autsL.length ∧ sp.2.1 < autsG.length) →
      ∃ a' : Nat → Bool,
        (∀ v < nv, a' v = a v) ∧
        ∀ cl ∈ symClausesAux n autsL autsG specs nv, validCl a' cl := by
  intro specs
  induction specs with
  | nil =>
    intro nv a _ _ _
    exact ⟨a, fun _ _ => rfl, by simp [symClausesAux]⟩
  | cons sp rest ih =>
    rcases sp with ⟨ai, gi, d⟩
    intro nv a hnv ha hsp
    have hbd := hsp (ai, gi, d) List.mem_cons_self
    have hrest : ∀ s ∈ rest, s.1 < autsL.length ∧ s.2.1 < autsG.length :=
      fun s hs => hsp s (List.mem_cons_of_mem _ hs)
    have hal_mem : autsL.getD ai [] ∈ autsL := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.1, Option.getD_some]
      exact List.getElem_mem hbd.1
    have hag_mem : autsG.getD gi [] ∈ autsG := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbd.2, Option.getD_some]
      exact List.getElem_mem hbd.2
    have hal_chk : checkAuto n mask (autsL.getD ai []) = true :=
      List.all_eq_true.mp hAutsL _ hal_mem
    have hag_chk : checkAuto 16 g16Mask (autsG.getD gi []) = true :=
      List.all_eq_true.mp hAutsG _ hag_mem
    let alFn : Fin n → Fin n := fun i => ⟨getAt (autsL.getD ai []) i.val, checkAuto_lt hal_chk i.isLt⟩
    let agFn : Fin 16 → Fin 16 := fun j => ⟨getAt (autsG.getD gi []) j.val, checkAuto_lt hag_chk j.isLt⟩
    have hlex1 := hLex alFn agFn (checkAuto_isAuto hal_chk) (checkAuto_isAuto hag_chk)
    have ha_ext : ∀ i j, i < n → j < 16 →
        a (i * 16 + j) = extendRows n rows i j ∧
        a (getAt (autsL.getD ai []) i * 16 + getAt (autsG.getD gi []) j) =
          extendRows n (fun i' j' => rows (alFn i') (agFn j')) i j := by
      intro i j hi hj
      constructor
      · simp [extendRows, hi, hj, ha ⟨i, hi⟩ ⟨j, hj⟩]
      · simp only [extendRows, hi, hj, and_self, ↓reduceDIte]
        exact ha (alFn ⟨i, hi⟩) (agFn ⟨j, hj⟩)
    have hchain := symChainClauses_sound
      (fun i hi => checkAuto_lt hal_chk hi)
      (fun j hj => checkAuto_lt hag_chk hj)
      (colOrderNat n) d none nv a true hnv ha_ext
      (fun p hp => mem_colOrderNat hp)
      (fun _ => rfl) (fun p hp => by cases hp) (fun _ => hlex1)
    set res := symChainClauses none (diffPairsAux (autsL.getD ai []) (autsG.getD gi []) (colOrderNat n) d) nv
    have hnv_le : nv ≤ res.2 := hchain.1
    obtain ⟨a1, ha1_agree, hcls1⟩ := hchain.2
    have ha1_rows : ∀ (i : Fin n) (j : Fin 16), a1 (i.val * 16 + j.val) = rows i j := by
      intro i j
      have hlt : i.val * 16 + j.val < nv := by have := i.isLt; have := j.isLt; omega
      rw [ha1_agree _ hlt, ha i j]
    obtain ⟨a2, ha2_agree, hcls2⟩ := ih res.2 a1 (le_trans hnv hnv_le) ha1_rows hrest
    refine ⟨a2, fun v hv => (ha2_agree v (lt_of_lt_of_le hv hnv_le)).trans (ha1_agree v hv), ?_⟩
    intro cl hcl
    unfold symClausesAux at hcl
    rw [List.mem_append] at hcl
    rcases hcl with h1 | h2
    · exact validCl_agree (hcls1 cl h1).1 (hcls1 cl h1).2 ha2_agree
    · exact hcls2 cl h2
private theorem unitT (a : Nat → Bool) (v : Nat) (h : a v = true) : validCl a (2 ^ v, 0) := by
  unfold validCl
  exact ⟨Nat.and_zero _, v, Or.inl ⟨Nat.testBit_two_pow_self, h⟩⟩
private theorem unitF (a : Nat → Bool) (v : Nat) (h : a v = false) : validCl a (0, 2 ^ v) := by
  unfold validCl
  exact ⟨Nat.zero_and _, v, Or.inr ⟨Nat.testBit_two_pow_self, h⟩⟩
private theorem nil_ok (a : Nat → Bool) : ∀ cl ∈ ([] : List (Nat × Nat)), validCl a cl :=
  fun _ h => absurd h List.not_mem_nil
private theorem cons_ok (a : Nat → Bool) (c : Nat × Nat) (L : List (Nat × Nat)) (hc : validCl a c)
    (hL : ∀ cl ∈ L, validCl a cl) : ∀ cl ∈ c :: L, validCl a cl := by
  intro cl hcl
  rcases List.mem_cons.mp hcl with h | h
  · rw [h]; exact hc
  · exact hL cl h
private theorem app_ok (a : Nat → Bool) (L1 L2 : List (Nat × Nat)) (h1 : ∀ cl ∈ L1, validCl a cl)
    (h2 : ∀ cl ∈ L2, validCl a cl) : ∀ cl ∈ L1 ++ L2, validCl a cl := by
  intro cl hcl
  rcases List.mem_append.mp hcl with h | h
  · exact h1 cl h
  · exact h2 cl h

private def autsL : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7], [0, 7, 6, 5, 4, 3, 2, 1], [1, 0, 7, 6, 5, 4, 3, 2], [1, 2, 3, 4, 5, 6, 7, 0], [2, 1, 0, 7, 6, 5, 4, 3], [2, 3, 4, 5, 6, 7, 0, 1],
  [3, 2, 1, 0, 7, 6, 5, 4], [3, 4, 5, 6, 7, 0, 1, 2], [4, 3, 2, 1, 0, 7, 6, 5], [4, 5, 6, 7, 0, 1, 2, 3], [5, 4, 3, 2, 1, 0, 7, 6], [5, 6, 7, 0, 1, 2, 3, 4],
  [6, 5, 4, 3, 2, 1, 0, 7], [6, 7, 0, 1, 2, 3, 4, 5], [7, 0, 1, 2, 3, 4, 5, 6], [7, 6, 5, 4, 3, 2, 1, 0]
]

private def autsG : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 5, 0, 7, 2, 6, 3, 4, 14, 15, 11, 8, 13, 10, 9, 12], [2, 0, 4, 6, 7, 1, 5, 3, 11, 14, 13, 10, 15, 12, 8, 9], [3, 7, 6, 0, 5, 4, 2, 1, 12, 10, 9, 15, 8, 14, 13, 11], [4, 2, 7, 5, 3, 0, 1, 6, 10, 8, 12, 13, 9, 15, 11, 14], [5, 6, 1, 4, 0, 3, 7, 2, 9, 12, 8, 14, 10, 11, 15, 13],
  [6, 3, 5, 2, 1, 7, 4, 0, 15, 13, 14, 9, 11, 8, 12, 10], [7, 4, 3, 1, 6, 2, 0, 5, 13, 11, 15, 12, 14, 9, 10, 8]
]

private def lexSpecs : List (Nat × Nat × Nat) := [
  (0, 1, 20), (0, 2, 20), (0, 3, 20), (0, 4, 20), (0, 5, 20), (0, 6, 20),
  (0, 7, 20), (1, 0, 20), (1, 1, 20), (1, 2, 20), (1, 3, 20), (1, 4, 20),
  (1, 5, 20), (1, 6, 20), (1, 7, 20), (2, 0, 20), (2, 1, 20), (2, 2, 20),
  (2, 3, 20), (2, 4, 20), (2, 5, 20), (2, 6, 20), (2, 7, 20), (3, 0, 20),
  (3, 1, 20), (3, 2, 20), (3, 3, 20), (3, 4, 20), (3, 5, 20), (3, 6, 20),
  (3, 7, 20), (4, 0, 20), (4, 1, 20), (4, 2, 20), (4, 3, 20), (4, 4, 20),
  (4, 5, 20), (4, 6, 20), (4, 7, 20), (5, 0, 20), (5, 1, 20), (5, 2, 20),
  (5, 3, 20), (5, 4, 20), (5, 5, 20), (5, 6, 20), (5, 7, 20), (6, 0, 20),
  (6, 1, 20), (6, 2, 20), (6, 3, 20), (6, 4, 20), (6, 5, 20), (6, 6, 20),
  (6, 7, 20), (7, 0, 20), (7, 1, 20), (7, 2, 20), (7, 3, 20), (7, 4, 20),
  (7, 5, 20), (7, 6, 20), (7, 7, 20), (8, 0, 20), (8, 1, 20), (8, 2, 20),
  (8, 3, 20), (8, 4, 20), (8, 5, 20), (8, 6, 20), (8, 7, 20), (9, 0, 20),
  (9, 1, 20), (9, 2, 20), (9, 3, 20), (9, 4, 20), (9, 5, 20), (9, 6, 20),
  (9, 7, 20), (10, 0, 20), (10, 1, 20), (10, 2, 20), (10, 3, 20), (10, 4, 20),
  (10, 5, 20), (10, 6, 20), (10, 7, 20), (11, 0, 20), (11, 1, 20), (11, 2, 20),
  (11, 3, 20), (11, 4, 20), (11, 5, 20), (11, 6, 20), (11, 7, 20), (12, 0, 20),
  (12, 1, 20), (12, 2, 20), (12, 3, 20), (12, 4, 20), (12, 5, 20), (12, 6, 20),
  (12, 7, 20), (13, 0, 20), (13, 1, 20), (13, 2, 20), (13, 3, 20), (13, 4, 20),
  (13, 5, 20), (13, 6, 20), (13, 7, 20), (14, 0, 20), (14, 1, 20), (14, 2, 20),
  (14, 3, 20), (14, 4, 20), (14, 5, 20), (14, 6, 20), (14, 7, 20), (15, 0, 20),
  (15, 1, 20), (15, 2, 20), (15, 3, 20), (15, 4, 20), (15, 5, 20), (15, 6, 20),
  (15, 7, 20)
]

private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h

private def fullF : List (Nat × Nat) :=
  ramseyClauses 8 59186376 ++ symClausesAux 8 autsL autsG lexSpecs 128

private def unpackClause : Nat → Nat → Nat × Nat → Nat × Nat
  | 0, _, acc => acc
  | fuel + 1, word, acc =>
    if word = 0 then acc else
      let lit := word &&& 8191
      let flag := 1 <<< ((lit >>> 1) - 1)
      let next := if lit &&& 1 = 0 then (acc.1 ||| flag, acc.2) else (acc.1, acc.2 ||| flag)
      unpackClause fuel (word >>> 13) next

private def clauses0 : List Nat := [
  0x4c00a003, 0x6400a003, 0x5c00e003, 0x54012003,
  0x7c01a005, 0x84022005, 0x8403e005, 0x74016007,
  0x7401e007, 0x7c01e007, 0x8401e009, 0x6c022009,
  0x84022009, 0x6c01a00b, 0xcc04a023, 0xe404a023,
  0xdc04e023, 0xe404e023, 0xd4052023, 0xdc052023,
  0xd4066023, 0xdc066023, 0xe406a023, 0xcc05a025,
  0xfc05a025, 0xe4062025, 0x104062025, 0x104066025,
  0xfc072025, 0x10407e025, 0xdc056027, 0xf4056027,
  0xf405e027, 0xfc05e027, 0xfc06e027, 0xf4072027,
  0xfc072027, 0xd405e029, 0x10405e029, 0xec062029,
  0x104062029, 0xec06a029, 0xec06e029, 0x10406e029,
  0xcc05a02b, 0xec05a02b, 0xec06202b, 0xf406202b,
  0xdc06602b, 0xf406602b, 0xec06e02b, 0xd405e02d,
  0xfc05e02d, 0xd406602d, 0xec06a02d, 0xfc07602d,
  0xf406a02f, 0x10407a02f, 0x10407e02f, 0xec072031,
  0xf4072031, 0x10407a031, 0xf406a033, 0x10406e033,
  0x10407a033, 0xec072035, 0xf4072035, 0xfc076037,
  0x10407e037, 0xfc076039, 0x14c08a043, 0x16408a043,
  0x15c08e043, 0x16408e043, 0x154092043, 0x15c092043,
  0x1540a6043, 0x15c0a6043, 0x1640aa043, 0x14c09a045,
  0x17c09a045, 0x1640a2045, 0x1840a2045, 0x1840a6045,
  0x17c0b2045, 0x1840be045, 0x15c096047, 0x174096047,
  0x17409e047, 0x17c09e047, 0x17c0ae047, 0x1740b2047,
  0x17c0b2047, 0x15409e049, 0x18409e049, 0x16c0a2049
]

private def clauses1 : List Nat := [
  0x1840a2049, 0x16c0aa049, 0x16c0ae049, 0x1840ae049,
  0x14c09a04b, 0x16c09a04b, 0x16c0a204b, 0x1740a204b,
  0x15c0a604b, 0x1740a604b, 0x16c0ae04b, 0x15409e04d,
  0x17c09e04d, 0x1540a604d, 0x16c0aa04d, 0x17c0b604d,
  0x1740aa04f, 0x1840ba04f, 0x1840be04f, 0x16c0b2051,
  0x1740b2051, 0x1840ba051, 0x1740aa053, 0x1840ae053,
  0x1840ba053, 0x16c0b2055, 0x1740b2055, 0x17c0b6057,
  0x1840be057, 0x17c0b6059, 0x1d40e6063, 0x1dc0e6063,
  0x1e40ea063, 0x1e40e2065, 0x2040e2065, 0x2040e6065,
  0x1fc0f2065, 0x2040fe065, 0x1dc0d6067, 0x1f40d6067,
  0x1f40de067, 0x1fc0de067, 0x1fc0ee067, 0x1f40f2067,
  0x1fc0f2067, 0x1d40de069, 0x2040de069, 0x1ec0e2069,
  0x2040e2069, 0x1ec0ea069, 0x1ec0ee069, 0x2040ee069,
  0x1cc0da06b, 0x1ec0da06b, 0x1ec0e206b, 0x1f40e206b,
  0x1dc0e606b, 0x1f40e606b, 0x1ec0ee06b, 0x1d40de06d,
  0x1fc0de06d, 0x1d40e606d, 0x1ec0ea06d, 0x1fc0f606d,
  0x1f40ea06f, 0x2040fa06f, 0x2040fe06f, 0x1ec0f2071,
  0x1f40f2071, 0x2040fa071, 0x1f40ea073, 0x2040ee073,
  0x2040fa073, 0x1ec0f2075, 0x1f40f2075, 0x1fc0f6077,
  0x2040fe077, 0x1fc0f6079, 0x254126083, 0x25c126083,
  0x26412a083, 0x24c11a085, 0x27c11a085, 0x264122085,
  0x284122085, 0x284126085, 0x27c132085, 0x28413e085,
  0x25c116087, 0x274116087, 0x27411e087, 0x27c11e087,
  0x27c12e087, 0x274132087, 0x27c132087, 0x25411e089
]

private def clauses2 : List Nat := [
  0x28411e089, 0x26c122089, 0x284122089, 0x26c12a089,
  0x26c12e089, 0x28412e089, 0x24c11a08b, 0x26c11a08b,
  0x26c12208b, 0x27412208b, 0x25c12608b, 0x27412608b,
  0x26c12e08b, 0x25411e08d, 0x27c11e08d, 0x25412608d,
  0x26c12a08d, 0x27c13608d, 0x27412a08f, 0x28413a08f,
  0x28413e08f, 0x26c132091, 0x274132091, 0x28413a091,
  0x27412a093, 0x28412e093, 0x28413a093, 0x26c132095,
  0x274132095, 0x27c136097, 0x28413e097, 0x27c136099,
  0x2d41520a3, 0x2dc1520a3, 0x2d41660a3, 0x2dc1660a3,
  0x2e416a0a3, 0x2cc15a0a5, 0x2fc15a0a5, 0x2e41620a5,
  0x3041620a5, 0x3041660a5, 0x2fc1720a5, 0x30417e0a5,
  0x2dc1560a7, 0x2f41560a7, 0x2f415e0a7, 0x2fc15e0a7,
  0x2fc16e0a7, 0x2f41720a7, 0x2fc1720a7, 0x2d415e0a9,
  0x30415e0a9, 0x2ec1620a9, 0x3041620a9, 0x2ec16a0a9,
  0x2ec16e0a9, 0x30416e0a9, 0x2cc15a0ab, 0x2ec15a0ab,
  0x2ec1620ab, 0x2f41620ab, 0x2dc1660ab, 0x2f41660ab,
  0x2ec16e0ab, 0x2d415e0ad, 0x2fc15e0ad, 0x2d41660ad,
  0x2ec16a0ad, 0x2fc1760ad, 0x2f416a0af, 0x30417a0af,
  0x30417e0af, 0x2ec1720b1, 0x2f41720b1, 0x30417a0b1,
  0x2f416a0b3, 0x30416e0b3, 0x30417a0b3, 0x2ec1720b5,
  0x2f41720b5, 0x2fc1760b7, 0x30417e0b7, 0x2fc1760b9,
  0x34c18a0c3, 0x36418a0c3, 0x35c18e0c3, 0x36418e0c3,
  0x3541920c3, 0x35c1920c3, 0x3541a60c3, 0x35c1a60c3,
  0x3641aa0c3, 0x34c19a0c5, 0x37c19a0c5, 0x3641a20c5
]

private def clauses3 : List Nat := [
  0x3841a20c5, 0x3841a60c5, 0x37c1b20c5, 0x3841be0c5,
  0x35c1960c7, 0x3741960c7, 0x37419e0c7, 0x37c19e0c7,
  0x37c1ae0c7, 0x3741b20c7, 0x37c1b20c7, 0x35419e0c9,
  0x38419e0c9, 0x36c1a20c9, 0x3841a20c9, 0x36c1aa0c9,
  0x36c1ae0c9, 0x3841ae0c9, 0x34c19a0cb, 0x36c19a0cb,
  0x36c1a20cb, 0x3741a20cb, 0x35c1a60cb, 0x3741a60cb,
  0x36c1ae0cb, 0x35419e0cd, 0x37c19e0cd, 0x3541a60cd,
  0x36c1aa0cd, 0x37c1b60cd, 0x3741aa0cf, 0x3841ba0cf,
  0x3841be0cf, 0x36c1b20d1, 0x3741b20d1, 0x3841ba0d1,
  0x3741aa0d3, 0x3841ae0d3, 0x3841ba0d3, 0x36c1b20d5,
  0x3741b20d5, 0x37c1b60d7, 0x3841be0d7, 0x37c1b60d9,
  0x3cc1ca0e3, 0x3e41ca0e3, 0x3dc1ce0e3, 0x3e41ce0e3,
  0x3d41d20e3, 0x3dc1d20e3, 0x3d41e60e3, 0x3dc1e60e3,
  0x3e41ea0e3, 0x3cc1da0e5, 0x3fc1da0e5, 0x3e41e20e5,
  0x4041e20e5, 0x4041e60e5, 0x3fc1f20e5, 0x4041fe0e5,
  0x3dc1d60e7, 0x3f41d60e7, 0x3f41de0e7, 0x3fc1de0e7,
  0x3fc1ee0e7, 0x3f41f20e7, 0x3fc1f20e7, 0x3d41de0e9,
  0x4041de0e9, 0x3ec1e20e9, 0x4041e20e9, 0x3ec1ea0e9,
  0x3ec1ee0e9, 0x4041ee0e9, 0x3cc1da0eb, 0x3ec1da0eb,
  0x3ec1e20eb, 0x3f41e20eb, 0x3dc1e60eb, 0x3f41e60eb,
  0x3ec1ee0eb, 0x3d41de0ed, 0x3fc1de0ed, 0x3d41e60ed,
  0x3ec1ea0ed, 0x3fc1f60ed, 0x3f41ea0ef, 0x4041fa0ef,
  0x4041fe0ef, 0x3ec1f20f1, 0x3f41f20f1, 0x4041fa0f1,
  0x3f41ea0f3, 0x4041ee0f3, 0x4041fa0f3, 0x3ec1f20f5
]

private def clauses4 : List Nat := [
  0x3f41f20f5, 0x3fc1f60f7, 0x4041fe0f7, 0x3fc1f60f9,
  0x32818c00a003, 0x33818c00e003, 0x34818c012003, 0x3a818c02a003,
  0x36819401a005, 0x388194022005, 0x3f819403e005, 0x408194042005,
  0x35819c016007, 0x37819c01e007, 0x3e819c03a007, 0x3781a401e009,
  0x3881a4022009, 0x3d81a4036009, 0x4081a4042009, 0x3681ac01a00b,
  0x3881ac02200b, 0x3d81ac03600b, 0x3781b401e00d, 0x3a81b402a00d,
  0x3d81b403600d, 0x3a81bc02a00f, 0x3d81d4036015, 0x3f81ec03e01b,
  0x4081f404201d, 0x42820c00a003, 0x43820c00e003, 0x44820c012003,
  0x46821401a005, 0x488214022005, 0x4f821403e005, 0x508214042005,
  0x45821c016007, 0x47821c01e007, 0x4e821c03a007, 0x4f821c03e007,
  0x47822401e009, 0x488224022009, 0x4d8224036009, 0x508224042009,
  0x46822c01a00b, 0x48822c02200b, 0x4d822c03600b, 0x47823401e00d,
  0x4d823403600d, 0x4a823c02a00f, 0x4e824403a011, 0x4f826c03e01b,
  0x52828c00a003, 0x53828c00e003, 0x54828c012003, 0x5a828c02a003,
  0x56829401a005, 0x588294022005, 0x5f829403e005, 0x608294042005,
  0x55829c016007, 0x57829c01e007, 0x5e829c03a007, 0x5f829c03e007,
  0x5782a401e009, 0x5882a4022009, 0x5d82a4036009, 0x6082a4042009,
  0x5682ac01a00b, 0x5882ac02200b, 0x5d82ac03600b, 0x5782b401e00d,
  0x5a82b402a00d, 0x5d82b403600d, 0x5a82bc02a00f, 0x6082bc04200f,
  0x5d82c4036011, 0x5e82c403a011, 0x5d82d4036015, 0x5e82d403a015,
  0x5f82ec03e01b, 0x6082f404201d, 0x49820c066023, 0x4a820c06a023,
  0x4b820c06e023, 0x4c820c072023, 0x46821405a025, 0x488214062025,
  0x498214066025, 0x4c8214072025, 0x4f821407e025, 0x508214082025,
  0x47821c05e027, 0x4b821c06e027, 0x4e821c07a027, 0x4f821c07e027
]

private def clauses5 : List Nat := [
  0x47822405e029, 0x488224062029, 0x4a822406a029, 0x4b822406e029,
  0x4d8224076029, 0x508224082029, 0x46822c05a02b, 0x48822c06202b,
  0x49822c06602b, 0x4b822c06e02b, 0x4d822c07602b, 0x4e822c07a02b,
  0x47823405e02d, 0x49823406602d, 0x4a823406a02d, 0x4d823407602d,
  0x4f823407e02d, 0x4a823c06a02f, 0x4e823c07a02f, 0x4f823c07e02f,
  0x50823c08202f, 0x4c8244072031, 0x4d8244076031, 0x4e824407a031,
  0x508244082031, 0x4a824c06a033, 0x4b824c06e033, 0x4e824c07a033,
  0x50824c082033, 0x4c8254072035, 0x4d8254076035, 0x4e825407a035,
  0x4d825c076037, 0x4f825c07e037, 0x50825c082037, 0x4d8264076039,
  0x4e826407a039, 0x4f826407e039, 0x4f826c07e03b, 0x50827408203d,
  0x50827c08203f, 0x54828c052023, 0x59828c066023, 0x5a828c06a023,
  0x5b828c06e023, 0x5c828c072023, 0x56829405a025, 0x588294062025,
  0x598294066025, 0x5c8294072025, 0x5f829407e025, 0x608294082025,
  0x55829c056027, 0x57829c05e027, 0x5b829c06e027, 0x5c829c072027,
  0x5e829c07a027, 0x5f829c07e027, 0x5782a405e029, 0x5882a4062029,
  0x5a82a406a029, 0x5b82a406e029, 0x5d82a4076029, 0x6082a4082029,
  0x5682ac05a02b, 0x5882ac06202b, 0x5982ac06602b, 0x5b82ac06e02b,
  0x5d82ac07602b, 0x5e82ac07a02b, 0x5782b405e02d, 0x5982b406602d,
  0x5a82b406a02d, 0x5d82b407602d, 0x5f82b407e02d, 0x5a82bc06a02f,
  0x5e82bc07a02f, 0x5f82bc07e02f, 0x6082bc08202f, 0x5c82c4072031,
  0x5d82c4076031, 0x5e82c407a031, 0x6082c4082031, 0x5a82cc06a033,
  0x5b82cc06e033, 0x5e82cc07a033, 0x6082cc082033, 0x5c82d4072035,
  0x5d82d4076035, 0x5e82d407a035, 0x5d82dc076037, 0x5f82dc07e037,
  0x6082dc082037, 0x5d82e4076039, 0x5e82e407a039, 0x5f82e407e039
]

private def clauses6 : List Nat := [
  0x5f82ec07e03b, 0x6082f408203d, 0x6082fc08203f, 0x62830c04a023,
  0x63830c04e023, 0x64830c052023, 0x69830c066023, 0x6a830c06a023,
  0x6b830c06e023, 0x6c830c072023, 0x66831405a025, 0x688314062025,
  0x698314066025, 0x6c8314072025, 0x6f831407e025, 0x708314082025,
  0x65831c056027, 0x67831c05e027, 0x6b831c06e027, 0x6c831c072027,
  0x6e831c07a027, 0x6f831c07e027, 0x67832405e029, 0x688324062029,
  0x6a832406a029, 0x6b832406e029, 0x6d8324076029, 0x708324082029,
  0x66832c05a02b, 0x68832c06202b, 0x69832c06602b, 0x6b832c06e02b,
  0x6d832c07602b, 0x6e832c07a02b, 0x67833405e02d, 0x69833406602d,
  0x6a833406a02d, 0x6d833407602d, 0x6f833407e02d, 0x6a833c06a02f,
  0x6e833c07a02f, 0x6f833c07e02f, 0x70833c08202f, 0x6c8344072031,
  0x6d8344076031, 0x6e834407a031, 0x708344082031, 0x6a834c06a033,
  0x6b834c06e033, 0x6e834c07a033, 0x70834c082033, 0x6c8354072035,
  0x6d8354076035, 0x6e835407a035, 0x6d835c076037, 0x6f835c07e037,
  0x70835c082037, 0x6d8364076039, 0x6e836407a039, 0x6f836407e039,
  0x6f836c07e03b, 0x70837408203d, 0x70837c08203f, 0x54828c092043,
  0x59828c0a6043, 0x5a828c0aa043, 0x5b828c0ae043, 0x5c828c0b2043,
  0x5882940a2045, 0x5982940a6045, 0x5c82940b2045, 0x5f82940be045,
  0x6082940c2045, 0x55829c096047, 0x57829c09e047, 0x5b829c0ae047,
  0x5c829c0b2047, 0x5e829c0ba047, 0x5f829c0be047, 0x5782a409e049,
  0x5882a40a2049, 0x5a82a40aa049, 0x5b82a40ae049, 0x5d82a40b6049,
  0x6082a40c2049, 0x5682ac09a04b, 0x5882ac0a204b, 0x5982ac0a604b,
  0x5d82ac0b604b, 0x5e82ac0ba04b, 0x5782b409e04d, 0x5982b40a604d,
  0x5a82b40aa04d, 0x5d82b40b604d, 0x5f82b40be04d, 0x5a82bc0aa04f
]

private def clauses7 : List Nat := [
  0x5e82bc0ba04f, 0x5f82bc0be04f, 0x6082bc0c204f, 0x5c82c40b2051,
  0x5d82c40b6051, 0x5e82c40ba051, 0x6082c40c2051, 0x5a82cc0aa053,
  0x5b82cc0ae053, 0x5e82cc0ba053, 0x6082cc0c2053, 0x5c82d40b2055,
  0x5d82d40b6055, 0x5e82d40ba055, 0x5d82dc0b6057, 0x5f82dc0be057,
  0x6082dc0c2057, 0x5d82e40b6059, 0x5e82e40ba059, 0x5f82e40be059,
  0x5f82ec0be05b, 0x6082f40c205d, 0x6082fc0c205f, 0x62830c08a043,
  0x63830c08e043, 0x64830c092043, 0x69830c0a6043, 0x6a830c0aa043,
  0x6b830c0ae043, 0x6c830c0b2043, 0x66831409a045, 0x6883140a2045,
  0x6983140a6045, 0x6c83140b2045, 0x6f83140be045, 0x65831c096047,
  0x67831c09e047, 0x6b831c0ae047, 0x6c831c0b2047, 0x6e831c0ba047,
  0x6f831c0be047, 0x67832409e049, 0x6883240a2049, 0x6a83240aa049,
  0x6b83240ae049, 0x6d83240b6049, 0x7083240c2049, 0x66832c09a04b,
  0x68832c0a204b, 0x69832c0a604b, 0x6b832c0ae04b, 0x6d832c0b604b,
  0x6e832c0ba04b, 0x67833409e04d, 0x6983340a604d, 0x6a83340aa04d,
  0x6d83340b604d, 0x6f83340be04d, 0x6a833c0aa04f, 0x6e833c0ba04f,
  0x6f833c0be04f, 0x70833c0c204f, 0x6c83440b2051, 0x6d83440b6051,
  0x6e83440ba051, 0x7083440c2051, 0x6a834c0aa053, 0x6b834c0ae053,
  0x6e834c0ba053, 0x70834c0c2053, 0x6c83540b2055, 0x6d83540b6055,
  0x6e83540ba055, 0x6d835c0b6057, 0x6f835c0be057, 0x70835c0c2057,
  0x6d83640b6059, 0x6e83640ba059, 0x6f83640be059, 0x6f836c0be05b,
  0x7083740c205d, 0x70837c0c205f, 0x79838c0a6043, 0x7b838c0ae043,
  0x76839409a045, 0x7883940a2045, 0x7983940a6045, 0x7c83940b2045,
  0x7f83940be045, 0x8083940c2045, 0x75839c096047, 0x77839c09e047,
  0x7b839c0ae047, 0x7c839c0b2047, 0x7e839c0ba047, 0x7f839c0be047
]

private def clauses8 : List Nat := [
  0x7783a409e049, 0x7883a40a2049, 0x7a83a40aa049, 0x7b83a40ae049,
  0x7d83a40b6049, 0x8083a40c2049, 0x7683ac09a04b, 0x7883ac0a204b,
  0x7983ac0a604b, 0x7b83ac0ae04b, 0x7d83ac0b604b, 0x7e83ac0ba04b,
  0x7783b409e04d, 0x7983b40a604d, 0x7a83b40aa04d, 0x7d83b40b604d,
  0x7f83b40be04d, 0x7a83bc0aa04f, 0x7e83bc0ba04f, 0x7f83bc0be04f,
  0x8083bc0c204f, 0x7c83c40b2051, 0x7d83c40b6051, 0x7e83c40ba051,
  0x8083c40c2051, 0x7a83cc0aa053, 0x7b83cc0ae053, 0x7e83cc0ba053,
  0x8083cc0c2053, 0x7c83d40b2055, 0x7d83d40b6055, 0x7e83d40ba055,
  0x7d83dc0b6057, 0x7f83dc0be057, 0x8083dc0c2057, 0x7d83e40b6059,
  0x7e83e40ba059, 0x7f83e40be059, 0x7f83ec0be05b, 0x8083f40c205d,
  0x8083fc0c205f, 0x69830c0e6063, 0x6b830c0ee063, 0x6c830c0f2063,
  0x6883140e2065, 0x6983140e6065, 0x6c83140f2065, 0x65831c0d6067,
  0x67831c0de067, 0x6b831c0ee067, 0x6e831c0fa067, 0x6f831c0fe067,
  0x6883240e2069, 0x6a83240ea069, 0x6b83240ee069, 0x708324102069,
  0x66832c0da06b, 0x68832c0e206b, 0x69832c0e606b, 0x6b832c0ee06b,
  0x6e832c0fa06b, 0x6783340de06d, 0x6983340e606d, 0x6d83340f606d,
  0x6f83340fe06d, 0x6e833c0fa06f, 0x6c83440f2071, 0x6d83440f6071,
  0x6e83440fa071, 0x708344102071, 0x6a834c0ea073, 0x6b834c0ee073,
  0x6e834c0fa073, 0x6c83540f2075, 0x6d835c0f6077, 0x6d83640f6079,
  0x6e83640fa079, 0x6f836c0fe07b, 0x70837410207d, 0x70837c10207f,
  0x79838c0e6063, 0x7a838c0ea063, 0x7883940e2065, 0x7983940e6065,
  0x7c83940f2065, 0x7f83940fe065, 0x808394102065, 0x75839c0d6067,
  0x77839c0de067, 0x7b839c0ee067, 0x7c839c0f2067, 0x7e839c0fa067,
  0x7f839c0fe067, 0x7783a40de069, 0x7883a40e2069, 0x7a83a40ea069
]

private def clauses9 : List Nat := [
  0x7b83a40ee069, 0x7d83a40f6069, 0x8083a4102069, 0x7683ac0da06b,
  0x7883ac0e206b, 0x7983ac0e606b, 0x7b83ac0ee06b, 0x7d83ac0f606b,
  0x7e83ac0fa06b, 0x7783b40de06d, 0x7983b40e606d, 0x7a83b40ea06d,
  0x7d83b40f606d, 0x7f83b40fe06d, 0x7a83bc0ea06f, 0x7e83bc0fa06f,
  0x7f83bc0fe06f, 0x8083bc10206f, 0x7c83c40f2071, 0x7d83c40f6071,
  0x7e83c40fa071, 0x8083c4102071, 0x7a83cc0ea073, 0x7b83cc0ee073,
  0x7e83cc0fa073, 0x8083cc102073, 0x7c83d40f2075, 0x7d83d40f6075,
  0x7e83d40fa075, 0x7d83dc0f6077, 0x7f83dc0fe077, 0x8083dc102077,
  0x7d83e40f6079, 0x7e83e40fa079, 0x7f83e40fe079, 0x7f83ec0fe07b,
  0x8083f410207d, 0x8083fc10207f, 0x79838c126083, 0x7a838c12a083,
  0x7b838c12e083, 0x7c838c132083, 0x76839411a085, 0x788394122085,
  0x798394126085, 0x7c8394132085, 0x7f839413e085, 0x808394142085,
  0x75839c116087, 0x77839c11e087, 0x7b839c12e087, 0x7c839c132087,
  0x7e839c13a087, 0x7f839c13e087, 0x7783a411e089, 0x7883a4122089,
  0x7a83a412a089, 0x7b83a412e089, 0x7d83a4136089, 0x8083a4142089,
  0x7683ac11a08b, 0x7883ac12208b, 0x7983ac12608b, 0x7b83ac12e08b,
  0x7d83ac13608b, 0x7e83ac13a08b, 0x7783b411e08d, 0x7983b412608d,
  0x7a83b412a08d, 0x7d83b413608d, 0x7f83b413e08d, 0x7a83bc12a08f,
  0x7e83bc13a08f, 0x7f83bc13e08f, 0x8083bc14208f, 0x7c83c4132091,
  0x7d83c4136091, 0x7e83c413a091, 0x8083c4142091, 0x7a83cc12a093,
  0x7b83cc12e093, 0x7e83cc13a093, 0x8083cc142093, 0x7c83d4132095,
  0x7d83d4136095, 0x7e83d413a095, 0x7d83dc136097, 0x7f83dc13e097,
  0x8083dc142097, 0x7d83e4136099, 0x7e83e413a099, 0x7f83e413e099,
  0x7f83ec13e09b, 0x8083f414209d, 0x8083fc14209f, 0x7002a0140060014008
]

private def clauses10 : List Nat := [
  0x7c02a0140078014008, 0x7002c0140060018008, 0x7802c0140070018008, 0x700320140060024008,
  0x7c0320140078024008, 0x7c03c0140078038008, 0x7002e015006001c00a, 0x7c034015007802800a,
  0x80034015008002800a, 0x80038015008003000a, 0x6c030016005802000c, 0x70036016006002c00c,
  0x78036016007002c00c, 0x80038016008003000c, 0x64030017004802000e, 0x6c030017005802000e,
  0x70032017006002400e, 0x74032017006802400e, 0x70036017006002c00e, 0x7c0320180078024010,
  0x6c0340180058028010, 0x7c0340180078028010, 0xb004a0240060014008, 0xbc04a0240078014008,
  0xb004c0240060018008, 0xb804c0240070018008, 0xb00520240060024008, 0xbc0520240078024008,
  0xbc05c0240078038008, 0xb004e025006001c00a, 0xbc054025007802800a, 0xc0054025008002800a,
  0xc0058025008003000a, 0xac050026005802000c, 0xb0056026006002c00c, 0xb8056026007002c00c,
  0xc0058026008003000c, 0xa4050027004802000e, 0xac050027005802000e, 0xb0052027006002400e,
  0xb4052027006802400e, 0xb0056027006002c00e, 0xbc0520280078024010, 0xac0540280058028010,
  0xbc0540280078028010, 0x1b00ca0640060014008, 0x1bc0ca0640078014008, 0x1b00cc0640060018008,
  0x1b80cc0640070018008, 0x1b00d20640060024008, 0x1bc0d20640078024008, 0x1bc0dc0640078038008,
  0x1b00ce065006001c00a, 0x1bc0d4065007802800a, 0x1c00d4065008002800a, 0x1c00d8065008003000a,
  0x1ac0d0066005802000c, 0x1b00d6066006002c00c, 0x1b80d6066007002c00c, 0x1c00d8066008003000c,
  0x1a40d0067004802000e, 0x1ac0d0067005802000e, 0x1b00d2067006002400e, 0x1b40d2067006802400e,
  0x1b00d6067006002c00e, 0x1bc0d20680078024010, 0x1ac0d40680058028010, 0x1bc0d40680078028010,
  0x1f00ea0740060014008, 0x1fc0ea0740078014008, 0x1f00ec0740060018008, 0x1f80ec0740070018008,
  0x1f00f20740060024008, 0x1fc0f20740078024008, 0x1fc0fc0740078038008, 0x1f00ee075006001c00a,
  0x1fc0f4075007802800a, 0x2000f4075008002800a, 0x2000f8075008003000a, 0x1ec0f0076005802000c,
  0x1f00f6076006002c00c, 0x1f80f6076007002c00c, 0x2000f8076008003000c, 0x1e40f0077004802000e,
  0x1ec0f0077005802000e, 0x1f00f2077006002400e, 0x1f40f2077006802400e, 0x1f00f6077006002c00e,
  0x1fc0f20780078024010, 0x1ec0f40780058028010, 0x1fc0f40780078028010, 0x9c04a02100b8054022,
  0xbc04a02100f8054022, 0xc004a0210100054022, 0xa004c02100c0058022, 0xb804c02100f0058022
]

private def clauses11 : List Nat := [
  0xc004c0210100058022, 0xa004e02100c005c022, 0xb404e02100e805c022, 0xbc05002100f8060022,
  0xb805a02100f0074022, 0xc005a0210100074022, 0xbc05c02100f8078022, 0x9004602200a004c024,
  0xa804602200d004c024, 0xb404602200e804c024, 0x9404802200a8050024, 0xb804802200f0050024,
  0x9c04a02200b8054024, 0xa804a02200d0054024, 0xac04e02200d805c024, 0xb404e02200e805c024,
  0xac05402200d8068024, 0xb805602200f006c024, 0xb805a02200f0074024, 0x9804802300b0050026,
  0xa404802300c8050026, 0xa004c02300c0058026, 0xc004c0230100058026, 0xa405002300c8060026,
  0xa805002300d0060026, 0xb405202300e8064026, 0xc00540230100068026, 0xc005a0230100074026,
  0xb004a02400e0054028, 0xbc04a02400f8054028, 0xb004c02400e0058028, 0xb804c02400f0058028,
  0xb005202400e0064028, 0xbc05202400f8064028, 0xbc05c02400f8078028, 0xb004e02500e005c02a,
  0xbc05402500f806802a, 0xc0054025010006802a, 0xc0058025010007002a, 0xb805602600f006c02c,
  0xc0058026010007002c, 0xa405002700c806002e, 0xac05002700d806002e, 0xb005202700e006402e,
  0xb405202700e806402e, 0xb005602700e006c02e, 0xbc05202800f8064030, 0xac05402800d8068030,
  0xbc05402800f8068030, 0xdc06a03100b8054022, 0xfc06a03100f8054022, 0x10006a0310100054022,
  0xe006c03100c0058022, 0xf806c03100f0058022, 0x10006c0310100058022, 0xe006e03100c005c022,
  0xf406e03100e805c022, 0xfc07003100f8060022, 0xf807a03100f0074022, 0x10007a0310100074022,
  0xfc07c03100f8078022, 0xd006603200a004c024, 0xe806603200d004c024, 0xf406603200e804c024,
  0xd406803200a8050024, 0xf806803200f0050024, 0xdc06a03200b8054024, 0xe806a03200d0054024,
  0xec06e03200d805c024, 0xf406e03200e805c024, 0xec07403200d8068024, 0xf807603200f006c024,
  0xf807a03200f0074024, 0xd806803300b0050026, 0xe406803300c8050026, 0xe006c03300c0058026,
  0x10006c0330100058026, 0xe407003300c8060026, 0xe807003300d0060026, 0xf407203300e8064026,
  0x1000740330100068026, 0x10007a0330100074026, 0xf006a03400e0054028, 0xfc06a03400f8054028,
  0xf006c03400e0058028, 0xf806c03400f0058028, 0xf007203400e0064028, 0xfc07203400f8064028,
  0xfc07c03400f8078028, 0xf006e03500e005c02a, 0xfc07403500f806802a, 0x100074035010006802a,
  0x100078035010007002a, 0xec07003600d806002c, 0xf007603600e006c02c, 0xf807603600f006c02c
]

private def clauses12 : List Nat := [
  0x100078036010007002c, 0xe407003700c806002e, 0xec07003700d806002e, 0xf007203700e006402e,
  0xf407203700e806402e, 0xf007603700e006c02e, 0xfc07203800f8064030, 0xec07403800d8068030,
  0xfc07403800f8068030, 0x1dc0ea07100b8054022, 0x1fc0ea07100f8054022, 0x2000ea0710100054022,
  0x1e00ec07100c0058022, 0x1f80ec07100f0058022, 0x2000ec0710100058022, 0x1e00ee07100c005c022,
  0x1f40ee07100e805c022, 0x1fc0f007100f8060022, 0x1f80fa07100f0074022, 0x2000fa0710100074022,
  0x1fc0fc07100f8078022, 0x1d00e607200a004c024, 0x1e80e607200d004c024, 0x1f40e607200e804c024,
  0x1d40e807200a8050024, 0x1f80e807200f0050024, 0x1dc0ea07200b8054024, 0x1e80ea07200d0054024,
  0x1ec0ee07200d805c024, 0x1f40ee07200e805c024, 0x1ec0f407200d8068024, 0x1f80f607200f006c024,
  0x1f80fa07200f0074024, 0x1d80e807300b0050026, 0x1e40e807300c8050026, 0x1e00ec07300c0058026,
  0x2000ec0730100058026, 0x1e40f007300c8060026, 0x1e80f007300d0060026, 0x1f40f207300e8064026,
  0x2000f40730100068026, 0x2000fa0730100074026, 0x1f00ea07400e0054028, 0x1fc0ea07400f8054028,
  0x1f00ec07400e0058028, 0x1f80ec07400f0058028, 0x1f00f207400e0064028, 0x1fc0f207400f8064028,
  0x1fc0fc07400f8078028, 0x1f00ee07500e005c02a, 0x1fc0f407500f806802a, 0x2000f4075010006802a,
  0x2000f8075010007002a, 0x1f00f607600e006c02c, 0x1f80f607600f006c02c, 0x2000f8076010007002c,
  0x1e40f007700c806002e, 0x1ec0f007700d806002e, 0x1f00f207700e006402e, 0x1f40f207700e806402e,
  0x1f00f607700e006c02e, 0x1fc0f207800f8064030, 0x1ec0f407800d8068030, 0x1fc0f407800f8068030,
  0xdc06a0310138094042, 0xfc06a0310178094042, 0x10006a0310180094042, 0xe006c0310140098042,
  0xf806c0310170098042, 0x10006c0310180098042, 0xe006e031014009c042, 0xf406e031016809c042,
  0xfc07003101780a0042, 0xf807a03101700b4042, 0x10007a03101800b4042, 0xfc07c03101780b8042,
  0xd0066032012008c044, 0xe8066032015008c044, 0xf4066032016808c044, 0xd40680320128090044,
  0xf80680320170090044, 0xdc06a0320138094044, 0xe806a0320150094044, 0xec06e032015809c044,
  0xf406e032016809c044, 0xec07403201580a8044, 0xf807603201700ac044, 0xf807a03201700b4044,
  0xd80680330130090046, 0xe40680330148090046, 0xe006c0330140098046, 0x10006c0330180098046,
  0xe407003301480a0046, 0xe807003301500a0046, 0xf407203301680a4046, 0x10007403301800a8046
]

private def clauses13 : List Nat := [
  0x10007a03301800b4046, 0xf006a0340160094048, 0xfc06a0340178094048, 0xf006c0340160098048,
  0xf806c0340170098048, 0xf007203401600a4048, 0xfc07203401780a4048, 0xfc07c03401780b8048,
  0xf006e035016009c04a, 0xfc07403501780a804a, 0x10007403501800a804a, 0x10007803501800b004a,
  0xec07003601580a004c, 0xf007603601600ac04c, 0xf807603601700ac04c, 0x10007803601800b004c,
  0xe407003701480a004e, 0xec07003701580a004e, 0xf007203701600a404e, 0xf407203701680a404e,
  0xf007603701600ac04e, 0xfc07203801780a4050, 0xec07403801580a8050, 0xfc07403801780a8050,
  0x11c08a0410138094042, 0x13c08a0410178094042, 0x14008a0410180094042, 0x12008c0410140098042,
  0x13808c0410170098042, 0x14008c0410180098042, 0x12008e041014009c042, 0x13408e041016809c042,
  0x13c09004101780a0042, 0x13809a04101700b4042, 0x14009a04101800b4042, 0x13c09c04101780b8042,
  0x110086042012008c044, 0x128086042015008c044, 0x134086042016808c044, 0x1140880420128090044,
  0x1380880420170090044, 0x11c08a0420138094044, 0x12808a0420150094044, 0x12c08e042015809c044,
  0x13408e042016809c044, 0x12c09404201580a8044, 0x13809604201700ac044, 0x13809a04201700b4044,
  0x1180880430130090046, 0x1240880430148090046, 0x12008c0430140098046, 0x14008c0430180098046,
  0x12409004301480a0046, 0x12809004301500a0046, 0x13409204301680a4046, 0x14009404301800a8046,
  0x14009a04301800b4046, 0x13008a0440160094048, 0x13c08a0440178094048, 0x13008c0440160098048,
  0x13808c0440170098048, 0x13009204401600a4048, 0x13c09204401780a4048, 0x13c09c04401780b8048,
  0x13008e045016009c04a, 0x13c09404501780a804a, 0x14009404501800a804a, 0x14009804501800b004a,
  0x13009604601600ac04c, 0x13809604601700ac04c, 0x14009804601800b004c, 0x12c09004701580a004e,
  0x13009204701600a404e, 0x13409204701680a404e, 0x13009604701600ac04e, 0x12c09404801580a8050,
  0x13c09404801780a8050, 0x11c08a04101b80d4062, 0x13c08a04101f80d4062, 0x14008a04102000d4062,
  0x12008c04101c00d8062, 0x13808c04101f00d8062, 0x14008c04102000d8062, 0x12008e04101c00dc062,
  0x13408e04101e80dc062, 0x13c09004101f80e0062, 0x13809a04101f00f4062, 0x14009a04102000f4062,
  0x13c09c04101f80f8062, 0x11008604201a00cc064, 0x12808604201d00cc064, 0x13408604201e80cc064,
  0x11408804201a80d0064, 0x13808804201f00d0064, 0x11c08a04201b80d4064, 0x12808a04201d00d4064
]

private def clauses14 : List Nat := [
  0x12c08e04201d80dc064, 0x13408e04201e80dc064, 0x12c09404201d80e8064, 0x13809604201f00ec064,
  0x13809a04201f00f4064, 0x11808804301b00d0066, 0x12408804301c80d0066, 0x12008c04301c00d8066,
  0x14008c04302000d8066, 0x12409004301c80e0066, 0x12809004301d00e0066, 0x13409204301e80e4066,
  0x14009404302000e8066, 0x14009a04302000f4066, 0x13008a04401e00d4068, 0x13c08a04401f80d4068,
  0x13008c04401e00d8068, 0x13808c04401f00d8068, 0x13c09204401f80e4068, 0x13c09c04401f80f8068,
  0x13008e04501e00dc06a, 0x13c09404501f80e806a, 0x14009404502000e806a, 0x14009804502000f006a,
  0x12c09004601d80e006c, 0x13009604601e00ec06c, 0x13809604601f00ec06c, 0x14009804602000f006c,
  0x12409004701c80e006e, 0x12c09004701d80e006e, 0x13009204701e00e406e, 0x13409204701e80e406e,
  0x13009604701e00ec06e, 0x13c09204801f80e4070, 0x13c09404801f80e8070, 0x15c0aa05101b80d4062,
  0x17c0aa05101f80d4062, 0x1800aa05102000d4062, 0x1600ac05101c00d8062, 0x1780ac05101f00d8062,
  0x1800ac05102000d8062, 0x1600ae05101c00dc062, 0x1740ae05101e80dc062, 0x17c0b005101f80e0062,
  0x1780ba05101f00f4062, 0x1800ba05102000f4062, 0x17c0bc05101f80f8062, 0x1500a605201a00cc064,
  0x1680a605201d00cc064, 0x1740a605201e80cc064, 0x1540a805201a80d0064, 0x1780a805201f00d0064,
  0x15c0aa05201b80d4064, 0x1680aa05201d00d4064, 0x16c0ae05201d80dc064, 0x1740ae05201e80dc064,
  0x16c0b405201d80e8064, 0x1780b605201f00ec064, 0x1780ba05201f00f4064, 0x1580a805301b00d0066,
  0x1640a805301c80d0066, 0x1600ac05301c00d8066, 0x1800ac05302000d8066, 0x1640b005301c80e0066,
  0x1680b005301d00e0066, 0x1740b205301e80e4066, 0x1800b405302000e8066, 0x1800ba05302000f4066,
  0x1700aa05401e00d4068, 0x17c0aa05401f80d4068, 0x1700ac05401e00d8068, 0x1780ac05401f00d8068,
  0x1700b205401e00e4068, 0x17c0b205401f80e4068, 0x17c0bc05401f80f8068, 0x1700ae05501e00dc06a,
  0x17c0b405501f80e806a, 0x1800b405502000e806a, 0x1800b805502000f006a, 0x16c0b005601d80e006c,
  0x1700b605601e00ec06c, 0x1780b605601f00ec06c, 0x1800b805602000f006c, 0x1640b005701c80e006e,
  0x16c0b005701d80e006e, 0x1700b205701e00e406e, 0x1740b205701e80e406e, 0x1700b605701e00ec06e,
  0x17c0b205801f80e4070, 0x16c0b405801d80e8070, 0x17c0b405801f80e8070, 0x15c0aa0510238114082,
  0x17c0aa0510278114082, 0x1800aa0510280114082, 0x1600ac0510240118082, 0x1780ac0510270118082
]

private def clauses15 : List Nat := [
  0x1800ac0510280118082, 0x1600ae051024011c082, 0x1740ae051026811c082, 0x17c0b00510278120082,
  0x1780ba0510270134082, 0x1800ba0510280134082, 0x17c0bc0510278138082, 0x1500a6052022010c084,
  0x1680a6052025010c084, 0x1740a6052026810c084, 0x1540a80520228110084, 0x1780a80520270110084,
  0x15c0aa0520238114084, 0x1680aa0520250114084, 0x16c0ae052025811c084, 0x1740ae052026811c084,
  0x16c0b40520258128084, 0x1780b6052027012c084, 0x1780ba0520270134084, 0x1580a80530230110086,
  0x1640a80530248110086, 0x1600ac0530240118086, 0x1800ac0530280118086, 0x1640b00530248120086,
  0x1680b00530250120086, 0x1740b20530268124086, 0x1800b40530280128086, 0x1800ba0530280134086,
  0x1700aa0540260114088, 0x17c0aa0540278114088, 0x1700ac0540260118088, 0x1780ac0540270118088,
  0x1700b20540260124088, 0x17c0b20540278124088, 0x17c0bc0540278138088, 0x1700ae055026011c08a,
  0x17c0b4055027812808a, 0x1800b4055028012808a, 0x1800b8055028013008a, 0x16c0b0056025812008c,
  0x1700b6056026012c08c, 0x1780b6056027012c08c, 0x1800b8056028013008c, 0x1640b0057024812008e,
  0x16c0b0057025812008e, 0x1700b2057026012408e, 0x1740b2057026812408e, 0x1700b6057026012c08e,
  0x17c0b20580278124090, 0x16c0b40580258128090, 0x17c0b40580278128090, 0x19c0ca0610238114082,
  0x1bc0ca0610278114082, 0x1c00ca0610280114082, 0x1a00cc0610240118082, 0x1b80cc0610270118082,
  0x1c00cc0610280118082, 0x1a00ce061024011c082, 0x1b40ce061026811c082, 0x1bc0d00610278120082,
  0x1b80da0610270134082, 0x1c00da0610280134082, 0x1bc0dc0610278138082, 0x1900c6062022010c084,
  0x1a80c6062025010c084, 0x1b40c6062026810c084, 0x1940c80620228110084, 0x1b80c80620270110084,
  0x19c0ca0620238114084, 0x1a80ca0620250114084, 0x1ac0ce062025811c084, 0x1b40ce062026811c084,
  0x1ac0d40620258128084, 0x1b80d6062027012c084, 0x1b80da0620270134084, 0x1980c80630230110086,
  0x1a40c80630248110086, 0x1a00cc0630240118086, 0x1c00cc0630280118086, 0x1a40d00630248120086,
  0x1a80d00630250120086, 0x1b40d20630268124086, 0x1c00d40630280128086, 0x1c00da0630280134086,
  0x1b00ca0640260114088, 0x1bc0ca0640278114088, 0x1b00cc0640260118088, 0x1b80cc0640270118088,
  0x1b00d20640260124088, 0x1bc0d20640278124088, 0x1bc0dc0640278138088, 0x1b00ce065026011c08a,
  0x1bc0d4065027812808a, 0x1c00d4065028012808a, 0x1c00d8065028013008a, 0x1ac0d0066025812008c
]

private def clauses16 : List Nat := [
  0x1c00d8066028013008c, 0x1a40d0067024812008e, 0x1ac0d0067025812008e, 0x1b00d2067026012408e,
  0x1b40d2067026812408e, 0x1b00d6067026012c08e, 0x1bc0d20680278124090, 0x1ac0d40680258128090,
  0x1bc0d40680278128090, 0x19c0ca06102b81540a2, 0x1bc0ca06102f81540a2, 0x1c00ca06103001540a2,
  0x1a00cc06102c01580a2, 0x1b80cc06102f01580a2, 0x1c00cc06103001580a2, 0x1a00ce06102c015c0a2,
  0x1b40ce06102e815c0a2, 0x1bc0d006102f81600a2, 0x1b80da06102f01740a2, 0x1c00da06103001740a2,
  0x1bc0dc06102f81780a2, 0x1900c606202a014c0a4, 0x1a80c606202d014c0a4, 0x1b40c606202e814c0a4,
  0x1940c806202a81500a4, 0x1b80c806202f01500a4, 0x19c0ca06202b81540a4, 0x1a80ca06202d01540a4,
  0x1ac0ce06202d815c0a4, 0x1b40ce06202e815c0a4, 0x1ac0d406202d81680a4, 0x1b80d606202f016c0a4,
  0x1b80da06202f01740a4, 0x1980c806302b01500a6, 0x1a40c806302c81500a6, 0x1a00cc06302c01580a6,
  0x1c00cc06303001580a6, 0x1a40d006302c81600a6, 0x1a80d006302d01600a6, 0x1b40d206302e81640a6,
  0x1c00d406303001680a6, 0x1c00da06303001740a6, 0x1b00ca06402e01540a8, 0x1bc0ca06402f81540a8,
  0x1b00cc06402e01580a8, 0x1b80cc06402f01580a8, 0x1b00d206402e01640a8, 0x1bc0d206402f81640a8,
  0x1bc0dc06402f81780a8, 0x1b00ce06502e015c0aa, 0x1bc0d406502f81680aa, 0x1c00d406503001680aa,
  0x1c00d806503001700aa, 0x1ac0d006602d81600ac, 0x1b00d606602e016c0ac, 0x1b80d606602f016c0ac,
  0x1c00d806603001700ac, 0x1a40d006702c81600ae, 0x1ac0d006702d81600ae, 0x1b00d206702e01640ae,
  0x1b40d206702e81640ae, 0x1b00d606702e016c0ae, 0x1bc0d206802f81640b0, 0x1ac0d406802d81680b0,
  0x1bc0d406802f81680b0, 0x1dc0ea07102b81540a2, 0x1fc0ea07102f81540a2, 0x2000ea07103001540a2,
  0x1e00ec07102c01580a2, 0x1f80ec07102f01580a2, 0x2000ec07103001580a2, 0x1e00ee07102c015c0a2,
  0x1f40ee07102e815c0a2, 0x1fc0f007102f81600a2, 0x1f80fa07102f01740a2, 0x2000fa07103001740a2,
  0x1fc0fc07102f81780a2, 0x1d00e607202a014c0a4, 0x1e80e607202d014c0a4, 0x1f40e607202e814c0a4,
  0x1d40e807202a81500a4, 0x1f80e807202f01500a4, 0x1dc0ea07202b81540a4, 0x1e80ea07202d01540a4,
  0x1ec0ee07202d815c0a4, 0x1f40ee07202e815c0a4, 0x1ec0f407202d81680a4, 0x1f80f607202f016c0a4,
  0x1f80fa07202f01740a4, 0x1d80e807302b01500a6, 0x1e40e807302c81500a6, 0x1e00ec07302c01580a6,
  0x2000ec07303001580a6, 0x1e40f007302c81600a6, 0x1e80f007302d01600a6, 0x1f40f207302e81640a6
]

private def clauses17 : List Nat := [
  0x2000f407303001680a6, 0x2000fa07303001740a6, 0x1f00ea07402e01540a8, 0x1fc0ea07402f81540a8,
  0x1f00ec07402e01580a8, 0x1f80ec07402f01580a8, 0x1f00f207402e01640a8, 0x1fc0f207402f81640a8,
  0x1fc0fc07402f81780a8, 0x1f00ee07502e015c0aa, 0x1fc0f407502f81680aa, 0x2000f407503001680aa,
  0x2000f807503001700aa, 0x1ec0f007602d81600ac, 0x1f00f607602e016c0ac, 0x1f80f607602f016c0ac,
  0x2000f807603001700ac, 0x1e40f007702c81600ae, 0x1ec0f007702d81600ae, 0x1f00f207702e01640ae,
  0x1f40f207702e81640ae, 0x1f00f607702e016c0ae, 0x1fc0f207802f81640b0, 0x1ec0f407802d81680b0,
  0x1fc0f407802f81680b0, 0x1dc0ea07103381940c2, 0x1fc0ea07103781940c2, 0x2000ea07103801940c2,
  0x1e00ec07103401980c2, 0x1f80ec07103701980c2, 0x2000ec07103801980c2, 0x1e00ee071034019c0c2,
  0x1f40ee071036819c0c2, 0x1fc0f007103781a00c2, 0x1f80fa07103701b40c2, 0x2000fa07103801b40c2,
  0x1fc0fc07103781b80c2, 0x1d00e6072032018c0c4, 0x1e80e6072035018c0c4, 0x1f40e6072036818c0c4,
  0x1d40e807203281900c4, 0x1f80e807203701900c4, 0x1dc0ea07203381940c4, 0x1e80ea07203501940c4,
  0x1ec0ee072035819c0c4, 0x1f40ee072036819c0c4, 0x1ec0f407203581a80c4, 0x1f80f607203701ac0c4,
  0x1f80fa07203701b40c4, 0x1d80e807303301900c6, 0x1e40e807303481900c6, 0x1e00ec07303401980c6,
  0x2000ec07303801980c6, 0x1e40f007303481a00c6, 0x1e80f007303501a00c6, 0x1f40f207303681a40c6,
  0x2000f407303801a80c6, 0x2000fa07303801b40c6, 0x1f00ea07403601940c8, 0x1fc0ea07403781940c8,
  0x1f00ec07403601980c8, 0x1f80ec07403701980c8, 0x1f00f207403601a40c8, 0x1fc0f207403781a40c8,
  0x1fc0fc07403781b80c8, 0x1f00ee075036019c0ca, 0x1fc0f407503781a80ca, 0x2000f407503801a80ca,
  0x2000f807503801b00ca, 0x1ec0f007603581a00cc, 0x1f80f607603701ac0cc, 0x2000f807603801b00cc,
  0x1e40f007703481a00ce, 0x1ec0f007703581a00ce, 0x1f40f207703681a40ce, 0x1fc0f207803781a40d0,
  0x1ec0f407803581a80d0, 0x1fc0f407803781a80d0, 0x9404801500a0014008, 0x9804801600a0018008,
  0xa404801900a0024008, 0xb004801c00a0030008, 0xb804801e00a0038008, 0xbc04801f00a003c008,
  0x9c04a01700a801c00a, 0xa804a01a00a802800a, 0xb004a01c00a803000a, 0xbc04a01f00a803c00a,
  0xc004a02000a804000a, 0xa004c01800b002000c, 0xac04c01b00b002c00c, 0xb004c01c00b003000c,
  0xb804c01e00b003800c, 0xc004c02000b004000c, 0xa004e01800b802000e, 0xa404e01900b802400e
]

private def clauses18 : List Nat := [
  0xac04e01b00b802c00e, 0xb004e01c00b803000e, 0xb404e01d00b803400e, 0xa405001900c0024010,
  0xa805001a00c0028010, 0xac05001b00c002c010, 0xbc05001f00c003c010, 0xb005201c00c8030012,
  0xb405201d00c8034012, 0xbc05201f00c803c012, 0xac05401b00d002c014, 0xbc05401f00d003c014,
  0xc005402000d0040014, 0xb005601c00d8030016, 0xb805601e00d8038016, 0xc005802000e0040018,
  0xb805a01e00e803801a, 0xc005a02000e804001a, 0xbc05c01f00f003c01c, 0x1d80e801600a0018008,
  0x1e40e801900a0024008, 0x1f00e801c00a0030008, 0x1f80e801e00a0038008, 0x1fc0e801f00a003c008,
  0x1dc0ea01700a801c00a, 0x1e80ea01a00a802800a, 0x1f00ea01c00a803000a, 0x1fc0ea01f00a803c00a,
  0x2000ea02000a804000a, 0x1e00ec01800b002000c, 0x1ec0ec01b00b002c00c, 0x1f00ec01c00b003000c,
  0x1f80ec01e00b003800c, 0x2000ec02000b004000c, 0x1e00ee01800b802000e, 0x1e40ee01900b802400e,
  0x1ec0ee01b00b802c00e, 0x1f00ee01c00b803000e, 0x1f40ee01d00b803400e, 0x1e40f001900c0024010,
  0x1e80f001a00c0028010, 0x1ec0f001b00c002c010, 0x1fc0f001f00c003c010, 0x1f00f201c00c8030012,
  0x1f40f201d00c8034012, 0x1fc0f201f00c803c012, 0x1ec0f401b00d002c014, 0x1fc0f401f00d003c014,
  0x2000f402000d0040014, 0x1f00f601c00d8030016, 0x1f80f601e00d8038016, 0x2000f802000e0040018,
  0x1f80fa01e00e803801a, 0x2000fa02000e804001a, 0x1fc0fc01f00f003c01c, 0x1d40e80650320014008,
  0x1d80e80660320018008, 0x1e40e80690320024008, 0x1f00e806c0320030008, 0x1f80e806e0320038008,
  0x1fc0e806f032003c008, 0x1dc0ea067032801c00a, 0x1e80ea06a032802800a, 0x1f00ea06c032803000a,
  0x1fc0ea06f032803c00a, 0x2000ea070032804000a, 0x1e00ec068033002000c, 0x1ec0ec06b033002c00c,
  0x1f00ec06c033003000c, 0x1f80ec06e033003800c, 0x2000ec070033004000c, 0x1e00ee068033802000e,
  0x1e40ee069033802400e, 0x1ec0ee06b033802c00e, 0x1f00ee06c033803000e, 0x1f40ee06d033803400e,
  0x1e40f00690340024010, 0x1e80f006a0340028010, 0x1ec0f006b034002c010, 0x1fc0f006f034003c010,
  0x1f00f206c0348030012, 0x1f40f206d0348034012, 0x1fc0f206f034803c012, 0x1ec0f406b035002c014,
  0x1fc0f406f035003c014, 0x2000f40700350040014, 0x1f00f606c0358030016, 0x1f80f606e0358038016,
  0x2000f80700360040018, 0x1f80fa06e036803801a, 0x2000fa070036804001a, 0x1fc0fc06f037003c01c,
  0xd80620260108058022, 0xdc062027010805c022, 0xe00620280108060022, 0xf406202d0108074022
]

private def clauses19 : List Nat := [
  0xf806202e0108078022, 0xfc06202f010807c022, 0x1000620300108080022, 0xcc064023011004c024,
  0xd00640240110050024, 0xd40640250110054024, 0xdc064027011005c024, 0xe806402a0110068024,
  0xec06402b011006c024, 0xf406402d0110074024, 0xf806402e0110078024, 0xd00660240118050026,
  0xd80660260118058026, 0xe40660290118064026, 0xe806602a0118068026, 0xf406602d0118074026,
  0x1000660300118080026, 0xd80680260120058028, 0xe40680290120064028, 0xf006802c0120070028,
  0xf806802e0120078028, 0xfc06802f012007c028, 0xdc06a027012805c02a, 0xe806a02a012806802a,
  0xf006a02c012807002a, 0xfc06a02f012807c02a, 0x10006a030012808002a, 0xe006c028013006002c,
  0xec06c02b013006c02c, 0xf006c02c013007002c, 0xf806c02e013007802c, 0x10006c030013008002c,
  0xe006e028013806002e, 0xe406e029013806402e, 0xec06e02b013806c02e, 0xf006e02c013807002e,
  0xf406e02d013807402e, 0xe807002a0140068030, 0xf007202c0148070032, 0xf407202d0148074032,
  0xfc07202f014807c032, 0xec07402b015006c034, 0xfc07402f015007c034, 0x1000740300150080034,
  0xf007602c0158070036, 0xf807602e0158078036, 0x1000780300160080038, 0xf807a02e016807803a,
  0x10007a030016808003a, 0x1140820350188094042, 0x1180820360188098042, 0x11c082037018809c042,
  0x12008203801880a0042, 0x13408203d01880b4042, 0x13808203e01880b8042, 0x13c08203f01880bc042,
  0x14008204001880c0042, 0x10c084033019008c044, 0x1100840340190090044, 0x1140840350190094044,
  0x11c084037019009c044, 0x12808403a01900a8044, 0x13408403d01900b4044, 0x13808403e01900b8044,
  0x1100860340198090046, 0x1180860360198098046, 0x12008603801980a0046, 0x12408603901980a4046,
  0x12808603a01980a8046, 0x13408603d01980b4046, 0x14008604001980c0046, 0x11408803501a0094048,
  0x11808803601a0098048, 0x12408803901a00a4048, 0x13008803c01a00b0048, 0x13808803e01a00b8048,
  0x13c08803f01a00bc048, 0x11c08a03701a809c04a, 0x12808a03a01a80a804a, 0x13008a03c01a80b004a,
  0x14008a04001a80c004a, 0x12008c03801b00a004c, 0x12c08c03b01b00ac04c, 0x13008c03c01b00b004c,
  0x13808c03e01b00b804c, 0x12008e03801b80a004e, 0x12408e03901b80a404e, 0x12c08e03b01b80ac04e,
  0x13008e03c01b80b004e, 0x13408e03d01b80b404e, 0x12409003901c00a4050, 0x12c09003b01c00ac050,
  0x13c09003f01c00bc050, 0x13009203c01c80b0052, 0x13409203d01c80b4052, 0x13c09203f01c80bc052
]

private def clauses20 : List Nat := [
  0x12c09403b01d00ac054, 0x13c09403f01d00bc054, 0x14009404001d00c0054, 0x13009603c01d80b0056,
  0x13809603e01d80b8056, 0x14009804001e00c0058, 0x13809a03e01e80b805a, 0x14009a04001e80c005a,
  0x1540a204502080d4062, 0x1580a204602080d8062, 0x15c0a204702080dc062, 0x1600a204802080e0062,
  0x1740a204d02080f4062, 0x1780a204e02080f8062, 0x17c0a204f02080fc062, 0x1800a20500208100062,
  0x14c0a404302100cc064, 0x1540a404502100d4064, 0x15c0a404702100dc064, 0x1780a404e02100f8064,
  0x1500a604402180d0066, 0x1580a604602180d8066, 0x1600a604802180e0066, 0x1640a604902180e4066,
  0x1680a604a02180e8066, 0x1740a604d02180f4066, 0x1800a60500218100066, 0x1540a804502200d4068,
  0x1580a804602200d8068, 0x17c0a804f02200fc068, 0x15c0aa04702280dc06a, 0x1680aa04a02280e806a,
  0x16c0ac04b02300ec06c, 0x1700ac04c02300f006c, 0x1780ac04e02300f806c, 0x1800ac050023010006c,
  0x1600ae04802380e006e, 0x1640ae04902380e406e, 0x16c0ae04b02380ec06e, 0x1700ae04c02380f006e,
  0x1700b204c02480f0072, 0x17c0b204f02480fc072, 0x16c0b404b02500ec074, 0x17c0b404f02500fc074,
  0x1940c20550288114082, 0x1980c20560288118082, 0x19c0c2057028811c082, 0x1a00c20580288120082,
  0x1b40c205d0288134082, 0x1b80c205e0288138082, 0x1bc0c205f028813c082, 0x1c00c20600288140082,
  0x18c0c4053029010c084, 0x1900c40540290110084, 0x1940c40550290114084, 0x19c0c4057029011c084,
  0x1a80c405a0290128084, 0x1ac0c405b029012c084, 0x1b40c405d0290134084, 0x1b80c405e0290138084,
  0x1900c60540298110086, 0x1980c60560298118086, 0x1a00c60580298120086, 0x1a40c60590298124086,
  0x1a80c605a0298128086, 0x1b40c605d0298134086, 0x1c00c60600298140086, 0x1940c805502a0114088,
  0x1980c805602a0118088, 0x1a40c805902a0124088, 0x1b00c805c02a0130088, 0x1b80c805e02a0138088,
  0x1bc0c805f02a013c088, 0x1a80ca05a02a812808a, 0x1b00ca05c02a813008a, 0x1bc0ca05f02a813c08a,
  0x1c00ca06002a814008a, 0x1ac0cc05b02b012c08c, 0x1c00cc06002b014008c, 0x1a00ce05802b812008e,
  0x1a40ce05902b812408e, 0x1ac0ce05b02b812c08e, 0x1b00ce05c02b813008e, 0x1b40ce05d02b813408e,
  0x1a40d005902c0124090, 0x1ac0d005b02c012c090, 0x1bc0d005f02c013c090, 0x1b00d205c02c8130092,
  0x1b40d205d02c8134092, 0x1bc0d205f02c813c092, 0x1ac0d405b02d012c094, 0x1bc0d405f02d013c094,
  0x1c00d406002d0140094, 0x1b00d605c02d8130096, 0x1b80d605e02d8138096, 0x1c00d806002e0140098
]

private def clauses21 : List Nat := [
  0x1b80da05e02e813809a, 0x1c00da06002e814009a, 0x1bc0dc05f02f013c09c, 0x1d40e206503081540a2,
  0x1d80e206603081580a2, 0x1dc0e2067030815c0a2, 0x1e00e206803081600a2, 0x1f40e206d03081740a2,
  0x1f80e206e03081780a2, 0x1fc0e206f030817c0a2, 0x2000e207003081800a2, 0x1cc0e4063031014c0a4,
  0x1d00e406403101500a4, 0x1d40e406503101540a4, 0x1dc0e4067031015c0a4, 0x1e80e406a03101680a4,
  0x1ec0e406b031016c0a4, 0x1f40e406d03101740a4, 0x1f80e406e03101780a4, 0x1d00e606403181500a6,
  0x1d80e606603181580a6, 0x1e00e606803181600a6, 0x1e40e606903181640a6, 0x1e80e606a03181680a6,
  0x1f40e606d03181740a6, 0x2000e607003181800a6, 0x1d40e806503201540a8, 0x1d80e806603201580a8,
  0x1e40e806903201640a8, 0x1f00e806c03201700a8, 0x1f80e806e03201780a8, 0x1fc0e806f032017c0a8,
  0x1dc0ea067032815c0aa, 0x1e80ea06a03281680aa, 0x1f00ea06c03281700aa, 0x1fc0ea06f032817c0aa,
  0x2000ea07003281800aa, 0x1e00ec06803301600ac, 0x1ec0ec06b033016c0ac, 0x1f00ec06c03301700ac,
  0x1f80ec06e03301780ac, 0x2000ec07003301800ac, 0x1e00ee06803381600ae, 0x1f00ee06c03381700ae,
  0x1f40ee06d03381740ae, 0x1e40f006903401640b0, 0x1e80f006a03401680b0, 0x1ec0f006b034016c0b0,
  0x1fc0f006f034017c0b0, 0x1f40f206d03481740b2, 0x1fc0f206f034817c0b2, 0x1ec0f406b035016c0b4,
  0x1fc0f406f035017c0b4, 0x2000f407003501800b4, 0x1f80f606e03581780b6, 0x2000f807003601800b8,
  0x1f80fa06e03681780ba, 0x2000fa07003681800ba, 0x1fc0fc06f037017c0bc, 0x14006102,
  0x81803400a104, 0x82800c00e106, 0x41c022008, 0x838044012108,
  0x838420020008, 0x42400e00a, 0x84801c01610a, 0x85803c01a10c,
  0x86802401e10e, 0x87802c022110, 0x88844803c012, 0x898450040014,
  0x8a8458030016, 0x8b8460024018, 0x8c846803801a, 0x8d847002c01c,
  0x8e847802801e, 0x8f8480034020, 0x48404a022, 0x1c006128,
  0x94800c00a12a, 0x95802c00e12c, 0x4b401e008, 0x96803c01212e,
  0x978044016130, 0x4c400a00c, 0x98801401a132, 0x99803401e134,
  0x9a8024022136, 0x9b84e0030012, 0x9c84e803c014, 0x9d84f0038016,
  0x9e84f802c018, 0x9f850004001a, 0xa0850803401c, 0xa1851002401e
]

private def clauses22 : List Nat := [
  0xa28518028020, 0x51c04e022, 0xa3809c046148, 0x524046024,
  0x2400614e, 0xa7804400a150, 0xa8803c00e152, 0xa9800c012154,
  0xaa8034016156, 0xaa855801800a, 0xab802c01a158, 0xab856001400c,
  0xac801c01e15a, 0xad801402215c, 0xae8578034012, 0xaf858002c014,
  0xb08588028016, 0xb18590040018, 0xb2859802401a, 0x59c03e01c,
  0xb385a003c01c, 0xb485a803801e, 0xb585b0030020, 0x5b4052022,
  0xb680a404616e, 0xb685b8050022, 0x5bc062024, 0xb785c0060024,
  0x5c405e026, 0x2c006174, 0xba801c00a176, 0xbb804400e178,
  0x5e401a008, 0xbc803401217a, 0xbd802401617c, 0xbe800c01a17e,
  0x5fc00a00e, 0x3c0061c0, 0xe0802400a1c2, 0xe1803400e1c4,
  0xe2801c0121c6, 0x71c00a00a, 0xe380140161c8, 0xe4804401a1ca,
  0xe5802c01e1cc, 0xe6800c0221ce, 0xe78740040012, 0xe88748038014,
  0xe9875003c016, 0xea8758028018, 0xeb876003001a, 0xec876802401c,
  0xed877003401e, 0xee877802c020, 0xef80bc0461e0, 0x784052024,
  0x1c6022, 0x38c04620c, 0x8301c4022, 0x8341ca024,
  0x106839404a20e, 0x10688381c8024, 0x83c1ce026, 0x107839c04e210,
  0x10788401cc026, 0x8441d2028, 0x10883a4052212, 0x10888481d0028,
  0x84c1d602a, 0x10983ac056214, 0x10988501d402a, 0x8541da02c,
  0x14006232, 0x119803400a234, 0x11a800c00e236, 0x11b8044012238,
  0x11b88e0020008, 0x8e400e00a, 0x11c801c01623a, 0x11d803c01a23c,
  0x11e802401e23e, 0x11f802c022240, 0x120890803c012, 0x1218910040014,
  0x1228918030016, 0x1238920024018, 0x124892803801a, 0x125893002c01c,
  0x126893802801e, 0x1278940034020, 0x9441ca022, 0x1c006258,
  0x12c800c00a25a, 0x12d802c00e25c, 0x12e803c01225e, 0x12e897801c008
]

private def clauses23 : List Nat := [
  0x12f8044016260, 0x98400a00c, 0x130801401a262, 0x131803401e264,
  0x1328024022266, 0x13389a0030012, 0x13489a803c014, 0x13589b0038016,
  0x13689b802c018, 0x13789c004001a, 0x13889c803401c, 0x13989d002401e,
  0x13a89d8028020, 0x9dc1ce022, 0x13b839c046278, 0x9e41c6024,
  0x2400627e, 0x13f804400a280, 0x140803c00e282, 0x141800c012284,
  0x1428034016286, 0x1428a1801800a, 0x143802c01a288, 0x1438a2001400c,
  0x144801c01e28a, 0x145801402228c, 0x1468a38034012, 0x1478a4002c014,
  0x1488a48028016, 0x1498a50040018, 0x14a8a5802401a, 0x14b8a6003c01c,
  0x14c8a6803801e, 0x14d8a70030020, 0xa741d2022, 0x14e83a404629e,
  0xa7c1e2024, 0x14f8a801e0024, 0x1508a881dc026, 0xa8c1c6028,
  0x2c0062a4, 0x152801c00a2a6, 0x153804400e2a8, 0x15480340122aa,
  0x15580240162ac, 0x156800c01a2ae, 0x157801401e2b0, 0x158803c0222b2,
  0x1598ad002c012, 0x15a8ad8024014, 0x15b8ae0034016, 0x15c8ae8038018,
  0x15d8af002801a, 0x15e8af804001c, 0x15f8b0003001e, 0x1608b0803c020,
  0x16183ac0462c4, 0xb141ce024, 0x3c0062f0, 0x178802400a2f2,
  0x179803400e2f4, 0x17a801c0122f6, 0xbdc00a00a, 0x8c00633c,
  0x19e809400a33e, 0x19f809c00e340, 0xd04052008, 0x94006362,
  0x1b180b400a364, 0x1b2808c00e366, 0xd9c062008, 0x1b380c4012368,
  0xda404e00a, 0x1b4809c01636a, 0x1b48da804c00a, 0xdac05e00c,
  0x9c006388, 0x1c4808c00a38a, 0x1c580ac00e38c, 0xe3405e008,
  0x1c680bc01238e, 0x1c68e3805c008, 0xe3c06200a, 0x1c780c4016390,
  0x1c78e4006000a, 0xe4404a00c, 0x1c88e4804800c, 0xe4c05a00e,
  0x1c980b401e394, 0xe54052010, 0x1ca80a4022396, 0x1cb8e60070012,
  0x1cc80fc02a39a, 0x1cd8e70078016, 0x1ce8e7806c018, 0x1cf81040363a0
]

private def clauses24 : List Nat := [
  0x1d08e8807401c, 0x1d18e9006401e, 0x1d28e98068020, 0x1d3801c0463a8,
  0xea4006024, 0xa40063ae, 0x1d780c400a3b0, 0x1d880bc00e3b2,
  0xecc046008, 0x1d9808c0123b4, 0x1d98ed0044008, 0xed405a00a,
  0x1da80b40163b6, 0x1da8ed805800a, 0xedc05600c, 0x1db80ac01a3b8,
  0x1db8ee005400c, 0xee404e00e, 0x1dc8ee804c00e, 0xeec04a010,
  0x1dd8ef0048010, 0x1de8ef8074012, 0x1df8f0006c014, 0x1e08f08068016,
  0x1e18f10080018, 0xf1406601a, 0x1e280cc0363c6, 0xf1c07e01c,
  0x1e38f2007c01c, 0xf2407a01e, 0xac0063d4, 0x1ea809c00a3d6,
  0x1eb80c400e3d8, 0xf6405a008, 0x1ec80b40123da, 0xf6c05200a,
  0x1ed80a40163dc, 0x1ed8f7005000a, 0xf7404600c, 0x1ee8f7804400c,
  0x1ef8f8004800e, 0xf8405e010, 0xb40063fa, 0x1fd80bc00a3fc,
  0x1fe809400e3fe, 0xffc056008, 0x1ff80ac012400, 0x1ff9000054008,
  0x100404600a, 0x200808c016402, 0x200900804400a, 0x100c05200c,
  0x20180a401a404, 0x201901005000c, 0x101406200e, 0xbc006420,
  0x21080a400a422, 0x21180b400e424, 0x109404e008, 0x212809c012426,
  0x212909804c008, 0x109c04a00a, 0x2138094016428, 0x21390a004800a,
  0x10a406200c, 0x21480c401a42a, 0x21490a806000c, 0x10ac05600e,
  0x21580ac01e42c, 0x21590b005400e, 0x10b4046010, 0x216808c02242e,
  0x21690b8044010, 0x21790c0080012, 0x10c407a014, 0x21880f402a432,
  0x21990d007c016, 0x21a90d8068018, 0x21b90e007001a, 0x21c90e806401c,
  0x21d90f007401e, 0x10f406e020, 0xc4006446, 0x22380ac00a448,
  0x22480a400e44a, 0x112c04a008, 0x225809401244c, 0x2259130048008,
  0x113405e00a, 0x22680bc01644e, 0x226913805c00a, 0x113c04e00c,
  0x227809c01a450, 0x227914004c00c, 0x114404600e, 0x228808c01e452
]

private def clauses25 : List Nat := [
  0x228914804400e, 0x114c05a010, 0x22980b4022454, 0x2299150058010,
  0x22a9158078012, 0x22b80e402a458, 0x22b9160070014, 0x22c9168080016,
  0x22d9170074018, 0x22e917807c01a, 0x22f918006801c, 0x23080dc03e462,
  0x230918806c01e, 0x23180cc042464, 0x2319190064020, 0x1194022022,
  0x2329198020022, 0x119c016024, 0x8c00646c, 0x236809400a46e,
  0x237809c00e470, 0x11c4052008, 0x9c0064b8, 0x25c808c00a4ba,
  0x25d80ac00e4bc, 0x25e80bc0124be, 0x12fc06200a, 0xa40064de,
  0x26f80c400a4e0, 0x27080bc00e4e2, 0x138c046008, 0x271808c0124e4,
  0x139405a00a, 0x27280b40164e6, 0x139c05600c, 0x27393a005400c,
  0x13a404e00e, 0xac006504, 0x282809c00a506, 0x28380c400e508,
  0x142405a008, 0x2849428058008, 0x142c05200a, 0xbc006550,
  0x2a880a400a552, 0x2a980b400e554, 0x155404e008, 0x2aa955804c008,
  0x2ab8094016558, 0x2ac80c401a55a, 0x2ad957005400e, 0x2ae9578044010,
  0x2af9580080012, 0x2b080f402a562, 0x2b1959007c016, 0x2b29598068018,
  0x2b395a007001a, 0x2b495a806401c, 0x2b595b007401e, 0x2b695b806c020,
  0x15bc09e022, 0xc4006576, 0x2bb80ac00a578, 0x2bc80a400e57a,
  0x15ec04a008, 0x2bd809401257c, 0x15f405e00a, 0x10c00659c,
  0x2ce811400a59e, 0x2cf811c00e5a0, 0x1684092008, 0x1140065c2,
  0x2e1813400a5c4, 0x2e2810c00e5c6, 0x2e381440125c8, 0x2e4811c0165ca,
  0x2e4972808c00a, 0x172c09e00c, 0x2e5813c01a5cc, 0x2e6973809000e,
  0x173c096010, 0x11c0065e8, 0x2f4810c00a5ea, 0x2f5812c00e5ec,
  0x2f6813c0125ee, 0x17bc0a200a, 0x2f781440165f0, 0x2f8811401a5f2,
  0x2f897c808800c, 0x17cc09a00e, 0x12400660e, 0x307814400a610,
  0x308813c00e612, 0x309810c012614, 0x3099850084008, 0x185409a00a
]

private def clauses26 : List Nat := [
  0x30a8134016616, 0x30a985809800a, 0x185c09600c, 0x30b812c01a618,
  0x30b986009400c, 0x186408e00e, 0x30c986808c00e, 0x30d9870088010,
  0x30e98780b4012, 0x30f815c02a620, 0x30f98800ac014, 0x31098880a8016,
  0x31198900c0018, 0x312814c036626, 0x31298980a401a, 0x189c0be01c,
  0x31398a00bc01c, 0x31498a80b801e, 0x18ac0b2020, 0x12c006634,
  0x31a811c00a636, 0x31b814400e638, 0x18e409a008, 0x31c813401263a,
  0x18ec09200a, 0x13400665a, 0x32d813c00a65c, 0x32e811400e65e,
  0x32f812c012660, 0x198408600a, 0x330998808400a, 0x198c09200c,
  0x331999009000c, 0x19940a200e, 0x13c006680, 0x340812400a682,
  0x341813400e684, 0x1a1408e008, 0x342811c012686, 0x3429a1808c008,
  0x1a1c08a00a, 0x3438114016688, 0x3439a2008800a, 0x1a240a200c,
  0x3449a280a000c, 0x1a2c09600e, 0x1440066a6, 0x353812c00a6a8,
  0x354812400e6aa, 0x35581140126ac, 0x1ab409e00a, 0x356813c0166ae,
  0x357811c01a6b0, 0x1ac408600e, 0x358810c01e6b2, 0x1acc09a010,
  0x1140066f2, 0x379813400a6f4, 0x37a810c00e6f6, 0x37b81440126f8,
  0x37c811c0166fa, 0x37d813c01a6fc, 0x37e812401e6fe, 0x37f9c00094010,
  0x3809c080bc012, 0x3819c100c0014, 0x3829c180b0016, 0x3839c200a4018,
  0x3849c280b801a, 0x3859c300ac01c, 0x3869c380a801e, 0x3879c400b4020,
  0x3889c480c8022, 0x3899c500d8024, 0x1c540c6026, 0x12400673e,
  0x39f814400a740, 0x3a0813c00e742, 0x3a1810c012744, 0x3a29d1809800a,
  0x1d1c09600c, 0x13c0067b0, 0x3d8812400a7b2, 0x3d9813400e7b4,
  0x1ed408e008, 0x2a4006d2e, 0x69782c400ad30, 0x69882bc00ed32,
  0x34cc146008, 0x2b4006d7a, 0x6bd82bc00ad7c, 0x6be829400ed7e,
  0x6bf82ac012d80, 0x6bfb600154008, 0x6c0b60814400a, 0x360c15200c
]

private def clauses27 : List Nat := [
  0x6c1b61015000c, 0x361416200e, 0x30c006f1c, 0x78e831400af1e,
  0x78f831c00ef20, 0x3c84192008, 0x7908324012f22, 0x3c8c19600a,
  0x314006f42, 0x7a1833400af44, 0x7a2830c00ef46, 0x3d1c1a2008,
  0x7a38344012f48, 0x7a3bd201a0008, 0x3d2418e00a, 0x7a4831c016f4a,
  0x7a4bd2818c00a, 0x3d2c19e00c, 0x7a5bd3019c00c, 0x7a6832401ef4e,
  0x3d3c196010, 0x7a7832c022f50, 0x7a8bd481bc012, 0x3d4c1c2014,
  0x7a9838402af54, 0x7aabd581b0016, 0x7abbd601a4018, 0x3d641ba01a,
  0x31c006f68, 0x7b4830c00af6a, 0x7b5832c00ef6c, 0x3db419e008,
  0x7b6833c012f6e, 0x7b6bdb819c008, 0x3dbc1a200a, 0x7b78344016f70,
  0x7b7bdc01a000a, 0x3dc418a00c, 0x7b8bdc818800c, 0x3dcc19a00e,
  0x7b9833401ef74, 0x3dd4192010, 0x7ba8324022f76, 0x7babdd8190010,
  0x7bbbde01b0012, 0x3de41be014, 0x7bcbde81bc014, 0x7bdbdf01b8016,
  0x7bebdf81ac018, 0x7bf8384036f80, 0x7c0be081b401c, 0x7c1be101a401e,
  0x7c2be181a8020, 0x3e1c14e022, 0x324006f8e, 0x7c7834400af90,
  0x7c8833c00ef92, 0x3e4c186008, 0x7c9830c012f94, 0x7c9be50184008,
  0x3e5419a00a, 0x7ca8334016f96, 0x7cabe5819800a, 0x3e5c19600c,
  0x7cb832c01af98, 0x7cbbe6019400c, 0x3e6418e00e, 0x7cc831c01ef9a,
  0x7ccbe6818c00e, 0x3e6c18a010, 0x7cdbe70188010, 0x7cebe781b4012,
  0x3e7c1ae014, 0x7cf835c02afa0, 0x7cfbe801ac014, 0x7d0be881a8016,
  0x7d1be901c0018, 0x7d2834c036fa6, 0x7d2be981a401a, 0x7d3bea01bc01c,
  0x3ea41ba01e, 0x7d4bea81b801e, 0x3eac1b2020, 0x32c006fb4,
  0x7da831c00afb6, 0x7db834400efb8, 0x3ee419a008, 0x7dc8334012fba,
  0x3eec19200a, 0x7dd8324016fbc, 0x7ddbef019000a, 0x3ef418600c,
  0x7debef818400c, 0x7dfbf0018800e, 0x3f0419e010, 0x7e0bf0819c010
]

private def clauses28 : List Nat := [
  0x7e1bf101ac012, 0x7e2bf181a4014, 0x7e3bf201b4016, 0x7e4bf281b8018,
  0x7e58354036fcc, 0x7e6bf381c001c, 0x3f3c1b201e, 0x334006fda,
  0x7ed833c00afdc, 0x7ee831400efde, 0x3f7c196008, 0x7ef832c012fe0,
  0x7efbf80194008, 0x3f8418600a, 0x7f0830c016fe2, 0x7f0bf8818400a,
  0x3f8c19200c, 0x7f1bf9019000c, 0x3f941a200e, 0x33c007000,
  0x800832400b002, 0x801833400f004, 0x401418e008, 0x802831c013006,
  0x802c01818c008, 0x401c18a00a, 0x8038314017008, 0x803c02018800a,
  0x40241a200c, 0x804834401b00a, 0x804c0281a000c, 0x402c19600e,
  0x805832c01f00c, 0x805c03019400e, 0x4034186010, 0x806830c02300e,
  0x806c038184010, 0x807c0401c0012, 0x40441ba014, 0x808837402b012,
  0x809c0501bc016, 0x80ac0581a8018, 0x80bc0601b001a, 0x80cc0681a401c,
  0x80dc0701b401e, 0x40741ae020, 0x344007026, 0x813832c00b028,
  0x814832400f02a, 0x40ac18a008, 0x815831401302c, 0x815c0b0188008,
  0x40b419e00a, 0x816c0b819c00a, 0x817c0c018c00c, 0x40c418600e,
  0x818830c01f032, 0x818c0c818400e, 0x40cc19a010, 0x8198334023034,
  0x819c0d0198010, 0x81ac0d81b8012, 0x40dc1b2014, 0x31c007098,
  0x84c830c00b09a, 0x84d832c00f09c, 0x84e833c01309e, 0x84ec27819c008,
  0x84f83440170a0, 0x84fc2801a000a, 0x850c28818800c, 0x428c19a00e,
  0x851833401f0a4, 0x85283240230a6, 0x853c2a01b0012, 0x854837c02b0aa,
  0x855c2b01b8016, 0x856c2b81ac018, 0x85783840370b0, 0x858c2c81b401c,
  0x859c2d01a401e, 0x85ac2d81a8020, 0x42dc1ce022, 0x3240070be,
  0x85f834400b0c0, 0x860833c00f0c2, 0x430c186008, 0x861830c0130c4,
  0x431419a00a, 0x86283340170c6, 0x862c31819800a, 0x431c19600c,
  0x863c32019400c, 0x864c32818c00e, 0x865c330188010, 0x866c3381b4012
]

private def clauses29 : List Nat := [
  0x867c3401ac014, 0x868c3481a8016, 0x869c3501c0018, 0x86a834c0370d6,
  0x86bc3601bc01c, 0x86c837403f0da, 0x86dc3701b0020, 0x86e83a40470de,
  0x437c1e2024, 0x32c0070e4, 0x872831c00b0e6, 0x873834400f0e8,
  0x43a419a008, 0x87483340130ea, 0x87583240170ec, 0x43b418600c,
  0x33c007130, 0x898832400b132, 0x899833400f134, 0x44d418e008,
  0x89ac4d818c008, 0x89b8314017138, 0x89bc4e018800a, 0x89c834401b13a,
  0x89cc4e81a000c, 0x89dc4f019400e, 0x44f4186010, 0x89ec4f8184010,
  0x89fc5001c0012, 0x8a0837402b142, 0x8a1c5101bc016, 0x8a2c5181a8018,
  0x8a3c5201b001a, 0x8a4c5281a401c, 0x8a5c5301b401e, 0x8a6835c04314e,
  0x8a6c5381ac020, 0x8a783bc047150, 0x45441d2024, 0x344007156,
  0x8ab832c00b158, 0x8ac832400f15a, 0x456c18a008, 0x8ad831401315c,
  0x8adc570188008, 0x457419e00a, 0x8aec57819c00a, 0x8afc58018c00c,
  0x458418600e, 0x8b0830c01f162, 0x458c19a010, 0x3a40071ee,
  0x8f783c400b1f0, 0x8f883bc00f1f2, 0x8f9838c0131f4, 0x8f9c7d01c4008,
  0x47d41da00a, 0x8fa83b40171f6, 0x8fac7d81d800a, 0x47dc1d600c,
  0x8fbc7e01d400c, 0x47e41ce00e, 0x8fc839c01f1fa, 0x8fcc7e81cc00e,
  0x47ec1ca010, 0x8fdc7f01c8010, 0x8fec7f81f4012, 0x8ffc8001ec014,
  0x900c8081e8016, 0x901c810200018, 0x48141e601a, 0x3ac007214,
  0x90a839c00b216, 0x90b83c400f218, 0x48641da008, 0x90c83b401321a,
  0x90cc8681d8008, 0x486c1d200a, 0x90d83a401721c, 0x90dc8701d000a,
  0x48741c600c, 0x90ec8781c400c, 0x487c1ca00e, 0x90fc8801c800e,
  0x48841de010, 0x910c8881dc010, 0x911c8901ec012, 0x48941e6014,
  0x912c8981e4014, 0x913c8a01f4016, 0x914c8a81f8018, 0x91583d403722c,
  0x916c8b820001c, 0x48bc1f201e, 0x91783e403f230, 0x918c8c81fc020
]

private def clauses30 : List Nat := [
  0x48cc016022, 0x919802c047234, 0x48d400e024, 0x3b400723a,
  0x91d83bc00b23c, 0x91e839400f23e, 0x48fc1d6008, 0x91f83ac013240,
  0x91fc9001d4008, 0x920c9081c400a, 0x490c1d200c, 0x921c9101d000c,
  0x49141e200e, 0x922c9181e000e, 0x491c1ce010, 0x3bc007260,
  0x93083a400b262, 0x93183b400f264, 0x49941ce008, 0x932c9981cc008,
  0x499c1ca00a, 0x9338394017268, 0x933c9a01c800a, 0x49a41e200c,
  0x93483c401b26a, 0x935c9b01d400e, 0x936c9b81c4010, 0x937c9c0200012,
  0x93883f402b272, 0x939c9d01fc016, 0x93ac9d81e8018, 0x93bc9e01f001a,
  0x93cc9e81e401c, 0x93dc9f01f401e, 0x49f41ee020, 0x3c4007286,
  0x94383ac00b288, 0x94483a400f28a, 0x4a2c1ca008, 0x945839401328c,
  0x945ca301c8008, 0x4a341de00a, 0x94683bc01728e, 0x946ca381dc00a,
  0x4a3c1ce00c, 0x947ca401cc00c, 0x948ca481c400e, 0x94983b4023294,
  0x94aca581f8012, 0x94bca601f0014, 0x94cca68200016, 0x94dca701f4018,
  0x94eca781fc01a, 0x94fca801e801c, 0x95083dc03f2a2, 0x951ca901e4020,
  0x4a94022022, 0x95280440472a6, 0x4a9c016024, 0x39c0072f8,
  0x97c838c00b2fa, 0x97d83ac00f2fc, 0x97e83bc0132fe, 0x4bfc1e200a,
  0x3a400731e, 0x98f83c400b320, 0x99083bc00f322, 0x991cc901c4008,
  0x4c941da00a, 0x99283b4017326, 0x99383ac01b328, 0x994cca81cc00e,
  0x995ccb01c8010, 0x996ccb81f4012, 0x99783dc02b330, 0x998ccc81e8016,
  0x999ccd0200018, 0x99accd81e401a, 0x99bcce01fc01c, 0x99ccce81f801e,
  0x4cec1f2020, 0x3ac007344, 0x9a2839c00b346, 0x9a383c400f348,
  0x4d241da008, 0x3bc007390, 0x9c883a400b392, 0x9c983b400f394,
  0x4e541ce008, 0x9ca839c013396, 0x9cace581cc008, 0x4e5c1ca00a,
  0x9cb8394017398, 0x4e641e200c, 0x9cc83c401b39a, 0x9cdce701d400e
]

private def clauses31 : List Nat := [
  0x9cece781c4010, 0x9cfce80200012, 0x9d083f402b3a2, 0x9d1ce901fc016,
  0x9d2ce981e8018, 0x9d3cea01f001a, 0x9d4cea81e401c, 0x9d5ceb01f401e,
  0x9d6ceb81ec020, 0x9d7833c0473b0, 0x4ec4192024, 0x3c40073b6,
  0x9db83ac00b3b8, 0x9dc83a400f3ba, 0x4eec1ca008, 0x9dd83940133bc,
  0x9ddcef01c8008, 0x4ef41de00a, 0x9de83bc0173be, 0x9decef81dc00a,
  0x4efc1ce00c, 0x9df839c01b3c0, 0x9dfcf001cc00c, 0x9e0cf081c400e,
  0x4f0c1da010, 0x9e1cf101d8010, 0x9e2cf181f8012, 0x9e383e402b3c8,
  0x9e4cf28200016, 0x9e5cf301f4018, 0x9e6cf381fc01a, 0x9e7cf401e801c,
  0x9e8cf481ec01e, 0x4f4c1e6020
]

private def baseF : List (Nat × Nat) :=
  (List.flatten [clauses0, clauses1, clauses2, clauses3, clauses4, clauses5, clauses6, clauses7, clauses8, clauses9, clauses10, clauses11, clauses12, clauses13, clauses14, clauses15, clauses16, clauses17, clauses18, clauses19, clauses20, clauses21, clauses22, clauses23, clauses24, clauses25, clauses26, clauses27, clauses28, clauses29, clauses30, clauses31]).map (fun word => unpackClause 8 word (0,0))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem base_selected : baseF = filterMask 0x324914b3fe9202a49245246fa4800000000000000000000000000a4800324914913892000000000005248000000000000000000000000000000b8a492452fe92000c9245247ea480000000036ce9202e38a4b2dbfa4800001924befc9200000000000000000000000000000000000000000000000000002e5e9202b492452cdaa4800000000000000000000000029a480a8a292492f69200648a45139b248000000000000000000000000000000000000cfe5e92000c92473fffa480000000006fe9200018a492cbda480036693cbffe9200648a4b3bbfa480000191c6afe92000000000005a4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006cc9200000000000000000000000000292000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a48000000000000000000000000000000000000000c49200000000000000064924924892492000000000000000000000002d34920000000001bfa480000000006d492000000000005a480032e93497fc920000000001cd2480000000031e492000000000000a480000000000169200649245244aa4800000000000000000000000006a480000000006b69200000000000524800000000000000000000000000a480dda4934fffe92000c92473fffa480000000007fe92000000000cbda480006b924b7fe9202a48a451bbfa480000000000f692000000000000a48000000000000000000000000052480000000000000002a49249124924b2b9249244b649202e49249126b24801924924493c9200000000003fffc0000000000000002a49249124d24800000000000000000000000149a486f92c9244b649202e492491269a4801924924493e92fbefcfffffffffffffdfcbdfffffff01d07f871ff8dff7ffdfbeffffdfff7ff2fffff7bfffefffffffff800000fffffffff000000fffffffff800000ebdfffffffffffffffffffffffffffffffffffffffff9fffffffffffffffffffffffffffffffffffffffbfffdfffffffffdeefffffffffffffffffffffffffffefffffffffffffffffffffffffffcffffffffffffffffe00000000fffffe00000000fffffe00000000fffffe00000000ffffffffffffff8fffffffffffff18ec97f2ddf76e768fffffffffffffa8fffffffffffeffffffffffefffff7cfffffffffffffffffffffffffffffcffffffffffedff86060696a79e79972000414a79e79876020016a79a7997fffffffffffffffffffffffffffffffffffffffff0ffffffffffffc0fffffffffff9c0ffffffffffffffffffffffffffff000000870e9417 fullF := by
  decide +kernel

private def cube1 : List (Nat × Nat) := [(2 ^ 0, 0), (2 ^ 1, 0), (2 ^ 2, 0), (0, 2 ^ 3)]
private def cube2 : List (Nat × Nat) := [(2 ^ 0, 0), (2 ^ 1, 0), (2 ^ 2, 0), (2 ^ 3, 0), (0, 2 ^ 5)]
private def cube3 : List (Nat × Nat) := [(2 ^ 0, 0), (2 ^ 1, 0), (2 ^ 2, 0), (2 ^ 3, 0), (2 ^ 5, 0)]

/-- Column 3 of row zero is blue. The fixed colors complete the input to the finite search. -/
def H1 : Prop :=
  ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → (∀ cl ∈ cube1, validCl a cl) → False

/-- Column 3 is red and column 5 is blue. The fixed colors complete the input to the finite search. -/
def H2 : Prop :=
  ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → (∀ cl ∈ cube2, validCl a cl) → False

/-- Columns 3 and 5 of row zero are both red. The fixed colors complete the input to the finite search. -/
def H3 : Prop :=
  ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → (∀ cl ∈ cube3, validCl a cl) → False

private theorem autL_ok : autsL.all (checkAuto 8 59186376) = true := by decide +kernel
private theorem autG_ok : autsG.all (checkAuto 16 g16Mask) = true := by decide +kernel
private theorem spec_ok (sp : Nat × Nat × Nat) (hsp : sp ∈ lexSpecs) :
    sp.1 < autsL.length ∧ sp.2.1 < autsG.length := by
  have h : lexSpecs.all (fun x => decide (x.1 < autsL.length) && decide (x.2.1 < autsG.length)) = true := by
    decide +kernel
  have hh := List.all_eq_true.mp h sp hsp
  rwa [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hh

private theorem selected_edges (r r' : Fin 8 → Fin 16 → Bool)
    (h : lexValNat (extendRows 8 r) (colOrderNat 8) ≤
      lexValNat (extendRows 8 r') (colOrderNat 8))
    (b0 : r 0 0 = true) (b1 : r 0 1 = true) (b2 : r 0 2 = true) :
    r' 0 0 = true ∧ r' 0 1 = true ∧ r' 0 2 = true := by
  change lexValNat _ ((0,0) :: (0,1) :: (0,2) :: _) ≤
    lexValNat _ ((0,0) :: (0,1) :: (0,2) :: _) at h
  have hr0 : extendRows 8 r 0 0 = true := by simpa [extendRows] using b0
  have hr1 : extendRows 8 r 0 1 = true := by simpa [extendRows] using b1
  have hr2 : extendRows 8 r 0 2 = true := by simpa [extendRows] using b2
  have h0 := lexValNat_head_ge h hr0
  have tail0 := lexValNat_tail_ge h (h0.trans hr0.symm)
  have h1 := lexValNat_head_ge tail0 hr1
  have tail1 := lexValNat_tail_ge tail0 (h1.trans hr1.symm)
  have h2 := lexValNat_head_ge tail1 hr2
  simpa [extendRows] using And.intro h0 (And.intro h1 h2)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  classical
  intro h1 h2 h3 rows red0 red1 red2
  change HasClique 8 59186376 rows
  obtain ⟨r, transport, ge, lex⟩ := exists_lexmax_orbit 8 59186376 rows
  apply transport
  obtain ⟨b0,b1,b2⟩ := selected_edges rows r ge red0 red1 red2
  by_contra noClique
  let a0 : Nat → Bool := fun v =>
    if h : v < 128 then r ⟨v/16, by omega⟩ ⟨v%16, by omega⟩ else false
  have agree0 (i : Fin 8) (j : Fin 16) : a0 (i.val * 16 + j.val) = r i j := by
    have bound : i.val * 16 + j.val < 128 := by omega
    have hd : (i.val * 16 + j.val) / 16 = i.val := by omega
    have hm : (i.val * 16 + j.val) % 16 = j.val := by omega
    simp only [a0,bound,dite_true,hd,hm]
  obtain ⟨a, agree, sym⟩ := symClausesAux_sound lex autL_ok autG_ok lexSpecs 128 a0 le_rfl agree0 spec_ok
  have allClauses : ∀ cl ∈ baseF, validCl a cl := by
    intro cl hcl
    rw [base_selected] at hcl
    have full := mem_filterMask hcl
    rcases List.mem_append.mp full with h | h
    · have hr := ramseyClauses_sound agree0 noClique cl h
      exact validCl_agree hr.1 hr.2 agree
    · exact sym cl h
  have ha0 : a 0 = true := (agree 0 (by decide)).trans ((agree0 0 0).trans b0)
  have ha1 : a 1 = true := (agree 1 (by decide)).trans ((agree0 0 1).trans b1)
  have ha2 : a 2 = true := (agree 2 (by decide)).trans ((agree0 0 2).trans b2)
  have withPinned (cs : List (Nat × Nat)) (hcs : ∀ cl ∈ cs, validCl a cl) :
      ∀ cl ∈ (2^0,0) :: (2^1,0) :: (2^2,0) :: cs, validCl a cl :=
    cons_ok a _ _ (unitT a 0 ha0)
      (cons_ok a _ _ (unitT a 1 ha1) (cons_ok a _ _ (unitT a 2 ha2) hcs))
  cases h3bit : a 3
  · exact h1 a allClauses (withPinned _ (cons_ok a _ _ (unitF a 3 h3bit) (nil_ok a)))
  · cases h5bit : a 5
    · exact h2 a allClauses (withPinned _ (cons_ok a _ _ (unitT a 3 h3bit)
        (cons_ok a _ _ (unitF a 5 h5bit) (nil_ok a))))
    · exact h3 a allClauses (withPinned _ (cons_ok a _ _ (unitT a 3 h3bit)
        (cons_ok a _ _ (unitT a 5 h5bit) (nil_ok a))))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
