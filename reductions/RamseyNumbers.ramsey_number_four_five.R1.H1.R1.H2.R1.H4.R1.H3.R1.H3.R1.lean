import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-!
Maximize the crossing coloring over the two automorphism groups, in row order.
The first three comparisons prefer the pinned colors, so the maximum stays in
the same case. At crossings 3, 17, and 4, split the remaining
model space into four cases according to the colors.

The clique and symmetry encoding is adapted from the merged reduction
`RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1`.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1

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
private def flipPin (i j : Nat) : Bool := (i == 0) && (j == 1)

private def prefer (i j : Nat) (b : Bool) : Bool := if flipPin i j then !b else b

private theorem orientedComparison (flip x y : Bool)
    (h : (if flip then !y else y) = true → (if flip then !x else x) = true) :
    (if flip then x else y) = true → (if flip then y else x) = true := by
  cases flip <;> cases x <;> cases y <;> simp_all

private def lexValNat (r : Nat → Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: rest => (if prefer i j (r i j) then 2 ^ rest.length else 0) + lexValNat r rest
private lemma lexValNat_lt (r : Nat → Nat → Bool) :
    ∀ L : List (Nat × Nat), lexValNat r L < 2 ^ L.length
  | [] => by simp [lexValNat]
  | (i, j) :: rest => by
    have ih := lexValNat_lt r rest
    simp only [lexValNat, List.length_cons, pow_succ']
    cases h : prefer i j (r i j) <;> simp [h] <;> omega
private lemma lexValNat_head_ge {r1 r2 : Nat → Nat → Bool} {i j : Nat} {rest : List (Nat × Nat)}
    (hge : lexValNat r2 ((i, j) :: rest) ≤ lexValNat r1 ((i, j) :: rest)) :
    prefer i j (r2 i j) = true → prefer i j (r1 i j) = true := by
  intro hr2
  have h1 := lexValNat_lt r1 rest
  cases hr1 : prefer i j (r1 i j)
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
      else (if flipPin i j then (v, u) else (u, v)) :: diffPairsAux al ag rest d'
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
      set x := i * 16 + j
      set y := getAt al i * 16 + getAt ag j
      have hx_lt : x < n * 16 := by have := hij.1; have := hij.2; omega
      have hy_lt : y < n * 16 := by
        have := hal i hij.1; have := hag j hij.2; omega
      have hax : a x = r1 i j := (ha i j hij.1 hij.2).1
      have hay : a y = r2 i j := (ha i j hij.1 hij.2).2
      by_cases hxy : x = y
      · simp only [beq_iff_eq, hxy, ↓reduceIte]
        have hreq : r1 i j = r2 i j := by rw [← hax, ← hay, hxy]
        exact ih (d' + 1) prev nv a prefOk hnv ha hrest hnone hsome
          (fun hp => lexValNat_tail_ge (hlex hp) hreq)
      · have hbeq : (x == y) = false := beq_false_of_ne hxy
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        let u := if flipPin i j then y else x
        let v := if flipPin i j then x else y
        have pair : (if flipPin i j then (y, x) else (x, y)) = (u, v) := by
          by_cases h : flipPin i j = true <;> simp [h, u, v]
        rw [pair]
        have hu_lt : u < n * 16 := by by_cases h : flipPin i j = true <;> simp [h, u, *]
        have hv_lt : v < n * 16 := by by_cases h : flipPin i j = true <;> simp [h, v, *]
        have huv : u ≠ v := by by_cases h : flipPin i j = true <;> simp [h, u, v, hxy, Ne.symm hxy]
        have orientation (hp : prefOk = true) : a v = true → a u = true := by
          have hg := lexValNat_head_ge (hlex hp)
          change prefer i j (r2 i j) = true → prefer i j (r1 i j) = true at hg
          rw [← hax, ← hay] at hg
          have step := orientedComparison (flipPin i j) (a x) (a y) hg
          by_cases h : flipPin i j = true <;> simpa [h, u, v] using step
        have same (hEq : a u = a v) : r1 i j = r2 i j := by
          rw [← hax, ← hay]
          by_cases h : flipPin i j = true
          · simpa [h, u, v] using hEq.symm
          · simpa [h, u, v] using hEq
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
          · cases hrv : a v
            · exact ⟨v, Or.inr ⟨by simp [cIneq, Nat.testBit_or, testBit_bit], hrv⟩⟩
            · exact ⟨u, Or.inl ⟨by simp [cIneq, testBit_bit], orientation hpok hrv⟩⟩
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
            exact lexValNat_tail_ge (hlex hp'.1) (same hp'.2)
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
  (0, 1, 28), (0, 2, 28), (0, 3, 28), (0, 4, 28), (0, 5, 28), (0, 6, 28),
  (0, 7, 28), (1, 0, 28), (1, 1, 28), (1, 2, 28), (1, 3, 28), (1, 4, 28),
  (1, 5, 28), (1, 6, 28), (1, 7, 28), (2, 0, 28), (2, 1, 28), (2, 2, 28),
  (2, 3, 28), (2, 4, 28), (2, 5, 28), (2, 6, 28), (2, 7, 28), (3, 0, 28),
  (3, 1, 28), (3, 2, 28), (3, 3, 28), (3, 4, 28), (3, 5, 28), (3, 6, 28),
  (3, 7, 28), (4, 0, 28), (4, 1, 28), (4, 2, 28), (4, 3, 28), (4, 4, 28),
  (4, 5, 28), (4, 6, 28), (4, 7, 28), (5, 0, 28), (5, 1, 28), (5, 2, 28),
  (5, 3, 28), (5, 4, 28), (5, 5, 28), (5, 6, 28), (5, 7, 28), (6, 0, 28),
  (6, 1, 28), (6, 2, 28), (6, 3, 28), (6, 4, 28), (6, 5, 28), (6, 6, 28),
  (6, 7, 28), (7, 0, 28), (7, 1, 28), (7, 2, 28), (7, 3, 28), (7, 4, 28),
  (7, 5, 28), (7, 6, 28), (7, 7, 28), (8, 0, 28), (8, 1, 28), (8, 2, 28),
  (8, 3, 28), (8, 4, 28), (8, 5, 28), (8, 6, 28), (8, 7, 28), (9, 0, 28),
  (9, 1, 28), (9, 2, 28), (9, 3, 28), (9, 4, 28), (9, 5, 28), (9, 6, 28),
  (9, 7, 28), (10, 0, 28), (10, 1, 28), (10, 2, 28), (10, 3, 28), (10, 4, 28),
  (10, 5, 28), (10, 6, 28), (10, 7, 28), (11, 0, 28), (11, 1, 28), (11, 2, 28),
  (11, 3, 28), (11, 4, 28), (11, 5, 28), (11, 6, 28), (11, 7, 28), (12, 0, 28),
  (12, 1, 28), (12, 2, 28), (12, 3, 28), (12, 4, 28), (12, 5, 28), (12, 6, 28),
  (12, 7, 28), (13, 0, 28), (13, 1, 28), (13, 2, 28), (13, 3, 28), (13, 4, 28),
  (13, 5, 28), (13, 6, 28), (13, 7, 28), (14, 0, 28), (14, 1, 28), (14, 2, 28),
  (14, 3, 28), (14, 4, 28), (14, 5, 28), (14, 6, 28), (14, 7, 28), (15, 0, 28),
  (15, 1, 28), (15, 2, 28), (15, 3, 28), (15, 4, 28), (15, 5, 28), (15, 6, 28),
  (15, 7, 28)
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
  0x5c00e003, 0x6400e003, 0x54012003, 0x54026003,
  0x74016007, 0x7401e007, 0x7c01e007, 0x8401e009,
  0x6c022009, 0x84022009, 0x4c01a00b, 0x6c01a00b,
  0x6c02200b, 0x5401e00d, 0x6c02a00d, 0x7c03600d,
  0x8403a011, 0x8403a013, 0xcc04a023, 0xe404a023,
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
  0x17409e047, 0x17c09e047, 0x17c0ae047, 0x1740b2047
]

private def clauses1 : List Nat := [
  0x17c0b2047, 0x15409e049, 0x18409e049, 0x16c0a2049,
  0x1840a2049, 0x16c0aa049, 0x16c0ae049, 0x1840ae049,
  0x14c09a04b, 0x16c09a04b, 0x16c0a204b, 0x1740a204b,
  0x15c0a604b, 0x1740a604b, 0x16c0ae04b, 0x15409e04d,
  0x17c09e04d, 0x1540a604d, 0x16c0aa04d, 0x17c0b604d,
  0x1740aa04f, 0x1840ba04f, 0x1840be04f, 0x16c0b2051,
  0x1740b2051, 0x1840ba051, 0x1740aa053, 0x1840ae053,
  0x1840ba053, 0x16c0b2055, 0x1740b2055, 0x17c0b6057,
  0x1840be057, 0x17c0b6059, 0x1cc0ca063, 0x1e40ca063,
  0x1d40d2063, 0x1dc0d2063, 0x1d40e6063, 0x1dc0e6063,
  0x1e40ea063, 0x1cc0da065, 0x1fc0da065, 0x1e40e2065,
  0x2040e2065, 0x2040e6065, 0x1fc0f2065, 0x2040fe065,
  0x1dc0d6067, 0x1f40d6067, 0x1f40de067, 0x1fc0de067,
  0x1fc0ee067, 0x1f40f2067, 0x1fc0f2067, 0x1d40de069,
  0x2040de069, 0x1ec0e2069, 0x2040e2069, 0x1ec0ea069,
  0x1ec0ee069, 0x2040ee069, 0x1cc0da06b, 0x1ec0da06b,
  0x1ec0e206b, 0x1f40e206b, 0x1dc0e606b, 0x1f40e606b,
  0x1ec0ee06b, 0x1d40de06d, 0x1fc0de06d, 0x1d40e606d,
  0x1ec0ea06d, 0x1fc0f606d, 0x1f40ea06f, 0x2040fa06f,
  0x2040fe06f, 0x1ec0f2071, 0x1f40f2071, 0x2040fa071,
  0x1f40ea073, 0x2040ee073, 0x2040fa073, 0x1ec0f2075,
  0x1f40f2075, 0x1fc0f6077, 0x2040fe077, 0x1fc0f6079,
  0x24c10a083, 0x26410a083, 0x25c112083, 0x254126083,
  0x25c126083, 0x26412a083, 0x24c11a085, 0x27c11a085
]

private def clauses2 : List Nat := [
  0x264122085, 0x284122085, 0x284126085, 0x27c132085,
  0x28413e085, 0x25c116087, 0x274116087, 0x27411e087,
  0x27c11e087, 0x27c12e087, 0x274132087, 0x27c132087,
  0x25411e089, 0x28411e089, 0x26c122089, 0x284122089,
  0x26c12a089, 0x26c12e089, 0x28412e089, 0x24c11a08b,
  0x26c11a08b, 0x26c12208b, 0x27412208b, 0x25c12608b,
  0x27412608b, 0x26c12e08b, 0x25411e08d, 0x27c11e08d,
  0x25412608d, 0x26c12a08d, 0x27c13608d, 0x27412a08f,
  0x28413a08f, 0x28413e08f, 0x26c132091, 0x274132091,
  0x28413a091, 0x27412a093, 0x28412e093, 0x28413a093,
  0x26c132095, 0x274132095, 0x27c136097, 0x28413e097,
  0x27c136099, 0x2cc14a0a3, 0x2e414a0a3, 0x2e414e0a3,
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
  0x2f416a0b3, 0x30416e0b3, 0x30417a0b3, 0x2ec1720b5
]

private def clauses3 : List Nat := [
  0x2f41720b5, 0x2fc1760b7, 0x30417e0b7, 0x2fc1760b9,
  0x34c18a0c3, 0x36418a0c3, 0x35c18e0c3, 0x36418e0c3,
  0x3541920c3, 0x35c1920c3, 0x3541a60c3, 0x35c1a60c3,
  0x3641aa0c3, 0x34c19a0c5, 0x37c19a0c5, 0x3641a20c5,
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
  0x3ec1e20eb, 0x3f41e20eb, 0x3dc1e60eb, 0x3f41e60eb
]

private def clauses4 : List Nat := [
  0x3ec1ee0eb, 0x3d41de0ed, 0x3fc1de0ed, 0x3d41e60ed,
  0x3ec1ea0ed, 0x3fc1f60ed, 0x3f41ea0ef, 0x4041fa0ef,
  0x4041fe0ef, 0x3ec1f20f1, 0x3f41f20f1, 0x4041fa0f1,
  0x3f41ea0f3, 0x4041ee0f3, 0x4041fa0f3, 0x3ec1f20f5,
  0x3f41f20f5, 0x3fc1f60f7, 0x4041fe0f7, 0x3fc1f60f9,
  0x33818c00e003, 0x34818c012003, 0x39818c026003, 0x3a818c02a003,
  0x35819c016007, 0x37819c01e007, 0x3e819c03a007, 0x3f819c03e007,
  0x3781a401e009, 0x3881a4022009, 0x3d81a4036009, 0x4081a4042009,
  0x3681ac01a00b, 0x3881ac02200b, 0x3981ac02600b, 0x3d81ac03600b,
  0x3781b401e00d, 0x3981b402600d, 0x3a81b402a00d, 0x3d81b403600d,
  0x3f81b403e00d, 0x3a81bc02a00f, 0x4081bc04200f, 0x3d81c4036011,
  0x3e81c403a011, 0x4081c4042011, 0x3e81cc03a013, 0x4081cc042013,
  0x3d81d4036015, 0x3f81ec03e01b, 0x4081f404201d, 0x4081fc04201f,
  0x43820c00e003, 0x44820c012003, 0x49820c026003, 0x4a820c02a003,
  0x45821c016007, 0x47821c01e007, 0x4e821c03a007, 0x4f821c03e007,
  0x47822401e009, 0x488224022009, 0x4d8224036009, 0x508224042009,
  0x46822c01a00b, 0x48822c02200b, 0x49822c02600b, 0x47823401e00d,
  0x49823402600d, 0x4a823402a00d, 0x4d823403600d, 0x4f823403e00d,
  0x50823c04200f, 0x4e824403a011, 0x508244042011, 0x4e824c03a013,
  0x50824c042013, 0x50827c04201f, 0x53828c00e003, 0x54828c012003,
  0x59828c026003, 0x5a828c02a003, 0x55829c016007, 0x57829c01e007,
  0x5e829c03a007, 0x5f829c03e007, 0x5782a401e009, 0x5882a4022009,
  0x5d82a4036009, 0x6082a4042009, 0x5682ac01a00b, 0x5882ac02200b,
  0x5982ac02600b, 0x5d82ac03600b, 0x5782b401e00d, 0x5982b402600d
]

private def clauses5 : List Nat := [
  0x5a82b402a00d, 0x5d82b403600d, 0x5f82b403e00d, 0x5a82bc02a00f,
  0x6082bc04200f, 0x5d82c4036011, 0x5e82c403a011, 0x6082c4042011,
  0x5e82cc03a013, 0x6082cc042013, 0x5d82d4036015, 0x5e82d403a015,
  0x5f82ec03e01b, 0x6082f404201d, 0x6082fc04201f, 0x42820c04a023,
  0x44820c052023, 0x4a820c06a023, 0x4b820c06e023, 0x4c820c072023,
  0x46821405a025, 0x488214062025, 0x498214066025, 0x4c8214072025,
  0x4f821407e025, 0x508214082025, 0x45821c056027, 0x47821c05e027,
  0x4b821c06e027, 0x4c821c072027, 0x4e821c07a027, 0x4f821c07e027,
  0x47822405e029, 0x488224062029, 0x4a822406a029, 0x4d8224076029,
  0x508224082029, 0x46822c05a02b, 0x48822c06202b, 0x49822c06602b,
  0x4b822c06e02b, 0x4d822c07602b, 0x4e822c07a02b, 0x47823405e02d,
  0x4a823406a02d, 0x4d823407602d, 0x4f823407e02d, 0x4a823c06a02f,
  0x4e823c07a02f, 0x4f823c07e02f, 0x50823c08202f, 0x4c8244072031,
  0x4d8244076031, 0x4e824407a031, 0x508244082031, 0x4a824c06a033,
  0x4b824c06e033, 0x4e824c07a033, 0x4d8254076035, 0x4e825407a035,
  0x4d825c076037, 0x4f825c07e037, 0x50825c082037, 0x4d8264076039,
  0x4e826407a039, 0x4f826407e039, 0x4f826c07e03b, 0x50827408203d,
  0x52828c04a023, 0x54828c052023, 0x59828c066023, 0x5a828c06a023,
  0x5b828c06e023, 0x5c828c072023, 0x56829405a025, 0x588294062025,
  0x598294066025, 0x5c8294072025, 0x5f829407e025, 0x608294082025,
  0x55829c056027, 0x57829c05e027, 0x5b829c06e027, 0x5c829c072027,
  0x5e829c07a027, 0x5f829c07e027, 0x5782a405e029, 0x5882a4062029,
  0x5a82a406a029, 0x5b82a406e029, 0x5d82a4076029, 0x6082a4082029,
  0x5682ac05a02b, 0x5882ac06202b, 0x5982ac06602b, 0x5b82ac06e02b
]

private def clauses6 : List Nat := [
  0x5d82ac07602b, 0x5e82ac07a02b, 0x5782b405e02d, 0x5982b406602d,
  0x5a82b406a02d, 0x5d82b407602d, 0x5f82b407e02d, 0x5a82bc06a02f,
  0x5e82bc07a02f, 0x5f82bc07e02f, 0x6082bc08202f, 0x5c82c4072031,
  0x5d82c4076031, 0x5e82c407a031, 0x6082c4082031, 0x5a82cc06a033,
  0x5b82cc06e033, 0x5e82cc07a033, 0x6082cc082033, 0x5c82d4072035,
  0x5d82d4076035, 0x5e82d407a035, 0x5d82dc076037, 0x5f82dc07e037,
  0x6082dc082037, 0x5d82e4076039, 0x5e82e407a039, 0x5f82e407e039,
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
  0x6f836c07e03b, 0x70837408203d, 0x70837c08203f, 0x52828c08a043,
  0x54828c092043, 0x59828c0a6043, 0x5a828c0aa043, 0x5b828c0ae043
]

private def clauses7 : List Nat := [
  0x5c828c0b2043, 0x56829409a045, 0x5882940a2045, 0x5982940a6045,
  0x5c82940b2045, 0x5f82940be045, 0x6082940c2045, 0x55829c096047,
  0x57829c09e047, 0x5b829c0ae047, 0x5c829c0b2047, 0x5f829c0be047,
  0x5782a409e049, 0x5882a40a2049, 0x5a82a40aa049, 0x5b82a40ae049,
  0x5d82a40b6049, 0x6082a40c2049, 0x5682ac09a04b, 0x5882ac0a204b,
  0x5982ac0a604b, 0x5b82ac0ae04b, 0x5d82ac0b604b, 0x5e82ac0ba04b,
  0x5782b409e04d, 0x5a82b40aa04d, 0x5d82b40b604d, 0x5f82b40be04d,
  0x5a82bc0aa04f, 0x5e82bc0ba04f, 0x5f82bc0be04f, 0x6082bc0c204f,
  0x5c82c40b2051, 0x5d82c40b6051, 0x5e82c40ba051, 0x5a82cc0aa053,
  0x5b82cc0ae053, 0x5c82d40b2055, 0x5d82d40b6055, 0x5e82d40ba055,
  0x5d82dc0b6057, 0x5f82dc0be057, 0x6082dc0c2057, 0x5d82e40b6059,
  0x5e82e40ba059, 0x5f82e40be059, 0x5f82ec0be05b, 0x6082f40c205d,
  0x6082fc0c205f, 0x62830c08a043, 0x63830c08e043, 0x64830c092043,
  0x6a830c0aa043, 0x6b830c0ae043, 0x6c830c0b2043, 0x66831409a045,
  0x6883140a2045, 0x6983140a6045, 0x6c83140b2045, 0x6f83140be045,
  0x7083140c2045, 0x65831c096047, 0x67831c09e047, 0x6b831c0ae047,
  0x6c831c0b2047, 0x6e831c0ba047, 0x6f831c0be047, 0x67832409e049,
  0x6883240a2049, 0x6a83240aa049, 0x6b83240ae049, 0x6d83240b6049,
  0x7083240c2049, 0x66832c09a04b, 0x68832c0a204b, 0x69832c0a604b,
  0x6b832c0ae04b, 0x6d832c0b604b, 0x6e832c0ba04b, 0x67833409e04d,
  0x6983340a604d, 0x6a83340aa04d, 0x6d83340b604d, 0x6f83340be04d,
  0x6a833c0aa04f, 0x6e833c0ba04f, 0x6f833c0be04f, 0x70833c0c204f,
  0x6d83440b6051, 0x6e83440ba051, 0x7083440c2051, 0x6a834c0aa053,
  0x6b834c0ae053, 0x6e834c0ba053, 0x6c83540b2055, 0x6d83540b6055
]

private def clauses8 : List Nat := [
  0x6e83540ba055, 0x6d835c0b6057, 0x6f835c0be057, 0x70835c0c2057,
  0x6d83640b6059, 0x6e83640ba059, 0x6f83640be059, 0x6f836c0be05b,
  0x7083740c205d, 0x7a838c0aa043, 0x7b838c0ae043, 0x7c838c0b2043,
  0x76839409a045, 0x7883940a2045, 0x7983940a6045, 0x7c83940b2045,
  0x7f83940be045, 0x8083940c2045, 0x75839c096047, 0x77839c09e047,
  0x7b839c0ae047, 0x7c839c0b2047, 0x7e839c0ba047, 0x7f839c0be047,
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
  0x8083fc0c205f, 0x62830c0ca063, 0x64830c0d2063, 0x6a830c0ea063,
  0x6b830c0ee063, 0x6c830c0f2063, 0x6683140da065, 0x6883140e2065,
  0x6983140e6065, 0x6c83140f2065, 0x6f83140fe065, 0x708314102065,
  0x65831c0d6067, 0x67831c0de067, 0x6b831c0ee067, 0x6c831c0f2067,
  0x6e831c0fa067, 0x6f831c0fe067, 0x6783240de069, 0x6883240e2069,
  0x6a83240ea069, 0x6b83240ee069, 0x6d83240f6069, 0x708324102069,
  0x66832c0da06b, 0x68832c0e206b, 0x69832c0e606b, 0x6b832c0ee06b,
  0x6d832c0f606b, 0x6e832c0fa06b, 0x6783340de06d, 0x6983340e606d
]

private def clauses9 : List Nat := [
  0x6a83340ea06d, 0x6d83340f606d, 0x6f83340fe06d, 0x6a833c0ea06f,
  0x6e833c0fa06f, 0x6f833c0fe06f, 0x70833c10206f, 0x6c83440f2071,
  0x6d83440f6071, 0x6e83440fa071, 0x708344102071, 0x6a834c0ea073,
  0x6b834c0ee073, 0x6e834c0fa073, 0x70834c102073, 0x6c83540f2075,
  0x6d83540f6075, 0x6e83540fa075, 0x6d835c0f6077, 0x6f835c0fe077,
  0x70835c102077, 0x6d83640f6079, 0x6e83640fa079, 0x6f83640fe079,
  0x6f836c0fe07b, 0x70837410207d, 0x70837c10207f, 0x7a838c0ea063,
  0x7b838c0ee063, 0x7c838c0f2063, 0x7683940da065, 0x7883940e2065,
  0x7983940e6065, 0x7c83940f2065, 0x7f83940fe065, 0x808394102065,
  0x75839c0d6067, 0x77839c0de067, 0x7b839c0ee067, 0x7c839c0f2067,
  0x7e839c0fa067, 0x7f839c0fe067, 0x7783a40de069, 0x7883a40e2069,
  0x7a83a40ea069, 0x7b83a40ee069, 0x7d83a40f6069, 0x8083a4102069,
  0x7683ac0da06b, 0x7883ac0e206b, 0x7983ac0e606b, 0x7b83ac0ee06b,
  0x7d83ac0f606b, 0x7e83ac0fa06b, 0x7783b40de06d, 0x7983b40e606d,
  0x7a83b40ea06d, 0x7d83b40f606d, 0x7f83b40fe06d, 0x7a83bc0ea06f,
  0x7e83bc0fa06f, 0x7f83bc0fe06f, 0x8083bc10206f, 0x7c83c40f2071,
  0x7d83c40f6071, 0x7e83c40fa071, 0x8083c4102071, 0x7a83cc0ea073,
  0x7b83cc0ee073, 0x7e83cc0fa073, 0x8083cc102073, 0x7c83d40f2075,
  0x7d83d40f6075, 0x7e83d40fa075, 0x7d83dc0f6077, 0x7f83dc0fe077,
  0x8083dc102077, 0x7d83e40f6079, 0x7e83e40fa079, 0x7f83e40fe079,
  0x7f83ec0fe07b, 0x8083f410207d, 0x8083fc10207f, 0x7b838c12e083,
  0x7c838c132083, 0x76839411a085, 0x788394122085, 0x798394126085,
  0x7c8394132085, 0x7f839413e085, 0x808394142085, 0x75839c116087,
  0x77839c11e087, 0x7b839c12e087, 0x7c839c132087, 0x7e839c13a087
]

private def clauses10 : List Nat := [
  0x7f839c13e087, 0x7783a411e089, 0x7883a4122089, 0x7a83a412a089,
  0x7b83a412e089, 0x7d83a4136089, 0x8083a4142089, 0x7683ac11a08b,
  0x7883ac12208b, 0x7983ac12608b, 0x7b83ac12e08b, 0x7d83ac13608b,
  0x7e83ac13a08b, 0x7783b411e08d, 0x7a83b412a08d, 0x7d83b413608d,
  0x7f83b413e08d, 0x7a83bc12a08f, 0x7e83bc13a08f, 0x7f83bc13e08f,
  0x8083bc14208f, 0x7c83c4132091, 0x7d83c4136091, 0x7e83c413a091,
  0x8083c4142091, 0x7a83cc12a093, 0x7b83cc12e093, 0x7e83cc13a093,
  0x8083cc142093, 0x7c83d4132095, 0x7d83d4136095, 0x7e83d413a095,
  0x7d83dc136097, 0x7f83dc13e097, 0x8083dc142097, 0x7d83e4136099,
  0x7e83e413a099, 0x7f83e413e099, 0x7f83ec13e09b, 0x8083f414209d,
  0x8083fc14209f, 0x540280120028010004, 0x780280120070010004, 0x5c02a0120038014004,
  0x6802a0120050014004, 0x6c02e012005801c004, 0x7402e012006801c004, 0x6c0340120058028004,
  0x78036012007002c004, 0x7803a0120070034004, 0x7002a0140060014008, 0x7c02a0140078014008,
  0x7002c0140060018008, 0x7802c0140070018008, 0x700320140060024008, 0x7c0320140078024008,
  0x7c03c0140078038008, 0x7002e015006001c00a, 0x7c034015007802800a, 0x80034015008002800a,
  0x80038015008003000a, 0x6c030016005802000c, 0x70036016006002c00c, 0x78036016007002c00c,
  0x80038016008003000c, 0x64030017004802000e, 0x6c030017005802000e, 0x70032017006002400e,
  0x74032017006802400e, 0x70036017006002c00e, 0x7c0320180078024010, 0x6c0340180058028010,
  0x7c0340180078028010, 0x940480220028010004, 0xb80480220070010004, 0x9c04a0220038014004,
  0xa804a0220050014004, 0xac04e022005801c004, 0xb404e022006801c004, 0xac0540220058028004,
  0xb8056022007002c004, 0xb805a0220070034004, 0xb004a0240060014008, 0xbc04a0240078014008,
  0xb004c0240060018008, 0xb804c0240070018008, 0xb00520240060024008, 0xbc0520240078024008,
  0xbc05c0240078038008, 0xb004e025006001c00a, 0xbc054025007802800a, 0xc0054025008002800a,
  0xc0058025008003000a, 0xac050026005802000c, 0xb0056026006002c00c, 0xb8056026007002c00c
]

private def clauses11 : List Nat := [
  0xc0058026008003000c, 0xa4050027004802000e, 0xac050027005802000e, 0xb0052027006002400e,
  0xb4052027006802400e, 0xb0056027006002c00e, 0xbc0520280078024010, 0xac0540280058028010,
  0xbc0540280078028010, 0x1940c80620028010004, 0x1b80c80620070010004, 0x19c0ca0620038014004,
  0x1a80ca0620050014004, 0x1ac0ce062005801c004, 0x1b40ce062006801c004, 0x1ac0d40620058028004,
  0x1b80d6062007002c004, 0x1b80da0620070034004, 0x1b00ca0640060014008, 0x1bc0ca0640078014008,
  0x1b00cc0640060018008, 0x1b80cc0640070018008, 0x1b00d20640060024008, 0x1bc0d20640078024008,
  0x1bc0dc0640078038008, 0x1b00ce065006001c00a, 0x1bc0d4065007802800a, 0x1c00d4065008002800a,
  0x1c00d8065008003000a, 0x1ac0d0066005802000c, 0x1b00d6066006002c00c, 0x1b80d6066007002c00c,
  0x1c00d8066008003000c, 0x1a40d0067004802000e, 0x1ac0d0067005802000e, 0x1b00d2067006002400e,
  0x1b40d2067006802400e, 0x1b00d6067006002c00e, 0x1bc0d20680078024010, 0x1ac0d40680058028010,
  0x1bc0d40680078028010, 0x1d40e80720028010004, 0x1f80e80720070010004, 0x1dc0ea0720038014004,
  0x1e80ea0720050014004, 0x1ec0ee072005801c004, 0x1f40ee072006801c004, 0x1ec0f40720058028004,
  0x1f80f6072007002c004, 0x1f80fa0720070034004, 0x1f00ea0740060014008, 0x1fc0ea0740078014008,
  0x1f00ec0740060018008, 0x1f80ec0740070018008, 0x1f00f20740060024008, 0x1fc0f20740078024008,
  0x1fc0fc0740078038008, 0x1f00ee075006001c00a, 0x1fc0f4075007802800a, 0x2000f4075008002800a,
  0x2000f8075008003000a, 0x1ec0f0076005802000c, 0x1f00f6076006002c00c, 0x1f80f6076007002c00c,
  0x2000f8076008003000c, 0x1e40f0077004802000e, 0x1ec0f0077005802000e, 0x1f00f2077006002400e,
  0x1f40f2077006802400e, 0x1f00f6077006002c00e, 0x1fc0f20780078024010, 0x1ec0f40780058028010,
  0x1fc0f40780078028010, 0x9c04a02100b8054022, 0xbc04a02100f8054022, 0xc004a0210100054022,
  0xa004c02100c0058022, 0xb804c02100f0058022, 0xc004c0210100058022, 0xa004e02100c005c022,
  0xb404e02100e805c022, 0xbc05002100f8060022, 0xb805a02100f0074022, 0xc005a0210100074022,
  0xbc05c02100f8078022, 0x9004602200a004c024, 0xa804602200d004c024, 0xb404602200e804c024,
  0x9404802200a8050024, 0xb804802200f0050024, 0x9c04a02200b8054024, 0xa804a02200d0054024,
  0xb404e02200e805c024, 0xac05402200d8068024, 0xb805a02200f0074024, 0x9804802300b0050026
]

private def clauses12 : List Nat := [
  0xa404802300c8050026, 0xa004c02300c0058026, 0xc004c0230100058026, 0xa405002300c8060026,
  0xa805002300d0060026, 0xb405202300e8064026, 0xc00540230100068026, 0xc005a0230100074026,
  0xb004a02400e0054028, 0xbc04a02400f8054028, 0xb004c02400e0058028, 0xb804c02400f0058028,
  0xb005202400e0064028, 0xbc05202400f8064028, 0xbc05c02400f8078028, 0xb004e02500e005c02a,
  0xbc05402500f806802a, 0xc0054025010006802a, 0xc0058025010007002a, 0xac05002600d806002c,
  0xb805602600f006c02c, 0xc0058026010007002c, 0xa405002700c806002e, 0xac05002700d806002e,
  0xb005202700e006402e, 0xb405202700e806402e, 0xb005602700e006c02e, 0xbc05202800f8064030,
  0xac05402800d8068030, 0xbc05402800f8068030, 0xdc06a03100b8054022, 0xfc06a03100f8054022,
  0x10006a0310100054022, 0xe006c03100c0058022, 0xf806c03100f0058022, 0x10006c0310100058022,
  0xe006e03100c005c022, 0xf406e03100e805c022, 0xfc07003100f8060022, 0xf807a03100f0074022,
  0x10007a0310100074022, 0xfc07c03100f8078022, 0xd006603200a004c024, 0xe806603200d004c024,
  0xf406603200e804c024, 0xd406803200a8050024, 0xf806803200f0050024, 0xdc06a03200b8054024,
  0xe806a03200d0054024, 0xec06e03200d805c024, 0xf406e03200e805c024, 0xf807603200f006c024,
  0xf807a03200f0074024, 0xd806803300b0050026, 0xe406803300c8050026, 0xe006c03300c0058026,
  0x10006c0330100058026, 0xe407003300c8060026, 0xe807003300d0060026, 0xf407203300e8064026,
  0x1000740330100068026, 0x10007a0330100074026, 0xf006a03400e0054028, 0xfc06a03400f8054028,
  0xf006c03400e0058028, 0xf806c03400f0058028, 0xf007203400e0064028, 0xfc07203400f8064028,
  0xfc07c03400f8078028, 0xf006e03500e005c02a, 0xfc07403500f806802a, 0x100074035010006802a,
  0x100078035010007002a, 0xec07003600d806002c, 0xf007603600e006c02c, 0xf807603600f006c02c,
  0x100078036010007002c, 0xe407003700c806002e, 0xec07003700d806002e, 0xf007203700e006402e,
  0xf407203700e806402e, 0xf007603700e006c02e, 0xfc07203800f8064030, 0xec07403800d8068030,
  0xfc07403800f8068030, 0x1dc0ea07100b8054022, 0x1fc0ea07100f8054022, 0x2000ea0710100054022,
  0x1e00ec07100c0058022, 0x1f80ec07100f0058022, 0x2000ec0710100058022, 0x1e00ee07100c005c022,
  0x1f40ee07100e805c022, 0x1fc0f007100f8060022, 0x1f80fa07100f0074022, 0x2000fa0710100074022
]

private def clauses13 : List Nat := [
  0x1fc0fc07100f8078022, 0x1d00e607200a004c024, 0x1e80e607200d004c024, 0x1f40e607200e804c024,
  0x1d40e807200a8050024, 0x1f80e807200f0050024, 0x1dc0ea07200b8054024, 0x1e80ea07200d0054024,
  0x1f40ee07200e805c024, 0x1ec0f407200d8068024, 0x1f80fa07200f0074024, 0x1d80e807300b0050026,
  0x1e40e807300c8050026, 0x1e00ec07300c0058026, 0x2000ec0730100058026, 0x1e40f007300c8060026,
  0x1e80f007300d0060026, 0x1f40f207300e8064026, 0x2000f40730100068026, 0x2000fa0730100074026,
  0x1f00ea07400e0054028, 0x1fc0ea07400f8054028, 0x1f00ec07400e0058028, 0x1f80ec07400f0058028,
  0x1f00f207400e0064028, 0x1fc0f207400f8064028, 0x1fc0fc07400f8078028, 0x1f00ee07500e005c02a,
  0x1fc0f407500f806802a, 0x2000f4075010006802a, 0x2000f8075010007002a, 0x1ec0f007600d806002c,
  0x1f00f607600e006c02c, 0x1f80f607600f006c02c, 0x2000f8076010007002c, 0x1e40f007700c806002e,
  0x1ec0f007700d806002e, 0x1f00f207700e006402e, 0x1f40f207700e806402e, 0x1fc0f207800f8064030,
  0x1ec0f407800d8068030, 0x1fc0f407800f8068030, 0xdc06a0310138094042, 0xfc06a0310178094042,
  0x10006a0310180094042, 0xe006c0310140098042, 0xf806c0310170098042, 0x10006c0310180098042,
  0xe006e031014009c042, 0xf406e031016809c042, 0xfc07003101780a0042, 0xf807a03101700b4042,
  0x10007a03101800b4042, 0xfc07c03101780b8042, 0xd0066032012008c044, 0xe8066032015008c044,
  0xf4066032016808c044, 0xd40680320128090044, 0xf80680320170090044, 0xdc06a0320138094044,
  0xe806a0320150094044, 0xec06e032015809c044, 0xf406e032016809c044, 0xec07403201580a8044,
  0xf807603201700ac044, 0xf807a03201700b4044, 0xd80680330130090046, 0xe40680330148090046,
  0xe006c0330140098046, 0x10006c0330180098046, 0xe407003301480a0046, 0xe807003301500a0046,
  0xf407203301680a4046, 0x10007403301800a8046, 0x10007a03301800b4046, 0xf006a0340160094048,
  0xfc06a0340178094048, 0xf006c0340160098048, 0xf806c0340170098048, 0xf007203401600a4048,
  0xfc07203401780a4048, 0xfc07c03401780b8048, 0xf006e035016009c04a, 0xfc07403501780a804a,
  0x10007403501800a804a, 0x10007803501800b004a, 0xec07003601580a004c, 0xf007603601600ac04c,
  0xf807603601700ac04c, 0x10007803601800b004c, 0xe407003701480a004e, 0xec07003701580a004e,
  0xf007203701600a404e, 0xf407203701680a404e, 0xf007603701600ac04e, 0xfc07203801780a4050
]

private def clauses14 : List Nat := [
  0xec07403801580a8050, 0xfc07403801780a8050, 0x11c08a0410138094042, 0x13c08a0410178094042,
  0x14008a0410180094042, 0x12008c0410140098042, 0x13808c0410170098042, 0x14008c0410180098042,
  0x12008e041014009c042, 0x13408e041016809c042, 0x13c09004101780a0042, 0x13809a04101700b4042,
  0x14009a04101800b4042, 0x13c09c04101780b8042, 0x110086042012008c044, 0x128086042015008c044,
  0x134086042016808c044, 0x1140880420128090044, 0x1380880420170090044, 0x11c08a0420138094044,
  0x12808a0420150094044, 0x1180880430130090046, 0x12008c0430140098046, 0x14008c0430180098046,
  0x12409004301480a0046, 0x12809004301500a0046, 0x13409204301680a4046, 0x14009404301800a8046,
  0x14009a04301800b4046, 0x13008a0440160094048, 0x13c08a0440178094048, 0x13008c0440160098048,
  0x13808c0440170098048, 0x13009204401600a4048, 0x13c09204401780a4048, 0x13c09c04401780b8048,
  0x13008e045016009c04a, 0x13c09404501780a804a, 0x14009404501800a804a, 0x14009804501800b004a,
  0x12c09004601580a004c, 0x13009604601600ac04c, 0x13809604601700ac04c, 0x14009804601800b004c,
  0x12409004701480a004e, 0x12c09004701580a004e, 0x13009204701600a404e, 0x13409204701680a404e,
  0x13009604701600ac04e, 0x13c09204801780a4050, 0x12c09404801580a8050, 0x13c09404801780a8050,
  0x11c08a04101b80d4062, 0x13c08a04101f80d4062, 0x14008a04102000d4062, 0x12008c04101c00d8062,
  0x13808c04101f00d8062, 0x14008c04102000d8062, 0x12008e04101c00dc062, 0x13408e04101e80dc062,
  0x13c09004101f80e0062, 0x13809a04101f00f4062, 0x14009a04102000f4062, 0x13c09c04101f80f8062,
  0x11008604201a00cc064, 0x12808604201d00cc064, 0x13408604201e80cc064, 0x11408804201a80d0064,
  0x13808804201f00d0064, 0x11c08a04201b80d4064, 0x12808a04201d00d4064, 0x12c08e04201d80dc064,
  0x13408e04201e80dc064, 0x12c09404201d80e8064, 0x13809604201f00ec064, 0x13809a04201f00f4064,
  0x11808804301b00d0066, 0x12008c04301c00d8066, 0x14008c04302000d8066, 0x12409004301c80e0066,
  0x12809004301d00e0066, 0x13409204301e80e4066, 0x14009404302000e8066, 0x14009a04302000f4066,
  0x13008a04401e00d4068, 0x13c08a04401f80d4068, 0x13008c04401e00d8068, 0x13808c04401f00d8068,
  0x13009204401e00e4068, 0x13c09204401f80e4068, 0x13c09c04401f80f8068, 0x13008e04501e00dc06a,
  0x13c09404501f80e806a, 0x14009404502000e806a, 0x14009804502000f006a, 0x12c09004601d80e006c
]

private def clauses15 : List Nat := [
  0x13009604601e00ec06c, 0x13809604601f00ec06c, 0x14009804602000f006c, 0x12409004701c80e006e,
  0x12c09004701d80e006e, 0x13009204701e00e406e, 0x13409204701e80e406e, 0x13009604701e00ec06e,
  0x13c09204801f80e4070, 0x12c09404801d80e8070, 0x13c09404801f80e8070, 0x15c0aa05101b80d4062,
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
  0x17c0aa0510278114082, 0x1800aa0510280114082, 0x1600ac0510240118082, 0x1780ac0510270118082,
  0x1800ac0510280118082, 0x1600ae051024011c082, 0x1740ae051026811c082, 0x17c0b00510278120082,
  0x1780ba0510270134082, 0x1800ba0510280134082, 0x17c0bc0510278138082, 0x1500a6052022010c084,
  0x1680a6052025010c084, 0x1740a6052026810c084, 0x1540a80520228110084, 0x1780a80520270110084,
  0x15c0aa0520238114084, 0x1680aa0520250114084, 0x16c0ae052025811c084, 0x1740ae052026811c084,
  0x16c0b40520258128084, 0x1780b6052027012c084, 0x1780ba0520270134084, 0x1580a80530230110086,
  0x1640a80530248110086, 0x1600ac0530240118086, 0x1800ac0530280118086, 0x1640b00530248120086
]

private def clauses16 : List Nat := [
  0x1680b00530250120086, 0x1740b20530268124086, 0x1800b40530280128086, 0x1800ba0530280134086,
  0x1700aa0540260114088, 0x17c0aa0540278114088, 0x1700ac0540260118088, 0x1780ac0540270118088,
  0x1700b20540260124088, 0x17c0b20540278124088, 0x17c0bc0540278138088, 0x1700ae055026011c08a,
  0x17c0b4055027812808a, 0x1800b4055028012808a, 0x1800b8055028013008a, 0x1700b6056026012c08c,
  0x1780b6056027012c08c, 0x1800b8056028013008c, 0x1640b0057024812008e, 0x16c0b0057025812008e,
  0x1700b2057026012408e, 0x1740b2057026812408e, 0x1700b6057026012c08e, 0x17c0b20580278124090,
  0x16c0b40580258128090, 0x17c0b40580278128090, 0x19c0ca0610238114082, 0x1bc0ca0610278114082,
  0x1c00ca0610280114082, 0x1a00cc0610240118082, 0x1b80cc0610270118082, 0x1c00cc0610280118082,
  0x1a00ce061024011c082, 0x1b40ce061026811c082, 0x1bc0d00610278120082, 0x1b80da0610270134082,
  0x1c00da0610280134082, 0x1bc0dc0610278138082, 0x1900c6062022010c084, 0x1a80c6062025010c084,
  0x1b40c6062026810c084, 0x1940c80620228110084, 0x1b80c80620270110084, 0x19c0ca0620238114084,
  0x1ac0ce062025811c084, 0x1b40ce062026811c084, 0x1b80d6062027012c084, 0x1b80da0620270134084,
  0x1980c80630230110086, 0x1a40c80630248110086, 0x1a00cc0630240118086, 0x1c00cc0630280118086,
  0x1a40d00630248120086, 0x1a80d00630250120086, 0x1b40d20630268124086, 0x1c00d40630280128086,
  0x1c00da0630280134086, 0x1b00ca0640260114088, 0x1bc0ca0640278114088, 0x1b00cc0640260118088,
  0x1b80cc0640270118088, 0x1b00d20640260124088, 0x1bc0d20640278124088, 0x1bc0dc0640278138088,
  0x1b00ce065026011c08a, 0x1bc0d4065027812808a, 0x1c00d4065028012808a, 0x1c00d8065028013008a,
  0x1ac0d0066025812008c, 0x1b00d6066026012c08c, 0x1b80d6066027012c08c, 0x1c00d8066028013008c,
  0x1a40d0067024812008e, 0x1ac0d0067025812008e, 0x1b00d2067026012408e, 0x1b40d2067026812408e,
  0x1b00d6067026012c08e, 0x1bc0d20680278124090, 0x1ac0d40680258128090, 0x1bc0d40680278128090,
  0x19c0ca06102b81540a2, 0x1bc0ca06102f81540a2, 0x1c00ca06103001540a2, 0x1a00cc06102c01580a2,
  0x1b80cc06102f01580a2, 0x1c00cc06103001580a2, 0x1a00ce06102c015c0a2, 0x1b40ce06102e815c0a2,
  0x1bc0d006102f81600a2, 0x1b80da06102f01740a2, 0x1c00da06103001740a2, 0x1bc0dc06102f81780a2,
  0x1900c606202a014c0a4, 0x1a80c606202d014c0a4, 0x1b40c606202e814c0a4, 0x1940c806202a81500a4
]

private def clauses17 : List Nat := [
  0x1b80c806202f01500a4, 0x19c0ca06202b81540a4, 0x1a80ca06202d01540a4, 0x1ac0ce06202d815c0a4,
  0x1b40ce06202e815c0a4, 0x1ac0d406202d81680a4, 0x1b80d606202f016c0a4, 0x1b80da06202f01740a4,
  0x1980c806302b01500a6, 0x1a40c806302c81500a6, 0x1a00cc06302c01580a6, 0x1c00cc06303001580a6,
  0x1a40d006302c81600a6, 0x1a80d006302d01600a6, 0x1b40d206302e81640a6, 0x1c00d406303001680a6,
  0x1c00da06303001740a6, 0x1b00ca06402e01540a8, 0x1bc0ca06402f81540a8, 0x1b00cc06402e01580a8,
  0x1b80cc06402f01580a8, 0x1b00d206402e01640a8, 0x1bc0d206402f81640a8, 0x1bc0dc06402f81780a8,
  0x1b00ce06502e015c0aa, 0x1bc0d406502f81680aa, 0x1c00d406503001680aa, 0x1c00d806503001700aa,
  0x1ac0d006602d81600ac, 0x1b00d606602e016c0ac, 0x1b80d606602f016c0ac, 0x1c00d806603001700ac,
  0x1a40d006702c81600ae, 0x1ac0d006702d81600ae, 0x1b00d206702e01640ae, 0x1b40d206702e81640ae,
  0x1b00d606702e016c0ae, 0x1bc0d206802f81640b0, 0x1ac0d406802d81680b0, 0x1bc0d406802f81680b0,
  0x1dc0ea07102b81540a2, 0x1fc0ea07102f81540a2, 0x2000ea07103001540a2, 0x1e00ec07102c01580a2,
  0x1f80ec07102f01580a2, 0x2000ec07103001580a2, 0x1e00ee07102c015c0a2, 0x1f40ee07102e815c0a2,
  0x1fc0f007102f81600a2, 0x1f80fa07102f01740a2, 0x2000fa07103001740a2, 0x1fc0fc07102f81780a2,
  0x1d00e607202a014c0a4, 0x1e80e607202d014c0a4, 0x1f40e607202e814c0a4, 0x1d40e807202a81500a4,
  0x1f80e807202f01500a4, 0x1dc0ea07202b81540a4, 0x1e80ea07202d01540a4, 0x1ec0ee07202d815c0a4,
  0x1f40ee07202e815c0a4, 0x1ec0f407202d81680a4, 0x1f80f607202f016c0a4, 0x1f80fa07202f01740a4,
  0x1d80e807302b01500a6, 0x1e40e807302c81500a6, 0x1e00ec07302c01580a6, 0x2000ec07303001580a6,
  0x1e40f007302c81600a6, 0x1e80f007302d01600a6, 0x1f40f207302e81640a6, 0x2000f407303001680a6,
  0x2000fa07303001740a6, 0x1f00ea07402e01540a8, 0x1fc0ea07402f81540a8, 0x1f00ec07402e01580a8,
  0x1f80ec07402f01580a8, 0x1f00f207402e01640a8, 0x1fc0f207402f81640a8, 0x1fc0fc07402f81780a8,
  0x1f00ee07502e015c0aa, 0x1fc0f407502f81680aa, 0x2000f407503001680aa, 0x2000f807503001700aa,
  0x1ec0f007602d81600ac, 0x1f00f607602e016c0ac, 0x1f80f607602f016c0ac, 0x2000f807603001700ac,
  0x1e40f007702c81600ae, 0x1ec0f007702d81600ae, 0x1f00f207702e01640ae, 0x1f40f207702e81640ae,
  0x1f00f607702e016c0ae, 0x1fc0f207802f81640b0, 0x1ec0f407802d81680b0, 0x1fc0f407802f81680b0
]

private def clauses18 : List Nat := [
  0x1dc0ea07103381940c2, 0x1fc0ea07103781940c2, 0x2000ea07103801940c2, 0x1e00ec07103401980c2,
  0x1f80ec07103701980c2, 0x2000ec07103801980c2, 0x1e00ee071034019c0c2, 0x1f40ee071036819c0c2,
  0x1fc0f007103781a00c2, 0x1f80fa07103701b40c2, 0x2000fa07103801b40c2, 0x1fc0fc07103781b80c2,
  0x1d00e6072032018c0c4, 0x1e80e6072035018c0c4, 0x1f40e6072036818c0c4, 0x1d40e807203281900c4,
  0x1f80e807203701900c4, 0x1dc0ea07203381940c4, 0x1e80ea07203501940c4, 0x1f40ee072036819c0c4,
  0x1f80fa07203701b40c4, 0x1d80e807303301900c6, 0x1e40e807303481900c6, 0x1e00ec07303401980c6,
  0x2000ec07303801980c6, 0x1e40f007303481a00c6, 0x1e80f007303501a00c6, 0x1f40f207303681a40c6,
  0x2000f407303801a80c6, 0x2000fa07303801b40c6, 0x1f00ea07403601940c8, 0x1fc0ea07403781940c8,
  0x1f00ec07403601980c8, 0x1f80ec07403701980c8, 0x1f00f207403601a40c8, 0x1fc0f207403781a40c8,
  0x1fc0fc07403781b80c8, 0x1f00ee075036019c0ca, 0x1fc0f407503781a80ca, 0x2000f407503801a80ca,
  0x2000f807503801b00ca, 0x1ec0f007603581a00cc, 0x1f00f607603601ac0cc, 0x1f80f607603701ac0cc,
  0x2000f807603801b00cc, 0x1e40f007703481a00ce, 0x1ec0f007703581a00ce, 0x1f00f207703601a40ce,
  0x1f40f207703681a40ce, 0x1f00f607703601ac0ce, 0x1fc0f207803781a40d0, 0x1ec0f407803581a80d0,
  0x1fc0f407803781a80d0, 0x900440140090010004, 0x940440150090014004, 0x9c044017009001c004,
  0xa804401a0090028004, 0xac04401b009002c004, 0xb404401d0090034004, 0xb804401e0090038004,
  0x9804801600a0018008, 0xa404801900a0024008, 0xb004801c00a0030008, 0xb804801e00a0038008,
  0xbc04801f00a003c008, 0x9c04a01700a801c00a, 0xa804a01a00a802800a, 0xb004a01c00a803000a,
  0xbc04a01f00a803c00a, 0xc004a02000a804000a, 0xa004c01800b002000c, 0xac04c01b00b002c00c,
  0xb004c01c00b003000c, 0xb804c01e00b003800c, 0xc004c02000b004000c, 0xa004e01800b802000e,
  0xa404e01900b802400e, 0xac04e01b00b802c00e, 0xb004e01c00b803000e, 0xb404e01d00b803400e,
  0xa405001900c0024010, 0xa805001a00c0028010, 0xac05001b00c002c010, 0xbc05001f00c003c010,
  0xb005201c00c8030012, 0xb405201d00c8034012, 0xbc05201f00c803c012, 0xac05401b00d002c014,
  0xbc05401f00d003c014, 0xc005402000d0040014, 0xb005601c00d8030016, 0xb805601e00d8038016,
  0xc005802000e0040018, 0xb805a01e00e803801a, 0xc005a02000e804001a, 0xbc05c01f00f003c01c
]

private def clauses19 : List Nat := [
  0x1d00e40140090010004, 0x1d40e40150090014004, 0x1dc0e4017009001c004, 0x1e80e401a0090028004,
  0x1ec0e401b009002c004, 0x1f40e401d0090034004, 0x1f80e401e0090038004, 0x1d40e801500a0014008,
  0x1d80e801600a0018008, 0x1e40e801900a0024008, 0x1f00e801c00a0030008, 0x1f80e801e00a0038008,
  0x1fc0e801f00a003c008, 0x1dc0ea01700a801c00a, 0x1e80ea01a00a802800a, 0x1f00ea01c00a803000a,
  0x1fc0ea01f00a803c00a, 0x2000ea02000a804000a, 0x1e00ec01800b002000c, 0x1ec0ec01b00b002c00c,
  0x1f00ec01c00b003000c, 0x1f80ec01e00b003800c, 0x2000ec02000b004000c, 0x1e00ee01800b802000e,
  0x1e40ee01900b802400e, 0x1ec0ee01b00b802c00e, 0x1f00ee01c00b803000e, 0x1f40ee01d00b803400e,
  0x1e40f001900c0024010, 0x1e80f001a00c0028010, 0x1ec0f001b00c002c010, 0x1fc0f001f00c003c010,
  0x1f00f201c00c8030012, 0x1f40f201d00c8034012, 0x1fc0f201f00c803c012, 0x1ec0f401b00d002c014,
  0x1fc0f401f00d003c014, 0x2000f402000d0040014, 0x1f00f601c00d8030016, 0x1f80f601e00d8038016,
  0x2000f802000e0040018, 0x1f80fa01e00e803801a, 0x2000fa02000e804001a, 0x1fc0fc01f00f003c01c,
  0x1d00e40640310010004, 0x1d40e40650310014004, 0x1dc0e4067031001c004, 0x1e80e406a0310028004,
  0x1ec0e406b031002c004, 0x1f40e406d0310034004, 0x1f80e406e0310038004, 0x1d40e80650320014008,
  0x1d80e80660320018008, 0x1e40e80690320024008, 0x1f00e806c0320030008, 0x1f80e806e0320038008,
  0x1fc0e806f032003c008, 0x1dc0ea067032801c00a, 0x1e80ea06a032802800a, 0x1f00ea06c032803000a,
  0x1fc0ea06f032803c00a, 0x2000ea070032804000a, 0x1e00ec068033002000c, 0x1ec0ec06b033002c00c,
  0x1f00ec06c033003000c, 0x1f80ec06e033003800c, 0x2000ec070033004000c, 0x1e00ee068033802000e,
  0x1e40ee069033802400e, 0x1ec0ee06b033802c00e, 0x1f00ee06c033803000e, 0x1f40ee06d033803400e,
  0x1e40f00690340024010, 0x1e80f006a0340028010, 0x1ec0f006b034002c010, 0x1fc0f006f034003c010,
  0x1f00f206c0348030012, 0x1f40f206d0348034012, 0x1fc0f206f034803c012, 0x1ec0f406b035002c014,
  0x1fc0f406f035003c014, 0x2000f40700350040014, 0x1f00f606c0358030016, 0x1f80f606e0358038016,
  0x2000f80700360040018, 0x1f80fa06e036803801a, 0x2000fa070036804001a, 0x1fc0fc06f037003c01c,
  0xd40620250108054022, 0xd80620260108058022, 0xdc062027010805c022, 0xe00620280108060022,
  0xf406202d0108074022, 0xf806202e0108078022, 0xfc06202f010807c022, 0x1000620300108080022
]

private def clauses20 : List Nat := [
  0xcc064023011004c024, 0xd00640240110050024, 0xd40640250110054024, 0xdc064027011005c024,
  0xf406402d0110074024, 0xd00660240118050026, 0xd80660260118058026, 0xe00660280118060026,
  0xe40660290118064026, 0xe806602a0118068026, 0xf406602d0118074026, 0x1000660300118080026,
  0xd40680250120054028, 0xd80680260120058028, 0xe40680290120064028, 0xf006802c0120070028,
  0xf806802e0120078028, 0xfc06802f012007c028, 0xdc06a027012805c02a, 0xe806a02a012806802a,
  0xf006a02c012807002a, 0xfc06a02f012807c02a, 0x10006a030012808002a, 0xe006c028013006002c,
  0xec06c02b013006c02c, 0xf006c02c013007002c, 0xf806c02e013007802c, 0x10006c030013008002c,
  0xe006e028013806002e, 0xe406e029013806402e, 0xec06e02b013806c02e, 0xf006e02c013807002e,
  0xf406e02d013807402e, 0xe40700290140064030, 0xe807002a0140068030, 0xec07002b014006c030,
  0xfc07002f014007c030, 0xf007202c0148070032, 0xf407202d0148074032, 0xfc07202f014807c032,
  0xec07402b015006c034, 0xfc07402f015007c034, 0x1000740300150080034, 0xf807602e0158078036,
  0x1000780300160080038, 0xf807a02e016807803a, 0x10007a030016808003a, 0xfc07c02f017007c03c,
  0x1140820350188094042, 0x1180820360188098042, 0x11c082037018809c042, 0x12008203801880a0042,
  0x13408203d01880b4042, 0x13808203e01880b8042, 0x13c08203f01880bc042, 0x14008204001880c0042,
  0x10c084033019008c044, 0x1100840340190090044, 0x1140840350190094044, 0x12808403a01900a8044,
  0x13408403d01900b4044, 0x1100860340198090046, 0x1180860360198098046, 0x12008603801980a0046,
  0x12408603901980a4046, 0x12808603a01980a8046, 0x13408603d01980b4046, 0x14008604001980c0046,
  0x11408803501a0094048, 0x11808803601a0098048, 0x13008803c01a00b0048, 0x13c08803f01a00bc048,
  0x11c08a03701a809c04a, 0x12808a03a01a80a804a, 0x13008a03c01a80b004a, 0x13c08a03f01a80bc04a,
  0x14008a04001a80c004a, 0x12008c03801b00a004c, 0x12c08c03b01b00ac04c, 0x13008c03c01b00b004c,
  0x13808c03e01b00b804c, 0x14008c04001b00c004c, 0x12408e03901b80a404e, 0x12c08e03b01b80ac04e,
  0x13008e03c01b80b004e, 0x12409003901c00a4050, 0x12809003a01c00a8050, 0x12c09003b01c00ac050,
  0x13c09003f01c00bc050, 0x13009203c01c80b0052, 0x13409203d01c80b4052, 0x13c09203f01c80bc052,
  0x12c09403b01d00ac054, 0x13c09403f01d00bc054, 0x14009404001d00c0054, 0x13009603c01d80b0056
]

private def clauses21 : List Nat := [
  0x13809603e01d80b8056, 0x14009804001e00c0058, 0x13809a03e01e80b805a, 0x14009a04001e80c005a,
  0x13c09c03f01f00bc05c, 0x1540a204502080d4062, 0x1580a204602080d8062, 0x15c0a204702080dc062,
  0x1600a204802080e0062, 0x1740a204d02080f4062, 0x1780a204e02080f8062, 0x17c0a204f02080fc062,
  0x1800a20500208100062, 0x14c0a404302100cc064, 0x1500a404402100d0064, 0x1540a404502100d4064,
  0x15c0a404702100dc064, 0x1680a404a02100e8064, 0x16c0a404b02100ec064, 0x1740a404d02100f4064,
  0x1780a404e02100f8064, 0x1500a604402180d0066, 0x1580a604602180d8066, 0x1600a604802180e0066,
  0x1680a604a02180e8066, 0x1740a604d02180f4066, 0x1800a60500218100066, 0x1540a804502200d4068,
  0x1580a804602200d8068, 0x1700a804c02200f0068, 0x1780a804e02200f8068, 0x17c0a804f02200fc068,
  0x15c0aa04702280dc06a, 0x1680aa04a02280e806a, 0x1700aa04c02280f006a, 0x17c0aa04f02280fc06a,
  0x1800aa050022810006a, 0x1600ac04802300e006c, 0x16c0ac04b02300ec06c, 0x1700ac04c02300f006c,
  0x1640ae04902380e406e, 0x16c0ae04b02380ec06e, 0x1700ae04c02380f006e, 0x1640b004902400e4070,
  0x1680b004a02400e8070, 0x16c0b004b02400ec070, 0x1700b204c02480f0072, 0x1740b204d02480f4072,
  0x17c0b204f02480fc072, 0x16c0b404b02500ec074, 0x17c0b404f02500fc074, 0x1800b40500250100074,
  0x1780b604e02580f8076, 0x1800b80500260100078, 0x1780ba04e02680f807a, 0x1800ba050026810007a,
  0x1940c20550288114082, 0x1980c20560288118082, 0x19c0c2057028811c082, 0x1a00c20580288120082,
  0x1b40c205d0288134082, 0x1b80c205e0288138082, 0x1bc0c205f028813c082, 0x1c00c20600288140082,
  0x18c0c4053029010c084, 0x1900c40540290110084, 0x1940c40550290114084, 0x19c0c4057029011c084,
  0x1a80c405a0290128084, 0x1ac0c405b029012c084, 0x1b40c405d0290134084, 0x1b80c405e0290138084,
  0x1900c60540298110086, 0x1980c60560298118086, 0x1a00c60580298120086, 0x1a40c60590298124086,
  0x1a80c605a0298128086, 0x1b40c605d0298134086, 0x1c00c60600298140086, 0x1940c805502a0114088,
  0x1980c805602a0118088, 0x1a40c805902a0124088, 0x1b00c805c02a0130088, 0x1b80c805e02a0138088,
  0x1bc0c805f02a013c088, 0x19c0ca05702a811c08a, 0x1a80ca05a02a812808a, 0x1b00ca05c02a813008a,
  0x1bc0ca05f02a813c08a, 0x1c00ca06002a814008a, 0x1a00cc05802b012008c, 0x1ac0cc05b02b012c08c,
  0x1b80cc05e02b013808c, 0x1c00cc06002b014008c, 0x1a40ce05902b812408e, 0x1ac0ce05b02b812c08e
]

private def clauses22 : List Nat := [
  0x1b00ce05c02b813008e, 0x1b40ce05d02b813408e, 0x1a40d005902c0124090, 0x1a80d005a02c0128090,
  0x1ac0d005b02c012c090, 0x1bc0d005f02c013c090, 0x1b00d205c02c8130092, 0x1b40d205d02c8134092,
  0x1bc0d205f02c813c092, 0x1ac0d405b02d012c094, 0x1bc0d405f02d013c094, 0x1c00d406002d0140094,
  0x1b00d605c02d8130096, 0x1b80d605e02d8138096, 0x1c00d806002e0140098, 0x1b80da05e02e813809a,
  0x1c00da06002e814009a, 0x1bc0dc05f02f013c09c, 0x1d40e206503081540a2, 0x1d80e206603081580a2,
  0x1dc0e2067030815c0a2, 0x1e00e206803081600a2, 0x1f40e206d03081740a2, 0x1f80e206e03081780a2,
  0x1fc0e206f030817c0a2, 0x2000e207003081800a2, 0x1cc0e4063031014c0a4, 0x1d00e406403101500a4,
  0x1d40e406503101540a4, 0x1dc0e4067031015c0a4, 0x1e80e406a03101680a4, 0x1f40e406d03101740a4,
  0x1f80e406e03101780a4, 0x1d00e606403181500a6, 0x1d80e606603181580a6, 0x1e00e606803181600a6,
  0x1e40e606903181640a6, 0x1e80e606a03181680a6, 0x1f40e606d03181740a6, 0x2000e607003181800a6,
  0x1d40e806503201540a8, 0x1d80e806603201580a8, 0x1e40e806903201640a8, 0x1f00e806c03201700a8,
  0x1f80e806e03201780a8, 0x1fc0e806f032017c0a8, 0x1dc0ea067032815c0aa, 0x1e80ea06a03281680aa,
  0x1f00ea06c03281700aa, 0x1fc0ea06f032817c0aa, 0x2000ea07003281800aa, 0x1e00ec06803301600ac,
  0x1ec0ec06b033016c0ac, 0x1f00ec06c03301700ac, 0x1f80ec06e03301780ac, 0x2000ec07003301800ac,
  0x1e00ee06803381600ae, 0x1e40ee06903381640ae, 0x1ec0ee06b033816c0ae, 0x1f00ee06c03381700ae,
  0x1f40ee06d03381740ae, 0x1e40f006903401640b0, 0x1e80f006a03401680b0, 0x1ec0f006b034016c0b0,
  0x1fc0f006f034017c0b0, 0x1f00f206c03481700b2, 0x1f40f206d03481740b2, 0x1fc0f206f034817c0b2,
  0x1ec0f406b035016c0b4, 0x1fc0f406f035017c0b4, 0x2000f407003501800b4, 0x1f80f606e03581780b6,
  0x2000f807003601800b8, 0x1f80fa06e03681780ba, 0x2000fa07003681800ba, 0x1fc0fc06f037017c0bc,
  0x2400616e, 0xb785c0008010, 0xb8803c00e172, 0xb9800c012174,
  0x5d401a00a, 0xba8034016176, 0xba85d801800a, 0xbb802c01a178,
  0xbb85e001400c, 0xbc801c01e17a, 0xbd85f0008010, 0x5f4036012,
  0xbe806c02617e, 0xbe85f8034012, 0xbf860002c014, 0xc08608028016,
  0xc18610040018, 0xc2804c036186, 0xc2861802401a, 0xc3862003c01c
]

private def clauses23 : List Nat := [
  0xc4862803801e, 0xc58630030020, 0x634052022, 0xc68638050022,
  0x63c062024, 0x3c006210, 0x1088848008008, 0x109803400e214,
  0x85400e008, 0x1c6022, 0x38c04627c, 0x9f01c4022,
  0x9f41ca024, 0x13e839404a27e, 0x13e89f81c8024, 0x9fc1ce026,
  0x13f839c04e280, 0x13f8a001cc026, 0xa041d2028, 0x14083a4052282,
  0x1408a081d0028, 0xa0c1d602a, 0x14183ac056284, 0x1418a101d402a,
  0xa141da02c, 0x14283b405a286, 0x1428a181d802c, 0xa1c1de02e,
  0x1438a201dc02e, 0xa241e2030, 0x2400631e, 0x18f8c80008010,
  0x190803c00e322, 0x191800c012324, 0xc9401a00a, 0x1928034016326,
  0x1928c9801800a, 0x193802c01a328, 0x1938ca001400c, 0x194801c01e32a,
  0x1958cb0008010, 0x196806c02632e, 0x1968cb8034012, 0x1978cc002c014,
  0x1988cc8028016, 0x1998cd0040018, 0x19a804c036336, 0x19a8cd802401a,
  0x19b8ce003c01c, 0x19c8ce803801e, 0x19d8cf0030020, 0xcf41d2022,
  0x19e83a404633e, 0x19e8cf81d0022, 0xcfc1e2024, 0x19f83c404a340,
  0x19f8d001e0024, 0xd041de026, 0x1a08d081dc026, 0x1a18d101c4028,
  0x1a283b4056346, 0x1a38d201d402c, 0x1a4839c05e34a, 0x1a5839406234c,
  0x1a68d381f4032, 0x1a78d401ec034, 0x1a883d406e352, 0xd4c202038,
  0x3c0063c0, 0x1e08f08008008, 0x1e1803400e3c4, 0xf1400e008,
  0x8c00642c, 0x21690b8008024, 0x217809c00e430, 0x10c4052008,
  0x21890c8050008, 0x10cc05600a, 0x94006462, 0x231919000802c,
  0x232808c00e466, 0x119c062008, 0x23380c4012468, 0x23391a0060008,
  0x11a404e00a, 0x234809c01646a, 0x23491a804c00a, 0x11ac05e00c,
  0x23580bc01a46c, 0x11b405200e, 0x23691b805000e, 0x11bc056010,
  0x23780ac022470, 0x23791c0054010, 0x23891c807c012, 0x23991d0080014
]

private def clauses24 : List Nat := [
  0x23a91d8070016, 0x23b91e0064018, 0x23c91e807801a, 0x11ec06e01c,
  0x23d91f006c01c, 0x23e80d403e47e, 0x11fc076020, 0x9c006498,
  0x24c9268008022, 0x24d80ac00e49c, 0x127405e008, 0x24e80bc01249e,
  0x127c06200a, 0x24f80c40164a0, 0x250809401a4a2, 0x251929005800e,
  0x1294052010, 0xa40064ce, 0x2679340008030, 0x26880bc00e4d2,
  0x134c046008, 0x269808c0124d4, 0x2699350044008, 0x135405a00a,
  0x26a80b40164d6, 0x26a935805800a, 0x135c05600c, 0x26b80ac01a4d8,
  0x26b936005400c, 0x136404e00e, 0x26c809c01e4da, 0x26c936804c00e,
  0x136c04a010, 0x26d80940224dc, 0x26d9370048010, 0x1374076012,
  0x26e9378074012, 0x137c06e014, 0x26f80dc02a4e0, 0x2709388068016,
  0x2719390080018, 0x272939806401a, 0x27393a007c01c, 0x13a407a01e,
  0xac006504, 0x2829418008026, 0x28380c400e508, 0x142405a008,
  0x28480b401250a, 0x2849428058008, 0x142c05200a, 0x28580a401650c,
  0x285943005000a, 0x143404600c, 0x286808c01a50e, 0x286943804400c,
  0x143c04a00e, 0x287809401e510, 0x287944004800e, 0x144405e010,
  0x28880bc022512, 0x288944805c010, 0x144c06e012, 0x28980dc026514,
  0x289945006c012, 0x28a80cc02a516, 0x28a9458064014, 0x28b9460074016,
  0x28c9468078018, 0x146c06a01a, 0x28d947006801a, 0x28e810403a51e,
  0x28e947808001c, 0x147c07201e, 0x28f948007001e, 0x29080fc042522,
  0x148c016022, 0xb400653a, 0x29d94f000802e, 0x29e809400e53e,
  0x14fc056008, 0x29f80ac012540, 0x29f9500054008, 0x150404600a,
  0x2a0808c016542, 0x2a0950804400a, 0x150c05200c, 0x2a1951005000c,
  0x151406200e, 0x2a280c401e546, 0x2a2951806000e, 0x151c04e010,
  0xbc006570, 0x2b895c8008028, 0x2b980b400e574, 0x15d404e008
]

private def clauses25 : List Nat := [
  0x2ba809c012576, 0x2ba95d804c008, 0x15dc04a00a, 0x2bb8094016578,
  0x2bb95e004800a, 0x15e406200c, 0x2bc80c401a57a, 0x2bc95e806000c,
  0x15ec05600e, 0x2bd80ac01e57c, 0x2bd95f005400e, 0x15f4046010,
  0x2be95f8044010, 0x15fc082012, 0xc40065a6, 0x2d396a000802a,
  0x2d480a400e5aa, 0x16ac04a008, 0x2d580940125ac, 0x2d596b0048008,
  0x16b405e00a, 0x2d680bc0165ae, 0x2d696b805c00a, 0x16bc04e00c,
  0x2d796c004c00c, 0x16c404600e, 0x2d8808c01e5b2, 0x16cc05a010,
  0x2d980b40225b4, 0x16d407a012, 0x2da80f40265b6, 0x2db96e0070014,
  0x2dc96e8080016, 0x2dd96f0074018, 0x2de96f807c01a, 0x2df970006801c,
  0x2e0970806c01e, 0x2e19710064020, 0x2e280440465c6, 0x2e3802c04a5c8,
  0x1724012026, 0x94006612, 0x309985000802c, 0x30a808c00e616,
  0x30b9860060008, 0x30c986804c00a, 0x30d80bc01a61c, 0x30e987805000e,
  0x30f80ac022620, 0x31080fc026622, 0x3119890080014, 0x3129898070016,
  0x31398a0064018, 0x18a407a01a, 0x9c006648, 0x3249928008022,
  0x32580ac00e64c, 0x193405e008, 0xa400667e, 0x33f9a00008030,
  0x34080bc00e682, 0x1a0c046008, 0x341808c012684, 0x3419a10044008,
  0x1a1405a00a, 0xac0066b4, 0x35a9ad8008026, 0x35b80c400e6b8,
  0x1ae405a008, 0x35c80b40126ba, 0x35c9ae8058008, 0x35d9af005000a,
  0x35e808c01a6be, 0x35f9b0004800e, 0x36080bc0226c2, 0x36180dc0266c4,
  0x3619b1006c012, 0x36280cc02a6c6, 0x3629b18064014, 0x3639b20074016,
  0x3649b28078018, 0x3659b3006801a, 0x366810403a6ce, 0x36780e403e6d0,
  0x3679b4007001e, 0x3689b4807c020, 0x369812c0466d4, 0x1b5408e024,
  0x36a9b5808c024, 0x1b5c0a2026, 0x36b9b600a0026, 0x1b6409a028,
  0x36c9b68098028, 0x36d81240566dc, 0x36e9b7808402c, 0x36f811405e6e0
]

private def clauses26 : List Nat := [
  0x370813c0626e2, 0x1b8c0ae032, 0x3719b900ac032, 0x1b940a6034,
  0xb40066ea, 0x3759bb000802e, 0x376809400e6ee, 0x3779bc0054008,
  0x378808c0166f2, 0x1bcc05200c, 0xbc006720, 0x3909c88008028,
  0x39180b400e724, 0x1c9404e008, 0xc4006756, 0x3ab9d6000802a,
  0x3ac80a400e75a, 0x1d6c04a008, 0x10c00678c, 0x3c69e38008044,
  0x3c7811c00e790, 0x1e44092008, 0x3c88124012792, 0x1e4c09600a,
  0x1140067c2, 0x3e19f1000804c, 0x3e2810c00e7c6, 0x1f1c0a2008,
  0x3e381440127c8, 0x3e39f200a0008, 0x1f2408e00a, 0x3e4811c0167ca,
  0x3e49f2808c00a, 0x3e5813c01a7cc, 0x1f3409200e, 0x3e69f3809000e,
  0x3e79f40094010, 0x3e89f480bc012, 0x3e99f500c0014, 0x3ea9f580b0016,
  0x3eb9f600a4018, 0x3ec9f680b801a, 0x3ed9f700ac01c, 0x1f740aa01e,
  0x11c0067f8, 0x3fc9fe8008042, 0x3fd812c00e7fc, 0x1ff409e008,
  0x3fe813c0127fe, 0x1ffc0a200a, 0x3ff8144016800, 0x3ffa0000a000a,
  0x200408a00c, 0x400811401a802, 0x200c09a00e, 0x401a01009800e,
  0x2014092010, 0x4028124022806, 0x201c0b2012, 0x12400682e,
  0x417a0c0008050, 0x418813c00e832, 0x20cc086008, 0x419810c012834,
  0x419a0d0084008, 0x20d409a00a, 0x41a8134016836, 0x41aa0d809800a,
  0x20dc09600c, 0x41b812c01a838, 0x41ba0e009400c, 0x20e408e00e,
  0x41c811c01e83a, 0x41ca0e808c00e, 0x20ec08a010, 0x41d811402283c,
  0x41da0f0088010, 0x20f40b6012, 0x41e816c02683e, 0x41ea0f80b4012,
  0x20fc0ae014, 0x41fa1000ac014, 0x420a1080a8016, 0x421a1100c0018,
  0x422a1180a401a, 0x423817c03a848, 0x21240ba01e, 0x12c006864,
  0x432a198008046, 0x433814400e868, 0x21a409a008, 0x434813401286a,
  0x434a1a8098008, 0x21ac09200a, 0x435812401686c, 0x436a1b808400c
]

private def clauses27 : List Nat := [
  0x21bc08a00e, 0x13400689a, 0x44da27000804e, 0x44e811400e89e,
  0x227c096008, 0x44f812c0128a0, 0x44fa280094008, 0x228408600a,
  0x450810c0168a2, 0x450a28808400a, 0x228c09200c, 0x451812401a8a4,
  0x452a2980a000e, 0x453811c0228a8, 0x45481540268aa, 0x455a2b00b4014,
  0x456a2b80a4016, 0x457a2c00bc018, 0x458a2c80ac01a, 0x22cc0b201c,
  0x459816403a8b4, 0x22d40c201e, 0x45aa2d80c001e, 0x45ba2e00b8020,
  0x45c80b40468ba, 0x22ec05e024, 0x13c0068d0, 0x468a348008048,
  0x469813400e8d4, 0x235408e008, 0x46a811c0128d6, 0x46aa35808c008,
  0x235c08a00a, 0x46b81140168d8, 0x46ba36008800a, 0x23640a200c,
  0x46ca3680a000c, 0x236c09600e, 0x144006906, 0x483a42000804a,
  0x484812400e90a, 0x242c08a008, 0x485811401290c, 0x485a430088008,
  0x243409e00a, 0x486813c01690e, 0x486a43809c00a, 0x243c08e00c,
  0x114006972, 0x4b9a5d000804c, 0x4ba810c00e976, 0x4bb8144012978,
  0x4bc811c01697a, 0x4bca5e808c00a, 0x4bd813c01a97c, 0x4be812401e97e,
  0x4bea5f809000e, 0x4bf812c022980, 0x4bfa600094010, 0x4c0817c026982,
  0x4c0a6080bc012, 0x4c1a6100c0014, 0x4c2a6180b0016, 0x4c3a6200a4018,
  0x4c4a6280b801a, 0x4c5a6300ac01c, 0x4c6815403e98e, 0x4c6a6380a801e,
  0x4c7816c042990, 0x4c7a6400b4020, 0x4c88194046992, 0x264c0da024,
  0x11c0069a8, 0x4d4a6a8008042, 0x4d5812c00e9ac, 0x26b409e008,
  0x4d6813c0129ae, 0x26bc0a200a, 0x1240069de, 0x4efa780008050,
  0x4f0813c00e9e2, 0x278c086008, 0x4f1810c0129e4, 0x4f1a790084008,
  0x279409a00a, 0x4f2a79809800a, 0x4f3812c01a9e8, 0x4f4a7a808c00e,
  0x4f581140229ec, 0x4f6816c0269ee, 0x4f7a7c00ac014, 0x4f8a7c80a8016,
  0x4f9a7d00c0018, 0x4faa7d80a401a, 0x4fb817c03a9f8, 0x4fc817403e9fa
]

private def clauses28 : List Nat := [
  0x4fda7f00b0020, 0x4fe81a40469fe, 0x4ffa8000e0024, 0x28040de026,
  0x12c006a14, 0x50aa858008046, 0x50b814400ea18, 0x50ca868098008,
  0x286c09200a, 0x134006a4a, 0x525a93000804e, 0x526811400ea4e,
  0x293c096008, 0x13c006a80, 0x540aa08008048, 0x541813400ea84,
  0x542811c012a86, 0x2a1c08a00a, 0x144006ab6, 0x55baae000804a,
  0x55c812400eaba, 0x2aec08a008, 0x194006b22, 0x591ac9000806c,
  0x592818c00eb26, 0x2c9c0e2008, 0x19c006b58, 0x5acad68008062,
  0x5ad81ac00eb5c, 0x2d740de008, 0x5ae81bc012b5e, 0x2d7c0e200a,
  0x5afad800e000a, 0x5b0819401ab62, 0x2d8c0da00e, 0x1a4006b8e,
  0x5c7ae40008070, 0x5c881bc00eb92, 0x2e4c0c6008, 0x1ac006bc4,
  0x5e2af18008066, 0x5e381c400ebc8, 0x2f240da008, 0x1b4006bfa,
  0x5fdaff000806e, 0x5fe819400ebfe, 0x2ffc0d6008, 0x5ffb0000d4008,
  0x30040c600a, 0x1bc006c30, 0x618b0c8008068, 0x61981b400ec34,
  0x30d40ce008, 0x61a819c012c36, 0x30dc0ca00a, 0x1c4006c66,
  0x633b1a000806a, 0x63481a400ec6a, 0x31ac0ca008, 0x194006cd2,
  0x669b35000806c, 0x66a818c00ecd6, 0x335c0e2008, 0x1c4006e16,
  0x70bb86000806a, 0x70c81a400ee1a, 0x386c0ca008, 0x214006e82,
  0x741ba1000808c, 0x742820c00ee86, 0x3a1c122008, 0x21c006eb8,
  0x75cbae8008082, 0x75d822c00eebc, 0x75e823c012ebe, 0x3afc12200a,
  0x75fbb0012000a, 0x760821401aec2, 0x3b0c11a00e, 0x224006eee,
  0x777bbc0008090, 0x778823c00eef2, 0x3bcc106008, 0x22c006f24,
  0x792bc98008086, 0x793824400ef28, 0x7948234012f2a, 0x3cac11200a,
  0x795bcb011000a, 0x3cb410600c, 0x796820c01af2e, 0x3cbc10a00e,
  0x234006f5a, 0x7adbd7000808e, 0x7ae821400ef5e, 0x7af822c012f60
]

private def clauses29 : List Nat := [
  0x3d8410600a, 0x7b0bd8810400a, 0x7b1822401af64, 0x3d9412200e,
  0x7b2bd9812000e, 0x3d9c10e010, 0x23c006f90, 0x7c8be48008088,
  0x7c9823400ef94, 0x7ca821c012f96, 0x3e5c10a00a, 0x7cbbe6010800a,
  0x3e6412200c, 0x244006fc6, 0x7e3bf2000808a, 0x7e4822400efca,
  0x3f2c10a008, 0x7e58214012fcc, 0x3f3411e00a, 0x7e6bf3811c00a,
  0x7e7821c01afd0, 0x7e8bf4810400e, 0x3f4c11a010, 0x214007032,
  0x819c0d000808c, 0x81a820c00f036, 0x40dc122008, 0x244007176,
  0x8bbc5e000808a, 0x8bc822400f17a, 0x45ec10a008, 0x8bd821401317c,
  0x45f411e00a, 0x2940071e2, 0x8f1c7900080ac, 0x8f2828c00f1e6,
  0x479c162008, 0x8f382c40131e8, 0x8f4c7a814c00a, 0x47ac15e00c,
  0x8f5c7b015c00c, 0x8f6c7b815000e, 0x8f7c7c0154010, 0x47c417e012,
  0x8f882fc0271f2, 0x8f9c7d0180014, 0x8fac7d8170016, 0x8fbc7e0164018,
  0x47e417a01a, 0x29c007218, 0x90cc8680080a2, 0x90d82ac00f21c,
  0x487415e008, 0x90e82bc01321e, 0x90ec87815c008, 0x487c16200a,
  0x90fc88016000a, 0x910829401b222, 0x488c15a00e, 0x2a400724e,
  0x927c9400080b0, 0x92882bc00f252, 0x494c146008, 0x2ac007284,
  0x942ca180080a6, 0x94382c400f288, 0x4a2415a008, 0x94482b401328a,
  0x4a2c15200a, 0x945ca3015000a, 0x946828c01b28e, 0x4a3c14a00e,
  0x947ca4014800e, 0x4a4415e010, 0x2b40072ba, 0x95dcaf00080ae,
  0x95e829400f2be, 0x4afc156008, 0x95f82ac0132c0, 0x95fcb00154008,
  0x4b0414600a, 0x960cb0814400a, 0x96182a401b2c4, 0x4b1416200e,
  0x962cb1816000e, 0x963cb2014c010, 0x4b2416a012, 0x2bc0072f0,
  0x978cbc80080a8, 0x97982b400f2f4, 0x4bd414e008, 0x97a829c0132f6,
  0x97acbd814c008, 0x4bdc14a00a, 0x97b82940172f8, 0x4be416200c
]

private def clauses30 : List Nat := [
  0x97c82c401b2fa, 0x97dcbf015400e, 0x4bf4146010, 0x2c4007326,
  0x993cca00080aa, 0x99482a400f32a, 0x4cac14a008, 0x995829401332c,
  0x995ccb0148008, 0x4cb415e00a, 0x996ccb815c00a, 0x997829c01b330,
  0x998ccc814400e, 0x4ccc15a010, 0x99982b4023334, 0x99a82f4027336,
  0x99bcce0170014, 0x99ccce8180016, 0x99dccf0174018, 0x99eccf817c01a,
  0x4cfc16a01c, 0x294007392, 0x9c9ce500080ac, 0x9ca828c00f396,
  0x4e5c162008, 0x2a40073fe, 0x9ffd0000080b0, 0xa0082bc00f402,
  0x500c146008, 0x2bc0074a0, 0xa50d2880080a8, 0xa5182b400f4a4,
  0x529414e008, 0x30c00750c, 0xa86d4380080c4, 0xa87831c00f510,
  0x5444192008, 0xa88d448190008, 0x544c19600a, 0x314007542,
  0xaa1d5100080cc, 0xaa2830c00f546, 0x551c1a2008, 0xaa38344013548,
  0xaa3d5201a0008, 0x552418e00a, 0xaa4831c01754a, 0xaa4d52818c00a,
  0x552c19e00c, 0xaa5833c01b54c, 0xaa5d53019c00c, 0x553419200e,
  0xaa6832401f54e, 0xaa6d53819000e, 0x553c196010, 0xaa7d540194010,
  0x55441be012, 0xaa8837c027552, 0xaa9d5501c0014, 0xaaad5581b0016,
  0xaabd5601a4018, 0x55641ba01a, 0xaac837403755a, 0x556c1ae01c,
  0x31c007578, 0xabcd5e80080c2, 0xabd832c00f57c, 0x55f419e008,
  0xabe833c01357e, 0x55fc1a200a, 0xabf8344017580, 0xabfd6001a000a,
  0x560418a00c, 0xac0831401b582, 0xac1833401f584, 0xac28324023586,
  0x561c1b2012, 0xac38364027588, 0xac4d6281bc014, 0xac5d6301b8016,
  0xac6d6381ac018, 0xac7d6401c001a, 0xac8d6481b401c, 0xac9d6501a401e,
  0xacad6581a8020, 0x565c14e022, 0x3240075ae, 0xad7d6c00080d0,
  0xad8833c00f5b2, 0x56cc186008, 0xad9830c0135b4, 0xad9d6d0184008,
  0x56d419a00a, 0xada83340175b6, 0xadad6d819800a, 0x56dc19600c
]

private def clauses31 : List Nat := [
  0xadb832c01b5b8, 0xadbd6e019400c, 0x56e418e00e, 0xadcd6e818c00e,
  0x56ec18a010, 0xadd83140235bc, 0x56f41b6012, 0xade836c0275be,
  0xadfd7001ac014, 0xae0d7081a8016, 0xae1d7101c0018, 0xae2d7181a401a,
  0x571c1be01c, 0x32c0075e4, 0xaf2d7980080c6, 0xaf3834400f5e8,
  0x57a419a008, 0xaf483340135ea, 0xaf4d7a8198008, 0x57ac19200a,
  0xaf583240175ec, 0xaf5d7b019000a, 0x57b418600c, 0xaf6830c01b5ee,
  0xaf6d7b818400c, 0x57bc18a00e, 0xaf7831401f5f0, 0xaf7d7c018800e,
  0x57c419e010, 0xaf8833c0235f2, 0xaf8d7c819c010, 0x57cc1ae012,
  0xaf9835c0275f4, 0xafad7d81a4014, 0xafbd7e01b4016, 0xafcd7e81b8018,
  0xafdd7f01a801a, 0xafe838403b5fe, 0xafed7f81c001c, 0x57fc1b201e,
  0xaff836403f600, 0xaffd8001b001e, 0xb00d8081bc020, 0x580c156022,
  0xb0182ac047604, 0xb02d81814c024, 0x581c162026, 0x33400761a,
  0xb0dd8700080ce, 0xb0e831400f61e, 0x587c196008, 0xb0f832c013620,
  0xb0fd880194008, 0x588418600a, 0xb10830c017622, 0xb10d88818400a,
  0x588c19200c, 0xb11832401b624, 0xb11d89019000c, 0x58941a200e,
  0xb12834401f626, 0xb12d8981a000e, 0x589c18e010, 0xb13d8a018c010,
  0xb14835402762a, 0xb15d8b01b4014, 0xb16d8b81a4016, 0xb17d8c01bc018,
  0x58c41ae01a, 0xb18835c037632, 0x58cc1b201c, 0xb19d8d01b001c,
  0xb1ad8d81c001e, 0xb1b8374043638, 0x58e415a022, 0x33c007650,
  0xb28d9480080c8, 0xb29833400f654, 0x595418e008, 0xb2a831c013656,
  0xb2ad95818c008, 0x595c18a00a, 0xb2b8314017658, 0xb2bd96018800a,
  0x59641a200c, 0xb2c834401b65a, 0xb2cd9681a000c, 0x596c19600e,
  0x344007686, 0xb43da200080ca, 0xb44832400f68a, 0x5a2c18a008,
  0xb45831401368c, 0xb45da30188008, 0x5a3419e00a, 0xb46833c01768e
]

private def clauses32 : List Nat := [
  0x5a3c18e00c, 0xb47831c01b690, 0xb47da4018c00c, 0x5a4418600e,
  0xb48830c01f692, 0x5a4c19a010, 0xb498334023694, 0x5a541ba012,
  0x30c0076bc, 0xb5edaf80080c4, 0xb5f831c00f6c0, 0x5b04192008,
  0xb60db08190008, 0x5b0c19600a, 0x3140076f2, 0xb79dbd00080cc,
  0xb7a830c00f6f6, 0x5bdc1a2008, 0xb7b83440136f8, 0x5be418e00a,
  0xb7cdbe818c00a, 0xb7d833c01b6fc, 0xb7edbf819000e, 0xb7fdc00194010,
  0xb80837c027702, 0xb81dc101c0014, 0xb82dc181b0016, 0xb83dc201a4018,
  0xb84837403770a, 0xb85dc301ac01c, 0xb86dc381a801e, 0xb87836c043710,
  0x5c441ca022, 0x31c007728, 0xb94dca80080c2, 0xb95832c00f72c,
  0x5cb419e008, 0xb96833c01372e, 0xb96dcb819c008, 0x5cbc1a200a,
  0xb97dcc01a000a, 0xb98831401b732, 0xb99833401f734, 0xb9a8324023736,
  0xb9b8364027738, 0xb9cdce81bc014, 0xb9ddcf01b8016, 0xb9edcf81ac018,
  0xb9fdd001c001a, 0xba0dd081b401c, 0xba1dd101a401e, 0xba2dd181a8020,
  0x5d1c1ce022, 0x32400775e, 0xbafdd800080d0, 0xbb0833c00f762,
  0x5d8c186008, 0x32c007794, 0xbcade580080c6, 0xbcb834400f798,
  0x5e6419a008, 0xbcc833401379a, 0x5e6c19200a, 0xbcdde7019000a,
  0xbce830c01b79e, 0xbcfde8018800e, 0xbd0833c0237a2, 0xbd1835c0277a4,
  0xbd2de981a4014, 0xbd3dea01b4016, 0xbd4dea81b8018, 0xbd5deb01a801a,
  0xbd6838403b7ae, 0xbd7836403f7b0, 0xbd7dec01b001e, 0xbd8dec81bc020,
  0x5ecc1d6022, 0x3340077ca, 0xbe5df300080ce, 0xbe6831400f7ce,
  0x5f3c196008, 0x33c007800, 0xc00e0080080c8, 0xc01833400f804,
  0xc02831c013806, 0x601c18a00a, 0x344007836, 0xc1be0e00080ca,
  0xc1c832400f83a, 0x60ec18a008, 0xc1d831401383c, 0xc1de0f0188008,
  0x60f419e00a, 0xc1e833c01783e, 0xc1ee0f819c00a, 0x60fc18e00c
]

private def clauses33 : List Nat := [
  0xc1fe10018c00c, 0x610418600e, 0xc20830c01f842, 0x610c19a010,
  0x38c00786c, 0xc36e1b80080e4, 0xc37839c00f870, 0x61c41d2008,
  0x3940078a2, 0xc51e2900080ec, 0xc52838c00f8a6, 0x629c1e2008,
  0xc53e2a01e0008, 0x62a41ce00a, 0x39c0078d8, 0xc6ce3680080e2,
  0xc6d83ac00f8dc, 0x63741de008, 0xc6e83bc0138de, 0xc6ee3781dc008,
  0x637c1e200a, 0xc6f83c40178e0, 0xc6fe3801e000a, 0x63841ca00c,
  0xc70839401b8e2, 0x638c1da00e, 0xc71e3901d800e, 0x63941d2010,
  0xc72e3981d0010, 0x639c1f2012, 0xc7383e40278e8, 0xc74e3a81fc014,
  0xc75e3b01f8016, 0xc76e3b81ec018, 0x63bc20201a, 0xc7784040378f0,
  0xc78e3c81f401c, 0xc79e3d01e401e, 0xc7a83d40438f6, 0xc7b801c0478f8,
  0x63e4006024, 0x3a400790e, 0xc87e4400080f0, 0xc8883bc00f912,
  0x644c1c6008, 0xc89e4501c4008, 0x64541da00a, 0xc8a83b4017916,
  0xc8ae4581d800a, 0x645c1d600c, 0xc8b83ac01b918, 0xc8be4601d400c,
  0x64641ce00e, 0xc8c839c01f91a, 0xc8ce4681cc00e, 0x646c1ca010,
  0xc8d839402391c, 0x64741f6012, 0xc8ee4781f4012, 0xc8f83dc02b920,
  0xc90e4881e8016, 0xc91e490200018, 0x64941e601a, 0xc9283cc037926,
  0xc93e4a01fc01c, 0xc94e4a81f801e, 0x64ac1f2020, 0x3ac007944,
  0xca2e5180080e6, 0xca383c400f948, 0x65241da008, 0xca483b401394a,
  0xca4e5281d8008, 0x652c1d200a, 0xca583a401794c, 0xca5e5301d000a,
  0x65341c600c, 0xca6838c01b94e, 0xca6e5381c400c, 0x653c1ca00e,
  0xca7839401f950, 0xca7e5401c800e, 0x65441de010, 0xca883bc023952,
  0xca8e5481dc010, 0x654c1ee012, 0xca983dc027954, 0xcaae5581e4014,
  0xcabe5601f4016, 0xcace5681f8018, 0xcad83d403795c, 0xcade5701e801a,
  0xcae840403b95e, 0xcaee57820001c, 0x657c1f201e, 0xcaf83e403f960
]

private def clauses34 : List Nat := [
  0xcafe5801f001e, 0x65841fe020, 0xcb083fc043962, 0x658c016022,
  0xcb1802c047964, 0x659400e024, 0xcb2801c04b966, 0xcb3804404f968,
  0xcb4e5a8018028, 0xcb5e5b001002a, 0xcb6800c05b96e, 0xcb7e5c000802e,
  0xcb8803c063972, 0xcb9e5d002c032, 0x65d4026034, 0x3b400797a,
  0xcbde5f00080ee, 0xcbe839400f97e, 0x65fc1d6008, 0xcbf83ac013980,
  0xcbfe6001d4008, 0x66041c600a, 0xcc0838c017982, 0xcc0e6081c400a,
  0x660c1d200c, 0xcc183a401b984, 0xcc1e6101d000c, 0x66141e200e,
  0xcc283c401f986, 0xcc2e6181e000e, 0x661c1ce010, 0xcc3839c023988,
  0xcc3e6201cc010, 0x66241ea012, 0xcc483d402798a, 0xcc4e6281e8012,
  0xcc583ec02b98c, 0xcc5e6301f4014, 0xcc6e6381e4016, 0xcc7e6401fc018,
  0x66441ee01a, 0xcc883dc037992, 0xcc8e6481ec01a, 0x664c1f201c,
  0xcc983e403b994, 0xcc9e6501f001c, 0x665420201e, 0xcca840403f996,
  0xccae65820001e, 0xccb83f4043998, 0xccbe6601f8020, 0xccc803404799a,
  0xccde67001c024, 0xccee678008026, 0xccfe680014028, 0x668400602a,
  0xcd0800c0579a2, 0x668c01202c, 0xcd1e69001002c, 0xcd2804405f9a6,
  0x669c00e030, 0xcd3801c0639a8, 0xcd4e6a8028032, 0x66ac036034,
  0xcd5e6b0034034, 0xcd6804c06f9ae, 0x66bc03e038, 0x3bc0079b0,
  0xcd8e6c80080e8, 0xcd983b400f9b4, 0x66d41ce008, 0xcda839c0139b6,
  0xcdae6d81cc008, 0x66dc1ca00a, 0xcdb83940179b8, 0xcdbe6e01c800a,
  0x66e41e200c, 0xcdce6e81e000c, 0x66ec1d600e, 0xcdd83ac01f9bc,
  0xcdde6f01d400e, 0xcdee6f81c4010, 0x66fc202012, 0x3c40079e6,
  0xcf3e7a00080ea, 0xcf483a400f9ea, 0x67ac1ca008, 0xcf583940139ec,
  0xcf5e7b01c8008, 0x67b41de00a, 0xcf683bc0179ee, 0x67bc1ce00c,
  0xcf7e7c01cc00c, 0x67c41c600e, 0xcf8e7c81c400e, 0x67cc1da010
]

private def clauses35 : List Nat := [
  0xcf983b40239f4, 0xcf9e7d01d8010, 0x67d41fa012, 0xcfa83f40279f6,
  0xcfbe7e01f0014, 0xcfce7e8200016, 0xcfde7f01f4018, 0x67f41fe01a,
  0xcfe83fc0379fe, 0xcffe8001e801c, 0x68041ee01e, 0xd0083dc03fa02,
  0xd0183cc043a04, 0xd02e818020022, 0xd03802c04ba08, 0xd04802404fa0a,
  0xd05e830008028, 0xd06e83801c02a, 0x683c00e02c, 0x39c007a88,
  0xd44ea280080e2, 0xd4583ac00fa8c, 0x6a341de008, 0xd4683bc013a8e,
  0xd46ea381dc008, 0x6a3c1e200a, 0xd4783c4017a90, 0x6a441ca00c,
  0x3a4007abe, 0xd5feb000080f0, 0xd6083bc00fac2, 0x6b0c1c6008,
  0xd61eb101c4008, 0x6b141da00a, 0xd6283b4017ac6, 0xd62eb181d800a,
  0x6b1c1d600c, 0xd63eb201d400c, 0x6b241ce00e, 0xd64839c01faca,
  0xd658394023acc, 0xd6683ec027ace, 0xd66eb381f4012, 0xd6783dc02bad0,
  0xd67eb401ec014, 0xd68eb481e8016, 0xd69eb50200018, 0xd6a83cc037ad6,
  0xd6aeb581e401a, 0xd6beb601fc01c, 0xd6ceb681f801e, 0x6b6c1f2020,
  0xd6d83e4043adc, 0xd6e8324047ade, 0x6b7c1a2024, 0xd6feb801a0024,
  0x6b8419e026, 0xd70eb8819c026, 0x6b8c186028, 0x3ac007af4,
  0xd7aebd80080e6, 0xd7b83c400faf8, 0x6be41da008, 0xd7c83b4013afa,
  0xd7cebe81d8008, 0xd7d83a4017afc, 0xd7debf01d000a, 0xd7eebf81c400c,
  0x6bfc1ca00e, 0xd7fec001c800e, 0x6c041de010, 0xd80ec081dc010,
  0x6c0c1ee012, 0xd8183dc027b04, 0xd82ec181e4014, 0xd83ec201f4016,
  0xd84ec281f8018, 0xd8583d4037b0c, 0xd86ec3820001c, 0xd8783e403fb10,
  0x6c441fe020, 0xd8883fc043b12, 0x6c4c196022, 0x3b4007b2a,
  0xd95ecb00080ee, 0xd96839400fb2e, 0x6cbc1d6008, 0xd9783ac013b30,
  0xd97ecc01d4008, 0xd98ecc81c400a, 0x6ccc1d200c, 0xd9983a401bb34,
  0xd9aecd81e000e, 0xd9b839c023b38, 0xd9bece01cc010, 0xd9c83d4027b3a
]

private def clauses36 : List Nat := [
  0xd9decf01f4014, 0xd9eecf81e4016, 0xd9fed001fc018, 0x6d041ee01a,
  0xda0ed081ec01a, 0xda183e403bb44, 0xda2840403fb46, 0xda3ed201f8020,
  0xda48334047b4a, 0x6d2c19e024, 0x3bc007b60, 0xdb0ed880080e8,
  0xdb183b400fb64, 0x6d941ce008, 0xdb2839c013b66, 0xdb2ed981cc008,
  0x6d9c1ca00a, 0xdb3eda01c800a, 0xdb4eda81e000c, 0xdb583ac01fb6c,
  0x6db41c6010, 0x3c4007b96, 0xdcbee600080ea, 0xdcc83a400fb9a,
  0x6e6c1ca008, 0xdcd8394013b9c, 0xdcdee701c8008, 0x6e741de00a,
  0xdce83bc017b9e, 0xdceee781dc00a, 0x6e7c1ce00c, 0xdcfee801cc00c,
  0xdd0ee881c400e, 0x6e8c1da010
]

private def baseF : List (Nat × Nat) :=
  (List.flatten [clauses0, clauses1, clauses2, clauses3, clauses4, clauses5, clauses6, clauses7, clauses8, clauses9, clauses10, clauses11, clauses12, clauses13, clauses14, clauses15, clauses16, clauses17, clauses18, clauses19, clauses20, clauses21, clauses22, clauses23, clauses24, clauses25, clauses26, clauses27, clauses28, clauses29, clauses30, clauses31, clauses32, clauses33, clauses34, clauses35, clauses36]).map (fun word => unpackClause 8 word (0,0))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem base_selected : baseF = filterMask 0x32fea2000000000000000a97a880000000a895922d1cea2000000005a8a48ed9ba880000036a7269364efaa200000000000000002fa88000000000000000000000000000000000000000000000c8944e3923f6bea20000000000000067bfa8aac6ab922dff937fffea203145226dfda48ffffa88000000003239157ffaa200000002948e48ed7fa8800000000000000001aa2000000000000000000a88000000000000002efea2000000000000000005288000000000000000002a2000000006652489455a88000000000000000002a2000000006492489257a88000000015229229156a2000000000000000006a88000000000000016fbea20000000000000001ffa880000000152b922bffea200000018e7d248ffffa880000000000c92377fea200000000649248d27da880000000000b923bffea2000000000000000006a8800000000000000000000000000000000000000a8800000000000000000000000000000000000000000000000000000000002a2000000000000000000000000000000000000002a20000000000000000000000000000000c922715ea2000000000000000c6fa8800000000000001955ea2000000000000000d55a88000000000000000002a2000000000000000157a880000000000192392c6a2000000000000000000000000000000000000016a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a2000000000000000000000000000000000003156a2000000000000000035288000000000000003554a2000000000000000175288000000000000000002a2000000000000000155288000000000000000002a2000000000000000000000000000000000000002a20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a2000000000000000000000000000000000000002a2000000000000000005a8800000000000000001aa2000000000000000000a88000000000000000002a2000000000000000155a88000000000000000002a2000000000000000000000000000000000000002a2000000000000000005288000000000000000002a200000000000000000628800000062894922515ea2000000000000000005a880000000ada4926d964a20000000000000000000000000000000000000fea20000000000000001bfa880000000a95c92251fea200000000000000018fa880000000005492ffffea2000000000000005d7da8800000000064924957ea2000000000000000005a88000000000000000002a2000000000000000000a880000000000000000a8a203528adaa6524d9453a8800000000000000001ea2000000000000000000a88000000000019225148a2000000000000000000000000000529249236efea2000000000000006fffa88000000000000003efea20000000055d64dffffa880000000006491dfffea2000000000000000c4da88000000002ac924f5fea2000000000000000006a8800000000000000000000000000000000000000a8800000000000000000000000000000000000000002a44a297f9269268b74a200000000000000000000000000000000000000000000000000000000dffffc00000000000000000000000000000000000000a88000000000000000000000000000000000000000000000000d9269278b74a200000000000000000000000000000000000000000fbfffffffffdffffffff6fffffffff7bf771ffdf7ffffffff77ff5ff57fffbfffffffff4ffffffffffff80fe00fffffffff80fe00fffffffff00fe00ffffffff97ffffffffffffffffffffffffffffffffffffffffdbffffffeffffffffffffffffffffffffffffffffdfffffffffffffd07ffffffffffffffffffefffffffb7ffffffffffffdfffffffdfffffb7fffffffffe00ff8000fffffe00ff8000fffffe00ff8000fffffe00ff8000ffffffeffffffe0ffffffffffffff0ffffffffffffff5ffffffffffffff07ff7efffffffff7fff37fefffdfffdfffffffffffffffffffffffffffffd7fe7ffeffbffff5e06ce9faf9e601e800cc8f8f9e601ee02ce9faf9e601efffffffffffffffffffffffffffffffffffffffffbffffffffffffe3fffffffffffff3ffffffffffffffffffffffffffff048321c70e005c fullF := by
  decide +kernel

private def cube1 : List (Nat × Nat) := [(2 ^ 0, 0), (0, 2 ^ 1), (2 ^ 2, 0), (0, 2 ^ 3), (0, 2 ^ 17)]
private def cube2 : List (Nat × Nat) := [(2 ^ 0, 0), (0, 2 ^ 1), (2 ^ 2, 0), (0, 2 ^ 3), (2 ^ 17, 0)]
private def cube3 : List (Nat × Nat) := [(2 ^ 0, 0), (0, 2 ^ 1), (2 ^ 2, 0), (2 ^ 3, 0), (0, 2 ^ 4)]
private def cube4 : List (Nat × Nat) := [(2 ^ 0, 0), (0, 2 ^ 1), (2 ^ 2, 0), (2 ^ 3, 0), (2 ^ 4, 0)]

def H1 : Prop :=
  ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → (∀ cl ∈ cube1, validCl a cl) → False

def H2 : Prop :=
  ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → (∀ cl ∈ cube2, validCl a cl) → False

def H3 : Prop :=
  ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → (∀ cl ∈ cube3, validCl a cl) → False

def H4 : Prop :=
  ∀ a : Nat → Bool, (∀ cl ∈ baseF, validCl a cl) → (∀ cl ∈ cube4, validCl a cl) → False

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
    (b0 : r 0 0 = true) (b1 : r 0 1 = false) (b2 : r 0 2 = true) :
    r' 0 0 = true ∧ r' 0 1 = false ∧ r' 0 2 = true := by
  change lexValNat _ ((0,0) :: (0,1) :: (0,2) :: _) ≤
    lexValNat _ ((0,0) :: (0,1) :: (0,2) :: _) at h
  have hr0 : prefer 0 0 (extendRows 8 r 0 0) = true := by simpa [extendRows, prefer, flipPin, b0]
  have e0 := lexValNat_head_ge h hr0
  have h0 : r' 0 0 = true := by simpa [extendRows, prefer, flipPin] using e0
  have equal0 : extendRows 8 r' 0 0 = extendRows 8 r 0 0 := by simp [extendRows, h0, b0]
  have tail0 := lexValNat_tail_ge h equal0
  have hr1 : prefer 0 1 (extendRows 8 r 0 1) = true := by simpa [extendRows, prefer, flipPin, b1]
  have e1 := lexValNat_head_ge tail0 hr1
  have h1 : r' 0 1 = false := by simpa [extendRows, prefer, flipPin] using e1
  have equal1 : extendRows 8 r' 0 1 = extendRows 8 r 0 1 := by simp [extendRows, h1, b1]
  have tail1 := lexValNat_tail_ge tail0 equal1
  have hr2 : prefer 0 2 (extendRows 8 r 0 2) = true := by simpa [extendRows, prefer, flipPin, b2]
  have e2 := lexValNat_head_ge tail1 hr2
  have h2 : r' 0 2 = true := by simpa [extendRows, prefer, flipPin] using e2
  exact ⟨h0, h1, h2⟩

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  classical
  intro h1 h2 h3 h4 rows red0 red1 red2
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
    rcases List.mem_append.mp (mem_filterMask hcl) with h | h
    · have hr := ramseyClauses_sound agree0 noClique cl h
      exact validCl_agree hr.1 hr.2 agree
    · exact sym cl h
  have ha0 : a 0 = true := (agree 0 (by decide)).trans ((agree0 0 0).trans b0)
  have ha1 : a 1 = false := (agree 1 (by decide)).trans ((agree0 0 1).trans b1)
  have ha2 : a 2 = true := (agree 2 (by decide)).trans ((agree0 0 2).trans b2)
  have withPinned (cs : List (Nat × Nat)) (hcs : ∀ cl ∈ cs, validCl a cl) :
      ∀ cl ∈ (2^0,0) :: (0,2^1) :: (2^2,0) :: cs, validCl a cl :=
    cons_ok a _ _ (unitT a 0 ha0)
      (cons_ok a _ _ (unitF a 1 ha1) (cons_ok a _ _ (unitT a 2 ha2) hcs))
  cases hFirst : a 3
  · cases hLater : a 17
    · exact h1 a allClauses (withPinned _ (cons_ok a _ _ (unitF a 3 hFirst)
        (cons_ok a _ _ (unitF a 17 hLater) (nil_ok a))))
    · exact h2 a allClauses (withPinned _ (cons_ok a _ _ (unitF a 3 hFirst)
        (cons_ok a _ _ (unitT a 17 hLater) (nil_ok a))))
  · cases hLater : a 4
    · exact h3 a allClauses (withPinned _ (cons_ok a _ _ (unitT a 3 hFirst)
        (cons_ok a _ _ (unitF a 4 hLater) (nil_ok a))))
    · exact h4 a allClauses (withPinned _ (cons_ok a _ _ (unitT a 3 hFirst)
        (cons_ok a _ _ (unitT a 4 hLater) (nil_ok a))))

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
