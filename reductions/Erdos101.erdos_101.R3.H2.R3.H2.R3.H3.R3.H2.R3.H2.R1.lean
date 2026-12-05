import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3

/-!
The random anchors in the logarithmic step must see both endpoints of each marked pair
on rich lines. For a marked four-cycle this forces all anchors into the intersection of
the four rich neighborhoods. The sampling lemmas below control all ordered quadruples
at once. For fixed scale M, an exceptional family of relative size at most 1/(2n)
suffices to ensure each surviving cycle has at least n/2^(12M) common rich neighbors.

The finite graph estimate H1 is proved below. It counts nondegenerate four-cycles
in the graph of marked pairs by two applications of Cauchy–Schwarz, then bounds
the loss from triples of collinear corners using the four-point cap.
H2 asks for a geometric bound on these quadrilaterals. It only counts quadrilaterals whose
four corners share a positive proportion of all points as rich neighbors. No choice of
anchors or transversal appears in that bound.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3_H2_R1

open Finset EuclideanGeometry
open scoped Classical

/-- Four-cycle supersaturation for the graph whose edges are the marked pairs. The
four exclusions remove every cycle with three collinear vertices. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    ∀ F ⊆ T.powersetCard 2, T.card^19 ≤ F.card^10 →
      T.card^18 ≤ (32 * ((T ×ˢ T ×ˢ T ×ˢ T).filter (fun t =>
        let a := t.1
        let b := t.2.1
        let c := t.2.2.1
        let d := t.2.2.2
        (({a,b} : Finset ℝ²) ∈ F ∧ {b,c} ∈ F ∧ {c,d} ∈ F ∧ {d,a} ∈ F) ∧
        c ∉ line[ℝ,a,b] ∧ d ∉ line[ℝ,a,b] ∧ d ∉ line[ℝ,a,c] ∧ d ∉ line[ℝ,b,c])).card)^5

/-- For each fixed denominator q, count ordered quadrilaterals in general position
whose sides are four-point lines and whose four corners have at least n/q
common neighbors along four-point lines. -/
def H2 : Prop :=
  ∀ q : ℕ, 0 < q → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    let rich := linesWithPointsFor 4 (T : Set ℝ²)
    (32 * ((T ×ˢ T ×ˢ T ×ˢ T).filter (fun t =>
      let a := t.1
      let b := t.2.1
      let c := t.2.2.1
      let d := t.2.2.2
      (line[ℝ,a,b] ∈ rich ∧ line[ℝ,b,c] ∈ rich ∧ line[ℝ,c,d] ∈ rich ∧ line[ℝ,d,a] ∈ rich) ∧
      (c ∉ line[ℝ,a,b] ∧ d ∉ line[ℝ,a,b] ∧ d ∉ line[ℝ,a,c] ∧ d ∉ line[ℝ,b,c]) ∧
      T.card ≤ q * (T.filter (fun v => line[ℝ,v,a] ∈ rich ∧ line[ℝ,v,b] ∈ rich ∧
        line[ℝ,v,c] ∈ rich ∧ line[ℝ,v,d] ∈ rich)).card)).card)^5 < T.card^18

lemma cap (T : Finset ℝ²) (hT : NonCollinearFor 5 (T : Set ℝ²)) (x y : ℝ²) :
    (T.filter (fun z => z ∈ line[ℝ,x,y])).card ≤ 4 := by
  by_contra! ht
  obtain ⟨W, hW, hc⟩ := exists_subset_card_eq (show 5 ≤ _ from ht)
  apply hT W (fun z hz => (mem_filter.mp (hW hz)).1) W.finite_toSet
    (by simpa using hc)
  have hl : Collinear ℝ (line[ℝ,x,y] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ x y)]
    refine ⟨y -ᵥ x, fun p hp => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  exact hl.subset (fun z hz => (mem_filter.mp (hW hz)).2)

lemma ordered_count {α : Type*} [DecidableEq α] (T : Finset α) (F : Finset (Finset α))
    (hF : F ⊆ T.powersetCard 2) :
    F.card ≤ ((T ×ˢ T).filter (fun p => ({p.1,p.2}:Finset α) ∈ F)).card := by
  let E := (T ×ˢ T).filter (fun p => ({p.1,p.2}:Finset α) ∈ F)
  have hsub : F ⊆ E.image (fun p => ({p.1,p.2}:Finset α)) := by
    intro s hs
    obtain ⟨hst,hc⟩ := mem_powersetCard.mp (hF hs)
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hc
    exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr
      ⟨hst (by simp), hst (by simp)⟩,hs⟩,rfl⟩
  exact (card_le_card hsub).trans card_image_le

lemma hom_count {α : Type*} [DecidableEq α] (T : Finset α) (F : Finset (Finset α))
    (hF : F ⊆ T.powersetCard 2) :
    F.card^4 ≤ T.card^4 * ((T ×ˢ T ×ˢ T ×ˢ T).filter (fun t =>
      ({t.1,t.2.1}:Finset α) ∈ F ∧ {t.2.1,t.2.2.1} ∈ F ∧
      {t.2.2.1,t.2.2.2} ∈ F ∧ {t.2.2.2,t.1} ∈ F)).card := by
  let m (a b : α) : ℕ := if ({a,b}:Finset α) ∈ F then 1 else 0
  have ms (a b : α) : m a b = m b a := by dsimp [m]; rw [Finset.pair_comm]
  let deg (b : α) := ∑ a ∈ T, m a b
  let co (q : α × α) := ∑ b ∈ T, m q.1 b * m q.2 b
  have hc : ∑ q ∈ T ×ˢ T, co q = ∑ b ∈ T, (deg b)^2 := by
    unfold co
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    simp [deg, pow_two, sum_product, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have he : F.card ≤ ∑ b ∈ T, deg b := by
    apply (ordered_count T F hF).trans_eq
    simp only [deg, m, card_eq_sum_ones, sum_filter, sum_product]
    exact sum_comm
  have hh : ∑ q ∈ T ×ˢ T, (co q)^2 = ((T ×ˢ T ×ˢ T ×ˢ T).filter (fun t =>
      ({t.1,t.2.1}:Finset α) ∈ F ∧ {t.2.1,t.2.2.1} ∈ F ∧
      {t.2.2.1,t.2.2.2} ∈ F ∧ {t.2.2.2,t.1} ∈ F)).card := by
    simp only [co, pow_two, sum_product, Finset.sum_mul, Finset.mul_sum,
      card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro d _
    rw [ms c b, ms a d]
    simp only [m]
    split_ifs <;> simp_all
  have cs := sq_sum_le_card_mul_sum_sq (s := T) (f := deg)
  have cs' := sq_sum_le_card_mul_sum_sq (s := T ×ˢ T) (f := co)
  rw [card_product, hh] at cs'
  rw [← hc] at cs
  have s1 := (Nat.pow_le_pow_left he 2).trans cs
  calc
    F.card^4 = (F.card^2)^2 := by ring
    _ ≤ (T.card * ∑ q ∈ T ×ˢ T, co q)^2 := Nat.pow_le_pow_left s1 2
    _ = T.card^2 * (∑ q ∈ T ×ˢ T, co q)^2 := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ cs').trans_eq (by simp only [Nat.cast_id]; ring)
lemma geom_loss (T : Finset ℝ²) (hc : NonCollinearFor 5 (T : Set ℝ²))
    (edge : ℝ² × ℝ² × ℝ² × ℝ² → Prop) [DecidablePred edge] :
    ((T ×ˢ T ×ˢ T ×ˢ T).filter edge).card ≤
      ((T ×ˢ T ×ˢ T ×ˢ T).filter (fun t =>
        edge t ∧ t.2.2.1 ∉ line[ℝ,t.1,t.2.1] ∧ t.2.2.2 ∉ line[ℝ,t.1,t.2.1] ∧
        t.2.2.2 ∉ line[ℝ,t.1,t.2.2.1] ∧ t.2.2.2 ∉ line[ℝ,t.2.1,t.2.2.1])).card + 16*T.card^3 := by
  let I (p : Prop) : ℕ := if p then 1 else 0
  let D (a b c : ℝ²) := I (c ∈ line[ℝ,a,b])
  have capSum (a b : ℝ²) : (∑ d ∈ T, D a b d) ≤ 4 := by
    simpa only [D,I,Finset.card_eq_sum_ones, Finset.sum_filter] using cap T hc a b
  let proper (a b c d : ℝ²) := c ∉ line[ℝ,a,b] ∧ d ∉ line[ℝ,a,b] ∧
    d ∉ line[ℝ,a,c] ∧ d ∉ line[ℝ,b,c]
  have pt (a b c d : ℝ²) : I (edge (a,b,c,d)) ≤ I (edge (a,b,c,d) ∧ proper a b c d) +
        (D a b c + D a b d + D a c d + D b c d) := by
    by_cases h : edge (a,b,c,d)
    · by_cases h1 : c ∈ line[ℝ,a,b] <;> by_cases h2 : d ∈ line[ℝ,a,b] <;>
        by_cases h3 : d ∈ line[ℝ,a,c] <;> by_cases h4 : d ∈ line[ℝ,b,c] <;>
        simp [I, D, proper, h, h1, h2, h3, h4]
    · simp [I,h]
  have err (a b : ℝ²) :
      (∑ c ∈ T, ∑ d ∈ T, (D a b c + D a b d + D a c d + D b c d)) ≤
        16*T.card := by
    calc
      _ ≤ ∑ c ∈ T, (T.card * D a b c + 4 + 4 + 4) := by
        apply sum_le_sum
        intro c _
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul,Nat.cast_id]
        have := capSum a b
        have := capSum a c
        have := capSum b c
        omega
      _ = T.card * (∑ c ∈ T, D a b c) + T.card*4 + T.card*4 + T.card*4 := by
        simp [sum_add_distrib, Finset.mul_sum]
      _ ≤ 16*T.card := by
        have := Nat.mul_le_mul_left T.card (capSum a b)
        omega
  let Z := T ×ˢ T ×ˢ T ×ˢ T
  have cf (p : ℝ² × ℝ² × ℝ² × ℝ² → Prop) [DecidablePred p] :
      (Z.filter p).card = ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, I (p (a,b,c,d)) := by
    simp only [Z, I, card_eq_sum_ones, sum_filter, sum_product]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro d _
    by_cases hh : p (a,b,c,d) <;> simp [hh]
  rw [cf edge,cf (fun t => edge t ∧ t.2.2.1 ∉ line[ℝ,t.1,t.2.1] ∧ t.2.2.2 ∉ line[ℝ,t.1,t.2.1] ∧ t.2.2.2 ∉ line[ℝ,t.1,t.2.2.1] ∧ t.2.2.2 ∉ line[ℝ,t.2.1,t.2.2.1])]
  calc
    _ ≤ ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T,
        (I (edge (a,b,c,d) ∧ proper a b c d) + (D a b c + D a b d + D a c d + D b c d)) :=
      sum_le_sum (fun a _ => sum_le_sum (fun b _ => sum_le_sum (fun c _ => sum_le_sum (fun d _ => pt a b c d))))
    _ = (∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T, I (edge (a,b,c,d) ∧ proper a b c d)) + ∑ a ∈ T, ∑ b ∈ T, ∑ c ∈ T, ∑ d ∈ T,
        (D a b c + D a b d + D a c d + D b c d) := by simp only [sum_add_distrib,proper]
    _ ≤ _ := by
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _a ∈ T, ∑ _b ∈ T, 16*T.card := sum_le_sum (fun a _ => sum_le_sum (fun b _ => err a b))
        _ = _ := by simp; ring

lemma threshold {n f g h : ℕ} (hn : 32768 ≤ n) (hf : n^19 ≤ f^10)
    (hs : f^4 ≤ n^4*h) (hg : h ≤ g + 16*n^3) : n^18 ≤ (32*g)^5 := by
  have hn0 : 0 < n := by omega
  have hnH : n^18 ≤ h^5 := by
    apply Nat.le_of_mul_le_mul_left (c := n^20) _ (pow_pos hn0 _)
    calc
      n^20*n^18 = (n^19)^2 := by ring
      _ ≤ (f^10)^2 := Nat.pow_le_pow_left hf 2
      _ = (f^4)^5 := by ring
      _ ≤ (n^4*h)^5 := Nat.pow_le_pow_left hs 5
      _ = _ := by ring
  have hlarge : 16*n^3 ≤ g := by
    by_contra! hsmall
    have hm : h < 32*n^3 := by omega
    have hh := hnH.trans_lt (Nat.pow_lt_pow_left hm (by decide : 5 ≠ 0))
    have hconst : 32^5 ≤ n^3 := by
      have ke := Nat.pow_le_pow_left hn 3
      omega
    have hcomp : (32*n^3)^5 ≤ n^18 := by
      calc (32*n^3)^5 = 32^5*n^15 := by ring
           _ ≤ n^3*n^15 := Nat.mul_le_mul_right _ hconst
           _ = _ := by ring
    omega
  exact hnH.trans (Nat.pow_le_pow_left (by omega) _)

set_option maxHeartbeats 1200000 in
lemma four_cycle_supersaturation : H1 := by
  refine ⟨32768,?_⟩
  intro T hn hc F hF hf
  apply threshold hn hf (hom_count T F hF)
  have hh := geom_loss T hc (fun t => ({t.1,t.2.1}:Finset ℝ²) ∈ F ∧ {t.2.1,t.2.2.1} ∈ F ∧
      {t.2.2.1,t.2.2.2} ∈ F ∧ {t.2.2.2,t.1} ∈ F)
  refine (le_of_eq ?_).trans (hh.trans (le_of_eq ?_))
  · apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter]
  · apply congrArg (fun a : ℕ => a + 16*T.card^3)
    apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter]

lemma choose_scale (a n q r : ℕ) (hq : 0 < q) (ha : q * a ≤ n) :
    q ^ r * a.choose r ≤ n.choose r := by
  have hd : q ^ r * a.descFactorial r ≤ n.descFactorial r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hrq : r ≤ q * r := Nat.le_mul_of_pos_left r hq
      have hcut : q * (a-r) ≤ n-r := by
        rw [Nat.mul_sub_left_distrib]
        omega
      calc
        q ^ (r+1) * a.descFactorial (r+1) =
            (q * (a-r)) * (q^r * a.descFactorial r) := by
              rw [pow_succ, Nat.descFactorial_succ]; ring
        _ ≤ (n-r) * n.descFactorial r := Nat.mul_le_mul hcut ih
        _ = _ := (Nat.descFactorial_succ ..).symm
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hd
  have hh : r.factorial * (q^r * a.choose r) ≤ r.factorial * n.choose r := by
    simpa only [Nat.mul_left_comm] using hd
  exact Nat.le_of_mul_le_mul_left hh (Nat.factorial_pos _)

lemma anchor_bound {α β : Type} (T : Finset α) (I : Finset β) (N : β → Finset α) (r q : ℕ)
    (hq : 0 < q) (hbudget : 2*T.card*I.card ≤ q^r) (hsub : ∀ x ∈ I, N x ⊆ T) :
    ∃ Bad ⊆ T.powersetCard r, 2 * T.card * Bad.card ≤ T.card.choose r ∧
      ∀ R ∈ T.powersetCard r, R ∉ Bad → ∀ x ∈ I, R ⊆ N x → T.card ≤ q*(N x).card := by
  let low := I.filter (fun x => q*(N x).card < T.card)
  let Bad := low.biUnion (fun x => (N x).powersetCard r)
  have hscaled : q^r * Bad.card ≤ I.card * T.card.choose r := calc
    q^r * Bad.card ≤ q^r * (∑ x ∈ low, ((N x).powersetCard r).card) :=
      Nat.mul_le_mul_left _ (card_biUnion_le ..)
    _ = ∑ x ∈ low, q^r * (N x).card.choose r := by simp [Finset.mul_sum]
    _ ≤ ∑ _x ∈ low, T.card.choose r := by
      apply sum_le_sum
      intro x hx
      exact choose_scale _ _ _ _ hq (Finset.mem_filter.mp hx).2.le
    _ ≤ I.card * T.card.choose r := by
      simp only [sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le ..)
  refine ⟨Bad,?_,?_,?_⟩
  · intro R hR
    obtain ⟨x,hx,hRx⟩ := Finset.mem_biUnion.mp hR
    obtain ⟨hsubR,hcardR⟩ := Finset.mem_powersetCard.mp hRx
    exact Finset.mem_powersetCard.mpr
      ⟨hsubR.trans (hsub x (Finset.mem_filter.mp hx).1),hcardR⟩
  · by_cases hn : I.card = 0
    · have he : I = ∅ := Finset.card_eq_zero.mp hn
      simp [Bad,low,he]
    · have hm : I.card * (2*T.card*Bad.card) ≤ I.card * T.card.choose r := by
        calc I.card * (2*T.card*Bad.card) = (2*T.card*I.card)*Bad.card := by ring
             _ ≤ q^r * Bad.card := Nat.mul_le_mul_right _ hbudget
             _ ≤ _ := hscaled
      exact Nat.le_of_mul_le_mul_left hm (Nat.pos_of_ne_zero hn)
  · intro R hR hgood x hx hRx
    by_contra! hl
    exact hgood (Finset.mem_biUnion.mpr
      ⟨x,Finset.mem_filter.mpr ⟨hx,hl⟩,Finset.mem_powersetCard.mpr
        ⟨hRx,(Finset.mem_powersetCard.mp hR).2⟩⟩)

lemma schedule (n M r : ℕ) (hM : 1 ≤ M) (hr : 1 ≤ r) (hhi : n < 2^(M*(r+1))) :
    2*n*n^4 ≤ (2^(12*M))^r := by
  have hm : M ≤ M*r := Nat.le_mul_of_pos_right _ hr
  have e : 1 + (M*(r+1))*5 ≤ 12*M*r := by nlinarith
  calc
    2*n*n^4 = 2*n^5 := by ring
    _ ≤ 2*(2^(M*(r+1)))^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi.le 5)
    _ = 2^(1+(M*(r+1))*5) := by rw [pow_add, pow_one, ← pow_mul]
    _ ≤ 2^(12*M*r) := Nat.pow_le_pow_right (by decide) e
    _ = _ := pow_mul ..

lemma marked_side {T X : Finset ℝ²} {F : Finset (Finset ℝ²)} (hf : F ⊆ X.powersetCard 2)
    (hXT : X ⊆ T)
    (hgeom : ∀ e ∈ F, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4)
    {a b : ℝ²} (he : ({a,b} : Finset ℝ²) ∈ F) :
    line[ℝ,a,b] ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  obtain ⟨habX,hcard⟩ := Finset.mem_powersetCard.mp (hf he)
  have hab : a ≠ b := by intro h; subst b; simp at hcard
  refine ⟨⟨a,hXT (habX (by simp)),b,hXT (habX (by simp)),hab,rfl⟩,?_⟩
  have hs : ((T.filter (fun z => z ∈ line[ℝ,a,b]) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ,a,b] : Set ℝ²) ∩ (T : Set ℝ²) := by ext z; simp [and_comm]
  rw [← hs, Set.ncard_coe_finset]
  simpa using hgeom _ he

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3.H2 := by
  intro cycles geometric L hL
  let q := 2^(12*L)
  obtain ⟨N,hN⟩ := geometric q (by dsimp [q]; positivity)
  obtain ⟨K,hK⟩ := cycles
  refine ⟨L,le_rfl,max N K,?_⟩
  intro T hn hcap r hr hlo hhi
  let rich := linesWithPointsFor 4 (T : Set ℝ²)
  let I := T ×ˢ T ×ˢ T ×ˢ T
  let Z (t : ℝ² × ℝ² × ℝ² × ℝ²) := T.filter (fun v =>
    line[ℝ,v,t.1] ∈ rich ∧ line[ℝ,v,t.2.1] ∈ rich ∧
    line[ℝ,v,t.2.2.1] ∈ rich ∧ line[ℝ,v,t.2.2.2] ∈ rich)
  have hbudget : 2*T.card*I.card ≤ q^r := by
    have hnum : I.card = T.card^4 := by simp [I]; ring
    rw [hnum]
    exact schedule _ _ _ hL hr hhi
  obtain ⟨Bad,hsub,hbad,hgood⟩ := anchor_bound T I Z r q (by dsimp [q]; positivity)
    hbudget (fun _ _ => Finset.filter_subset ..)
  refine ⟨Bad,hsub,?_,?_⟩
  · have hProd : T.card*Bad.card ≤ T.card.choose r := by
      calc T.card*Bad.card ≤ 2*T.card*Bad.card := by nlinarith
           _ ≤ _ := hbad
    calc T.card * Bad.card^10 ≤ T.card^10 * Bad.card^10 := Nat.mul_le_mul_right _
           (Nat.le_self_pow (by decide : 10 ≠ 0) _)
         _ = (T.card * Bad.card)^10 := (mul_pow ..).symm
         _ ≤ _ := Nat.pow_le_pow_left hProd _
  · intro R hR hout X hX _ F hF hqual
    by_contra! hlarge
    have hxT : X ⊆ T := hX.trans Finset.sdiff_subset
    have hFT : F ⊆ T.powersetCard 2 := by
      intro e he
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp (hF he)
      exact Finset.mem_powersetCard.mpr ⟨hs.trans hxT,hc⟩
    have hsides := fun {a b : ℝ²} (h : ({a,b} : Finset ℝ²) ∈ F) =>
      marked_side hF hxT (fun e he => (hqual e he).1) h
    let marks := I.filter (fun t =>
      (({t.1,t.2.1} : Finset ℝ²) ∈ F ∧ {t.2.1,t.2.2.1} ∈ F ∧
        {t.2.2.1,t.2.2.2} ∈ F ∧ {t.2.2.2,t.1} ∈ F) ∧
      t.2.2.1 ∉ line[ℝ,t.1,t.2.1] ∧ t.2.2.2 ∉ line[ℝ,t.1,t.2.1] ∧
      t.2.2.2 ∉ line[ℝ,t.1,t.2.2.1] ∧ t.2.2.2 ∉ line[ℝ,t.2.1,t.2.2.1])
    let quads := I.filter (fun t =>
      (line[ℝ,t.1,t.2.1] ∈ rich ∧ line[ℝ,t.2.1,t.2.2.1] ∈ rich ∧
        line[ℝ,t.2.2.1,t.2.2.2] ∈ rich ∧ line[ℝ,t.2.2.2,t.1] ∈ rich) ∧
      (t.2.2.1 ∉ line[ℝ,t.1,t.2.1] ∧ t.2.2.2 ∉ line[ℝ,t.1,t.2.1] ∧
        t.2.2.2 ∉ line[ℝ,t.1,t.2.2.1] ∧ t.2.2.2 ∉ line[ℝ,t.2.1,t.2.2.1]) ∧
      T.card ≤ q*(Z t).card)
    have hmq : marks ⊆ quads := by
      intro t ht
      obtain ⟨hi,⟨hab,hbc,hcd,hda⟩,hproper⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨hi,⟨hsides hab,hsides hbc,hsides hcd,hsides hda⟩,
        hproper,hgood R hR hout t hi ?_⟩
      intro v hv
      have good {a b : ℝ²} (h : ({a,b} : Finset ℝ²) ∈ F) :
          line[ℝ,v,a] ∈ rich ∧ line[ℝ,v,b] ∈ rich :=
        ⟨(hqual _ h).2.2 v hv a (by simp),(hqual _ h).2.2 v hv b (by simp)⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_powersetCard.mp hR).1 hv,
        (good hab).1,(good hab).2,(good hcd).1,(good hcd).2⟩
    have hl : T.card^18 ≤ (32*marks.card)^5 := hK T (by omega) hcap F hFT hlarge
    have hu : (32*quads.card)^5 < T.card^18 := hN T (by omega) hcap
    exact hu.not_ge (hl.trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Finset.card_le_card hmq)) _))


theorem of_heavy_quadrilaterals : H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3.H2 :=
  main four_cycle_supersaturation

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3_H2_R1
