import OMAStatements.S_oeis_a296346
import Mathlib

/- The same greedy rule applies to each of the three axial spokes of A274820.
   R encodes forbidden pairs of positions, including every pair on the chosen spoke. -/
namespace Spoke

theorem mex_rules (R : ℕ → ℕ → Prop) (tab : ℕ → List ℕ)
    (base : tab 0 = [])
    (step : ∀ n, tab (n+1) = tab n ++ [sInf {v : ℕ | ∀ j < n, R j n → (tab n).getD j 0 ≠ v}])
    : let a := fun i => (tab (i+1)).getD i 0
      (∀ i j, i < j → R i j → a i ≠ a j) ∧
      (∀ j m, m < a j → ∃ i < j, R i j ∧ a i = m) := by
  classical
  dsimp only
  have len (n : ℕ) : (tab n).length = n := by
    induction n with
    | zero => simp [base]
    | succ n ih => rw [step]; simp [ih]
  have stable (i n : ℕ) (h : i < n) : (tab n).getD i 0 = (tab (i+1)).getD i 0 := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hi : i = n
      · subst i; rfl
      · rw [step n, List.getD_append _ _ _ _ (by rw [len]; omega)]
        exact ih (by omega)
  have rules (j : ℕ) :
      (∀ i < j, R i j → (tab (i+1)).getD i 0 ≠ (tab (j+1)).getD j 0) ∧
      (∀ m < (tab (j+1)).getD j 0, ∃ i < j, R i j ∧ (tab (i+1)).getD i 0 = m) := by
    let S : Set ℕ := {v | ∀ k < j, R k j → (tab j).getD k 0 ≠ v}
    have hex : S.Nonempty := by
      refine ⟨(Finset.range j).sup (fun k => (tab j).getD k 0) + 1, ?_⟩
      intro k hk _
      have hle := Finset.le_sup (f := fun b => (tab j).getD b 0) (Finset.mem_range.mpr hk)
      omega
    have endval : (tab (j+1)).getD j 0 = sInf S := by
      rw [step, List.getD_eq_getElem?_getD]
      change ((tab j ++ [sInf S])[j]?).getD 0 = _
      have hl := List.getElem?_concat_length (l := tab j) (a := sInf S)
      rw [len] at hl
      rw [hl]
      rfl
    rw [endval]
    constructor
    · intro i hi hr
      rw [← stable i j hi]
      exact (show sInf S ∈ S from Nat.sInf_mem hex) i hi hr
    · intro m hm
      by_contra! hn
      have good : m ∈ S := by
        intro i hi hr
        rw [stable i j hi]
        exact hn i hi hr
      exact (Nat.not_lt_of_ge (Nat.sInf_le good)) hm
  exact ⟨fun i j hi hr => (rules j).1 i hi hr, fun j => (rules j).2⟩

theorem unique_iff_hits (R : ℕ → ℕ → Prop) (tab : ℕ → List ℕ)
    (base : tab 0 = [])
    (step : ∀ n, tab (n+1) = tab n ++ [sInf {v : ℕ | ∀ j < n, R j n → (tab n).getD j 0 ≠ v}])
    (line : ℕ → Prop) (related : ∀ i j, line i → line j → R i j) (m : ℕ) :
    (∃! i, line i ∧ (tab (i+1)).getD i 0 = m) ↔
    (∃ i, line i ∧ (tab (i+1)).getD i 0 = m) := by
  classical
  refine ⟨ExistsUnique.exists, ?_⟩
  have diff := (mex_rules R tab base step).1
  rintro ⟨i, hi, hm⟩
  refine ⟨i, ⟨hi,hm⟩, ?_⟩
  rintro j ⟨hj,hv⟩
  rcases lt_trichotomy j i with h | h | h
  · exact False.elim (diff j i h (related j i hj hi) (hv.trans hm.symm))
  · exact h
  · exact False.elim (diff i j h (related i j hi hj) (hm.trans hv.symm))

end Spoke

namespace Spoke

/-- A set of blocking queens indexed by the blocked signed radii cannot nearly
    fill all three coordinate projections throughout the concentric hexagons. -/
theorem projection_budget (D A : Finset ℤ) (hA : A ⊆ D) (K : ℕ)
    (bounded : ∀ t ∈ D, t.natAbs ≤ K)
    (x y z : ℤ → ℤ)
    (inside : ∀ f ∈ [x,y,z], ∀ i ∈ A, f i ∈ D)
    (one : ∀ f ∈ [x,y,z], Set.InjOn f ↑A)
    (shell : ∀ i ∈ A, (x i).natAbs + (y i).natAbs + (z i).natAbs = 2*i.natAbs) :
    ∑ i ∈ D, i.natAbs ≤ 3 * (D.card - A.card) * K := by
  classical
  let W := ∑ i ∈ D, i.natAbs
  let loss := (D.card - A.card)*K
  have proj (f : ℤ → ℤ) (hf : f ∈ [x,y,z]) :
      W ≤ (∑ i ∈ A, (f i).natAbs) + loss := by
    have sub : A.image f ⊆ D := Finset.image_subset_iff.mpr (inside f hf)
    have eqc : (A.image f).card = A.card := Finset.card_image_of_injOn (one f hf)
    have cap : ∑ i ∈ D \ A.image f, i.natAbs ≤ (D.card - A.card)*K := by
      calc
        _ ≤ ∑ _i ∈ D \ A.image f, K :=
          Finset.sum_le_sum fun i hi => bounded i (Finset.mem_sdiff.mp hi).1
        _ = _ := by simp [Finset.card_sdiff_of_subset sub,eqc]
    have cover := Finset.sum_sdiff sub (f := Int.natAbs)
    rw [Finset.sum_image (one f hf)] at cover
    dsimp [W,loss]
    omega
  have px := proj x (by simp)
  have py := proj y (by simp)
  have pz := proj z (by simp)
  have cost : (∑ i ∈ A, (x i).natAbs) + (∑ i ∈ A, (y i).natAbs) + (∑ i ∈ A, (z i).natAbs)
      = 2 * ∑ i ∈ A, i.natAbs := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl shell
  have cap : (∑ i ∈ A, i.natAbs) ≤ W := Finset.sum_le_sum_of_subset_of_nonneg hA (by intros; omega)
  change W ≤ _
  rw [Nat.mul_assoc]
  change W ≤ 3*loss
  omega

theorem hex_weight (q r : ℤ) :
    q.natAbs + r.natAbs + (q+r).natAbs = 2 * max q.natAbs (max r.natAbs (q+r).natAbs) := by
  omega

end Spoke

namespace Spoke
/-- The total radial weight in the interval is already too large for m exceptions. -/
theorem heavy_interval (m : ℕ) : ∃ K : ℕ,
    3*m*K < ∑ i ∈ Finset.Icc (-(K:ℤ)) (K:ℤ), i.natAbs := by
  let B := 6*m+1
  let K := 2*B
  let T := Finset.Icc (B:ℤ) (K:ℤ)
  have sub : T ⊆ Finset.Icc (-(K:ℤ)) (K:ℤ) := by
    intro z hz
    simp only [T,Finset.mem_Icc] at hz ⊢
    omega
  have card : T.card = B+1 := by simp [T,K,Int.card_Icc]; omega
  have lower : B*(B+1) ≤ ∑ z ∈ T,z.natAbs := by
    calc
      _ = ∑ _z ∈ T,B := by simp [card,Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun z hz => by
        have := (Finset.mem_Icc.mp hz).1
        omega
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := Int.natAbs) sub (by intros; omega)
  refine ⟨K,?_⟩
  dsimp [K,B] at *
  nlinarith
end Spoke
-- Requires Spoke.projection_budget, Spoke.hex_weight and Spoke.heavy_interval.
namespace Spoke

abbrev radius (x y : ℤ) := max x.natAbs (max y.natAbs (x+y).natAbs)
abbrev aligned (x y : ℕ → ℤ) (i j : ℕ) :=
  x i = x j ∨ y i = y j ∨ x i + y i = x j + y j

theorem cover (x y : ℕ → ℤ) (c : ℕ → ℕ)
    (apart : ∀ i j, i < j → aligned x y i j → c i ≠ c j)
    (blocked : ∀ j m, m < c j → ∃ i < j, aligned x y i j ∧ c i = m)
    (order : Monotone fun i => radius (x i) (y i))
    (visit : ∀ t : ℤ, ∃ i, x i = t ∧ y i = 0) (m : ℕ) :
    ∃ i, y i = 0 ∧ c i = m := by
  classical
  by_contra! missing
  choose v vx vy using visit
  have eqidx {i j} (hr : aligned x y i j) (hc : c i = c j) : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (apart i j h hr hc)
    · exact h
    · have rev : aligned x y j i := by
        rcases hr with h|h|h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      exact False.elim (apart j i h rev hc.symm)
  obtain ⟨K,heavy⟩ := heavy_interval m
  let D := Finset.Icc (-(K:ℤ)) (K:ℤ)
  let A := D.filter fun t => m < c (v t)
  have sub : A ⊆ D := Finset.filter_subset _ _
  have deficit : D.card-A.card ≤ m := by
    rw [← Finset.card_sdiff_of_subset sub]
    apply le_trans (Finset.card_le_card_of_injOn (fun t => c (v t)) (t := Finset.range m) ?_ ?_)
    · simp
    · intro t ht
      obtain ⟨hd,ha⟩ := Finset.mem_sdiff.mp ht
      have hc := missing (v t) (vy t)
      have hsmall : ¬ m < c (v t) := fun h => ha (Finset.mem_filter.mpr ⟨hd,h⟩)
      exact Finset.mem_range.mpr (show c (v t) < m by omega)
    · intro a _ b _ he
      have h := eqidx (i := v a) (j := v b) (Or.inr (Or.inl ((vy a).trans (vy b).symm))) he
      simpa only [vx] using congrArg x h
  have has (t : ℤ) (ht : t ∈ A) : ∃ j < v t, aligned x y j (v t) ∧ c j = m :=
    blocked (v t) m (Finset.mem_filter.mp ht).2
  let w (t : ℤ) := if ht : t ∈ A then (has t ht).choose else 0
  have spec (t : ℤ) (ht : t ∈ A) : w t < v t ∧ aligned x y (w t) (v t) ∧ c (w t)=m := by
    simpa [w,ht] using (has t ht).choose_spec
  have data' (t : ℤ) (ht : t ∈ A) :
      (x (w t) = t ∨ x (w t)+y (w t) = t) ∧ radius (x (w t)) (y (w t)) = t.natAbs := by
    obtain ⟨h,hr,hc⟩ := spec t ht
    have hn : y (w t) ≠ 0 := fun hy => missing _ hy hc
    have radial := order h.le
    simp only [vx,vy,add_zero,radius,Int.natAbs_zero,zero_le, max_eq_right] at radial
    have side : x (w t) = t ∨ x (w t)+y (w t) = t := by
      simpa [aligned,vx,vy,hn] using hr
    refine ⟨side,?_⟩
    unfold radius at *
    rcases side with h|h <;> omega
  have recover {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) (he : w a = w b) : a=b := by
    obtain ⟨sa,ra⟩ := data' a ha
    obtain ⟨sb,rb⟩ := data' b hb
    rw [he] at sa ra
    unfold radius at ra rb
    rcases sa with h|h <;> rcases sb with k|k <;> omega
  let X := fun t => x (w t)
  let Y := fun t => y (w t)
  let Z := fun t => x (w t) + y (w t)
  have pack := projection_budget D A sub K (fun t ht => by
    have h := Finset.mem_Icc.mp ht; omega) X Y Z
  have inside : ∀ f ∈ [X,Y,Z], ∀ t ∈ A, f t ∈ D := by
    intro f hf t ht
    have rad := (data' t ht).2
    have bounds := Finset.mem_Icc.mp (sub ht)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    apply Finset.mem_Icc.mpr
    unfold radius at rad
    rcases hf with rfl|rfl|rfl <;> dsimp [X,Y,Z] <;> omega
  have one : ∀ f ∈ [X,Y,Z], Set.InjOn f ↑A := by
    intro f hf a ha b hb he
    apply recover ha hb
    apply eqidx _ ((spec a ha).2.2.trans (spec b hb).2.2.symm)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  have h := pack inside one (fun t ht => (hex_weight _ _).trans (congrArg (2*·) (data' t ht).2))
  have hx := Nat.mul_le_mul_right K (Nat.mul_le_mul_left 3 deficit)
  exact (Nat.not_lt_of_ge (h.trans hx)) heavy

end Spoke
namespace SpokeExact
open OMA.S_oeis_a296346
private theorem unfold_moves (k : ℕ) : moves (k+1) = moves k ++ ringMoves (k+1) := by
  simp [moves,List.range_succ]

private theorem ring_len (k : ℕ) : (ringMoves (k+1)).length = 6*(k+1) := by
  simp [ringMoves]; omega

private theorem long_enough (n : ℕ) : n < (moves n).length := by
  induction n with
  | zero => simp [moves]
  | succ n ih => rw [unfold_moves,List.length_append,ring_len]; omega

private theorem length_mono : Monotone fun k => (moves k).length := by
  apply monotone_nat_of_le_succ
  intro n
  rw [unfold_moves,List.length_append]
  omega

private theorem stable_prefix (n : ℕ) {a b : ℕ} (h : a ≤ b) (hn : n ≤ (moves a).length) :
    (moves b).take n = (moves a).take n := by
  induction b, h using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    rw [unfold_moves,List.take_append_of_le_length (le_trans hn (length_mono hab)),ih]

private theorem pos_prefix (k n : ℕ) (h : n ≤ (moves k).length) : pos n = ((moves k).take n).sum := by
  unfold pos
  by_cases hk : k ≤ n
  · rw [stable_prefix n hk h]
  · rw [stable_prefix n (by omega : n ≤ k) (long_enough n).le]

private theorem ring_sum (k : ℕ) : (ringMoves (k+1)).sum = ((1:ℤ),(-1:ℤ)) := by
  apply Prod.ext <;> simp [ringMoves,List.sum_replicate] <;> omega

private theorem start_sum (k : ℕ) : (moves k).sum = ((k:ℤ)+1,-(k:ℤ)) := by
  induction k with
  | zero => simp [moves]
  | succ k ih => rw [unfold_moves,List.sum_append,ih,ring_sum]; ext <;> simp <;> omega

private theorem local_pos (k s : ℕ) (hs : s ≤ 6*(k+1)) :
    pos ((moves k).length+s) = ((k:ℤ)+1,-(k:ℤ)) + ((ringMoves (k+1)).take s).sum := by
  rw [pos_prefix (k+1) _ (by rw [unfold_moves,List.length_append,ring_len];omega),
      unfold_moves,List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left,
      List.sum_append,start_sum]

private def rad (p : ℤ × ℤ) := max p.1.natAbs (max p.2.natAbs (p.1+p.2).natAbs)

private theorem take_segment (k s : ℕ) (d : ℤ × ℤ) (rest : List (ℤ × ℤ)) :
    ((List.replicate k d ++ rest).take s).sum =
      if s ≤ k then s • d else k • d + (rest.take (s-k)).sum := by
  by_cases h : s ≤ k
  · rw [if_pos h,List.take_append_of_le_length (by simpa),List.take_replicate,min_eq_left h,List.sum_replicate]
  · rw [if_neg h,List.take_append,List.take_of_length_le (by simp;omega),List.sum_append,List.sum_replicate,List.length_replicate]

private theorem short_segment (k s : ℕ) (d : ℤ × ℤ) (rest : List (ℤ × ℤ)) (hs : s ≤ k) :
    ((List.replicate k d ++ rest).take s).sum = s • d := by rw [take_segment,if_pos hs]

private theorem full_segment (k s : ℕ) (d : ℤ × ℤ) (rest : List (ℤ × ℤ)) (hs : k < s) :
    ((List.replicate k d ++ rest).take s).sum = k • d + (rest.take (s-k)).sum := by
  rw [take_segment,if_neg (by omega)]

private theorem on_ring (k s : ℕ) (hs : s < 6*(k+1)) :
    rad (pos ((moves k).length+s)) = k+1 := by
  rw [local_pos k s (by omega)]
  rcases (show s ≤ k ∨ (k<s ∧ s≤k+(k+1)) ∨ (k+(k+1)<s ∧ s≤k+2*(k+1)) ∨
      (k+2*(k+1)<s ∧ s≤k+3*(k+1)) ∨ (k+3*(k+1)<s ∧ s≤k+4*(k+1)) ∨
      (k+4*(k+1)<s ∧ s≤k+5*(k+1)) by omega) with h|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩|⟨h,g⟩
  all_goals simp (disch := omega) [rad,ringMoves,short_segment,full_segment] <;> omega

private theorem corner (k : ℕ) :
    pos ((moves k).length+k) = ((k:ℤ)+1,0) ∧
    pos ((moves k).length+(k+(k+1))) = (0,(k:ℤ)+1) ∧
    pos ((moves k).length+(k+2*(k+1))) = (-((k:ℤ)+1),(k:ℤ)+1) ∧
    pos ((moves k).length+(k+3*(k+1))) = (-((k:ℤ)+1),0) ∧
    pos ((moves k).length+(k+4*(k+1))) = (0,-((k:ℤ)+1)) ∧
    pos ((moves k).length+(k+5*(k+1))) = ((k:ℤ)+1,-((k:ℤ)+1)) := by
  repeat' apply And.intro
  all_goals rw [local_pos k _ (by omega)]
  all_goals apply Prod.ext <;> simp (disch := omega) [ringMoves,short_segment,full_segment] <;> omega

private theorem locate (n : ℕ) (hn : 0 < n) : ∃ k, (moves k).length ≤ n ∧ n < (moves (k+1)).length := by
  let P := fun k => n < (moves k).length
  have hex : ∃ k, P k := ⟨n,long_enough n⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  cases h : k with
  | zero => rw [h] at hk; simp [P,moves] at hk; omega
  | succ j =>
    refine ⟨j,?_,by simpa [h,P] using hk⟩
    have small := Nat.find_min hex (show j < Nat.find hex by change j < k;omega)
    dsimp [P] at small
    omega

private theorem ring_of_bounds {k n : ℕ} (hlo : (moves k).length ≤ n)
    (hhi : n < (moves (k+1)).length) : rad (pos n) = k+1 := by
  have hs : n - (moves k).length < 6*(k+1) := by rw [unfold_moves,List.length_append,ring_len] at hhi; omega
  simpa [Nat.add_sub_of_le hlo] using on_ring k _ hs

private theorem outward : Monotone fun n => rad (pos n) := by
  intro i j hij
  by_cases hz : i=0
  · subst i; simp [rad,pos]
  obtain ⟨a,al,ah⟩ := locate i (by omega)
  obtain ⟨b,bl,bh⟩ := locate j (by omega)
  change rad (pos i) ≤ rad (pos j)
  rw [ring_of_bounds al ah,ring_of_bounds bl bh]
  by_contra! h
  have hx : (moves (b+1)).length ≤ (moves a).length := length_mono (show b+1 ≤ a by omega)
  omega


theorem result : type_of% @OMA.S_oeis_a296346.main := by
  intro m
  let X := fun i => (pos i).1
  let Y := fun i => (pos i).2
  let line := fun i => Y i = 0
  have relation (i j : ℕ) : Spoke.aligned X Y i j ↔ OMA.S_oeis_a296346.Collinear (pos i) (pos j) := by
    dsimp [Spoke.aligned,X,Y,OMA.S_oeis_a296346.Collinear] <;> omega
  have visit : ∀ t : ℤ, ∃ i, X i = t ∧ Y i = 0 := by
    intro t
    cases t with
    | ofNat n =>
      cases n with
      | zero => exact ⟨0,by simp [X,Y,pos,moves]⟩
      | succ k =>
        refine ⟨(moves k).length+k, ?_⟩
        simp [X,Y,(corner k).1] <;> omega
    | negSucc k =>
      refine ⟨(moves k).length+(k+3*(k+1)), ?_⟩
      simp [X,Y,(corner k).2.2.2.1] <;> omega
  have ord : Monotone fun i => Spoke.radius (X i) (Y i) := by
    have ident (i : ℕ) : Spoke.radius (X i) (Y i) = rad (pos i) := by
      dsimp [Spoke.radius,rad,X,Y] <;> omega
    intro i j hij
    change Spoke.radius (X i) (Y i) ≤ Spoke.radius (X j) (Y j)
    rw [ident,ident]
    exact outward hij
  have rules := Spoke.mex_rules (fun i j => OMA.S_oeis_a296346.Collinear (pos i) (pos j)) tab rfl (fun _ => rfl)
  have occurs := Spoke.cover X Y a (fun i j h hr => rules.1 i j h ((relation i j).mp hr))
    (fun j k h => by
      obtain ⟨i,hi,hr,hc⟩ := rules.2 j k h
      exact ⟨i,hi,(relation i j).mpr hr,hc⟩) ord visit m
  have unique := (Spoke.unique_iff_hits (fun i j => OMA.S_oeis_a296346.Collinear (pos i) (pos j)) tab rfl
    (fun _ => rfl) line (fun i j hi hj => (relation i j).mp (Or.inr (Or.inl ((show Y i = 0 from hi).trans (show Y j = 0 from hj).symm)))) m).2 occurs
  simpa [line,Y,a] using unique

end SpokeExact

theorem OMA.solution : type_of% @OMA.S_oeis_a296346.main := SpokeExact.result
