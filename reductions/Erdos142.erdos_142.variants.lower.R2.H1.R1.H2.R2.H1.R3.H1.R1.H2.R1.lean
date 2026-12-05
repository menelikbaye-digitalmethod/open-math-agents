import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Critical color classes in the Erdős 142 Ramsey comparison

The extraction theorem finds a deletion-minimal obstruction in a finite set.
For the interval comparison, reserve a largest subset colorable with one
palette, then apply extraction in its complement. The open augmentation
hypothesis asks whether repacking the reserved subset with points of the
critical set can increase its cardinality. The resulting cover uses three
disjoint palettes.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1
open Finset

/-- Failure of the two-palette cover forces an exchange-stable critical configuration. -/
def H1 : Prop :=
  let triple (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d}
  let four (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d,a+3*d}
  let Proper {C : Type} (edge : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → C) : Prop :=
    ∀ a d : ℕ, 0 < d → edge a d ⊆ S → ¬ ∃ i, ∀ v ∈ edge a d, f v = i
  let Block {C : Type} (edge : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → C)
      (x : ℕ) (i : C) : Prop :=
    ∃ a d : ℕ, 0 < d ∧ x ∈ edge a d ∧ (edge a d).erase x ⊆ S ∧
      ∀ v ∈ (edge a d).erase x, f v = i
  let ExchangeStable {q k : ℕ} (N T : Finset ℕ) (f : ℕ → Fin q)
      (g : ℕ → Fin q × Fin k) : Prop :=
    ∀ (j : Fin q) (i : Fin k) (A B : Finset ℕ), A ⊆ N \ T → B ⊆ T →
      (∀ v ∈ A, f v = j) →
      (¬ ∃ a d : ℕ, 0 < d ∧ triple a d ⊆ A ∪ (T \ B).filter (fun x => g x = (j,i))) →
      A.card ≤ B.card
  ∀ (q k : ℕ) (N : Finset ℕ), 0 < k → ∀ initial : ℕ → Fin q,
    Proper four N initial →
    (¬ ∃ p : ℕ → (Fin q × Fin k) ⊕ (Fin q × Fin k), Proper triple N p) →
    ∃ T ⊆ N, ∃ f : ℕ → Fin q, ∃ g : ℕ → Fin q × Fin k, Proper four N f ∧ Proper triple T g ∧
      (∀ v ∈ T, (g v).1=f v) ∧ ExchangeStable N T f g ∧
      ∃ j : Fin q, ∃ S ⊆ (N \ T).filter (fun v => f v=j),
      S.Nonempty ∧ (¬ ∃ c : ℕ → Fin k, Proper triple S c) ∧
      (∀ x ∈ S, ∃ c : ℕ → Fin k, Proper triple (S.erase x) c) ∧
      ∀ x ∈ S, (∀ i : Fin k, Block triple T g x (j,i)) ∧
        ∀ l : Fin q, Block four N f x l ∨ ∀ i : Fin k, Block triple T g x (l,i)

/-- A critical obstruction in the complement supplies an augmentation of a reserved palette. -/
def H2 : Prop :=
  let triple (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d}
  let four (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d,a+3*d}
  let Proper {C : Type} (edge : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → C) : Prop :=
    ∀ a d : ℕ, 0 < d → edge a d ⊆ S → ¬ ∃ i, ∀ v ∈ edge a d, f v = i
  let Block {C : Type} (edge : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → C)
      (x : ℕ) (i : C) : Prop :=
    ∃ a d : ℕ, 0 < d ∧ x ∈ edge a d ∧ (edge a d).erase x ⊆ S ∧
      ∀ v ∈ (edge a d).erase x, f v = i
  let ExchangeStable {q k : ℕ} (N T : Finset ℕ) (f : ℕ → Fin q)
      (g : ℕ → Fin q × Fin k) : Prop :=
    ∀ (j : Fin q) (i : Fin k) (A B : Finset ℕ), A ⊆ N \ T → B ⊆ T →
      (∀ v ∈ A, f v = j) →
      (¬ ∃ a d : ℕ, 0 < d ∧ triple a d ⊆ A ∪ (T \ B).filter (fun x => g x = (j,i))) →
      A.card ≤ B.card
  ∀ n q : ℕ, 292 < n → 0 < q →
    let N := Icc 1 n
    let k := Nat.nthRoot 3 (q^2)
    ∀ initial : ℕ → Fin q, Proper four N initial →
    ∀ M ⊆ N, (∃ h : ℕ → Fin q × Fin k, Proper triple M h) →
    ∀ T ⊆ N \ M, ∀ (f : ℕ → Fin q) (g : ℕ → Fin q × Fin k),
      Proper four (N \ M) f → Proper triple T g →
      (∀ v ∈ T, (g v).1 = f v) → ExchangeStable (N \ M) T f g →
      ∀ j : Fin q, ∀ S ⊆ ((N \ M) \ T).filter (fun v => f v=j),
      S.Nonempty → (¬ ∃ c : ℕ → Fin k, Proper triple S c) →
      (∀ x ∈ S, ∃ c : ℕ → Fin k, Proper triple (S.erase x) c) →
      (∀ x ∈ S, (∀ i : Fin k, Block triple T g x (j,i)) ∧
        ∀ l : Fin q, Block four (N \ M) f x l ∨ ∀ i : Fin k, Block triple T g x (l,i)) →
      ∃ U ⊆ M ∪ S, M.card < U.card ∧ ∃ p : ℕ → Fin q × Fin k, Proper triple U p

/-- The critical configuration exists for arbitrary finite sets and palettes. -/
theorem extract_critical_configuration : H1 := by
  classical
  unfold H1
  intro triple four Proper Block ExchangeStable
  have insertion {C : Type} {edge : ℕ → ℕ → Finset ℕ} {S : Finset ℕ}
      {f : ℕ → C} (old : Proper edge S f) {x : ℕ} {i : C}
      (absent : ¬ Block edge S f x i) : Proper edge (insert x S) (Function.update f x i) := by
    intro a d hd sub mono
    obtain ⟨t,ht⟩ := mono
    have away (y : ℕ) (hy : y ∈ edge a d) (ne : y ≠ x) : f y = t := by
      simpa only [Function.update_of_ne ne] using ht y hy
    by_cases hx : x ∈ edge a d
    · have eq : i=t := by simpa using ht x hx
      apply absent
      refine ⟨a,d,hd,hx,?_,?_⟩
      · intro y hy
        exact (mem_insert.mp (sub (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
      · intro y hy
        exact (away y (mem_erase.mp hy).2 (mem_erase.mp hy).1).trans eq.symm
    · have ne (y : ℕ) (hy : y ∈ edge a d) : y ≠ x := fun h => hx (h ▸ hy)
      exact old a d hd (fun y hy => (mem_insert.mp (sub hy)).resolve_left (ne y hy))
        ⟨t,fun y hy => away y hy (ne y hy)⟩

  have shade_exchange_bound {q k : ℕ} {N T : Finset ℕ} {f : ℕ → Fin q}
      {g : ℕ → Fin q × Fin k} (incl : T ⊆ N) (old : Proper triple T g)
      (agree : ∀ v ∈ T, (g v).1 = f v)
      (largest : ∀ U ⊆ N, ∀ p : ℕ → Fin q × Fin k, Proper triple U p →
        (∀ v ∈ U, (p v).1 = f v) → U.card ≤ T.card)
      (j : Fin q) (i : Fin k) (A B : Finset ℕ) (unmarked : A ⊆ N \ T)
      (removed : B ⊆ T) (primary : ∀ v ∈ A, f v = j)
      (clear : ¬ ∃ a d : ℕ, 0 < d ∧ triple a d ⊆ A ∪ (T \ B).filter (fun x => g x = (j,i))) :
      A.card ≤ B.card := by
    classical
    let U := (T \ B) ∪ A
    let p (v : ℕ) := if v ∈ A then (j,i) else g v
    have sub : U ⊆ N := union_subset ((sdiff_subset).trans incl) (unmarked.trans sdiff_subset)
    have work : Proper triple U p := by
      rintro a d hd ht ⟨t,m⟩
      by_cases eq : t = (j,i)
      · apply clear
        refine ⟨a,d,hd,fun v hv => ?_⟩
        by_cases ha : v ∈ A
        · exact mem_union_left _ ha
        · have hb := (mem_union.mp (ht hv)).resolve_right ha
          exact mem_union_right _ (mem_filter.mpr ⟨hb,by simpa [p,ha,eq] using m v hv⟩)
      · have away (v : ℕ) (hv : v ∈ triple a d) : v ∉ A := by
          intro ha
          exact eq ((by simpa only [p,if_pos ha] using m v hv : (j,i) = t).symm)
        exact old a d hd (fun v hv => (mem_sdiff.mp ((mem_union.mp (ht hv)).resolve_right (away v hv))).1)
          ⟨t,fun v hv => by simpa only [p,if_neg (away v hv)] using m v hv⟩
    have fits (v : ℕ) (hv : v ∈ U) : (p v).1=f v := by
      by_cases ha : v ∈ A
      · simpa only [p,if_pos ha] using (primary v ha).symm
      · simpa only [p,if_neg ha] using agree v (mem_sdiff.mp ((mem_union.mp hv).resolve_right ha)).1
    have le := largest U sub p work fits
    have disj : Disjoint (T \ B) A :=
      disjoint_left.mpr (fun v hv ha => (mem_sdiff.mp (unmarked ha)).2 (mem_sdiff.mp hv).1)
    change ((T \ B) ∪ A).card ≤ T.card at le
    rw [card_union_of_disjoint disj,card_sdiff_of_subset removed] at le
    have := card_le_card removed
    omega

  have maximal_partial {q k : ℕ} (N : Finset ℕ) (hk : 0 < k) (initial : ℕ → Fin q)
      (start : Proper four N initial) :
      ∃ T ⊆ N, ∃ f : ℕ → Fin q, ∃ g : ℕ → Fin q × Fin k,
        Proper four N f ∧ Proper triple T g ∧ (∀ v ∈ T, (g v).1=f v) ∧ ExchangeStable N T f g ∧
        ∀ x ∈ N \ T, ∀ l : Fin q, Block four N f x l ∨ ∀ i : Fin k, Block triple T g x (l,i) := by
    classical
    let feasible (T : Finset ℕ) := ∃ f : ℕ → Fin q, ∃ g : ℕ → Fin q × Fin k,
      Proper four N f ∧ Proper triple T g ∧ ∀ v ∈ T, (g v).1=f v
    let pool := N.powerset.filter feasible
    have empty : ∅ ∈ pool := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (empty_subset _),initial,fun v => (initial v,⟨0,hk⟩),start,?_,by simp⟩
      intro a d hd sub
      have := sub (show a ∈ triple a d by simp [triple])
      simp at this
    obtain ⟨T,good,best⟩ := pool.exists_max_image Finset.card ⟨_,empty⟩
    obtain ⟨inN,f,g,oldF,oldG,agree⟩ := mem_filter.mp good
    have incl := mem_powerset.mp inN
    have largest : ∀ U ⊆ N, ∀ p : ℕ → Fin q × Fin k, Proper triple U p →
        (∀ v ∈ U, (p v).1=f v) → U.card ≤ T.card := fun U hU p goodP matchP =>
      best U (mem_filter.mpr ⟨mem_powerset.mpr hU,f,p,oldF,goodP,matchP⟩)
    refine ⟨T,incl,f,g,oldF,oldG,agree,shade_exchange_bound incl oldG agree largest,?_⟩
    intro x hx l
    obtain ⟨xn,xt⟩ := mem_sdiff.mp hx
    by_cases blocked : Block four N f x l
    · exact Or.inl blocked
    right
    intro i
    by_contra clear
    have move := insertion oldF blocked
    rw [insert_eq_of_mem xn] at move
    have mark := insertion oldG clear
    have better : insert x T ∈ pool := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset xn incl),Function.update f x l,
        Function.update g x (l,i),move,mark,?_⟩
      intro v hv
      obtain rfl | vt := mem_insert.mp hv
      · simp
      · by_cases same : v=x
        · simp [same]
        · simpa only [Function.update_of_ne same] using agree v vt
    have h := best _ better
    rw [card_insert_of_notMem xt] at h
    omega

  have own_color {q : ℕ} {N : Finset ℕ} {f : ℕ → Fin q} (good : Proper four N f)
      {x : ℕ} (hx : x ∈ N) : ¬ Block four N f x (f x) := by
    rintro ⟨a,d,hd,hp,sub,all⟩
    apply good a d hd
    · intro y hy
      by_cases e : y=x
      · exact e ▸ hx
      · exact sub (mem_erase.mpr ⟨e,hy⟩)
    · refine ⟨f x,fun y hy => ?_⟩
      by_cases e : y=x
      · rw [e]
      · exact all y (mem_erase.mpr ⟨e,hy⟩)

  have glue {C : Type} {N T : Finset ℕ} {g u : ℕ → C} (old : Proper triple T g)
      (extra : Proper triple (N \ T) u) :
      ∃ p : ℕ → C ⊕ C, Proper triple N p := by
    classical
    let p (v : ℕ) : C ⊕ C := if v ∈ T then Sum.inl (g v) else Sum.inr (u v)
    refine ⟨p,fun a d hd sub eq => ?_⟩
    obtain ⟨i,hi⟩ := eq
    cases i with
    | inl t =>
      have data (v : ℕ) (hv : v ∈ triple a d) : v ∈ T ∧ g v=t := by
        by_cases mem : v ∈ T <;> simpa [p,mem] using hi v hv
      exact old a d hd (fun v hv => (data v hv).1) ⟨t,fun v hv => (data v hv).2⟩
    | inr t =>
      have data (v : ℕ) (hv : v ∈ triple a d) : v ∉ T ∧ u v=t := by
        by_cases mem : v ∈ T <;> simpa [p,mem] using hi v hv
      exact extra a d hd (fun v hv => mem_sdiff.mpr ⟨sub hv,(data v hv).1⟩)
        ⟨t,fun v hv => (data v hv).2⟩

  have proper_iff {C : Type} {S : Finset ℕ} {c : ℕ → C} :
      Proper triple S c ↔ ∀ a s : ℕ, 0 < s → ({a,a+s,a+2*s} : Finset ℕ) ⊆ S →
        c a=c (a+s) → c (a+s)=c (a+2*s) → False := by
    constructor
    · intro good a s hs sub e₁ e₂
      apply good a s hs sub
      refine ⟨c (a+s),fun v hv => ?_⟩
      obtain rfl | rfl | rfl := (by simpa [triple] using hv : v=a ∨ v=a+s ∨ v=a+2*s)
      · exact e₁
      · rfl
      · exact e₂.symm
    · rintro good a s hs sub ⟨t,mono⟩
      have a₀ := mono a (by simp [triple])
      have a₁ := mono (a+s) (by simp [triple])
      have a₂ := mono (a+2*s) (by simp [triple])
      exact good a s hs sub (a₀.trans a₁.symm) (a₁.trans a₂.symm)

  intro q k N hk initial start hard
  obtain ⟨T,inN,f,g,old,marked,agree,stable,blockers⟩ := maximal_partial N hk initial start
  obtain ⟨j,bad⟩ : ∃ j : Fin q, ¬ ∃ c : ℕ → Fin k, Proper triple ((N \ T).filter (fun v => f v=j)) c := by
    by_contra! all
    choose c good using all
    let label (v : ℕ) := (f v,c (f v) v)
    apply hard
    apply glue marked (u := label)
    rintro a d hd sub ⟨⟨j,i⟩,mono⟩
    have col (v : ℕ) (hv : v ∈ triple a d) : f v=j := congrArg Prod.fst (mono v hv)
    apply good j a d hd (fun v hv => mem_filter.mpr ⟨sub hv,col v hv⟩)
    refine ⟨i,fun v hv => ?_⟩
    have eq : c (f v) v=i := congrArg Prod.snd (mono v hv)
    simpa only [col v hv] using eq
  have bad' : ¬ ∃ c : ℕ → Fin k, ∀ a s : ℕ, 0 < s →
      ({a,a+s,a+2*s} : Finset ℕ) ⊆ (N \ T).filter (fun v => f v=j) →
      c a=c (a+s) → c (a+s)=c (a+2*s) → False := fun ⟨c,hc⟩ => bad ⟨c,proper_iff.mpr hc⟩
  obtain ⟨S,sub,ne,notColor,erase⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1.critical_fan _ k hk bad'
  refine ⟨T,inN,f,g,old,marked,agree,stable,j,S,sub,ne,fun ⟨c,hc⟩ => notColor ⟨c,proper_iff.mp hc⟩,?_,?_⟩
  · intro x hx
    obtain ⟨c,hc⟩ := (erase x hx).1
    exact ⟨c,proper_iff.mpr hc⟩
  · intro x hx
    obtain ⟨out,same⟩ := mem_filter.mp (sub hx)
    refine ⟨(blockers x out j).resolve_left ?_,blockers x out⟩
    rw [← same]
    exact own_color old (mem_sdiff.mp out).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Explicitly label [1,292] using four residue labels and a two-color expansion. -/
theorem eight_labels : ∃ p : Nat → Fin 8,
    ∀ a d : Nat, 1 ≤ a → 0 < d → a+2*d ≤ 292 → ¬ (p a = p (a+d) ∧ p (a+d) = p (a+2*d)) := by
  let residueWord : Array Nat := #[
    0,1,2,2,3,3,0,3,0,0,2,0,3,1,1,0,3,1,3,1,2,3,3,1,2,0,2,2,1,2,1,1,0,0,3,2,0,
    0,1,2,2,3,3,0,3,0,0,2,0,3,1,1,0,3,1,3,1,2,3,3,1,2,0,2,2,1,2,1,1,0,0,3,2]
  let palette (x : Nat) : Fin 8 :=
    ⟨2 * ((residueWord[x / 4]?.getD 0) % 4) + (x % 4) / 2, by omega⟩
  have certificate : (List.range 292).all (fun x => (List.range ((291-x)/2)).all (fun i =>
      let d := i+1
      !(palette x == palette (x+d) && palette (x+d) == palette (x+2*d)))) = true := by
    dsimp only [palette, residueWord]
    decide +kernel
  refine ⟨fun a => palette (a-1),?_⟩
  intro a d ha hd fit
  have row := List.all_eq_true.mp certificate (a-1) (List.mem_range.mpr (by omega))
  have entry := List.all_eq_true.mp row (d-1) (List.mem_range.mpr (by omega))
  simp only [show d-1+1 = d by omega] at entry
  intro ⟨h₀,h₁⟩
  have h₀' : palette (a-1) = palette (a-1+d) := by simpa only [show a+d-1=a-1+d by omega] using h₀
  have h₁' : palette (a-1+d) = palette (a-1+2*d) := by
    simpa only [show a+d-1=a-1+d by omega,show a+2*d-1=a-1+2*d by omega] using h₁
  simp [h₀',h₁'] at entry

/-- Uniform short-interval cover, with its palette cost. -/
theorem short_cover (n : ℕ) (hn : n ≤ 292) : ∃ t : ℕ, ∃ B : Fin t → Finset ℕ,
    Finset.Icc 1 n ⊆ Finset.univ.biUnion B ∧
    (∀ i, B i ⊆ Finset.Icc 1 n ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
    (t : ℝ) ^ (3/5 : ℝ) ≤ 4 := by
  classical
  obtain ⟨p,clean⟩ := eight_labels
  let B (i : Fin 8) := (Icc 1 n).filter (fun x => p x=i)
  refine ⟨8,B,fun x hx => mem_biUnion.mpr ⟨p x,mem_univ _,mem_filter.mpr ⟨hx,rfl⟩⟩,
    fun i => ⟨filter_subset ..,?_⟩,?_⟩
  · apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a,d,hd,h⟩
    have h₀ : a ∈ B i := by simpa using h 0 (by decide)
    have h₁ : a+d ∈ B i := by simpa using h 1 (by decide)
    have h₂ : a+2*d ∈ B i := h 2 (by decide)
    rcases mem_filter.mp h₀ with ⟨i₀,c₀⟩
    rcases mem_filter.mp h₁ with ⟨_,c₁⟩
    rcases mem_filter.mp h₂ with ⟨i₂,c₂⟩
    exact clean a d (mem_Icc.mp i₀).1 hd ((mem_Icc.mp i₂).2.trans hn) ⟨c₀.trans c₁.symm,c₁.trans c₂.symm⟩
  · have bound : ((8:ℝ)^(3/5:ℝ))^5 ≤ (4:ℝ)^5 := by
      rw [← Real.rpow_natCast (n := 5),← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 8)]
      norm_num
    by_contra! greater
    exact bound.not_gt (pow_lt_pow_left₀ greater (by norm_num) (by decide))

/-- Restricting an ambient palette enlarges the reserved set by any fresh point. -/
theorem augment_of_palette {C : Type} {N M S : Finset ℕ}
    (incl : M ⊆ N) (outside : S ⊆ N \ M) (ne : S.Nonempty)
    (h : ℕ → C) (proper : ∀ a d : ℕ, 0 < d →
      ({a,a+d,a+2*d} : Finset ℕ) ⊆ N → ¬ ∃ i, ∀ v ∈ ({a,a+d,a+2*d} : Finset ℕ), h v = i) :
    ∃ U ⊆ M ∪ S, M.card < U.card ∧ ∃ p : ℕ → C, ∀ a d : ℕ, 0 < d →
      ({a,a+d,a+2*d} : Finset ℕ) ⊆ U → ¬ ∃ i, ∀ v ∈ ({a,a+d,a+2*d} : Finset ℕ), p v = i := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨xn,xm⟩ := mem_sdiff.mp (outside hx)
  refine ⟨insert x M,insert_subset (mem_union_right _ hx) subset_union_left,?_,h,?_⟩
  · rw [card_insert_of_notMem xm]
    omega
  · intro a d hd sub
    exact proper a d hd (sub.trans (insert_subset xn incl))

/-- Nine labels cover the entire 293-point interval, within the ten-label reserve at q = 5. -/
theorem palette_293 : ∃ h : ℕ → Fin 5 × Fin 2, ∀ a d : ℕ, 0 < d →
    ({a,a+d,a+2*d} : Finset ℕ) ⊆ Icc 1 293 →
    ¬ ∃ i, ∀ v ∈ ({a,a+d,a+2*d} : Finset ℕ), h v = i := by
  classical
  obtain ⟨p,clean⟩ := eight_labels
  let label (v : ℕ) : Fin 10 := if v=293 then 8 else (p v).castLE (by decide)
  let idx := Fintype.equivFinOfCardEq (α := Fin 5 × Fin 2) (n := 10) (by decide)
  refine ⟨fun v => idx.symm (label v),?_⟩
  rintro a d hd sub ⟨i,mono⟩
  have one := mem_Icc.mp (sub (show a ∈ ({a,a+d,a+2*d} : Finset ℕ) by simp))
  have last := mem_Icc.mp (sub (show a+2*d ∈ ({a,a+d,a+2*d} : Finset ℕ) by simp))
  have first := Equiv.injective idx.symm ((mono a (by simp)).trans (mono (a+d) (by simp)).symm)
  have second := Equiv.injective idx.symm ((mono (a+d) (by simp)).trans (mono (a+2*d) (by simp)).symm)
  have ha : a ≠ 293 := by omega
  have hm : a+d ≠ 293 := by omega
  by_cases he : a+2*d=293
  · have contrast := congrArg Fin.val second
    simp [label,hm,he] at contrast
    have := (p (a+d)).isLt
    omega
  · apply clean a d one.1 hd (by omega)
    constructor
    · apply Fin.ext
      simpa [label,ha,hm] using congrArg Fin.val first
    · apply Fin.ext
      simpa [label,hm,he] using congrArg Fin.val second

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1.H2 := by
  classical
  intro extraction augment
  let triple (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d}
  let four (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d,a+3*d}
  let Proper {C : Type} (edge : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → C) : Prop :=
    ∀ a d : ℕ, 0 < d → edge a d ⊆ S → ¬ ∃ i, ∀ v ∈ edge a d, f v = i
  let Block {C : Type} (edge : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → C)
      (x : ℕ) (i : C) : Prop :=
    ∃ a d : ℕ, 0 < d ∧ x ∈ edge a d ∧ (edge a d).erase x ⊆ S ∧
      ∀ v ∈ (edge a d).erase x, f v = i
  let ExchangeStable {q k : ℕ} (N T : Finset ℕ) (f : ℕ → Fin q)
      (g : ℕ → Fin q × Fin k) : Prop :=
    ∀ (j : Fin q) (i : Fin k) (A B : Finset ℕ), A ⊆ N \ T → B ⊆ T →
      (∀ v ∈ A, f v = j) →
      (¬ ∃ a d : ℕ, 0 < d ∧ triple a d ⊆ A ∪ (T \ B).filter (fun x => g x = (j,i))) →
      A.card ≤ B.card
  refine ⟨3/5,4,by norm_num,by norm_num,?_⟩
  intro n q hn init hb noFour
  let N := Icc 1 n
  let k := Nat.nthRoot 3 (q^2)
  have hq := (Nat.zero_le (init 1)).trans_lt (hb 1 (mem_Icc.mpr ⟨by decide,by omega⟩))
  by_cases small : n ≤ 292
  · obtain ⟨t,B,cover,free,price⟩ := short_cover n small
    refine ⟨t,B,cover,free,price.trans ?_⟩
    have qpos : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith
  let f (x : ℕ) : Fin q := if hx : x ∈ N then ⟨init x,hb x hx⟩ else ⟨0,hq⟩
  have val {x : ℕ} (hx : x ∈ N) : (f x).val=init x := by simp [f,hx]
  have clean : Proper four N f := by
    rintro a d hd sub ⟨l,mono⟩
    apply noFour
    refine ⟨a,d,hd,fun i hi => ?_⟩
    have atTerm : a+i*d ∈ four a d := by interval_cases i <;> simp [four]
    have atHead : a ∈ four a d := by simp [four]
    refine ⟨sub atTerm,?_⟩
    rw [← val (sub atTerm),← val (sub atHead)]
    exact congrArg Fin.val ((mono _ atTerm).trans (mono _ atHead).symm)
  have hk : 0 < k := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    (by change (1:ℕ)^3 ≤ q^2; simpa only [one_pow] using (show 1 ≤ q^2 from pow_pos hq 2))
  let P := Fin q × Fin k
  let C := P ⊕ (P ⊕ P)
  let pool := N.powerset.filter (fun U => ∃ p : ℕ → P, Proper triple U p)
  have empty : ∅ ∈ pool := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (empty_subset _),fun v => (f v,⟨0,hk⟩),?_⟩
    intro a d hd sub
    have impossible := sub (show a ∈ triple a d by simp [triple])
    simp at impossible
  obtain ⟨M,hM,best⟩ := pool.exists_max_image Finset.card ⟨_,empty⟩
  obtain ⟨subM,h,hgood⟩ := mem_filter.mp hM
  have inside := mem_powerset.mp subM
  obtain ⟨r,rgood⟩ : ∃ r : ℕ → P ⊕ P, Proper triple (N \ M) r := by
    by_contra fail
    have tail : Proper four (N \ M) f := fun a d hd sub => clean a d hd (sub.trans sdiff_subset)
    obtain ⟨T,inT,f',g,good,marked,agree,stable,j,S,sub,ne,hard,erase,hits⟩ :=
      extraction q k (N \ M) hk f tail fail
    obtain ⟨U,inU,larger,u,valid⟩ := augment n q (by omega) hq f clean M inside ⟨h,hgood⟩
      T inT f' g good marked agree stable j S sub ne hard erase hits
    have subS : S ⊆ N := sub.trans ((filter_subset ..).trans (sdiff_subset.trans sdiff_subset))
    have candidate : U ∈ pool := mem_filter.mpr
      ⟨mem_powerset.mpr (inU.trans (union_subset inside subS)),u,valid⟩
    exact (not_lt_of_ge (best U candidate)) larger
  let p (v : ℕ) : C := if v ∈ M then Sum.inl (h v) else Sum.inr (r v)
  have hp : Proper triple N p := by
    rintro a d hd sub ⟨c,mono⟩
    cases c with
    | inl l =>
      have labels (v : ℕ) (hv : v ∈ triple a d) : v ∈ M ∧ h v = l := by
        by_cases hm : v ∈ M
        · have eq : (Sum.inl (h v) : C) = Sum.inl l := by
            simpa only [p,if_pos hm] using mono v hv
          exact ⟨hm,Sum.inl.inj eq⟩
        · have impossible : (Sum.inr (r v) : C) = Sum.inl l := by
            simpa only [p,if_neg hm] using mono v hv
          cases impossible
      exact hgood a d hd (fun v hv => (labels v hv).1) ⟨l,fun v hv => (labels v hv).2⟩
    | inr l =>
      have labels (v : ℕ) (hv : v ∈ triple a d) : v ∉ M ∧ r v = l := by
        by_cases hm : v ∈ M
        · have impossible : (Sum.inl (h v) : C) = Sum.inr l := by
            simpa only [p,if_pos hm] using mono v hv
          cases impossible
        · have eq : (Sum.inr (r v) : C) = Sum.inr l := by
            simpa only [p,if_neg hm] using mono v hv
          exact ⟨hm,Sum.inr.inj eq⟩
      exact rgood a d hd (fun v hv => mem_sdiff.mpr ⟨sub hv,(labels v hv).1⟩)
        ⟨l,fun v hv => (labels v hv).2⟩
  let t := 3*q*k
  let idx := Fintype.equivFinOfCardEq (α := C) (n := t) (by simp [C,P,t]; ring)
  let B (i : Fin t) := N.filter (fun v => idx (p v)=i)
  refine ⟨t,B,fun v hv => mem_biUnion.mpr ⟨idx (p v),mem_univ _,mem_filter.mpr ⟨hv,rfl⟩⟩,
    fun i => ⟨filter_subset ..,?_⟩,?_⟩
  · apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a,d,hd,all⟩
    have data (v : ℕ) (hv : v ∈ triple a d) : v ∈ N ∧ idx (p v)=i := by
      apply (fun hv' : v ∈ B i => (mem_filter.mp hv' : v ∈ N ∧ idx (p v)=i))
      have h₀ : a ∈ B i := by simpa using all 0 (by decide)
      have h₁ : a+d ∈ B i := by simpa using all 1 (by decide)
      have h₂ : a+2*d ∈ B i := all 2 (by decide)
      rcases (by simpa [triple] using hv : v=a ∨ v=a+d ∨ v=a+2*d) with e | e | e
      · exact e ▸ h₀
      · exact e ▸ h₁
      · exact e ▸ h₂
    exact hp a d hd (fun v hv => (data v hv).1) ⟨idx.symm i,fun v hv => idx.eq_symm_apply.mpr (data v hv).2⟩
  · have hscale : k^3 ≤ q^2 := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
    have cube : t^3 ≤ (3*q)^5 := calc
      _ = 27*q^3*k^3 := by dsimp [t]; ring
      _ ≤ 27*q^3*q^2 := Nat.mul_le_mul_left _ hscale
      _ ≤ (3*q)^5 := by ring_nf; omega
    have cast : (t:ℝ)^3 ≤ (3*(q:ℝ))^5 := by exact_mod_cast cube
    have hh : (((t:ℝ)^(3/5:ℝ))^5) ≤ (3*(q:ℝ))^5 := by
      rw [← Real.rpow_natCast (n := 5),← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
      simpa using cast
    have price : (t:ℝ)^(3/5:ℝ) ≤ 3*q := by
      by_contra! greater
      exact (not_lt_of_ge hh) (pow_lt_pow_left₀ greater (by positivity) (by decide))
    linarith [Nat.cast_nonneg (α := ℝ) q]

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R1
