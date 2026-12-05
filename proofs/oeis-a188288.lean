import OMAStatements.S_oeis_a188288

/-! Gaps in divisor supports give a bijection with words of short single gaps and long gaps followed by 1. -/
namespace OMA.S_oeis_a188288

open Finset

@[simp] lemma mem_mask {m a : ℕ} : a∈mask m ↔ a ≤ m ∧ a ≠ 1 := by simp [mask];omega

@[simp] lemma mem_sumset {A B : Finset ℕ} {z : ℕ} :
    z∈sumset A B ↔ ∃ a∈A,∃ b∈B,a+b=z := by simp [sumset]

@[simp] lemma mem_divisors {m : ℕ} {A : Finset ℕ} :
    A∈divisors m ↔ (∀ a∈A,a ≤ m) ∧ ∃ B : Finset ℕ,sumset A B=mask m := by
  classical
  simp only [divisors,mem_filter,mem_powerset,subset_iff]
  simp [Nat.lt_succ_iff]

def positions : List ℕ → Finset ℕ
  | [] => {0}
  | g::w => insert 0 ((positions w).image (g+·))

def Positive (w : List ℕ) := ∀ g∈w,0 < g

@[simp] lemma zero_pos (w : List ℕ) : 0∈positions w := by cases w <;> simp [positions]

@[simp] lemma mem_pos_cons {g a : ℕ} {w : List ℕ} :
    a∈positions (g::w) ↔ a=0 ∨ ∃ b∈positions w,g+b=a := by simp [positions]

lemma sum_pos (w : List ℕ) : w.sum∈positions w := by
  induction w with
  | nil => simp [positions]
  | cons g w ih => exact mem_pos_cons.mpr (Or.inr ⟨_,ih,rfl⟩)

lemma pos_le_sum {w : List ℕ} {a : ℕ} (ha : a∈positions w) : a ≤ w.sum := by
  induction w generalizing a with
  | nil => simpa [positions] using ha
  | cons g w ih =>
    rcases mem_pos_cons.mp ha with rfl|⟨b,hb,rfl⟩
    · simp
    · exact Nat.add_le_add_left (ih hb) _

@[simp] lemma positive_cons {g : ℕ} {w : List ℕ} :
    Positive (g::w) ↔ 0 < g ∧ Positive w := by simp [Positive]

lemma positions_inj {u v : List ℕ} (hu : Positive u) (hv : Positive v) (h : positions u=positions v) :
    u=v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons g v =>
      have ht := (positive_cons.mp hv).1
      have hm : g∈positions (g::v) := mem_pos_cons.mpr (Or.inr ⟨0,zero_pos _,by omega⟩)
      rw [←h] at hm;simp [positions] at hm;omega
  | cons f u ih =>
    obtain ⟨hf,hu⟩ := positive_cons.mp hu
    have hm : f∈positions (f::u) := mem_pos_cons.mpr (Or.inr ⟨0,zero_pos _,by omega⟩)
    rw [h] at hm
    cases v with
    | nil => simp [positions] at hm;omega
    | cons g v =>
      obtain ⟨hg,hv⟩ := positive_cons.mp hv
      have hn : g∈positions (g::v) := mem_pos_cons.mpr (Or.inr ⟨0,zero_pos _,by omega⟩)
      rw [←h] at hn
      have le (a b : ℕ) (w : List ℕ) (ha : 0 < a) (hh : a∈positions (b::w)) : b ≤ a := by
        rcases mem_pos_cons.mp hh with h|⟨j,_,hj⟩ <;> omega
      have he := Nat.le_antisymm (le g f u hg hn) (le f g v hf hm)
      subst g
      congr 1;apply ih (v:=v) hu (by assumption)
      ext j
      have l := Finset.ext_iff.mp h (f+j)
      simpa [hf.ne'] using l

lemma positions_exist {A : Finset ℕ} (hzero : 0∈A) (d : ℕ) (bound : ∀a∈A,a ≤ d) :
    ∃ w,Positive w ∧ positions w=A := by
  induction d using Nat.strong_induction_on generalizing A with
  | h d ih =>
    by_cases h : (A.erase 0).Nonempty
    · let g := (A.erase 0).min' h
      have hgmem : g∈A.erase 0 := Finset.min'_mem _ _
      have hg := (Finset.mem_erase.mp hgmem)
      have hp : 0 < g := by omega
      let B := (A.erase 0).image (·-g)
      have hb : 0∈B := Finset.mem_image.mpr ⟨g,hgmem,by simp⟩
      have hgmin (j : ℕ) (hj : j∈A.erase 0) : g ≤ j := Finset.min'_le _ _ hj
      obtain ⟨w,hw,hA⟩ := ih (d-g) (by have := bound _ hg.2;omega) hb (by
        intro j hj
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hj
        exact Nat.sub_le_sub_right (bound t (Finset.mem_erase.mp ht).2) _)
      refine ⟨g::w,positive_cons.mpr ⟨hp,hw⟩,?_⟩
      ext a;rw [mem_pos_cons,hA]
      constructor
      · rintro (rfl|⟨b,hb,rfl⟩)
        · exact hzero
        · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
          rw [show g+(t-g)=t by have := hgmin t ht;omega]
          exact (Finset.mem_erase.mp ht).2
      · intro ha
        by_cases haz : a=0
        · exact Or.inl haz
        · have hx := Finset.mem_erase.mpr ⟨haz,ha⟩
          exact Or.inr ⟨a-g,Finset.mem_image.mpr ⟨a,hx,rfl⟩,by have := hgmin a hx;omega⟩
    · refine ⟨[],by simp [Positive],?_⟩
      ext a;simp only [positions,Finset.mem_singleton]
      exact ⟨fun he => he ▸ hzero,fun ha => by
        by_contra he;exact h ⟨a,Finset.mem_erase.mpr ⟨he,ha⟩⟩⟩

def Covered (e : ℕ) (w : List ℕ) (y : ℕ) := y∈sumset (positions w) (mask e)

def Good (e : ℕ) (w : List ℕ) := ∀ y ≤ w.sum+e,y ≠ 1 → Covered e w y

private lemma covered_base (e y : ℕ) (hy : y ≤ e) (hne : y ≠ 1) (w : List ℕ) :
    Covered e w y := mem_sumset.mpr ⟨0,zero_pos _,y,mem_mask.mpr ⟨hy,hne⟩,by omega⟩

private lemma covered_cons (e g y : ℕ) (w : List ℕ) :
    Covered e (g::w) y ↔ (y ≤ e ∧ y ≠ 1) ∨ ∃ z,Covered e w z ∧ g+z=y := by
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,hab⟩ := mem_sumset.mp h
    rcases mem_pos_cons.mp ha with rfl|⟨t,ht,rfl⟩
    · left; simpa [←hab] using mem_mask.mp hb
    · right;exact ⟨t+b,mem_sumset.mpr ⟨t,ht,b,hb,rfl⟩,by omega⟩
  · rintro (h|⟨z,hz,rfl⟩)
    · exact covered_base e y h.1 h.2 _
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_sumset.mp hz
      exact mem_sumset.mpr ⟨g+a,mem_pos_cons.mpr (Or.inr ⟨a,ha,rfl⟩),b,hb,by omega⟩

def startsOne : List ℕ → Prop
  | [] => False
  | a::_ => a=1

private lemma pos_one (w : List ℕ) (hw : Positive w) : 1∈positions w ↔ startsOne w := by
  cases w with
  | nil => simp [startsOne,positions]
  | cons g w =>
    have hg := (positive_cons.mp hw).1
    constructor
    · intro h;rcases mem_pos_cons.mp h with h|⟨_,_,h⟩ <;> change g=1 <;> omega
    · intro h;change g=1 at h
      exact mem_pos_cons.mpr (Or.inr ⟨0,zero_pos _,by omega⟩)

private lemma covered_one (e : ℕ) (w : List ℕ) (hw : Positive w) :
    Covered e w 1 ↔ startsOne w := by
  rw [←pos_one _ hw];constructor
  · intro h;obtain ⟨a,ha,b,hb,he⟩ := mem_sumset.mp h
    have := mem_mask.mp hb
    rwa [show a=1 by omega] at ha
  · intro h;exact mem_sumset.mpr ⟨1,h,0,by simp,rfl⟩

private lemma good_nil (e : ℕ) : Good e [] := by
  intro y hy hne;apply covered_base _ _ _ hne;simp_all

theorem good_cons (e g : ℕ) (he : 2 ≤ e) (hg : 0 < g) (w : List ℕ) (hw : Positive w) :
    Good e (g::w) ↔ g ≤ e+1 ∧ (e ≤ g → startsOne w) ∧ Good e w := by
  constructor
  · intro h
    have cap : g ≤ e+1 := by
      by_contra! hh
      have h1 := (covered_cons e g (e+1) w).mp (h (e+1) (by simp;omega) (by omega))
      rcases h1 with h1|⟨_,_,hz⟩ <;> omega
    refine ⟨cap,?_,?_⟩
    · intro hbig;apply (covered_one e w hw).mp
      have h1 := (covered_cons e g (g+1) w).mp (h (g+1) (by simp;omega) (by omega))
      rcases h1 with h1|⟨z,hz,he⟩
      · omega
      · simpa [show z=1 by omega] using hz
    · intro y hy hne
      by_cases hye : y ≤ e
      · exact covered_base _ _ hye hne _
      · have h1 := (covered_cons e g (g+y) w).mp (h (g+y) (by simp;omega) (by omega))
        rcases h1 with h1|⟨z,hz,he⟩
        · omega
        · simpa [show z=y by omega] using hz
  · rintro ⟨cap,follow,tail⟩ y hy hne
    by_cases hye : y ≤ e
    · exact covered_base _ _ hye hne _
    · apply (covered_cons e g y w).mpr;right
      refine ⟨y-g,?_,by omega⟩
      by_cases hone : y-g=1
      · rw [hone];exact (covered_one e w hw).mpr (follow (by omega))
      · apply tail _ _ hone;simp only [List.sum_cons] at hy;omega

private lemma exact_cover (e : ℕ) (w : List ℕ) (hw : Positive w) :
    sumset (positions w) (mask e)=mask (w.sum+e) ↔ Good e w ∧ ¬startsOne w := by
  constructor
  · intro h;constructor
    · intro y hy hne;show y∈sumset _ _;rw [h];exact mem_mask.mpr ⟨hy,hne⟩
    · intro hfirst
      have hx := (covered_one e w hw).mpr hfirst
      change 1∈sumset _ _ at hx;rw [h] at hx;simp at hx
  · rintro ⟨h,hfirst⟩;ext y;constructor
    · intro hh;apply mem_mask.mpr
      obtain ⟨a,ha,b,hb,eq⟩ := mem_sumset.mp hh
      have := pos_le_sum ha;have := mem_mask.mp hb
      exact ⟨by omega,fun hy => hfirst ((covered_one _ _ hw).mp (hy ▸ hh))⟩
    · intro hy;exact h _ (mem_mask.mp hy).1 (mem_mask.mp hy).2

def alphabet (e : ℕ) := (Icc 1 (e+2)).erase e

private lemma token_mem {e a : ℕ} : a∈alphabet e ↔ 0 < a ∧ a ≤ e+2 ∧ a ≠ e := by
  simp [alphabet];omega

def expandToken (e a : ℕ) : List ℕ := if a < e then [a] else [a-1,1]

def expand (e : ℕ) (u : List ℕ) := u.flatMap (expandToken e)

def Tokens (e : ℕ) (u : List ℕ) := ∀a∈u,a∈alphabet e

@[simp] lemma tokens_cons {e a : ℕ} {u : List ℕ} : Tokens e (a::u) ↔ a∈alphabet e ∧ Tokens e u := by
  simp [Tokens]

private lemma expand_sum (e : ℕ) (u : List ℕ) (he : 2 ≤ e) (hu : Tokens e u) : (expand e u).sum=u.sum := by
  induction u with
  | nil => rfl
  | cons t u ih =>
    obtain ⟨ht,hu⟩ := tokens_cons.mp hu
    simp only [expand,List.flatMap_cons,List.sum_append,List.sum_cons]
    change _+(expand e u).sum=_
    rw [ih hu];have := token_mem.mp ht
    unfold expandToken;split_ifs <;> simp <;> omega

private lemma expand_head (e : ℕ) (u : List ℕ) (he : 2 ≤ e) (hu : Tokens e u) :
    startsOne (expand e u) ↔ startsOne u := by
  cases u with
  | nil => rfl
  | cons a u =>
    have := token_mem.mp (tokens_cons.mp hu).1
    simp only [expand,List.flatMap_cons,expandToken];split_ifs <;> simp [startsOne] <;> omega

private lemma expand_good (e : ℕ) (u : List ℕ) (he : 2 ≤ e) (hu : Tokens e u) :
    Positive (expand e u) ∧ Good e (expand e u) := by
  induction u with
  | nil => exact ⟨by simp [Positive,expand],good_nil _⟩
  | cons a u ih =>
    obtain ⟨ht,hu⟩ := tokens_cons.mp hu
    have ha := token_mem.mp ht
    obtain ⟨hp,hg⟩ := ih hu
    by_cases hs : a < e
    · change Positive (expandToken e a++expand e u) ∧ Good _ (expandToken e a++expand e u)
      simp only [expandToken,if_pos hs,List.singleton_append]
      exact ⟨positive_cons.mpr ⟨ha.1,hp⟩,(good_cons _ _ he ha.1 _ hp).mpr ⟨by omega,by omega,hg⟩⟩
    · have hp1 := positive_cons.mpr (And.intro (by decide : 0 < 1) hp)
      have hg1 := (good_cons e 1 he (by decide) _ hp).mpr ⟨by omega,by omega,hg⟩
      have hp2 : 0 < a-1 := by omega
      change Positive (expandToken e a++expand e u) ∧ Good _ (expandToken e a++expand e u)
      simp only [expandToken,if_neg hs,List.cons_append,List.nil_append]
      exact ⟨positive_cons.mpr ⟨hp2,hp1⟩,(good_cons _ _ he hp2 _ hp1).mpr ⟨by omega,by simp [startsOne],hg1⟩⟩

def pack (e : ℕ) : List ℕ → List ℕ
  | [] => []
  | a::u => if a < e then a::pack e u else (a+1)::pack e u.tail
termination_by u => u.length
decreasing_by all_goals simp

private lemma pack_expand (e : ℕ) (u : List ℕ) (he : 2 ≤ e) (hu : Tokens e u) :
    pack e (expand e u)=u := by
  induction u with
  | nil => simp [expand,pack]
  | cons a u ih =>
    obtain ⟨ht,hu⟩ := tokens_cons.mp hu
    have ha := token_mem.mp ht
    by_cases hs : a < e
    · change pack e (expandToken e a++expand e u)=_
      simp [expandToken,hs,pack,ih hu]
    · change pack e (expandToken e a++expand e u)=_
      simp [expandToken,hs,pack,show ¬a-1 < e by omega,show a-1+1=a by omega,ih hu]

private lemma expand_pack (e : ℕ) (he : 2 ≤ e) (w : List ℕ) (hw : Positive w) (hg : Good e w) :
    Tokens e (pack e w) ∧ expand e (pack e w)=w := by
  match w with
  | [] => simp [pack,Tokens,expand]
  | a::u =>
    obtain ⟨ha,hu⟩ := positive_cons.mp hw
    obtain ⟨hcap,hnext,ht⟩ := (good_cons _ _ he ha _ hu).mp hg
    by_cases hshort : a < e
    · obtain ⟨hr,hs⟩ := expand_pack e he u hu ht
      rw [pack,if_pos hshort];constructor
      · exact tokens_cons.mpr ⟨token_mem.mpr ⟨ha,by omega,by omega⟩,hr⟩
      · change expandToken e a++expand e (pack e u)=a::u
        simp [expandToken,hshort,hs]
    · have h1 := hnext (by omega)
      obtain ⟨v,rfl⟩ : ∃ v,u=1::v := by cases u <;> simp_all [startsOne]
      have hp := (positive_cons.mp hu).2
      have ht' := ((good_cons e 1 he (by decide) v hp).mp ht).2.2
      obtain ⟨hr,hs⟩ := expand_pack e he v hp ht'
      rw [pack,if_neg hshort,List.tail_cons];constructor
      · exact tokens_cons.mpr ⟨token_mem.mpr ⟨by omega,by omega,by omega⟩,hr⟩
      · change expandToken e (a+1)++expand e (pack e v)=_
        simp [expandToken,show ¬a+1 < e by omega,hs]
termination_by w.length

def words (e : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | d+1 => (range (d+1)).biUnion (fun a => if a+1∈alphabet e then
      (words e (d-a)).image (List.cons (a+1)) else ∅)
termination_by d => d

lemma mem_words (e d : ℕ) (u : List ℕ) :
    u∈words e d ↔ Tokens e u ∧ u.sum=d := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    cases d with
    | zero =>
      rw [words];cases u with
      | nil => simp [Tokens]
      | cons a u =>
        simp only [Finset.mem_singleton,List.cons_ne_nil,false_iff,List.sum_cons,tokens_cons]
        rintro ⟨⟨ha,_⟩,he⟩;have := token_mem.mp ha;omega
    | succ d =>
      rw [words];constructor
      · intro hu;obtain ⟨a,ha,hA⟩ := Finset.mem_biUnion.mp hu
        split_ifs at hA with ht
        · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨hv',hs⟩ := (ih (d-a) (by omega) v).mp hv
          exact ⟨tokens_cons.mpr ⟨ht,hv'⟩,by simp [hs];simp at ha;omega⟩
        · simp at hA
      · rintro ⟨hu,hs⟩
        cases u with
        | nil => simp at hs
        | cons a v =>
          obtain ⟨ha,hv⟩ := tokens_cons.mp hu
          have ha' := token_mem.mp ha
          simp only [List.sum_cons] at hs
          refine Finset.mem_biUnion.mpr ⟨a-1,Finset.mem_range.mpr (by omega),?_⟩
          rw [show a-1+1=a by omega,if_pos ha]
          exact Finset.mem_image.mpr ⟨v,(ih _ (by omega) _).mpr ⟨hv,by omega⟩,rfl⟩

instance (u : List ℕ) : Decidable (startsOne u) := by cases u <;> unfold startsOne <;> infer_instance

def allowed (e d : ℕ) := (words e d).filter (fun u => ¬startsOne u)

def supports (e d : ℕ) := (allowed e d).image (fun u => positions (expand e u))

private lemma card_supports (e d : ℕ) (he : 2 ≤ e) : (supports e d).card=(allowed e d).card := by
  unfold supports;apply Finset.card_image_of_injOn
  intro u hu v hv h
  have htu := ((mem_words e d u).mp (Finset.mem_filter.mp hu).1).1
  have htv := ((mem_words e d v).mp (Finset.mem_filter.mp hv).1).1
  have hh := positions_inj (expand_good e u he htu).1 (expand_good e v he htv).1 h
  simpa only [pack_expand e u he htu,pack_expand e v he htv] using congrArg (pack e) hh

private lemma supports_max {e d : ℕ} (he : 2 ≤ e) {A : Finset ℕ} (ha : A∈supports e d) :
    d∈A ∧ ∀ a∈A,a ≤ d := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ht,hs⟩ := (mem_words _ _ _).mp (Finset.mem_filter.mp hu).1
  rw [←hs,←expand_sum _ _ he ht]
  exact ⟨sum_pos _,fun _ ha => pos_le_sum ha⟩

private lemma support_product {A : Finset ℕ} {e d : ℕ} (he : 2 ≤ e) (ha : A∈supports e d) :
    sumset A (mask e)=mask (d+e) := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hm,hf⟩ := Finset.mem_filter.mp hu
  obtain ⟨ht,hs⟩ := (mem_words _ _ _).mp hm
  obtain ⟨hp,hg⟩ := expand_good e u he ht
  rw [←hs,←expand_sum _ _ he ht]
  exact (exact_cover e _ hp).mpr ⟨hg,fun h => hf ((expand_head _ _ he ht).mp h)⟩

def families (m : ℕ) := (Icc 2 m).biUnion (fun e => supports e (m-e))

theorem enumerate (m : ℕ) (hm : 2 ≤ m) : divisors m=insert (mask m) (families m) := by
  classical
  ext A;rw [mem_divisors,Finset.mem_insert]
  constructor
  · rintro ⟨bound,B,hab⟩
    have hz : 0∈sumset A B := by rw [hab];simp
    obtain ⟨a,ha,b,hb,hh⟩ := mem_sumset.mp hz
    have ha0 : 0∈A := by simpa [show a=0 by omega] using ha
    have hb0 : 0∈B := by simpa [show b=0 by omega] using hb
    let e := B.max' ⟨0,hb0⟩
    have heb : e∈B := Finset.max'_mem _ _
    have absum (a : ℕ) (ha : a∈A) (b : ℕ) (hb : b∈B) : a+b∈mask m := by
      rw [←hab];exact mem_sumset.mpr ⟨a,ha,b,hb,rfl⟩
    have Bbound (b : ℕ) (hb : b∈B) : b ≤ e := Finset.le_max' _ _ hb
    have Bmask (b : ℕ) (hb : b∈B) : b∈mask e := by
      have hh := mem_mask.mp (absum 0 ha0 b hb)
      exact mem_mask.mpr ⟨Bbound b hb,by omega⟩
    have he1 := mem_mask.mp (Bmask e heb)
    by_cases hzero : e=0
    · left
      suffices sumset A B=A by rw [this] at hab;exact hab
      ext y;constructor
      · intro hy;obtain ⟨a,ha,b,hb,he⟩ := mem_sumset.mp hy
        have := Bbound b hb;simpa [show y=a by omega] using ha
      · intro hy;exact mem_sumset.mpr ⟨y,hy,0,hb0,by omega⟩
    right
    have he : 2 ≤ e := by omega
    obtain ⟨w,hp,rfl⟩ := positions_exist ha0 m bound
    have bound' := (mem_mask.mp (absum w.sum (sum_pos _) e heb)).1
    have htop : m∈sumset (positions w) B := by rw [hab];simp [show m ≠ 1 by omega]
    obtain ⟨a,ha,b,hb,hm'⟩ := mem_sumset.mp htop
    have exactSum : w.sum+e=m := by have := pos_le_sum ha;have := Bbound b hb;omega
    have enlarged : sumset (positions w) (mask e)=mask (w.sum+e) := by
      ext y;constructor
      · intro hy;obtain ⟨a,ha,b,hb,hy⟩ := mem_sumset.mp hy
        have ha1 := (mem_mask.mp (absum a ha 0 hb0)).2
        have hb1 := mem_mask.mp hb;have ha' := pos_le_sum ha
        exact mem_mask.mpr ⟨by omega,by omega⟩
      · intro hy;rw [exactSum,←hab] at hy
        obtain ⟨a,ha,b,hb,rfl⟩ := mem_sumset.mp hy
        exact mem_sumset.mpr ⟨a,ha,b,Bmask _ hb,rfl⟩
    obtain ⟨hg,hn⟩ := (exact_cover _ _ hp).mp enlarged
    obtain ⟨ht,hx⟩ := expand_pack e he w hp hg
    apply Finset.mem_biUnion.mpr
    refine ⟨e,Finset.mem_Icc.mpr ⟨he,by omega⟩,Finset.mem_image.mpr ⟨pack e w,?_,by rw [hx]⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_words _ _ _).mpr ⟨ht,?_⟩,?_⟩
    · rw [←expand_sum _ _ he ht,hx];omega
    · intro hone;apply hn;rw [←hx];exact (expand_head _ _ he ht).mpr hone
  · rintro (rfl|hf)
    · exact ⟨fun a ha => (mem_mask.mp ha).1,{0},by ext y;simp⟩
    · obtain ⟨e,he,ha⟩ := Finset.mem_biUnion.mp hf
      have he' := Finset.mem_Icc.mp he
      have hh := support_product he'.1 ha
      rw [Nat.sub_add_cancel he'.2] at hh
      exact ⟨fun a ha' => (supports_max he'.1 ha).2 a ha' |>.trans (Nat.sub_le ..),mask e,hh⟩

theorem count_groups (m : ℕ) (hm : 2 ≤ m) :
    (divisors m).card=1+∑ e∈Icc 2 m,(allowed e (m-e)).card := by
  rw [enumerate _ hm,Finset.card_insert_of_notMem]
  · rw [families,Finset.card_biUnion]
    · simp only [Nat.add_comm _ 1];congr 1
      apply Finset.sum_congr rfl;intro e he
      exact card_supports e (m-e) (Finset.mem_Icc.mp he).1
    · intro e he f hf hne;apply Finset.disjoint_left.mpr
      intro A hA hB
      have h1 := Finset.mem_Icc.mp he
      have h2 := Finset.mem_Icc.mp hf
      have ea := supports_max h1.1 hA
      have fa := supports_max h2.1 hB
      have := ea.2 _ fa.1;have := fa.2 _ ea.1;omega
  · intro h
    obtain ⟨e,he,hA⟩ := Finset.mem_biUnion.mp h
    have hp := Finset.mem_Icc.mp he
    have := (supports_max hp.1 hA).2 m (mem_mask.mpr ⟨le_rfl,by omega⟩)
    omega

private lemma first_split (e d : ℕ) (hd : 0 < d) :
    words e d=(alphabet e).biUnion (fun a => if a ≤ d then
      (words e (d-a)).image (List.cons a) else ∅) := by
  ext u;rw [mem_words,Finset.mem_biUnion]
  constructor
  · rintro ⟨ht,hs⟩
    cases u with
    | nil => simp at hs;omega
    | cons a u =>
      obtain ⟨ha,hu⟩ := tokens_cons.mp ht
      simp only [List.sum_cons] at hs
      refine ⟨a,ha,?_⟩
      rw [if_pos (by omega)]
      exact Finset.mem_image.mpr ⟨u,(mem_words _ _ _).mpr ⟨hu,by omega⟩,rfl⟩
  · rintro ⟨a,ha,h⟩
    split_ifs at h with he
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ht,hs⟩ := (mem_words _ _ _).mp hv
      exact ⟨tokens_cons.mpr ⟨ha,ht⟩,by simp [hs];omega⟩
    · simp at h

private lemma first_card (e d : ℕ) (hd : 0 < d) :
    (words e d).card=∑ a∈alphabet e,if a ≤ d then (words e (d-a)).card else 0 := by
  rw [first_split e d hd,Finset.card_biUnion]
  · apply Finset.sum_congr rfl;intro a ha
    split_ifs with h
    · exact Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
    · rfl
  · intro a ha b hb hne;apply Finset.disjoint_left.mpr
    intro u ha' hb';dsimp only at ha' hb';split_ifs at ha' hb' <;> try contradiction
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨_,_,h⟩ := Finset.mem_image.mp hb'
    exact hne (List.cons.inj h).1.symm

private lemma first_one_split (e d : ℕ) (he : 2 ≤ e) :
    words e (d+1)=allowed e (d+1) ∪ (words e d).image (List.cons 1) := by
  ext u;rw [Finset.mem_union,allowed,Finset.mem_filter]
  constructor
  · intro hu;by_cases hs : startsOne u
    · right;cases u with
      | nil => simp [startsOne] at hs
      | cons a u =>
        change a=1 at hs;subst a
        obtain ⟨ht,hv⟩ := (mem_words _ _ _).mp hu
        apply Finset.mem_image.mpr
        exact ⟨u,(mem_words _ _ _).mpr ⟨(tokens_cons.mp ht).2,by simp at hv;omega⟩,rfl⟩
    · exact Or.inl ⟨hu,hs⟩
  · rintro (⟨hu,_⟩|h)
    · exact hu
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ht,hs⟩ := (mem_words _ _ _).mp hv
      exact (mem_words _ _ _).mpr ⟨tokens_cons.mpr ⟨token_mem.mpr ⟨by decide,by omega,by omega⟩,ht⟩,
        by simp [hs,Nat.add_comm]⟩

private lemma first_one_count (e d : ℕ) (he : 2 ≤ e) :
    (words e (d+1)).card=(allowed e (d+1)).card+(words e d).card := by
  conv_lhs => rw [first_one_split _ _ he,Finset.card_union_of_disjoint (by
    apply Finset.disjoint_left.mpr;intro u hu hm
    have h := (Finset.mem_filter.mp hu).2
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hm
    exact h rfl)]
  rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]

open PowerSeries

noncomputable def allSeries (e : ℕ) : S := PowerSeries.mk (fun d => ((words e d).card:ℚ))

noncomputable def allowedSeries (e : ℕ) : S := PowerSeries.mk (fun d => ((allowed e d).card:ℚ))

noncomputable def atoms (e : ℕ) : S := ∑ a∈alphabet e, X^a

private lemma all_series (e : ℕ) : (1-atoms e)*allSeries e=1 := by
  ext d
  rw [sub_mul,one_mul,map_sub,atoms,Finset.sum_mul,map_sum]
  simp only [coeff_X_pow_mul',allSeries,coeff_mk]
  by_cases h : d=0
  · subst d;rw [Finset.sum_eq_zero]
    · simp [words]
    · intro a ha;have := token_mem.mp ha;simp [show ¬a ≤ 0 by omega]
  · have hh := first_card e d (Nat.pos_of_ne_zero h)
    have hc : ((words e d).card:ℚ)=
        ∑ a∈alphabet e,if a ≤ d then ((words e (d-a)).card:ℚ) else 0 := by
      exact_mod_cast hh
    rw [hc,sub_self];simp [coeff_one,h]

private lemma allowed_series (e : ℕ) (he : 2 ≤ e) : allowedSeries e=(1-X)*allSeries e := by
  ext d
  rw [sub_mul,one_mul,map_sub]
  rw [show X*allSeries e=X^1*allSeries e by simp,coeff_X_pow_mul']
  simp only [allSeries,allowedSeries,coeff_mk]
  cases d with
  | zero =>
    have h : allowed e 0={[]} := by
      ext u;rw [allowed,words,mem_filter];simp only [mem_singleton]
      constructor
      · exact And.left
      · rintro rfl;exact ⟨rfl,by simp [startsOne]⟩
    simp [h,words]
  | succ d =>
    simp only [show 1 ≤ d+1 by omega,if_true,Nat.add_sub_cancel]
    have hh : ((words e (d+1)).card:ℚ)=(allowed e (d+1)).card+((words e d).card:ℚ) := by
      exact_mod_cast first_one_count e d he
    linarith

private noncomputable def atomSum (r : ℕ) : S := ∑ k∈range r, X^(k+1)

private lemma atom_full (e : ℕ) (he : 2 ≤ e) : atoms e+X^e=atomSum (e+2) := by
  unfold atoms alphabet atomSum
  rw [Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
  apply Finset.sum_bij (fun a _ => a-1)
  · intro a ha;simp at ha ⊢;omega
  · intro a ha b hb hh;simp at ha hb;omega
  · intro b hb;simp at hb;exact ⟨b+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro a ha;simp at ha;rw [show a-1+1=a by omega]

private lemma geom_atoms (r : ℕ) : atomSum r*(1-X)=X-X^(r+1) := by
  induction r with
  | zero => simp [atomSum]
  | succ r ih =>
    rw [show atomSum (r+1)=atomSum r+X^(r+1) by simp [atomSum,Finset.sum_range_succ],add_mul,ih,pow_succ X (r+1)];ring

private lemma denominator_eq (e : ℕ) (he : 2 ≤ e) : denominator e=(1-atoms e)*(1-X) := by
  have h := geom_atoms (e+2);rw [←atom_full _ he] at h
  unfold denominator
  rw [pow_succ X e]
  linear_combination h

theorem cofactor_series (e : ℕ) (he : 2 ≤ e) :
    allowedSeries e=(1-X)^2*(denominator e)⁻¹ := by
  have h : allowedSeries e*denominator e=(1-X)^2 := by
    rw [denominator_eq _ he,allowed_series _ he]
    calc
      _ = (1-X)^2*((1-atoms e)*allSeries e) := by ring
      _ = _ := by rw [all_series,mul_one]
  have hn : constantCoeff (denominator e) ≠ 0 := by
    simp [denominator,show e ≠ 0 by omega]
  rw [←h,mul_assoc,PowerSeries.mul_inv_cancel _ hn,mul_one]

theorem target_value (m : ℕ) (hm : 2 ≤ m) :
    ∑ j∈mask m,2^j=2^(m+1)-3 := by
  have powers (t : ℕ) : (∑ j∈range t,2^j)+1=2^t := by
    induction t with
    | zero => simp
    | succ t ih => rw [Finset.sum_range_succ,pow_succ];omega
  have he := Finset.sum_erase_add (range (m+1)) (fun j => 2^j) (show 1∈range (m+1) by simp;omega)
  have h := powers (m+1)
  change (∑ j∈mask m,2^j)+2^1=∑ j∈range (m+1),2^j at he
  norm_num only [pow_one] at he;omega

private noncomputable def ones : S := PowerSeries.mk (fun _ => 1)

private lemma geom_ones : ((1-X:S))⁻¹=ones := by
  have h : ones*(1-X)=1 := by
    ext d;rw [mul_sub,mul_one,map_sub]
    cases d with
    | zero => simp [ones]
    | succ d => simp [ones]
  calc
    _ = (ones*(1-X))*(1-X)⁻¹ := by rw [h,one_mul]
    _ = _ := by rw [mul_assoc,PowerSeries.mul_inv_cancel _ (by simp),mul_one]

theorem generating_function :
    PowerSeries.mk (fun n => (count n:ℚ))=X+X^3*(1-X)⁻¹+contributions := by
  ext n;rw [map_add,map_add,geom_ones,coeff_X_pow_mul',contributions,coeff_mk,coeff_mk]
  by_cases h : n < 3
  · have hi : Icc 3 n=∅ := Finset.Icc_eq_empty_of_lt h
    rw [hi,Finset.sum_empty,if_neg (by omega)]
    simp [count,h,coeff_X,eq_comm]
  · let m := n-1
    have hm : 2 ≤ m := by dsimp [m];omega
    have hn : n=m+1 := by dsimp [m];omega
    rw [count,if_neg h,if_pos (by omega),ones,coeff_mk,coeff_X,if_neg (by omega),zero_add]
    change ((divisors m).card:ℚ)=_
    rw [count_groups _ hm,Nat.cast_add,Nat.cast_one,Nat.cast_sum];congr 1
    apply Finset.sum_bij (fun e _ => e+1)
    · intro e he;have := Finset.mem_Icc.mp he;exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro e he f hf h;omega
    · intro l hl;have := Finset.mem_Icc.mp hl
      exact ⟨l-1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro e he
      have hp := (Finset.mem_Icc.mp he).1
      rw [show e+1-1=e by omega,←cofactor_series _ hp,allowedSeries,coeff_mk,show n-(e+1)=m-e by omega]

end OMA.S_oeis_a188288

theorem OMA.solution : type_of% @OMA.S_oeis_a188288.main := OMA.S_oeis_a188288.generating_function
