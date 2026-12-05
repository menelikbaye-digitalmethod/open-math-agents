import OMAStatements.S_oeis_a396857

/-! The height-independent exponent estimate follows from Matveev's theorem on two
rational powers. The finite table brackets the large towers between consecutive
self-powers, whose monotonicity supplies separation from every other self-power.
The argument extends PianothShaveck's proof of the first positive gap, 11. -/

namespace OMA.R_oeis_a396857_R1
open OMA.S_oeis_a396857

/-- A close pair of distinct powers with exponents at least their bases has bounded exponents. -/
def H1 : Prop := ∀ a A b B : ℕ, 2 ≤ a → a ≤ A → 2 ≤ b → b ≤ B →
  a^A ≠ b^B → Nat.dist (a^A) (b^B) ≤ 16777212 → A ≤ 2^65 ∧ B ≤ 2^65

/-- Sixteen explicit large powers lie strictly inside separated consecutive self-power brackets. -/
def H2 : Prop := ∀ r ∈ ([(2,65536,5297),
    (3,27,11),
    (3,7625597484987,316371496058),
    (4,256,80),
    (5,3125,758),
    (6,46656,9163),
    (7,823543,135607),
    (8,16777216,2376341),
    (9,387420489,48122413),
    (10,10000000000,1105747502),
    (11,285311670611,28422708555),
    (12,8916100448256,808072924335),
    (13,302875106592253,25176178504163),
    (14,11112006825558016,852979371086831),
    (15,437893890380859375,31222775265851433),
    (16,18446744073709551616,1227922129080763866)] : List (ℕ × ℕ × ℕ)),
  r.2.2^r.2.2 + 16777212 < r.1^r.2.1 ∧ r.1^r.2.1+16777212 < (r.2.2+1)^(r.2.2+1)

theorem self_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : a^a ≤ b^b :=
  (Nat.pow_le_pow_left hab a).trans (Nat.pow_le_pow_right (by omega) hab)

theorem tower_lower {a : ℕ} (ha : 2 ≤ a) (h : ℕ) : a ≤ tower a (h+1) := by
  induction h with
  | zero => simp [tower]
  | succ h ih =>
    change a ≤ a^tower a (h+1)
    simpa using Nat.pow_le_pow_right (by omega : 0<a) (show 1 ≤ tower a (h+1) by omega)

theorem exp_list (v : List (ℕ × ℕ))
    (base : ∀ a : Fin 17, 2 ≤ a.val → a.val^a.val ≤ 2^65 → (a.val,a.val^a.val) ∈ v)
    (next : ∀ pr ∈ v, pr.2 ≤ 65 → pr.1^pr.2 ≤ 2^65 → (pr.1,pr.1^pr.2) ∈ v)
    {a : ℕ} (ha : 2 ≤ a) (h : ℕ) : tower a (h+2) ≤ 2^65 → (a,tower a (h+2)) ∈ v := by
  induction h with
  | zero =>
    simp only [Nat.zero_add,tower,pow_one]
    intro hc
    have ha' : a < 17 := by
      by_contra! bad
      have up:=self_mono (by decide : 1 ≤ 17) bad
      have low : (2:ℕ)^65 < 17^17 := by decide
      omega
    exact base ⟨a,ha'⟩ ha hc
  | succ h ih =>
    change a^tower a (h+2) ≤ 2^65 → (a,a^tower a (h+2)) ∈ v
    intro hc
    have lower := Nat.pow_le_pow_left ha (tower a (h+2))
    have bound : tower a (h+2) ≤ 65 := by
      by_contra! too_large
      have he:=Nat.pow_le_pow_right (by decide : 0 < 2) too_large
      omega
    exact next _ (ih (by omega)) bound hc

theorem small_bound {x : ℕ} (hx : x ∈ smallTowers) : x ≤ 8^8 := by
  simp [smallTowers] at hx
  omega

theorem small_self {x : ℕ} (hx : 2 ≤ x) (hx' : x ≤ 8) : x^x ∈ smallTowers := by
  interval_cases x <;> decide

theorem gap_self {x y : ℕ} (hx : 8 ≤ x) (h : x < y) : x^x+16777212 < y^y := by
  have h0 := self_mono (by decide : 1 ≤ 8) hx
  have hpos : (16777212:ℕ) < 8*(8^8) := by decide
  have hp := Nat.mul_le_mul hx h0
  have h1 : x^x ≤ (x+1)^x := Nat.pow_le_pow_left (Nat.le_succ x) x
  rw [Nat.mul_comm x (x^x)] at hp
  calc
    x^x+16777212 < x^x*(x+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    _ ≤ (x+1)^x*(x+1) := Nat.mul_le_mul_right _ h1
    _ = (x+1)^(x+1) := (pow_succ _ _).symm
    _ ≤ y^y := self_mono (show 1≤x+1 by omega) (show x+1≤y by omega)

theorem small_real (x : ℕ) (hx : x ∈ smallTowers) :
    ∃ a h : ℕ, 2 ≤ a ∧ 2 ≤ h ∧ tower a h=x := by
  simp [smallTowers] at hx
  rcases hx with h|h|h|h|h|h|h|h|h <;> subst x
  all_goals first
    | exact ⟨2,2,by decide,by decide,by decide⟩
    | exact ⟨2,3,by decide,by decide,by decide⟩
    | exact ⟨3,2,by decide,by decide,by decide⟩
    | exact ⟨4,2,by decide,by decide,by decide⟩
    | exact ⟨5,2,by decide,by decide,by decide⟩
    | exact ⟨6,2,by decide,by decide,by decide⟩
    | exact ⟨2,4,by decide,by decide,by decide⟩
    | exact ⟨7,2,by decide,by decide,by decide⟩
    | exact ⟨8,2,by decide,by decide,by decide⟩

theorem classify (rows : List (ℕ × ℕ × ℕ))
    (base : ∀ a : Fin 17, 2 ≤ a.val → a.val^a.val ≤ 2^65 →
      (a.val,a.val^a.val) ∈ ([(2,4),(2,16)] ++ rows.map (fun r => (r.1,r.2.1))))
    (next : ∀ pr ∈ ([(2,4),(2,16)] ++ rows.map (fun r => (r.1,r.2.1))),
      pr.2 ≤ 65 → pr.1^pr.2 ≤ 2^65 → (pr.1,pr.1^pr.2) ∈ ([(2,4),(2,16)] ++ rows.map (fun r => (r.1,r.2.1))))
    (a h : ℕ) (ha : 2 ≤ a) (hh : 1 ≤ h) (bound : tower a h ≤ 2^65) :
    tower a (h+1) ∈ smallTowers ∨ (∃ x : ℕ, 9 ≤ x ∧ tower a (h+1)=x^x) ∨
    ∃ r ∈ rows, tower a (h+1)=r.1^r.2.1 := by
  by_cases ht : h=1
  · subst h
    simp only [tower,pow_one]
    by_cases hs : a ≤ 8
    · exact Or.inl (small_self ha hs)
    · exact Or.inr (Or.inl ⟨a,by omega,rfl⟩)
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, h=j+2 := ⟨h-2,by omega⟩
    have he := exp_list _ base next ha j bound
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at he
    change a^tower a (j+2) ∈ smallTowers ∨ _
    rcases he with (hs|hs)|⟨r,hr,he⟩
    · have h1:=congrArg Prod.fst hs; have h2:=congrArg Prod.snd hs
      change a=2 at h1; change tower a (j+2)=4 at h2
      left; rw [h2,h1]; decide
    · have h1:=congrArg Prod.fst hs; have h2:=congrArg Prod.snd hs
      change a=2 at h1; change tower a (j+2)=16 at h2
      left; rw [h2,h1]; decide
    · have h1:=congrArg Prod.fst he; have h2:=congrArg Prod.snd he
      exact Or.inr (Or.inr ⟨r,hr,congrArg₂ (fun x y : ℕ => x^y) h1.symm h2.symm⟩)

theorem small_vs_self {u x : ℕ} (hu : u ∈ smallTowers) (hx : 9 ≤ x) : u+16777212 < x^x := by
  have lo:=small_bound hu
  have hi:=self_mono (by decide : 1≤9) hx
  have gap : (8:ℕ)^8+16777212<9^9 := by decide
  omega

theorem self_vs_bracket {x b L : ℕ} (hx : 9 ≤ x) (hb : 9 ≤ b)
    (h1 : b^b+16777212<L) (h2 : L+16777212<(b+1)^(b+1)) :
    x^x+16777212<L ∨ L+16777212<x^x := by
  by_cases h : x ≤ b
  · have g:=self_mono (show 1≤x by omega) h; omega
  · have g:=self_mono (show 1≤b+1 by omega) (show b+1≤x by omega); omega

theorem two_brackets {b c U V : ℕ} (hbc : b<c) (hu : U+16777212<(b+1)^(b+1))
    (hv : c^c+16777212<V) : U+16777212<V := by
  have mid:=self_mono (show 1≤b+1 by omega) (show b+1≤c by omega)
  omega

theorem close_small (rows : List (ℕ × ℕ × ℕ))
    (minIndex : ∀ r ∈ rows, 9 ≤ r.2.2)
    (distinctIndex : ∀ r ∈ rows, ∀ s ∈ rows, r.2.2=s.2.2 → r=s)
    (bounds : ∀ r ∈ rows, r.2.2^r.2.2 + 16777212 < r.1^r.2.1 ∧
      r.1^r.2.1+16777212 < (r.2.2+1)^(r.2.2+1))
    {u v : ℕ} (hu : u ∈ smallTowers ∨ (∃ x : ℕ, 9≤x ∧ u=x^x) ∨ ∃ r ∈ rows, u=r.1^r.2.1)
    (hv : v ∈ smallTowers ∨ (∃ x : ℕ, 9≤x ∧ v=x^x) ∨ ∃ r ∈ rows, v=r.1^r.2.1)
    (hne : u≠v) (hclose : Nat.dist u v ≤ 16777212) : u ∈ smallTowers ∧ v ∈ smallTowers := by
  have hdist : u ≤ v+16777212 ∧ v ≤ u+16777212 := by
    rcases le_total u v with h|h
    · rw [Nat.dist_eq_sub_of_le h] at hclose; omega
    · rw [Nat.dist_eq_sub_of_le_right h] at hclose; omega
  rcases hu with uSmall|⟨a,ha,rfl⟩|⟨r,hr,rfl⟩ <;> rcases hv with vSmall|⟨b,hb,rfl⟩|⟨s,hs,rfl⟩
  · exact ⟨uSmall,vSmall⟩
  · have h:=small_vs_self uSmall hb; omega
  · have h:=small_vs_self uSmall (minIndex s hs); have hh:=(bounds s hs).1; omega
  · have h:=small_vs_self vSmall ha; omega
  · rcases lt_trichotomy a b with hh|rfl|hh
    · have h:=gap_self (by omega) hh; omega
    · contradiction
    · have h:=gap_self (by omega) hh; omega
  · have h:=self_vs_bracket ha (minIndex s hs) (bounds s hs).1 (bounds s hs).2; omega
  · have h:=small_vs_self vSmall (minIndex r hr); have hh:=(bounds r hr).1; omega
  · have h:=self_vs_bracket hb (minIndex r hr) (bounds r hr).1 (bounds r hr).2; omega
  · rcases lt_trichotomy r.2.2 s.2.2 with hh|hh|hh
    · have h:=two_brackets hh (bounds r hr).2 (bounds s hs).1; omega
    · have eq:=distinctIndex r hr s hs hh
      subst s; contradiction
    · have h:=two_brackets hh (bounds s hs).2 (bounds r hr).1; omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a396857.main := by
  intro expBound brackets d hd
  let rows := ([(2,65536,5297),
    (3,27,11),
    (3,7625597484987,316371496058),
    (4,256,80),
    (5,3125,758),
    (6,46656,9163),
    (7,823543,135607),
    (8,16777216,2376341),
    (9,387420489,48122413),
    (10,10000000000,1105747502),
    (11,285311670611,28422708555),
    (12,8916100448256,808072924335),
    (13,302875106592253,25176178504163),
    (14,11112006825558016,852979371086831),
    (15,437893890380859375,31222775265851433),
    (16,18446744073709551616,1227922129080763866)] : List (ℕ × ℕ × ℕ))
  constructor
  · rintro ⟨a,b,h,k,ha,hb,hh,hk,hgap⟩
    obtain ⟨i,rfl⟩ : ∃ i : ℕ, h=i+1 := ⟨h-1,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, k=j+1 := ⟨k-1,by omega⟩
    by_cases eq : tower a (i+1)=tower b (j+1)
    · rw [eq,Nat.dist_self] at hgap
      exact ⟨4,by decide,4,by decide,by simpa using hgap⟩
    have hei : a ≤ tower a i := by
      obtain ⟨t,ht⟩ : ∃t:ℕ, i=t+1 := ⟨i-1,by omega⟩
      rw [ht]; exact tower_lower ha t
    have hej : b ≤ tower b j := by
      obtain ⟨t,ht⟩ : ∃t:ℕ, j=t+1 := ⟨j-1,by omega⟩
      rw [ht]; exact tower_lower hb t
    have near : Nat.dist (tower a (i+1)) (tower b (j+1)) ≤ 16777212 := hgap.trans_le hd
    have ex:=expBound a (tower a i) b (tower b j) ha hei hb hej eq near
    have forms := classify rows (by decide +kernel) (by decide +kernel)
    have small:=close_small rows (by decide +kernel) (by decide +kernel) brackets
      (forms a i ha (by omega) ex.1) (forms b j hb (by omega) ex.2) eq near
    exact ⟨_,small.1,_,small.2,hgap⟩
  · rintro ⟨x,hx,y,hy,hdist⟩
    obtain ⟨a,h,ha,hh,rfl⟩:=small_real x hx
    obtain ⟨b,k,hb,hk,rfl⟩:=small_real y hy
    exact ⟨a,b,h,k,ha,hb,hh,hk,hdist⟩

end OMA.R_oeis_a396857_R1
