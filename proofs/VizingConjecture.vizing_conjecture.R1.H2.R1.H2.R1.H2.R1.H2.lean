import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The local lemma: Brešar's case analysis in fibre form

Credit: @mht77

Step H2 of the reduction for Vizing's inequality when `γ(G) = 3` (Sun 2004; shorter proof by
Brešar 2015). The ordering argument (witness scheduling, step H1) is our repair of a step the
published proof leaves unjustified; this file supplies the local data it needs.

Write `v = (a, b, c)`. Each vertex `x` gets a colour set `τ x`: `{i}` for `x = v i`, otherwise
the indices of the `v i` adjacent to `x`. `U y` is the set of colours `i` such that no point of
`W` over the closed neighbourhood of `y` has `τ = {i}`. A colour set is admissible for `y` if it
has `min(|W y|, 3)` elements and meets `τ x` for every `x ∈ W y`; `L y` keeps the admissible
sets meeting `U y` (all of them if `U y` is empty). A fibre is static if some set of `L y`
contains `U y`. A non-static fibre has one or two points, `|U y| ≥ 2`, and `L y` is the set of
singletons `{e}` (one point) or complements of points `e` (two points) with `e ∈ U y`. It is
late if it has one point, `U y` is everything and all neighbours have at most one point, or it
has two points outside `{a, b, c}`, `|U y| = 2` and only static neighbours. Every other
non-static fibre gets a witness: a neighbour containing a point with `τ` equal to `U y`, a
neighbour with two points, a neighbour with a point, or a non-static neighbour, according to
the case. Late fibres are finished as in Brešar's third step.
-/

open Finset SimpleGraph

namespace OMA

section
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α) (a b c : α)

def vzv : Fin 3 → α := ![a, b, c]

open Classical in
noncomputable def vzτ (x : α) : Finset (Fin 3) :=
  if x = a then {0} else if x = b then {1} else if x = c then {2} else
    univ.filter fun i => G.Adj x (vzv a b c i)

open Classical in
noncomputable def vzU (y : β) : Finset (Fin 3) :=
  univ.filter fun i => ∀ y', (y' = y ∨ H.Adj y y') → ∀ x ∈ W y', vzτ G a b c x ≠ {i}

open Classical in
noncomputable def vzA (y : β) : Finset (Finset (Fin 3)) :=
  univ.filter fun S => S.card = min (W y).card 3 ∧ ∀ x ∈ W y, (S ∩ vzτ G a b c x).Nonempty

open Classical in
noncomputable def vzL (y : β) : Finset (Finset (Fin 3)) :=
  (vzA G W a b c y).filter fun S => vzU G H W a b c y = ∅ ∨ (S ∩ vzU G H W a b c y).Nonempty

def vzStatic (y : β) : Prop := ∃ S ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ S

def vzLate (y : β) : Prop := ¬ vzStatic G H W a b c y ∧
  (((W y).card = 1 ∧ vzU G H W a b c y = univ ∧ ∀ y', H.Adj y y' → (W y').card ≤ 1) ∨
   ((W y).card = 2 ∧ (∀ x ∈ W y, x ≠ a ∧ x ≠ b ∧ x ≠ c) ∧ (vzU G H W a b c y).card = 2 ∧
     ∀ y', H.Adj y y' → vzStatic G H W a b c y'))

open Classical in
noncomputable def vzk (y : β) : Fin 3 :=
  if vzStatic G H W a b c y then 0 else if vzLate G H W a b c y then 2 else 1

def vzGood (y y' : β) : Prop :=
  H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧
    (∀ s' ∈ vzL G H W a b c y', ∃ s ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ s ∪ s') ∧
    (vzk G H W a b c y' = 1 → ∃ s ∈ vzL G H W a b c y, ∃ s' ∈ vzL G H W a b c y',
      vzU G H W a b c y ∪ vzU G H W a b c y' ⊆ s ∪ s')

open Classical in
noncomputable def vzw (y : β) : β :=
  if h : ∃ y', vzGood G H W a b c y y' then h.choose else y

lemma f3_two (T : Finset (Fin 3)) (k : Fin 3) (h0 : T ≠ ∅) (hk : k ∉ T)
    (h : ∀ i, i ≠ k → T ≠ {i}) : T = univ.erase k := by
  revert T k; decide

lemma f3_card2 (s : Finset (Fin 3)) (h : s.card = 2) : ∃ d, s = univ.erase d := by
  revert s; decide

lemma f3_erase_card (d : Fin 3) : (univ.erase d).card = 2 := by
  revert d; decide

lemma f3_meet (T : Finset (Fin 3)) (d : Fin 3) (h0 : T ≠ ∅) (h1 : T ≠ {d}) :
    (univ.erase d ∩ T).Nonempty := by
  revert T d; decide

lemma f3_meet2 (U : Finset (Fin 3)) (d : Fin 3) (h : 2 ≤ U.card) :
    (univ.erase d ∩ U).Nonempty := by
  revert U d; decide

lemma f3_le1 (U : Finset (Fin 3)) (h : U.card ≤ 1) :
    ∃ d1 d2, d1 ≠ d2 ∧ d1 ∉ U ∧ d2 ∉ U := by
  revert U; decide

lemma f3_third (e f g : Fin 3) (h1 : e ≠ f) (h2 : g ≠ e) (h3 : g ≠ f) (h4 : e ≠ 2)
    (h5 : g ≠ 2) : f = 2 := by
  revert e f g; decide

lemma f3_exists_third (e f : Fin 3) : ∃ g, g ≠ e ∧ g ≠ f := by
  revert e f; decide

lemma f3_cup1 (e : Fin 3) : ({e} ∪ univ.erase e : Finset (Fin 3)) = univ := by
  revert e; decide

lemma f3_inter (U U' : Finset (Fin 3)) (h : 2 ≤ U.card) (h' : 2 ≤ U'.card) :
    (U ∩ U').Nonempty := by
  revert U U'; decide

lemma f3_cup2 (d d' : Fin 3) (h : d ≠ d') : (univ.erase d ∪ univ.erase d' : Finset (Fin 3)) = univ := by
  revert d d'; decide

lemma f3_diff (U s : Finset (Fin 3)) (hU : U.card = 2) (h : (s ∩ U).Nonempty) :
    (U \ s).card ≤ 1 := by
  revert U s; decide

lemma f3_diff_univ (s : Finset (Fin 3)) (h : 2 ≤ s.card) : (univ \ s).card ≤ 1 := by
  revert s; decide

lemma f3_pick (c0 c1 c2 : Fin 3) (h0 : c0 ≠ 0) (h1 : c1 ≠ 1) (h2 : c2 ≠ 2) :
    ∃ d, ∀ i, i = d ∨ c0 = i ∨ c1 = i ∨ c2 = i := by
  revert c0 c1 c2; decide

variable {G a b c}

lemma vz_no_pair (hG : G.dominationNumber = 3) (u u' : α) :
    ∃ z, z ≠ u ∧ ¬ G.Adj z u ∧ z ≠ u' ∧ ¬ G.Adj z u' := by
  by_contra hcon
  push Not at hcon
  have hdom : G.IsDominating (({u, u'} : Finset α) : Set α) := by
    intro z
    by_cases h1 : z = u
    · exact .inl (by simp [h1])
    by_cases h2 : G.Adj z u
    · exact .inr ⟨u, by simp, h2⟩
    by_cases h3 : z = u'
    · exact .inl (by simp [h3])
    exact .inr ⟨u', by simp, hcon z h1 h2 h3⟩
  have h := dominationNumber_le_of_isDominating G _ hdom
  have := card_le_two (a := u) (b := u')
  omega

variable (hG : G.dominationNumber = 3)
  (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
include hG hN

lemma vz_ca : c ≠ a ∧ c ≠ b ∧ ¬ G.Adj c a ∧ ¬ G.Adj c b := by
  have h := (hN c).not.2 (by simp)
  push Not at h
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

lemma vz_ab : a ≠ b := by
  intro hab
  subst hab
  obtain ⟨z, h1, h2, h3, h4⟩ := vz_no_pair hG a c
  have := (hN z).2 h3
  tauto

lemma vz_cover (x : α) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : G.Adj x a ∨ G.Adj x b := by
  have := (hN x).2 hc
  tauto


lemma vz_tau_a : vzτ G a b c a = {0} := by simp [vzτ]

lemma vz_tau_b : vzτ G a b c b = {1} := by simp [vzτ, (vz_ab hG hN).symm]

lemma vz_tau_c : vzτ G a b c c = {2} := by
  have h := vz_ca hG hN
  simp [vzτ, h.1, h.2.1]

lemma vz_tau_v (i : Fin 3) : vzτ G a b c (vzv a b c i) = {i} := by
  fin_cases i
  · exact vz_tau_a hG hN
  · exact vz_tau_b hG hN
  · exact vz_tau_c hG hN

omit hG hN in
lemma vz_tau_out {x : α} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (i : Fin 3) :
    i ∈ vzτ G a b c x ↔ G.Adj x (vzv a b c i) := by
  simp [vzτ, ha, hb, hc]

omit [Fintype α] [DecidableEq α] hG hN in
lemma vz_I_or (x : α) : (∃ i, x = vzv a b c i) ∨ (x ≠ a ∧ x ≠ b ∧ x ≠ c) := by
  by_cases ha : x = a
  · exact .inl ⟨0, ha⟩
  by_cases hb : x = b
  · exact .inl ⟨1, hb⟩
  by_cases hc : x = c
  · exact .inl ⟨2, hc⟩
  exact .inr ⟨ha, hb, hc⟩

lemma vz_tau_ne (x : α) : vzτ G a b c x ≠ ∅ := by
  rcases vz_I_or (a := a) (b := b) (c := c) x with ⟨i, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [vz_tau_v hG hN]; simp
  · intro h
    rcases vz_cover hG hN x ha hb hc with h1 | h1
    · have : (0 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 0).2 h1
      simp [h] at this
    · have : (1 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 1).2 h1
      simp [h] at this

lemma vz_T2 {x : α} (h : vzτ G a b c x = {2}) : x = c := by
  rcases vz_I_or (a := a) (b := b) (c := c) x with ⟨i, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [vz_tau_v hG hN] at h
    rw [singleton_inj.1 h]; rfl
  · exfalso
    rcases vz_cover hG hN x ha hb hc with h1 | h1
    · have : (0 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 0).2 h1
      simp [h] at this
    · have : (1 : Fin 3) ∈ vzτ G a b c x := (vz_tau_out ha hb hc 1).2 h1
      simp [h] at this

lemma vz_T3 {x : α} {i j : Fin 3} (h : vzτ G a b c x = {i}) (hji : j ≠ i)
    (hadj : G.Adj x (vzv a b c j)) : x = vzv a b c i ∧ i ≠ 2 ∧ j ≠ 2 := by
  have hca := vz_ca hG hN
  rcases vz_I_or (a := a) (b := b) (c := c) x with ⟨l, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [vz_tau_v hG hN] at h
    obtain rfl := singleton_inj.1 h
    refine ⟨rfl, ?_, ?_⟩
    · rintro rfl
      fin_cases j <;> simp_all [vzv, G.adj_comm]
    · rintro rfl
      fin_cases l <;> simp_all [vzv, G.adj_comm]
  · have := (vz_tau_out ha hb hc j).2 hadj
    rw [h, mem_singleton] at this
    exact (hji this).elim

lemma vz_T4 {i j : Fin 3} (hij : i ≠ j) (hadj : G.Adj (vzv a b c i) (vzv a b c j)) :
    ∃ u, u ≠ vzv a b c i ∧ vzτ G a b c u = {i} := by
  obtain ⟨-, hi2, hj2⟩ := vz_T3 hG hN (vz_tau_v hG hN i) hij.symm hadj
  have hca := vz_ca hG hN
  have hab := vz_ab hG hN
  have key : ∀ p q k : Fin 3, p ≠ q → p ≠ 2 → q ≠ 2 → G.Adj (vzv a b c p) (vzv a b c q) →
      k = 2 → ∃ u, u ≠ vzv a b c p ∧ vzτ G a b c u = {p} := by
    intro p q k hpq hp hq hadj' hk
    obtain ⟨z, hz1, hz2, hz3, hz4⟩ := vz_no_pair hG (vzv a b c q) (vzv a b c 2)
    have hzp : z ≠ vzv a b c p := by
      rintro rfl
      exact hz2 hadj'
    have hzI : z ≠ a ∧ z ≠ b ∧ z ≠ c := by
      fin_cases p <;> fin_cases q <;> simp_all [vzv]
    refine ⟨z, hzp, ?_⟩
    ext l
    rw [vz_tau_out hzI.1 hzI.2.1 hzI.2.2, mem_singleton]
    have hcov := vz_cover hG hN z hzI.1 hzI.2.1 hzI.2.2
    fin_cases p <;> fin_cases q <;> fin_cases l <;> simp_all [vzv]
  exact key i j 2 hij hi2 hj2 hadj rfl

end

section
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {G : SimpleGraph α} {H : SimpleGraph β} {W : β → Finset α} {a b c : α}
  (hG : G.dominationNumber = 3)
  (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
  (hdom : ∀ y x, x ∈ W y ∨ (∃ x' ∈ W y, G.Adj x x') ∨ ∃ y', H.Adj y y' ∧ x ∈ W y')

lemma vz_U_mem {i : Fin 3} {y : β} : i ∈ vzU G H W a b c y ↔
    ∀ y', (y' = y ∨ H.Adj y y') → ∀ x ∈ W y', vzτ G a b c x ≠ {i} := by
  simp [vzU]

lemma vz_U_W {i : Fin 3} {y : β} {x : α} (hi : i ∈ vzU G H W a b c y) (hx : x ∈ W y) :
    vzτ G a b c x ≠ {i} :=
  vz_U_mem.1 hi y (.inl rfl) x hx

lemma vz_U_nb {i : Fin 3} {y y' : β} {x : α} (hi : i ∈ vzU G H W a b c y) (h : H.Adj y y')
    (hx : x ∈ W y') : vzτ G a b c x ≠ {i} :=
  vz_U_mem.1 hi y' (.inr h) x hx

lemma vz_A_mem {s : Finset (Fin 3)} {y : β} : s ∈ vzA G W a b c y ↔
    s.card = min (W y).card 3 ∧ ∀ x ∈ W y, (s ∩ vzτ G a b c x).Nonempty := by
  simp [vzA]

lemma vz_L_mem {s : Finset (Fin 3)} {y : β} : s ∈ vzL G H W a b c y ↔
    s ∈ vzA G W a b c y ∧ (vzU G H W a b c y = ∅ ∨ (s ∩ vzU G H W a b c y).Nonempty) := by
  rw [vzL, mem_filter]

lemma vz_k0 {y : β} : vzk G H W a b c y = 0 ↔ vzStatic G H W a b c y := by
  unfold vzk; split_ifs with h1 h2 <;> simp_all

lemma vz_k2 {y : β} : vzk G H W a b c y = 2 ↔ vzLate G H W a b c y := by
  unfold vzk; split_ifs with h1 h2 <;> simp_all [vzLate]

lemma vz_k1 {y : β} : vzk G H W a b c y = 1 ↔
    ¬ vzStatic G H W a b c y ∧ ¬ vzLate G H W a b c y := by
  unfold vzk; split_ifs with h1 h2 <;> simp_all

include hdom in
lemma vz_D3a {i : Fin 3} {y : β} {u : α} (hi : i ∈ vzU G H W a b c y)
    (hu : vzτ G a b c u = {i}) : ∃ x ∈ W y, G.Adj u x := by
  rcases hdom y u with h | h | ⟨y', hy', h⟩
  · exact (vz_U_W hi h hu).elim
  · exact h
  · exact (vz_U_nb hi hy' h hu).elim

include hdom in
lemma vz_D3b {y : β} {z : α} (hz : ∀ x ∈ W y, z ≠ x ∧ ¬ G.Adj z x) :
    ∃ y', H.Adj y y' ∧ z ∈ W y' := by
  rcases hdom y z with h | ⟨x, hx, h⟩ | h
  · exact ((hz z h).1 rfl).elim
  · exact ((hz x hx).2 h).elim
  · exact h

omit [Fintype α] [DecidableEq α] in
lemma vz_two_cover (s : Finset α) (u0 : α) (h : s.card ≤ 2) :
    ∃ u u', ∀ x ∈ s, x = u ∨ x = u' := by
  classical
  rcases Nat.lt_or_ge s.card 2 with h1 | h1
  · rcases Nat.lt_or_ge s.card 1 with h0 | h0
    · refine ⟨u0, u0, fun x hx => ?_⟩
      have h0' : s.card = 0 := by omega
      rw [card_eq_zero.1 h0'] at hx
      simp at hx
    · obtain ⟨u, hu⟩ := card_eq_one.1 (by omega : s.card = 1)
      exact ⟨u, u, fun x hx => by rw [hu] at hx; exact .inl (mem_singleton.1 hx)⟩
  · obtain ⟨u, u', -, hu⟩ := card_eq_two.1 (by omega : s.card = 2)
    refine ⟨u, u', fun x hx => ?_⟩
    rw [hu] at hx
    simpa using hx

include hG hN hdom in
lemma vz_D3c {y : β} (h : (W y).card ≤ 2) : ∃ y', H.Adj y y' ∧ (W y').Nonempty := by
  obtain ⟨u, u', hu⟩ := vz_two_cover (W y) a h
  obtain ⟨z, h1, h2, h3, h4⟩ := vz_no_pair hG u u'
  obtain ⟨y', hy', hz⟩ := vz_D3b hdom (y := y) (z := z) fun x hx => by
    rcases hu x hx with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  exact ⟨y', hy', z, hz⟩

include hG hN hdom in
lemma vz_zlem {y : β} (k : Fin 3) (u : α) (hU : ∀ i, i ≠ k → i ∈ vzU G H W a b c y)
    (hW : ∀ x ∈ W y, x = u ∨ x = vzv a b c k) :
    ∃ y', H.Adj y y' ∧ ∃ z ∈ W y', vzτ G a b c z = univ.erase k := by
  obtain ⟨z, h1, h2, h3, h4⟩ := vz_no_pair hG u (vzv a b c k)
  obtain ⟨y', hy', hz⟩ := vz_D3b hdom (y := y) (z := z) fun x hx => by
    rcases hW x hx with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  refine ⟨y', hy', z, hz, ?_⟩
  have hne : ∀ i, i ≠ k → vzτ G a b c z ≠ {i} := fun i hi => vz_U_nb (hU i hi) hy' hz
  rcases vz_I_or (a := a) (b := b) (c := c) z with ⟨l, rfl⟩ | ⟨ha, hb, hc⟩
  · have hlk : l ≠ k := fun e => h3 (e ▸ rfl)
    exact (hne l hlk (vz_tau_v hG hN l)).elim
  · refine f3_two _ k (vz_tau_ne hG hN z) ?_ hne
    rw [vz_tau_out ha hb hc]
    exact h4


include hG hN hdom in
lemma vz_ns_size {y : β} (hns : ¬ vzStatic G H W a b c y) :
    1 ≤ (W y).card ∧ (W y).card ≤ 2 := by
  by_contra hcon
  apply hns
  rcases Nat.lt_or_ge (W y).card 1 with h0 | h3
  · have hW : W y = ∅ := card_eq_zero.1 (by omega)
    have hU : vzU G H W a b c y = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      obtain ⟨x, hx, -⟩ := vz_D3a hdom hi (vz_tau_v hG hN i)
      simp [hW] at hx
    refine ⟨∅, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hW], by simp [hW]⟩, .inl hU⟩, by simp [hU]⟩
  · have h3 : 3 ≤ (W y).card := by omega
    refine ⟨univ, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp; omega, fun x _ => ?_⟩, ?_⟩, subset_univ _⟩
    · rw [univ_inter]
      exact nonempty_iff_ne_empty.2 (vz_tau_ne hG hN x)
    · by_cases hU : vzU G H W a b c y = ∅
      · exact .inl hU
      · exact .inr (by rw [univ_inter]; exact nonempty_iff_ne_empty.2 hU)

include hG hN hdom in
lemma vz_ns1 {y : β} {x : α} (hns : ¬ vzStatic G H W a b c y) (hW : W y = {x}) :
    vzU G H W a b c y ⊆ vzτ G a b c x ∧ 2 ≤ (vzU G H W a b c y).card ∧
      ∀ s, s ∈ vzL G H W a b c y ↔ ∃ e ∈ vzU G H W a b c y, s = {e} := by
  have hxW : x ∈ W y := by rw [hW]; exact mem_singleton_self x
  have hsub : vzU G H W a b c y ⊆ vzτ G a b c x := by
    intro i hi
    obtain ⟨x', hx', hadj⟩ := vz_D3a hdom hi (vz_tau_v hG hN i)
    rw [hW, mem_singleton] at hx'
    subst hx'
    have hne := vz_U_W hi hxW
    rcases vz_I_or (a := a) (b := b) (c := c) x' with ⟨j, rfl⟩ | ⟨ha, hb, hc⟩
    · have hji : j ≠ i := fun e => hne (e ▸ vz_tau_v hG hN j)
      obtain ⟨u, hu, hτu⟩ := vz_T4 hG hN hji.symm hadj
      obtain ⟨x'', hx'', hadj2⟩ := vz_D3a hdom hi hτu
      rw [hW, mem_singleton] at hx''
      subst hx''
      exact (hu (vz_T3 hG hN hτu hji hadj2).1).elim
    · exact (vz_tau_out ha hb hc i).2 hadj.symm
  have hm : (W y).card = 1 := by rw [hW]; rfl
  have h2 : 2 ≤ (vzU G H W a b c y).card := by
    by_contra hlt
    apply hns
    rcases Nat.lt_or_ge (vzU G H W a b c y).card 1 with h0 | h1
    · have hU : vzU G H W a b c y = ∅ := card_eq_zero.1 (by omega)
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 (vz_tau_ne hG hN x)
      refine ⟨{e}, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inl hU⟩,
        by simp [hU]⟩
      rw [hW, mem_singleton] at hx'
      subst hx'
      exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, he⟩⟩
    · obtain ⟨i, hi⟩ := card_eq_one.1 (by omega : (vzU G H W a b c y).card = 1)
      have hix : i ∈ vzτ G a b c x := hsub (by rw [hi]; exact mem_singleton_self i)
      refine ⟨{i}, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inr ?_⟩,
        by rw [hi]⟩
      · rw [hW, mem_singleton] at hx'
        subst hx'
        exact ⟨i, mem_inter.2 ⟨mem_singleton_self i, hix⟩⟩
      · rw [hi]; simp
  refine ⟨hsub, h2, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨hA, hL⟩ := vz_L_mem.1 hs
    obtain ⟨hc, -⟩ := vz_A_mem.1 hA
    rw [hm] at hc
    obtain ⟨e, rfl⟩ := card_eq_one.1 hc
    rcases hL with hU | ⟨i, hi⟩
    · rw [hU] at h2; simp at h2
    · rw [mem_inter, mem_singleton] at hi
      obtain ⟨rfl, hi⟩ := hi
      exact ⟨i, hi, rfl⟩
  · rintro ⟨e, he, rfl⟩
    refine vz_L_mem.2 ⟨vz_A_mem.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inr ⟨e, by simp [he]⟩⟩
    rw [hW, mem_singleton] at hx'
    subst hx'
    exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, hsub he⟩⟩

include hG hN hdom in
lemma vz_bad2 {y : β} {p q : α} {e f g : Fin 3} (hW : W y = {p, q})
    (hp : vzτ G a b c p = {e}) (hq : vzτ G a b c q = {f}) (hef : e ≠ f) (hge : g ≠ e)
    (hgf : g ≠ f) (hg : g ∈ vzU G H W a b c y) (hadj : G.Adj (vzv a b c g) p) : False := by
  obtain ⟨rfl, he2, hg2⟩ := vz_T3 hG hN hp hge hadj.symm
  have hf2 : f = 2 := f3_third e f g hef hge hgf he2 hg2
  subst hf2
  have hqc : q = vzv a b c 2 := vz_T2 hG hN hq
  obtain ⟨u, hu, hτu⟩ := vz_T4 hG hN hge hadj
  obtain ⟨x, hx, hux⟩ := vz_D3a hdom hg hτu
  rw [hW, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hu (vz_T3 hG hN hτu hge.symm hux).1
  · rw [hqc] at hux
    exact hu (vz_T3 hG hN hτu hgf.symm hux).1

include hG hN hdom in
lemma vz_ns2 {y : β} (hns : ¬ vzStatic G H W a b c y) (hm : (W y).card = 2) :
    2 ≤ (vzU G H W a b c y).card ∧
      (∀ i, i ∉ vzU G H W a b c y → ∃ p ∈ W y, vzτ G a b c p = {i}) ∧
      ∀ s, s ∈ vzL G H W a b c y ↔ ∃ d ∈ vzU G H W a b c y, s = univ.erase d := by
  obtain ⟨p, q, hpq, hW⟩ := card_eq_two.1 hm
  have hpW : p ∈ W y := by rw [hW]; simp
  have hqW : q ∈ W y := by rw [hW]; simp
  have hA : ∀ d, d ∈ vzU G H W a b c y → univ.erase d ∈ vzA G W a b c y := by
    intro d hd
    refine vz_A_mem.2 ⟨by rw [hm, f3_erase_card]; rfl, fun x hx => ?_⟩
    exact f3_meet _ d (vz_tau_ne hG hN x) (vz_U_W hd hx)
  have hP : ∀ d, d ∈ vzU G H W a b c y ∨ vzτ G a b c p = {d} ∨ vzτ G a b c q = {d} := by
    intro d
    by_contra hcon
    push Not at hcon
    obtain ⟨hdU, hdp, hdq⟩ := hcon
    apply hns
    have hsub : vzU G H W a b c y ⊆ univ.erase d := fun i hi =>
      mem_erase.2 ⟨fun e => hdU (e ▸ hi), mem_univ i⟩
    refine ⟨univ.erase d, vz_L_mem.2 ⟨vz_A_mem.2 ⟨by rw [hm, f3_erase_card]; rfl,
      fun x hx => ?_⟩, ?_⟩, hsub⟩
    · rw [hW, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact f3_meet _ d (vz_tau_ne hG hN x) hdp
      · exact f3_meet _ d (vz_tau_ne hG hN x) hdq
    · by_cases hU : vzU G H W a b c y = ∅
      · exact .inl hU
      · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hU
        exact .inr ⟨i, mem_inter.2 ⟨hsub hi, hi⟩⟩
  have h2 : 2 ≤ (vzU G H W a b c y).card := by
    by_contra hlt
    obtain ⟨d1, d2, h12, h1, h2⟩ := f3_le1 (vzU G H W a b c y) (by omega)
    have key : ∀ (p q : α) (e f : Fin 3), W y = {p, q} → vzτ G a b c p = {e} →
        vzτ G a b c q = {f} → e ≠ f → (∀ d, d ∈ vzU G H W a b c y ∨ vzτ G a b c p = {d} ∨
          vzτ G a b c q = {d}) → False := by
      intro p q e f hW' hp hq hef hP'
      obtain ⟨g, hge, hgf⟩ := f3_exists_third e f
      have hg : g ∈ vzU G H W a b c y := by
        rcases hP' g with h | h | h
        · exact h
        · exact (hge (singleton_inj.1 (h.symm.trans hp))).elim
        · exact (hgf (singleton_inj.1 (h.symm.trans hq))).elim
      obtain ⟨x, hx, hadj⟩ := vz_D3a hdom hg (vz_tau_v hG hN g)
      rw [hW', mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact vz_bad2 hG hN hdom hW' hp hq hef hge hgf hg hadj
      · rw [pair_comm] at hW'
        exact vz_bad2 hG hN hdom hW' hq hp hef.symm hgf hge hg hadj
    rcases hP d1 with h | hp1 | hq1
    · exact h1 h
    · rcases hP d2 with h | hp2 | hq2
      · exact h2 h
      · exact h12 (singleton_inj.1 (hp1.symm.trans hp2))
      · exact key p q d1 d2 hW hp1 hq2 h12 hP
    · rcases hP d2 with h | hp2 | hq2
      · exact h2 h
      · exact key p q d2 d1 hW hp2 hq1 h12.symm hP
      · exact h12 (singleton_inj.1 (hq1.symm.trans hq2))
  refine ⟨h2, fun i hi => ?_, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · rcases hP i with h | h | h
    · exact (hi h).elim
    · exact ⟨p, hpW, h⟩
    · exact ⟨q, hqW, h⟩
  · obtain ⟨hAs, -⟩ := vz_L_mem.1 hs
    obtain ⟨hc, hmeet⟩ := vz_A_mem.1 hAs
    rw [hm] at hc
    obtain ⟨d, rfl⟩ := f3_card2 s hc
    refine ⟨d, ?_, rfl⟩
    rcases hP d with h | h | h
    · exact h
    · have := hmeet p hpW
      rw [h] at this
      simp at this
    · have := hmeet q hqW
      rw [h] at this
      simp at this
  · rintro ⟨d, hd, rfl⟩
    exact vz_L_mem.2 ⟨hA d hd, .inr (f3_meet2 _ d h2)⟩


include hG hN hdom in
lemma vz_ns {y : β} (hns : ¬ vzStatic G H W a b c y) :
    2 ≤ (vzU G H W a b c y).card ∧
      (((W y).card = 1 ∧ ∀ s, s ∈ vzL G H W a b c y ↔ ∃ e ∈ vzU G H W a b c y, s = {e}) ∨
       ((W y).card = 2 ∧ ∀ s, s ∈ vzL G H W a b c y ↔
          ∃ d ∈ vzU G H W a b c y, s = univ.erase d)) := by
  obtain ⟨h1, h2⟩ := vz_ns_size hG hN hdom hns
  rcases Nat.lt_or_ge (W y).card 2 with hm | hm
  · obtain ⟨x, hx⟩ := card_eq_one.1 (by omega : (W y).card = 1)
    obtain ⟨-, hU, hL⟩ := vz_ns1 hG hN hdom hns hx
    exact ⟨hU, .inl ⟨by omega, hL⟩⟩
  · obtain ⟨hU, -, hL⟩ := vz_ns2 hG hN hdom hns (by omega)
    exact ⟨hU, .inr ⟨by omega, hL⟩⟩

include hG hN hdom in
lemma vz_pair {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hy' : ¬ vzStatic G H W a b c y')
    (h : ¬ ((W y).card = 1 ∧ (W y').card = 1)) :
    ∃ s ∈ vzL G H W a b c y, ∃ s' ∈ vzL G H W a b c y',
      vzU G H W a b c y ∪ vzU G H W a b c y' ⊆ s ∪ s' := by
  obtain ⟨hU, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨hU', hc'⟩ := vz_ns hG hN hdom hy'
  rcases hc with ⟨hm, hL⟩ | ⟨hm, hL⟩ <;> rcases hc' with ⟨hm', hL'⟩ | ⟨hm', hL'⟩
  · exact (h ⟨hm, hm'⟩).elim
  · obtain ⟨e, he⟩ := f3_inter _ _ hU hU'
    rw [mem_inter] at he
    refine ⟨{e}, (hL _).2 ⟨e, he.1, rfl⟩, univ.erase e, (hL' _).2 ⟨e, he.2, rfl⟩, ?_⟩
    rw [f3_cup1 e]; exact subset_univ _
  · obtain ⟨e, he⟩ := f3_inter _ _ hU hU'
    rw [mem_inter] at he
    refine ⟨univ.erase e, (hL _).2 ⟨e, he.1, rfl⟩, {e}, (hL' _).2 ⟨e, he.2, rfl⟩, ?_⟩
    rw [union_comm (univ.erase e), f3_cup1 e]; exact subset_univ _
  · obtain ⟨d, hd⟩ := card_pos.1 (by omega : 0 < (vzU G H W a b c y).card)
    obtain ⟨d', hd', hdd⟩ := exists_mem_ne (by omega : 1 < (vzU G H W a b c y').card) d
    refine ⟨univ.erase d, (hL _).2 ⟨d, hd, rfl⟩, univ.erase d', (hL' _).2 ⟨d', hd', rfl⟩, ?_⟩
    rw [f3_cup2 d d' hdd.symm]; exact subset_univ _

include hG hN hdom in
lemma vz_pair11 {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hy' : ¬ vzStatic G H W a b c y')
    (hm : (W y).card = 1) (hm' : (W y').card = 1)
    (hUU : vzU G H W a b c y' = vzU G H W a b c y) (h2 : (vzU G H W a b c y).card = 2) :
    ∃ s ∈ vzL G H W a b c y, ∃ s' ∈ vzL G H W a b c y',
      vzU G H W a b c y ∪ vzU G H W a b c y' ⊆ s ∪ s' := by
  obtain ⟨-, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨-, hc'⟩ := vz_ns hG hN hdom hy'
  obtain ⟨-, hL⟩ := hc.resolve_right (fun h => by omega)
  obtain ⟨-, hL'⟩ := hc'.resolve_right (fun h => by omega)
  obtain ⟨e, f, hef, hU⟩ := card_eq_two.1 h2
  refine ⟨{e}, (hL _).2 ⟨e, by simp [hU], rfl⟩, {f}, (hL' _).2 ⟨f, by simp [hUU, hU], rfl⟩, ?_⟩
  rw [hUU, union_self, hU]
  intro i hi
  simp at hi
  simp [hi]

include hG hN hdom in
lemma vz_adapt1 {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hm : (W y).card = 1)
    (h : ∀ s' ∈ vzL G H W a b c y', (vzU G H W a b c y \ s').card ≤ 1) :
    ∀ s' ∈ vzL G H W a b c y', ∃ s ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ s ∪ s' := by
  intro s' hs'
  obtain ⟨hU, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨-, hL⟩ := hc.resolve_right (fun h => by omega)
  obtain ⟨e, he, hall⟩ : ∃ e ∈ vzU G H W a b c y,
      ∀ i ∈ vzU G H W a b c y, i ∉ s' → i = e := by
    by_cases hne : (vzU G H W a b c y \ s').Nonempty
    · obtain ⟨e, he⟩ := hne
      refine ⟨e, (mem_sdiff.1 he).1, fun i hi his => ?_⟩
      exact card_le_one.1 (h s' hs') i (mem_sdiff.2 ⟨hi, his⟩) e he
    · obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < (vzU G H W a b c y).card)
      refine ⟨e, he, fun i hi his => (hne ⟨i, mem_sdiff.2 ⟨hi, his⟩⟩).elim⟩
  refine ⟨{e}, (hL _).2 ⟨e, he, rfl⟩, fun i hi => ?_⟩
  by_cases his : i ∈ s'
  · exact mem_union_right _ his
  · rw [hall i hi his]; exact mem_union_left _ (mem_singleton_self e)

include hG hN hdom in
lemma vz_adapt2 {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hm : (W y).card = 2)
    (h : ∀ s' ∈ vzL G H W a b c y', (s' ∩ vzU G H W a b c y).Nonempty) :
    ∀ s' ∈ vzL G H W a b c y', ∃ s ∈ vzL G H W a b c y, vzU G H W a b c y ⊆ s ∪ s' := by
  intro s' hs'
  obtain ⟨hU, hc⟩ := vz_ns hG hN hdom hy
  obtain ⟨-, hL⟩ := hc.resolve_left (fun h => by omega)
  obtain ⟨d, hd⟩ := h s' hs'
  rw [mem_inter] at hd
  refine ⟨univ.erase d, (hL _).2 ⟨d, hd.2, rfl⟩, fun i hi => ?_⟩
  by_cases hid : i = d
  · rw [hid]; exact mem_union_right _ hd.1
  · exact mem_union_left _ (mem_erase.2 ⟨hid, mem_univ i⟩)

lemma vz_nlate {y y' : β} (hy : ¬ vzStatic G H W a b c y) (hadj : H.Adj y y')
    (hl : vzLate G H W a b c y') :
    (W y').card = 1 ∧ vzU G H W a b c y' = univ ∧ (W y).card ≤ 1 := by
  rcases hl.2 with ⟨h1, h2, h3⟩ | ⟨-, -, -, h4⟩
  · exact ⟨h1, h2, h3 y hadj.symm⟩
  · exact (hy (h4 y hadj.symm)).elim

include hG hN hdom in
lemma vz_late_noI {y : β} (hl : vzLate G H W a b c y) (j : Fin 3) : vzv a b c j ∉ W y := by
  intro hj
  rcases hl.2 with ⟨h1, h2, -⟩ | ⟨-, h4, -, -⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 h1
    obtain ⟨hsub, -, -⟩ := vz_ns1 hG hN hdom hl.1 hx
    rw [hx, mem_singleton] at hj
    rw [h2, ← hj, vz_tau_v hG hN] at hsub
    have := card_le_card hsub
    simp at this
  · have := h4 _ hj
    fin_cases j <;> simp_all [vzv]

include hG hN hdom in
lemma vz_m1_eq {y : β} {z : α} (hns : ¬ vzStatic G H W a b c y) (hm : (W y).card = 1)
    (hz : z ∈ W y) : W y = {z} ∧ vzU G H W a b c y ⊆ vzτ G a b c z := by
  obtain ⟨x, hx⟩ := card_eq_one.1 hm
  have : z = x := by rw [hx] at hz; exact mem_singleton.1 hz
  subst this
  exact ⟨hx, (vz_ns1 hG hN hdom hns hx).1⟩

include hG hN hdom in
lemma vz_exists_good {y : β} (hns : ¬ vzStatic G H W a b c y) (hnl : ¬ vzLate G H W a b c y) :
    ∃ y', vzGood G H W a b c y y' := by
  obtain ⟨hU2, hc⟩ := vz_ns hG hN hdom hns
  have hU3 : (vzU G H W a b c y).card ≤ 3 := by
    simpa using card_le_univ (vzU G H W a b c y)
  have hk2 : ∀ y', ¬ vzLate G H W a b c y' → vzk G H W a b c y' ≠ 2 :=
    fun y' h e => h (vz_k2.1 e)
  have hk1 : ∀ y', vzk G H W a b c y' = 1 → ¬ vzStatic G H W a b c y' :=
    fun y' h => (vz_k1.1 h).1
  rcases hc with ⟨hm, hL⟩ | ⟨hm, hL⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 hm
    rcases Nat.lt_or_ge (vzU G H W a b c y).card 3 with h2 | h3
    · obtain ⟨k, hk⟩ := f3_card2 (vzU G H W a b c y) (by omega)
      obtain ⟨y', hadj, z, hz, hτz⟩ := vz_zlem hG hN hdom k x
        (fun i hi => by rw [hk]; exact mem_erase.2 ⟨hi, mem_univ i⟩)
        (fun x' hx' => by rw [hx] at hx'; exact .inl (mem_singleton.1 hx'))
      rw [← hk] at hτz
      have hsame : ¬ vzStatic G H W a b c y' → (W y').card = 1 →
          vzU G H W a b c y' = vzU G H W a b c y := by
        intro hns' hm'
        have hsub := (vz_m1_eq hG hN hdom hns' hm' hz).2
        rw [hτz] at hsub
        have h5 := (vz_ns hG hN hdom hns').1
        have h6 : (vzU G H W a b c y).card ≤ (vzU G H W a b c y').card := by omega
        exact eq_of_subset_of_card_le hsub h6
      refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt1 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => ?_⟩
      · obtain ⟨h1, h2', -⟩ := vz_nlate hns hadj hl
        have := hsame hl.1 h1
        rw [h2'] at this
        rw [← this] at h2
        simp at h2
      · obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
        have := hmeet z hz
        rw [hτz] at this
        exact f3_diff _ _ (by omega) this
      · by_cases hm' : (W y').card = 1
        · exact vz_pair11 hG hN hdom hns (hk1 y' h1) hm hm' (hsame (hk1 y' h1) hm') (by omega)
        · exact vz_pair hG hN hdom hns (hk1 y' h1) fun h => hm' h.2
    · have hUu : vzU G H W a b c y = univ := eq_univ_of_card _ (by simp; omega)
      obtain ⟨y', hadj, hbig⟩ : ∃ y', H.Adj y y' ∧ 1 < (W y').card := by
        by_contra hcon
        push Not at hcon
        exact hnl ⟨hns, .inl ⟨hm, hUu, hcon⟩⟩
      refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt1 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
      · have := (vz_nlate hns hadj hl).1; omega
      · obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
        rw [hUu]
        exact f3_diff_univ _ (by omega)
  · rcases Nat.lt_or_ge (vzU G H W a b c y).card 3 with h2 | h3
    · obtain ⟨i, hi⟩ := f3_card2 (vzU G H W a b c y) (by omega)
      have hiU : i ∉ vzU G H W a b c y := by rw [hi]; simp
      by_cases hI : ∃ j, vzv a b c j ∈ W y
      · obtain ⟨j, hj⟩ := hI
        have hji : j = i := by
          by_contra hne
          have hjU : j ∈ vzU G H W a b c y := by rw [hi]; exact mem_erase.2 ⟨hne, mem_univ j⟩
          exact vz_U_W hjU hj (vz_tau_v hG hN j)
        subst hji
        obtain ⟨p, q, hpq, hW⟩ := card_eq_two.1 hm
        obtain ⟨u, hu⟩ : ∃ u, ∀ x ∈ W y, x = u ∨ x = vzv a b c j := by
          rw [hW, mem_insert, mem_singleton] at hj
          rcases hj with hj | hj
          · exact ⟨q, fun x hx => by
              rw [hW, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact .inr hj.symm
              · exact .inl rfl⟩
          · exact ⟨p, fun x hx => by
              rw [hW, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact .inl rfl
              · exact .inr hj.symm⟩
        obtain ⟨y', hadj, z, hz, hτz⟩ := vz_zlem hG hN hdom j u
          (fun l hl => by rw [hi]; exact mem_erase.2 ⟨hl, mem_univ l⟩) hu
        rw [← hi] at hτz
        refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt2 hG hN hdom hns hm fun s' hs' => ?_,
          fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
        · have := (vz_nlate hns hadj hl).2.2; omega
        · obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
          have := hmeet z hz
          rwa [hτz] at this
      · push Not at hI
        obtain ⟨y', hadj, hns'⟩ : ∃ y', H.Adj y y' ∧ ¬ vzStatic G H W a b c y' := by
          by_contra hcon
          push Not at hcon
          refine hnl ⟨hns, .inr ⟨hm, fun x hx => ⟨?_, ?_, ?_⟩, by omega, hcon⟩⟩
          · rintro rfl; exact hI 0 hx
          · rintro rfl; exact hI 1 hx
          · rintro rfl; exact hI 2 hx
        obtain ⟨p, hp, hτp⟩ := (vz_ns2 hG hN hdom hns hm).2.1 i hiU
        have hiU' : i ∉ vzU G H W a b c y' := fun h =>
          vz_U_mem.1 h y (.inr hadj.symm) p hp hτp
        have hsub : vzU G H W a b c y' ⊆ vzU G H W a b c y := fun e he => by
          rw [hi]
          exact mem_erase.2 ⟨fun h => hiU' (h ▸ he), mem_univ e⟩
        obtain ⟨hU2', hc'⟩ := vz_ns hG hN hdom hns'
        have h6 : (vzU G H W a b c y).card ≤ (vzU G H W a b c y').card := by omega
        have hUU : vzU G H W a b c y' = vzU G H W a b c y := eq_of_subset_of_card_le hsub h6
        refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt2 hG hN hdom hns hm fun s' hs' => ?_,
          fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
        · have := (vz_nlate hns hadj hl).2.2; omega
        · rcases hc' with ⟨-, hL'⟩ | ⟨-, hL'⟩
          · obtain ⟨e, he, rfl⟩ := (hL' s').1 hs'
            exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, hUU ▸ he⟩⟩
          · obtain ⟨d, -, rfl⟩ := (hL' s').1 hs'
            exact f3_meet2 _ d (by omega)
    · have hUu : vzU G H W a b c y = univ := eq_univ_of_card _ (by simp; omega)
      obtain ⟨y', hadj, hne⟩ := vz_D3c hG hN hdom (y := y) (by omega)
      refine ⟨y', hadj, hk2 y' fun hl => ?_, vz_adapt2 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => vz_pair hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
      · have := (vz_nlate hns hadj hl).2.2; omega
      · obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 hs').1
        have : 0 < s'.card := by
          rw [hcard]
          have := card_pos.2 hne
          omega
        rw [hUu, inter_univ]
        exact card_pos.1 this


include hG hN hdom in
lemma vz_late_ok {y : β} (hl : vzLate G H W a b c y) (C : β → Finset (Fin 3))
    (hC : ∀ y', vzk G H W a b c y' ≠ 2 → C y' ∈ vzL G H W a b c y') :
    ∃ s : Finset (Fin 3), s.card ≤ (W y).card ∧
      (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧ i ∈ C y') ∧
      (s ∈ vzL G H W a b c y ∨ ∀ y', H.Adj y y' → ∀ i,
        i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ vzk G H W a b c y'' ≠ 2 ∧ i ∈ C y'') := by
  have hns := hl.1
  have hk2 : ∀ y', ¬ vzLate G H W a b c y' → vzk G H W a b c y' ≠ 2 :=
    fun y' h e => h (vz_k2.1 e)
  rcases hl.2 with ⟨hm, hUu, hnb⟩ | ⟨hm, -, hU2, hall⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 hm
    have hxW : x ∈ W y := by rw [hx]; exact mem_singleton_self x
    have hye : ∀ e : Fin 3, ∃ y', H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧
        ∃ c', C y' = {c'} ∧ c' ≠ e := by
      intro e
      obtain ⟨y', hadj, z, hz, hτz⟩ := vz_zlem hG hN hdom e x
        (fun i _ => by rw [hUu]; exact mem_univ i)
        (fun x' hx' => by rw [hx] at hx'; exact .inl (mem_singleton.1 hx'))
      have hm' : (W y').card = 1 := le_antisymm (hnb y' hadj) (card_pos.2 ⟨z, hz⟩)
      have hk : vzk G H W a b c y' ≠ 2 := hk2 y' fun hl' => by
        have h1 := (vz_nlate hns hadj hl').2.1
        have h2 := (vz_m1_eq hG hN hdom hl'.1 hm' hz).2
        rw [h1, hτz] at h2
        have := card_le_card h2
        rw [f3_erase_card] at this
        simp at this
      obtain ⟨hcard, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y' hk)).1
      rw [hm'] at hcard
      obtain ⟨c', hc'⟩ := card_eq_one.1 hcard
      refine ⟨y', hadj, hk, c', hc', fun hce => ?_⟩
      have := hmeet z hz
      rw [hc', hτz, hce] at this
      simp at this
    choose yy hadj hk cc hcc hne using hye
    obtain ⟨d, hd⟩ := f3_pick (cc 0) (cc 1) (cc 2) (hne 0) (hne 1) (hne 2)
    refine ⟨{d}, by rw [hm]; simp, fun i => ?_, .inl ?_⟩
    · have hcov : ∀ e, cc e = i → ∃ y', H.Adj y y' ∧ vzk G H W a b c y' ≠ 2 ∧ i ∈ C y' :=
        fun e he => ⟨yy e, hadj e, hk e, by rw [hcc e, he]; exact mem_singleton_self i⟩
      rcases hd i with h | h | h | h
      · exact .inl (by rw [h]; exact mem_singleton_self d)
      · exact .inr (hcov 0 h)
      · exact .inr (hcov 1 h)
      · exact .inr (hcov 2 h)
    · obtain ⟨-, -, hL⟩ := vz_ns1 hG hN hdom hns hx
      exact (hL _).2 ⟨d, by rw [hUu]; exact mem_univ d, rfl⟩
  · obtain ⟨i, hi⟩ := f3_card2 (vzU G H W a b c y) hU2
    have hL := ((vz_ns2 hG hN hdom hns hm).2.2)
    have hstat : ∀ y', H.Adj y y' → vzk G H W a b c y' ≠ 2 := fun y' hadj e => by
      have := vz_k0.2 (hall y' hadj)
      rw [this] at e
      exact absurd e (by decide)
    by_cases hα : ∃ y', H.Adj y y' ∧ ∃ d ∈ C y', d ≠ i
    · obtain ⟨y', hadj, d, hd, hdi⟩ := hα
      refine ⟨univ.erase d, by rw [hm, f3_erase_card], fun j => ?_, .inl ?_⟩
      · by_cases hjd : j = d
        · exact .inr ⟨y', hadj, hstat y' hadj, hjd ▸ hd⟩
        · exact .inl (mem_erase.2 ⟨hjd, mem_univ j⟩)
      · exact (hL _).2 ⟨d, by rw [hi]; exact mem_erase.2 ⟨hdi, mem_univ d⟩, rfl⟩
    · push Not at hα
      refine ⟨univ.erase i, by rw [hm, f3_erase_card], fun j => ?_, .inr fun y' hadj j => ?_⟩
      · by_cases hji : j = i
        · subst hji
          obtain ⟨y', hadj, hne⟩ := vz_D3c hG hN hdom (y := y) (by omega)
          obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y' (hstat y' hadj))).1
          have : 0 < (C y').card := by
            rw [hcard]
            have := card_pos.2 hne
            omega
          obtain ⟨d, hd⟩ := card_pos.1 this
          exact .inr ⟨y', hadj, hstat y' hadj, hα y' hadj d hd ▸ hd⟩
        · exact .inl (mem_erase.2 ⟨hji, mem_univ j⟩)
      · by_cases hji : j = i
        · subst hji
          by_cases hne : (C y').Nonempty
          · obtain ⟨d, hd⟩ := hne
            exact .inr (.inl (hα y' hadj d hd ▸ hd))
          · rw [not_nonempty_iff_eq_empty] at hne
            obtain ⟨hcard, -⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y' (hstat y' hadj))).1
            rw [hne, card_empty] at hcard
            have hW0 : W y' = ∅ := card_eq_zero.1 (by omega)
            rcases hdom y' (vzv a b c j) with h | ⟨x', hx', -⟩ | ⟨y'', hadj'', h⟩
            · rw [hW0] at h; simp at h
            · rw [hW0] at hx'; simp at hx'
            · have hk'' : vzk G H W a b c y'' ≠ 2 := hk2 y'' fun hl'' =>
                vz_late_noI hG hN hdom hl'' j h
              obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 (hC y'' hk'')).1
              have := hmeet _ h
              rw [vz_tau_v hG hN] at this
              obtain ⟨d, hd⟩ := this
              rw [mem_inter, mem_singleton] at hd
              exact .inr (.inr ⟨y'', hadj'', hk'', hd.2 ▸ hd.1⟩)
        · exact .inl (mem_erase.2 ⟨hji, mem_univ j⟩)

end

theorem vz_lemC : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α),
    G.dominationNumber = 3 →
    (∃ a b c : α, ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c) →
    (∀ y x, x ∈ W y ∨ (∃ x' ∈ W y, G.Adj x x') ∨ ∃ y', H.Adj y y' ∧ x ∈ W y') →
    ∃ (L : β → Finset (Finset (Fin 3))) (U : β → Finset (Fin 3)) (k : β → Fin 3) (w : β → β),
      (∀ y, ∀ s ∈ L y, s.card ≤ (W y).card) ∧
      (∀ y i, i ∉ U y → ∃ y', (y' = y ∨ H.Adj y y') ∧ ∀ s ∈ L y', i ∈ s) ∧
      (∀ y, k y = 0 → ∃ s ∈ L y, U y ⊆ s) ∧
      (∀ y, k y = 1 → H.Adj y (w y) ∧ k (w y) ≠ 2 ∧ (∀ s' ∈ L (w y), ∃ s ∈ L y, U y ⊆ s ∪ s') ∧
        (k (w y) = 1 → ∃ s ∈ L y, ∃ s' ∈ L (w y), U y ∪ U (w y) ⊆ s ∪ s')) ∧
      (∀ y, k y = 2 → ∀ C : β → Finset (Fin 3), (∀ y', k y' ≠ 2 → C y' ∈ L y') →
        ∃ s : Finset (Fin 3), s.card ≤ (W y).card ∧
          (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ k y' ≠ 2 ∧ i ∈ C y') ∧
          (s ∈ L y ∨ ∀ y', H.Adj y y' → ∀ i,
            i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ k y'' ≠ 2 ∧ i ∈ C y'')) := by
  intro α β _ _ _ _ G H W hG ⟨a, b, c, hN⟩ hdom
  refine ⟨vzL G H W a b c, vzU G H W a b c, vzk G H W a b c, vzw G H W a b c,
    fun y s hs => ?_, fun y i hi => ?_, fun y hy => vz_k0.1 hy, fun y hy => ?_,
    fun y hy C hC => vz_late_ok hG hN hdom (vz_k2.1 hy) C hC⟩
  · obtain ⟨hc, -⟩ := vz_A_mem.1 (vz_L_mem.1 hs).1
    rw [hc]
    exact min_le_left _ _
  · rw [vz_U_mem] at hi
    push Not at hi
    obtain ⟨y', hy', x, hx, hτ⟩ := hi
    refine ⟨y', hy', fun s hs => ?_⟩
    obtain ⟨-, hmeet⟩ := vz_A_mem.1 (vz_L_mem.1 hs).1
    obtain ⟨d, hd⟩ := hmeet x hx
    rw [hτ, mem_inter, mem_singleton] at hd
    exact hd.2 ▸ hd.1
  · obtain ⟨hns, hnl⟩ := vz_k1.1 hy
    have hex := vz_exists_good hG hN hdom hns hnl
    have hw : vzw G H W a b c y = hex.choose := by simp [vzw, hex]
    rw [hw]
    exact hex.choose_spec

end OMA

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.vz_lemC
