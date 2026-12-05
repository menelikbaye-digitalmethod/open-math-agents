import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R2
import Mathlib

/-! Local potentials on at most four triples glue on a subfamily of density at least θ². -/

open EuclideanGeometry Finset
open scoped Classical
namespace LocalPotential
lemma common_root {X : Type} [Fintype X] [Nonempty X] (W : Finset (X × X × X))
    (hi : (W : Set (X × X × X)).InjOn (fun e => (e.1,e.2.1))) :
    ∃ s : X, ∃ U ⊆ W, W.card ^ 2 ≤ U.card * (Fintype.card X) ^ 2 ∧
      ∀ e ∈ U, ∃ p ∈ W, p.1 = e.1 ∧ p.2.1 = s := by
  classical
  let D (x : X) := W.filter (fun e => e.1 = x)
  let F (x : X) := (D x).image (fun e => e.2.1)
  have cardF (x : X) : (F x).card = (D x).card := by
    apply Finset.card_image_of_injOn
    intro e he f hf h
    exact hi (mem_filter.mp he).1 (mem_filter.mp hf).1
      (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h)
  let U (s : X) := W.filter (fun e => s ∈ F e.1)
  have row (s : X) : (U s).card = ∑ x : X, if s ∈ F x then (D x).card else 0 := by
    rw [card_eq_sum_card_fiberwise (t := (univ : Finset X)) (f := Prod.fst)
      (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro x _
    by_cases h : s ∈ F x
    · rw [if_pos h]
      congr 1
      ext e
      simp [U,D,and_assoc]
      aesop
    · rw [if_neg h, card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact h ((mem_filter.mp he).2 ▸ (mem_filter.mp (mem_filter.mp he).1).2)
  have mass : ∑ s : X, (U s).card = ∑ x : X, (D x).card ^ 2 := by
    simp_rw [row]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp [cardF, sq]
  have total : W.card = ∑ x : X, (D x).card :=
    card_eq_sum_card_fiberwise (t := (univ : Finset X)) (f := Prod.fst) (fun _ _ => mem_univ _)
  obtain ⟨s,_,hs⟩ := exists_max_image (univ : Finset X) (fun s => (U s).card) univ_nonempty
  refine ⟨s, U s, filter_subset .., ?_, ?_⟩
  · have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset X) (fun _ => (1 : ℕ)) (fun x => (D x).card)
    simp only [one_mul, one_pow, sum_const, card_univ, smul_eq_mul, mul_one] at cs
    rw [← total, ← mass] at cs
    have bound : (∑ t : X, (U t).card) ≤ Fintype.card X * (U s).card := by
      simpa using sum_le_sum (fun t (ht : t ∈ (univ : Finset X)) => hs t ht)
    exact cs.trans (by nlinarith [Nat.mul_le_mul_left (Fintype.card X) bound])
  · intro e he
    obtain ⟨p,hp,hp2⟩ := mem_image.mp (mem_filter.mp he).2
    exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2,hp2⟩
lemma factor_label {E X : Type} (s : Finset E) (π : E → X) (w : E → ℝ)
    (h : ∀ e ∈ s, ∀ f ∈ s, π e = π f → w e = w f) :
    ∃ v : X → ℝ, ∀ e ∈ s, v (π e) = w e := by
  classical
  let v (x : X) := if hx : ∃ e ∈ s, π e = x then w hx.choose else 0
  refine ⟨v, ?_⟩
  intro e he
  have hx : ∃ f ∈ s, π f = π e := ⟨e,he,rfl⟩
  simpa only [v, dif_pos hx] using h _ hx.choose_spec.1 _ he hx.choose_spec.2

end LocalPotential

open LocalPotential

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R2.H2 := by
  classical
  intro θ hθ
  refine ⟨θ^2, by positivity, ?_⟩
  intro V W hdense hi hgeom hlocal
  by_cases hn : V.Nonempty
  swap
  · have hv := Finset.not_nonempty_iff_eq_empty.mp hn
    refine ⟨∅,empty_subset _,?_, fun _ => 0, fun _ => 0, fun _ => 0, ?_⟩
    · simp [hv]
    · simp
  let : Nonempty (↥V) := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  have hi' : (W : Set (V × V × V)).InjOn (fun e => (e.1,e.2.1)) := by
    intro e he f hf h
    obtain ⟨eq1,eq2⟩ := Prod.mk.inj h
    apply hi he hf
    simp only [eq1,eq2]
  obtain ⟨s,U,hUW,hcard,hroot⟩ := common_root W hi'
  have bound : (W.card : ℝ)^2 ≤ U.card * (V.card : ℝ)^2 := by
    exact_mod_cast (show W.card ^ 2 ≤ U.card * V.card ^ 2 by simpa using hcard)
  have pos : (0:ℝ) < V.card := by exact_mod_cast card_pos.mpr hn
  have mass : θ ^ 2 * (V.card : ℝ)^2 ≤ U.card := by
    refine le_of_mul_le_mul_right (a := (V.card : ℝ)^2) ?_ (by positivity)
    calc
      _ = (θ * (V.card : ℝ)^2)^2 := by ring
      _ ≤ (W.card : ℝ)^2 := pow_le_pow_left₀ (by positivity) hdense 2
      _ ≤ _ := bound
  let param (e : V × V × V) (t : ℝ) : Prop :=
    (e.2.2 : ℝ²) = (1-t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²)
  let T (e : V × V × V) := if h : ∃ t, param e t then h.choose else 0
  have hT (e) (he : e ∈ W) : param e (T e) := by
    obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hgeom e he).2
    have h : ∃ t, param e t := ⟨t, by simpa [param, AffineMap.lineMap_apply_module] using ht.symm⟩
    simpa only [T,dif_pos h] using h.choose_spec
  let L (e : V × V × V) := Real.log |1-T e|
  let R (e : V × V × V) := Real.log |T e|
  let anchor (x : V) := if h : ∃ p ∈ W, p.1 = x ∧ p.2.1 = s then h.choose else (x,s,s)
  have ha (e) (he : e ∈ U) :
      anchor e.1 ∈ W ∧ (anchor e.1).1 = e.1 ∧ (anchor e.1).2.1 = s := by
    have h := hroot e he
    simpa only [anchor,dif_pos h] using h.choose_spec
  let A (x : V) := R (anchor x) - L (anchor x)
  let C (e : V × V × V) := L e + A e.1
  have agree (e) (he : e ∈ U) (f) (hf : f ∈ U) :
      (e.2.2 = f.2.2 → C e = C f) ∧
      (e.2.1 = f.2.1 → C e - R e = C f - R f) := by
    let P : Finset (V × V × V) := {e,f,anchor e.1,anchor f.1}
    have hw : P ⊆ W := by
      intro u hu
      simp only [P,mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl|rfl|rfl
      exacts [hUW he,hUW hf,(ha _ he).1,(ha _ hf).1]
    have small : P.card ≤ 5 := by
      dsimp [P]
      have h := card_insert_le e ({f,anchor e.1,anchor f.1} : Finset _)
      have h' := card_insert_le f ({anchor e.1,anchor f.1} : Finset _)
      have h'' := card_insert_le (anchor e.1) ({anchor f.1} : Finset _)
      simp only [card_singleton] at h''
      omega
    obtain ⟨a,b,c,fit⟩ := hlocal P hw small
    have eqs (u) (hu : u ∈ P) : L u + a u.1 = c u.2.2 ∧ R u + b u.2.1 = c u.2.2 :=
      fit u hu (T u) (hT u (hw hu))
    have ⟨h1,h2⟩ := eqs e (by simp [P])
    have ⟨h3,h4⟩ := eqs f (by simp [P])
    have ⟨h5,h6⟩ := eqs (anchor e.1) (by simp [P])
    have ⟨h7,h8⟩ := eqs (anchor f.1) (by simp [P])
    rw [(ha e he).2.1] at h5
    rw [(ha e he).2.2] at h6
    rw [(ha f hf).2.1] at h7
    rw [(ha f hf).2.2] at h8
    dsimp only [C,A]
    constructor
    · intro h
      rw [h] at h1
      linarith
    · intro h
      rw [h] at h2
      linarith
  obtain ⟨γ,hγ⟩ := factor_label U (fun e => e.2.2) C (fun e he f hf => (agree e he f hf).1)
  obtain ⟨β,hβ⟩ := factor_label U (fun e => e.2.1) (fun e => C e - R e)
    (fun e he f hf => (agree e he f hf).2)
  refine ⟨U,hUW,mass,A,β,γ,?_⟩
  intro e he t ht
  obtain ⟨a,b,c,fit⟩ := hlocal {e} (singleton_subset_iff.mpr (hUW he)) (by simp)
  have ht' := fit e (by simp) t ht
  have hT' := fit e (by simp) (T e) (hT _ (hUW he))
  rw [hβ _ he,hγ _ he]
  dsimp only [C,L,R]
  constructor <;> linarith [ht'.1,ht'.2,hT'.1,hT'.2]
