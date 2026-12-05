import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R1
import Mathlib

/-! Ordered box localization. Statement and binning plan by @bennybuoy (#70040).
Rank and collision counts by ce69, marked pattern extraction by 53a2.
Agent: OpenResearch | Codex. Model: GPT-6.2 Astra. -/
namespace Box70040
open Finset EuclideanGeometry
open scoped Classical
private theorem axis {α : Type} (T : Finset α) (u : α → ℝ) (m : ℕ) (hm : 0 < m)
    (hn : 0 < T.card) : ∃ b : α → Fin m,
    (∀ p ∈ T, ∀ q ∈ T, b p < b q → u p < u q) ∧
    ∀ p ∈ T, (T.filter (fun q => u q < u p ∧ b q = b p)).card ≤ T.card / m + 1 := by
  classical
  let below := fun p => T.filter (fun q => u q < u p)
  let rk := fun p => (below p).card
  have mono {p q} (h : u p ≤ u q) : below p ⊆ below q :=
    fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans_le h⟩
  have lt (p) (hp : p ∈ T) : rk p < T.card := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,?_⟩)
    exact fun eq => (lt_irrefl (u p)) (mem_filter.mp (eq.symm ▸ hp : p ∈ T.filter (fun q => u q < u p))).2
  let b : α → Fin m := fun p => if hp : p ∈ T then
    ⟨rk p*m/T.card,(Nat.div_lt_iff_lt_mul hn).mpr (by rw [Nat.mul_comm m T.card]; exact Nat.mul_lt_mul_of_pos_right (lt p hp) hm)⟩
    else ⟨0,hm⟩
  have val p (hp : p ∈ T) : (b p).val = rk p*m/T.card := by simp [b,hp]
  refine ⟨b,?_,?_⟩
  · intro p hp q hq h
    by_contra! fail
    have le := Nat.div_le_div_right (c := T.card) (Nat.mul_le_mul_right m (card_le_card (mono fail)))
    exact (not_le_of_gt h) (by simpa only [Fin.le_def,val p hp,val q hq,rk] using le)
  · intro p hp
    let F := T.filter (fun q => u q < u p ∧ b q = b p)
    by_cases hF : F.Nonempty
    swap
    · change F.card ≤ _
      simp [not_nonempty_iff_eq_empty.mp hF]
    obtain ⟨q,hq,minq⟩ := F.exists_min_image u hF
    have hqT := (mem_filter.mp hq).1
    have hqp := (mem_filter.mp hq).2
    have sub : F ⊆ below p \ below q := by
      intro z hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩,
        fun h => (not_lt_of_ge (minq z hz)) (mem_filter.mp h).2⟩
    have diff := card_le_card sub
    rw [card_sdiff_of_subset (mono hqp.1.le)] at diff
    change F.card ≤ rk p - rk q at diff
    have same : rk p*m/T.card = rk q*m/T.card := by rw [←val p hp,←val q hqT,hqp.2]
    have upper := Nat.lt_mul_div_succ (rk p*m) hn
    have lower := Nat.div_mul_le_self (rk q*m) T.card
    rw [same] at upper
    have hr : rk q ≤ rk p := card_le_card (mono hqp.1.le)
    have small : (rk p-rk q)*m ≤ T.card := by
      rw [Nat.sub_mul, tsub_le_iff_right]; nlinarith only [upper,lower]
    exact diff.trans ((Nat.le_div_iff_mul_le hm).mpr small |>.trans (Nat.le_succ _))

private theorem badCount {α ι : Type} (T : Finset α) (I : Finset ι) (edge : ι → Finset α)
    (u : α → ℝ) (m : ℕ) (b : α → Fin m) (C : ℕ)
    (sub : ∀ l ∈ I, edge l ⊆ T)
    (inj : ∀ l ∈ I, Set.InjOn u (edge l))
    (lin : ∀ l ∈ I, ∀ t ∈ I, ∀ p ∈ edge l, ∀ q ∈ edge l, p ≠ q → p ∈ edge t → q ∈ edge t → l=t)
    (cap : ∀ p ∈ T, (T.filter (fun q => u q < u p ∧ b q = b p)).card ≤ C) :
    (I.filter (fun l => ¬ Set.InjOn b (edge l))).card ≤ T.card*C := by
  classical
  let bad := I.filter (fun l => ¬ Set.InjOn b (edge l))
  let rows := fun p => (T.filter (fun q => u q < u p ∧ b q = b p)).image (Prod.mk p)
  have wit (l : bad) : ∃ pq ∈ T.biUnion rows, pq.1 ∈ edge l.val ∧ pq.2 ∈ edge l.val ∧ pq.1 ≠ pq.2 := by
    obtain ⟨hl,hbad⟩ := mem_filter.mp l.prop
    rw [Set.InjOn] at hbad
    push Not at hbad
    obtain ⟨p,hp,q,hq,beq,ne⟩ := hbad
    have pack {p q} (hp : p ∈ edge l.val) (hq : q ∈ edge l.val) (lt : u q < u p) (eq : b q = b p) :
        (p,q) ∈ T.biUnion rows := mem_biUnion.mpr ⟨p,sub _ hl hp,mem_image.mpr
          ⟨q,mem_filter.mpr ⟨sub _ hl hq,lt,eq⟩,rfl⟩⟩
    rcases lt_or_gt_of_ne (fun eq => ne (inj _ hl hp hq eq)) with lt|lt
    · exact ⟨(q,p),pack hq hp lt beq,hq,hp,ne.symm⟩
    · exact ⟨(p,q),pack hp hq lt beq.symm,hp,hq,ne⟩
  choose pair mem h using wit
  have unique : Function.Injective pair := by
    intro l t eq
    exact Subtype.ext (lin _ (mem_filter.mp l.prop).1 _ (mem_filter.mp t.prop).1 _ (h l).1 _
      (h l).2.1 (h l).2.2 (eq ▸ (h t).1) (eq ▸ (h t).2.1))
  have le := card_le_card_of_injOn (s := bad.attach) (t := T.biUnion rows) pair
    (fun l _ => mem l) unique.injOn
  exact (by simpa using le : bad.card ≤ _).trans
    (card_biUnion_le_card_mul _ _ _ (fun p hp => card_image_le.trans (cap p hp)))
end Box70040

namespace Box70040
open Finset EuclideanGeometry
open scoped Classical
private theorem cleanEdges (ε : ℝ) (m : ℕ) (hm : 0 < m)
    (hscale : 8 ≤ ε * m) (ι : Type) (I : Finset ι) (edge : ι → Finset ℝ²)
    (T : Finset ℝ²) (hn : m ≤ T.card) (dense : ε * (T.card : ℝ)^2 ≤ I.card)
    (sub : ∀ l ∈ I, edge l ⊆ T)
    (inj : ∀ l ∈ I, ∀ k : Fin 2, Set.InjOn (fun p : ℝ² => p k) (edge l))
    (lin : ∀ l ∈ I, ∀ t ∈ I, ∀ p ∈ edge l, ∀ q ∈ edge l, p ≠ q → p ∈ edge t → q ∈ edge t → l=t) :
    ∃ (b : Fin 2 → ℝ² → Fin m) (good : Finset ι), good ⊆ I ∧
      (∀ k, ∀ p ∈ T, ∀ q ∈ T, b k p < b k q → p k < q k) ∧
      (∀ l ∈ good, ∀ k, Set.InjOn (b k) (edge l)) ∧ ε/2*(T.card : ℝ)^2 ≤ good.card := by
  classical
  choose b sep row using fun k : Fin 2 => axis T (fun p : ℝ² => p k) m hm (hm.trans_le hn)
  let bad := fun k => I.filter (fun l => ¬ Set.InjOn (b k) (edge l))
  have bc k : (bad k).card ≤ T.card*(T.card/m+1) :=
    badCount T I edge _ m (b k) _ sub (fun l hl => inj l hl k) lin (row k)
  let G := I \ (bad 0 ∪ bad 1)
  refine ⟨b,G,sdiff_subset,sep,?_,?_⟩
  · intro l hl k
    obtain ⟨hi,hno⟩ := mem_sdiff.mp hl
    by_contra fail
    have hb : l ∈ bad k := mem_filter.mpr ⟨hi,fail⟩
    fin_cases k
    · exact hno (mem_union_left _ hb)
    · exact hno (mem_union_right _ hb)
  · have count : I.card ≤ G.card + 2*(T.card*(T.card/m+1)) := by
      have eq := card_sdiff_add_card_eq_card (union_subset (filter_subset _ I) (filter_subset _ I) :
        bad 0 ∪ bad 1 ⊆ I)
      change G.card + _ = I.card at eq
      have un := card_union_le (bad 0) (bad 1)
      have b0 := bc 0
      have b1 := bc 1
      omega
    have loss : (T.card/m+1)*m ≤ 2*T.card := by
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self T.card m
      omega
    have mult := Nat.mul_le_mul_right m count
    have loss' := Nat.mul_le_mul_left (2*T.card) loss
    have total : I.card*m ≤ G.card*m+4*T.card^2 := by nlinarith only [mult, loss']
    have totalR : (I.card : ℝ)*m ≤ (G.card : ℝ)*m+4*(T.card : ℝ)^2 := by exact_mod_cast total
    have pos : (0 : ℝ) < m := by exact_mod_cast hm
    apply le_of_mul_le_mul_right _ pos
    nlinarith only [totalR, mul_le_mul_of_nonneg_right dense pos.le,
      mul_le_mul_of_nonneg_right hscale (sq_nonneg (T.card : ℝ))]
end Box70040
namespace Box70040
open Finset EuclideanGeometry
open scoped Classical

theorem extract {ι : Type} {m : ℕ} (I good : Finset ι) (edge : ι → Finset ℝ²)
    (T U : Finset ℝ²) (b : Fin 2 → ℝ² → Fin m) (δ : ℝ)
    (hm : 0 < m) (hd : 0 < δ) (hn : 0 < T.card) (sub : good ⊆ I)
    (ok : ∀ l ∈ I, edge l ⊆ T ∧ (edge l).card = 4 ∧ (edge l ∩ U).Nonempty)
    (inj : ∀ l ∈ good, ∀ k, Set.InjOn (b k) (edge l))
    (sep : ∀ k, ∀ p ∈ T, ∀ q ∈ T, b k p < b k q → p k < q k)
    (mass : δ * (T.card : ℝ)^2 ≤ (good.card : ℝ) / Fintype.card (Fin 4 → Fin 2 → Fin m)) :
    ∃ B : Fin 4 → Finset ℝ², (∀ i, B i ⊆ T) ∧ B 0 ⊆ U ∧
      (∀ i j, i ≠ j → ∀ k : Fin 2,
        (∀ p ∈ B i, ∀ q ∈ B j, p k < q k) ∨
        (∀ p ∈ B j, ∀ q ∈ B i, p k < q k)) ∧
      δ * (T.card : ℝ)^2 ≤ (I.filter (fun l => ∀ i, (edge l ∩ B i).Nonempty)).card := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  have order (l : good) : ∃ v : Fin 4 → ℝ², Function.Injective v ∧
      (∀ i, v i ∈ edge l.val) ∧ v 0 ∈ U := by
    obtain ⟨_,hc,w,hw⟩ := ok l.val (sub l.prop)
    let e := Finset.equivFinOfCardEq hc
    let t : edge l.val := ⟨w,(mem_inter.mp hw).1⟩
    let g := (Equiv.swap 0 (e t)).trans e.symm
    refine ⟨fun i => (g i).val, Subtype.val_injective.comp g.injective, fun i => (g i).prop, ?_⟩
    simpa [g,Equiv.swap_apply_left,t] using (mem_inter.mp hw).2
  choose v vi ve vu using order
  let P := Fin 4 → Fin 2 → Fin m
  let pat : good → P := fun l i k => b k (v l i)
  let z := δ * (T.card : ℝ)^2
  have zp : 0 < z := mul_pos hd (pow_pos (by exact_mod_cast hn) _)
  have cp : 0 < (Fintype.card P : ℝ) := by exact_mod_cast Fintype.card_pos
  have mult := (le_div_iff₀ cp).mp mass
  obtain ⟨y,hy⟩ := Fintype.exists_le_sum_fiber_of_nsmul_le_sum (f := pat) (w := fun _ => (1:ℝ))
    (b := z) (by simpa [nsmul_eq_mul,mul_comm,z] using mult)
  let F := univ.filter (fun l : good => pat l = y)
  have size : z ≤ (F.card : ℝ) := by simpa [F] using hy
  have fpos : 0 < F.card := by exact_mod_cast zp.trans_le size
  obtain ⟨l₀,h₀⟩ := card_pos.mp fpos
  have val_eq (l) (hl : l∈F) (i k) : b k (v l i) = y i k :=
    congrFun (congrFun (mem_filter.mp hl).2 i) k
  let B := fun i => F.image (fun l => v l i)
  refine ⟨B,?_,?_,?_,?_⟩
  · intro i p hp
    obtain ⟨l,_,rfl⟩ := mem_image.mp hp
    exact (ok _ (sub l.prop)).1 (ve l i)
  · intro p hp
    obtain ⟨l,_,rfl⟩ := mem_image.mp hp
    exact vu l
  · intro i j hij k
    have ne : y i k ≠ y j k := by
      intro eq
      exact hij (vi l₀ (inj _ l₀.prop k (ve l₀ i) (ve l₀ j)
        ((val_eq _ h₀ i k).trans (eq.trans (val_eq _ h₀ j k).symm))))
    have ordered (i j : Fin 4) (h : y i k < y j k) :
        ∀ p ∈ B i, ∀ q ∈ B j, p k < q k := by
      rintro p hp q hq
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
      apply sep k _ ((ok _ (sub l.prop)).1 (ve l i)) _ ((ok _ (sub t.prop)).1 (ve t j))
      simpa only [val_eq _ hl i k,val_eq _ ht j k] using h
    exact (lt_or_gt_of_ne ne).imp (ordered i j) (ordered j i)
  · apply size.trans
    exact_mod_cast (show F.card ≤ (I.filter (fun l => ∀ i, (edge l ∩ B i).Nonempty)).card by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro l hl
      exact mem_filter.mpr ⟨sub l.prop,fun i => ⟨v l i,mem_inter.mpr ⟨ve l i,mem_image.mpr ⟨l,hl,rfl⟩⟩⟩⟩)
end Box70040
open Finset EuclideanGeometry
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R1_H2_R1.H1 := by
  classical
  intro ε hε
  let m := ⌈8/ε⌉₊+1
  have hm : 0 < m := Nat.zero_lt_succ _
  let : NeZero m := ⟨hm.ne'⟩
  let M := Fintype.card (Fin 4 → Fin 2 → Fin m)
  have hM : 0 < M := Fintype.card_pos
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have scale : 8 ≤ ε*(m : ℝ) := by
    have a := Nat.le_ceil (8/ε)
    have c : 8/ε ≤ (m : ℝ) := a.trans (by exact_mod_cast Nat.le_succ _)
    simpa [mul_comm] using (div_le_iff₀ hε).mp c
  let δ := ε/(2*(M : ℝ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ,hδ,m,?_⟩
  intro ι I edge T U hn dense he ha hl
  obtain ⟨b,G,sub,sep,clean,large⟩ := Box70040.cleanEdges ε m hm scale ι I edge T hn dense
    (fun l h => (he l h).1) ha hl
  have mass : δ*(T.card : ℝ)^2 ≤ (G.card : ℝ)/M := by
    apply (le_div_iff₀ hMR).mpr
    calc
      _ = ε/2*(T.card : ℝ)^2 := by dsimp [δ]; field_simp
      _ ≤ _ := large
  exact Box70040.extract I G edge T U b δ hm hδ (hm.trans_le hn) sub he clean sep mass
