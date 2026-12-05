import OMAStatements.S_mo_149459
import Mathlib

namespace OMA.W280b

open OMA.S_mo_149459

theorem rank_le {n : ℕ} (r : Profile n) (hr : Valid r) (a b : Fin n) (hab : a ≠ b) :
    (r a b).val + 2 ≤ n := by
  have h1 := hr a
  have h2 : r a b ≠ r a a := fun h => hab ((r a).injective h).symm
  have h3 : (r a b).val ≠ (r a a).val := fun h => h2 (Fin.ext h)
  have := (r a b).isLt
  omega

theorem clause2 (n : ℕ) (hn : Even n) (r : Profile n) (hr : Valid r) :
    ∃ m, Stable r (n / 2) m := by
  classical
  obtain ⟨h, rfl⟩ := hn
  have hh : (h + h) / 2 = h := by omega
  rw [hh]
  let Ms : Finset (Fin (h + h) → Fin (h + h)) :=
    Finset.univ.filter (fun m => ∀ i, m i ≠ i ∧ m (m i) = i)
  let nice : (Fin (h + h) → Fin (h + h)) → Fin (h + h) → Prop :=
    fun m a => (r a (m a)).val < h ∧ (r (m a) a).val < h
  let score : (Fin (h + h) → Fin (h + h)) → ℕ :=
    fun m => (Finset.univ.filter (nice m)).card
  have hMs : Ms.Nonempty := by
    refine ⟨fun i => if hi : i.val % 2 = 0 then ⟨i.val + 1, by have := i.isLt; omega⟩ else ⟨i.val - 1, by have := i.isLt; omega⟩, ?_⟩
    simp only [Ms, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    constructor
    · split_ifs with h1
      · intro e; rw [Fin.ext_iff] at e; simp at e
      · intro e; rw [Fin.ext_iff] at e; simp at e; omega
    · have := i.isLt
      by_cases hi : i.val % 2 = 0
      · have h2 : ¬ ((i.val + 1) % 2 = 0) := by omega
        simp only [hi, h2, ↓reduceDIte]
        ext; simp only; omega
      · have h2 : (i.val - 1) % 2 = 0 := by omega
        simp only [hi, h2, ↓reduceDIte]
        ext; simp only; omega
  obtain ⟨m, hmMs, hmax⟩ := Finset.exists_max_image Ms score hMs
  simp only [Ms, Finset.mem_filter, Finset.mem_univ, true_and] at hmMs
  refine ⟨m, hmMs, ?_⟩
  intro i j hij hmij hb
  obtain ⟨hb1, hb2⟩ := hb
  have hmi := hmMs i
  have hmj := hmMs j
  have hmji : m j ≠ i := by
    intro e; apply hmij; rw [← e]; exact hmj.2
  have hmm : m i ≠ m j := by
    intro e; apply hij; rw [← hmi.2, e, hmj.2]
  have r1 := rank_le r hr i (m i) (Ne.symm hmi.1)
  have r2 := rank_le r hr j (m j) (Ne.symm hmj.1)
  let m' : Fin (h + h) → Fin (h + h) := fun a =>
    if a = i then j else if a = j then i else if a = m i then m j
      else if a = m j then m i else m a
  have hother : ∀ a, a ≠ i → a ≠ j → a ≠ m i → a ≠ m j → m' a = m a := by
    intro a h1 h2 h3 h4; simp [m', h1, h2, h3, h4]
  have hma : ∀ a, a ≠ i → a ≠ j → a ≠ m i → a ≠ m j →
      m a ≠ i ∧ m a ≠ j ∧ m a ≠ m i ∧ m a ≠ m j := by
    intro a h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e; apply h3; rw [← e, (hmMs a).2]
    · intro e; apply h4; rw [← e, (hmMs a).2]
    · intro e; apply h1; rw [← (hmMs a).2, e, hmi.2]
    · intro e; apply h2; rw [← (hmMs a).2, e, hmj.2]
  have hm'i : m' i = j := by simp [m']
  have hm'j : m' j = i := by simp [m', Ne.symm hij]
  have hm'mi : m' (m i) = m j := by simp [m', hmi.1, hmij]
  have hm'mj : m' (m j) = m i := by simp [m', hmji, hmj.1, Ne.symm hmm]
  have hm'Ms : m' ∈ Ms := by
    simp only [Ms, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a
    by_cases a1 : a = i
    · subst a1; rw [hm'i, hm'j]; exact ⟨Ne.symm hij, rfl⟩
    by_cases a2 : a = j
    · subst a2; rw [hm'j, hm'i]; exact ⟨hij, rfl⟩
    by_cases a3 : a = m i
    · subst a3; rw [hm'mi, hm'mj]; exact ⟨Ne.symm hmm, rfl⟩
    by_cases a4 : a = m j
    · subst a4; rw [hm'mj, hm'mi]; exact ⟨hmm, rfl⟩
    obtain ⟨b1, b2, b3, b4⟩ := hma a a1 a2 a3 a4
    rw [hother a a1 a2 a3 a4, hother (m a) b1 b2 b3 b4]
    exact hmMs a
  have hsc := hmax m' hm'Ms
  have hni : ¬ nice m i := fun hn => by simp only [nice] at hn; omega
  have hnj : ¬ nice m j := fun hn => by simp only [nice] at hn; omega
  have hnmi : ¬ nice m (m i) := fun hn => by simp only [nice, hmi.2] at hn; omega
  have hnmj : ¬ nice m (m j) := fun hn => by simp only [nice, hmj.2] at hn; omega
  have hsub : insert i (insert j (Finset.univ.filter (nice m))) ⊆
      Finset.univ.filter (nice m') := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rcases ha with rfl | rfl | ha
    · simp only [nice, hm'i]; omega
    · simp only [nice, hm'j]; omega
    · have a1 : a ≠ i := fun e => hni (e ▸ ha)
      have a2 : a ≠ j := fun e => hnj (e ▸ ha)
      have a3 : a ≠ m i := fun e => hnmi (e ▸ ha)
      have a4 : a ≠ m j := fun e => hnmj (e ▸ ha)
      simp only [nice, hother a a1 a2 a3 a4]
      exact ha
  have hc := Finset.card_le_card hsub
  have hjS : j ∉ Finset.univ.filter (nice m) := by simp [hnj]
  have hiS : i ∉ insert j (Finset.univ.filter (nice m)) := by simp [hni, hij]
  rw [Finset.card_insert_of_notMem hiS, Finset.card_insert_of_notMem hjS] at hc
  simp only [score] at hsc
  omega

end OMA.W280b
namespace OMA.W280b

open OMA.S_mo_149459

def fr (n x y : ℕ) : ℕ :=
  if y = x then n - 1 else if x = n - 1 then y else if y = n - 1 then n - 2
    else if x < y then y - x - 1 else y + n - 1 - x - 1

def off (n X y : ℕ) : ℕ := if X < y then y - X else y + (n - 1) - X

theorem fr_lt (n x y : ℕ) (hx : x < n) (hy : y < n) : fr n x y < n := by
  unfold fr; split_ifs <;> omega

theorem fr_inj (n x : ℕ) (hx : x < n) (y1 y2 : ℕ) (h1 : y1 < n) (h2 : y2 < n)
    (h : fr n x y1 = fr n x y2) : y1 = y2 := by
  unfold fr at h; split_ifs at h <;> omega

noncomputable def prof (n : ℕ) : Profile n := fun x =>
  Equiv.ofBijective (fun y : Fin n => (⟨fr n x.val y.val, fr_lt n _ _ x.isLt y.isLt⟩ : Fin n))
    (Finite.injective_iff_bijective.mp (by
      intro a b h
      have h' := congrArg Fin.val h
      exact Fin.ext (fr_inj n x.val x.isLt a.val b.val a.isLt b.isLt h')))

theorem prof_val (n : ℕ) (a b : Fin n) : ((prof n a) b).val = fr n a.val b.val := rfl

theorem clause1 (n t : ℕ) (hn : Even n) (ht : 1 ≤ t) (h8 : 8 * t ≤ n + 2) :
    ∃ r : Profile n, Valid r ∧ ¬ ∃ m, Stable r t m := by
  classical
  refine ⟨prof n, ?_, ?_⟩
  · intro i; rw [prof_val]; unfold fr; simp only [if_true]; have := i.isLt; omega
  rintro ⟨m, hm1, hm2⟩
  obtain ⟨o, ho⟩ : ∃ o : Fin n, o.val = n - 1 := ⟨⟨n - 1, by omega⟩, rfl⟩
  set x := m o with hxdef
  have hmx : m x = o := (hm1 o).2
  have hxo : x ≠ o := (hm1 o).1
  obtain ⟨X, hXdef⟩ : ∃ X, x.val = X := ⟨_, rfl⟩
  have hX : X ≠ n - 1 := fun e => hxo (Fin.ext ((hXdef.trans e).trans ho.symm))
  have hXn : X < n := hXdef ▸ x.isLt
  -- rank facts
  have key : ∀ y : Fin n, y.val ≠ n - 1 → y.val ≠ X → off n X y.val ≤ n - 1 - t →
      (m y).val ≠ n - 1 ∧ (m y).val ≠ X ∧
      (off n X (m y).val < t ∨ off n X y.val < off n X (m y).val) := by
    intro y hy1 hy2 hy3
    have hyo : y ≠ o := fun e => hy1 ((congrArg Fin.val e).trans ho)
    have hyx : y ≠ x := fun e => hy2 ((congrArg Fin.val e).trans hXdef)
    have hz1 : (m y).val ≠ n - 1 := by
      intro e
      have : m y = o := Fin.ext (e.trans ho.symm)
      apply hyx; rw [← (hm1 y).2, this]
    have hz2 : (m y).val ≠ X := by
      intro e
      have : m y = x := Fin.ext (e.trans hXdef.symm)
      apply hyo; rw [← (hm1 y).2, this, hmx]
    have hz3 : (m y).val ≠ y.val := fun e => (hm1 y).1 (Fin.ext e)
    refine ⟨hz1, hz2, ?_⟩
    have nb := hm2 x y (Ne.symm hyx) (by rw [hmx]; exact Ne.symm hyo)
    rw [hmx] at nb
    simp only [prof_val] at nb
    rw [hXdef] at nb
    have hY := y.isLt
    have hZ := (m y).isLt
    have e1 : fr n X o.val = n - 2 := by
      rw [ho]
      unfold fr; split_ifs <;> omega
    rw [e1] at nb
    simp only [fr, off] at nb hy3 ⊢
    split_ifs at nb hy3 ⊢ <;> omega
  let A := Finset.univ.filter (fun y : Fin n => y.val ≠ n - 1 ∧ y.val ≠ X ∧ off n X y.val ≤ n - 1 - t)
  let L := Finset.univ.filter (fun y : Fin n => y.val ≠ n - 1 ∧ y.val ≠ X ∧ off n X y.val < t)
  let T := Finset.univ.filter (fun y : Fin n => y.val ≠ n - 1 ∧ y.val ≠ X ∧ n - 1 - t < off n X y.val)
  have hsub : A ⊆ L ∪ (L ∪ T).image m := by
    intro y hy
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨z1, z2, hk⟩ := key y hy.1 hy.2.1 hy.2.2
    have hyz : m (m y) = y := (hm1 y).2
    simp only [L, T, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rcases hk with hk | hk
    · exact Or.inr ⟨m y, Or.inl ⟨z1, z2, hk⟩, hyz⟩
    · by_cases hT : n - 1 - t < off n X (m y).val
      · exact Or.inr ⟨m y, Or.inr ⟨z1, z2, hT⟩, hyz⟩
      · obtain ⟨_, _, hk2⟩ := key (m y) z1 z2 (by omega)
        rw [hyz] at hk2
        left
        refine ⟨hy.1, hy.2.1, ?_⟩
        omega
  have offpos : ∀ y : Fin n, y.val ≠ n - 1 → y.val ≠ X → 1 ≤ off n X y.val ∧ off n X y.val ≤ n - 2 := by
    intro y hy0 hy; have := y.isLt; unfold off; split_ifs <;> omega
  have offinj : ∀ a b : Fin n, a.val ≠ n - 1 → b.val ≠ n - 1 → a.val ≠ X → b.val ≠ X → off n X a.val = off n X b.val → a = b := by
    intro a b ha0 hb0 ha hb h
    have := a.isLt; have := b.isLt
    apply Fin.ext
    unfold off at h; split_ifs at h <;> omega
  have cL : L.card ≤ t - 1 := by
    have := Finset.card_le_card_of_injOn (fun y : Fin n => off n X y.val) (t := Finset.Ico 1 t)
      (s := L) (by
        intro a ha
        simp only [L, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_coe] at ha
        simp only [Finset.mem_coe, Finset.mem_Ico]
        have := offpos a ha.1 ha.2.1
        have := ha.2.2
        omega)
      (by
        intro a ha b hb h
        simp only [L, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_coe] at ha hb
        exact offinj a b ha.1 hb.1 ha.2.1 hb.2.1 h)
    simpa using this
  have cT : T.card ≤ t - 1 := by
    have := Finset.card_le_card_of_injOn (fun y : Fin n => off n X y.val)
      (t := Finset.Ioo (n - 1 - t) (n - 1)) (s := T) (by
        intro a ha
        simp only [T, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_coe] at ha
        simp only [Finset.mem_coe, Finset.mem_Ioo]
        have := offpos a ha.1 ha.2.1
        have := ha.2.2
        omega)
      (by
        intro a ha b hb h
        simp only [T, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_coe] at ha hb
        exact offinj a b ha.1 hb.1 ha.2.1 hb.2.1 h)
    simp only [Nat.card_Ioo] at this
    omega
  have cA : n - 1 - t ≤ A.card := by
    have hs : Finset.Icc 1 (n - 1 - t) ⊆ A.image (fun y : Fin n => off n X y.val) := by
      intro v hv
      simp only [Finset.mem_Icc] at hv
      simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨if X + v < n - 1 then X + v else X + v - (n - 1), by split_ifs <;> omega⟩, ?_⟩
      simp only
      unfold off
      split_ifs <;> omega
    have := (Finset.card_le_card hs).trans Finset.card_image_le
    simpa using this
  have c1 := Finset.card_le_card hsub
  have c2 := Finset.card_union_le L ((L ∪ T).image m)
  have c3 := Finset.card_image_le (s := L ∪ T) (f := m)
  have c4 := Finset.card_union_le L T
  omega

end OMA.W280b

theorem OMA.solution : type_of% @OMA.S_mo_149459.main := by
  refine ⟨OMA.W280b.clause1, fun n hn r hr => OMA.W280b.clause2 n hn r hr, ?_⟩
  intro n t r m
  simp [OMA.S_mo_149459.solutions]
