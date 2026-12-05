import OMAReductions.R_mse_4941096_R2

-- Step mse-4941096.R2.H1: hypothesis H1 of reduction mse-4941096.R2
-- Credit: @mt211211

/-!
# mse-4941096, R2.H1: no example graph has minimum out-degree 3

Hypothesis `H1` says that a vertex `v` of minimum out-degree, all of whose out-neighbours have
an out-neighbour in `out v`, cannot have out-degree 3. We prove more: in an example graph, no
vertex of minimum out-degree has out-degree 3 (the sink-free hypothesis is not used).
(Resubmission of the unmerged pull request #110451, unchanged apart from this line.)

Assume `d v = 3` is the minimum, so every out-degree is at least 3. Write `front S` for
`S.biUnion out \ S` (so `front (out u) = second out u`).

**Triangle lemma (`gml`).** Let `a → b → c → a` and `E = front {a, b, c}` with `|E| = 3`. Then
`out a = {b} ∪ E`, `out b = {c} ∪ E` and `out c = {a} ∪ E`. Each `out x` is `{x⁺}` plus a subset
of `E` with at least two elements. If one of them contains all of `E`, so do the others
(`full_pred`, `full_succ`), using tightness at `a`, `b` and `c`. If each misses one element,
a short case analysis (`case222`) shows that the three triangle vertices, the three vertices of `E`,
and one more vertex `w` with `out w = {a, b, c}` form a finite set closed under arcs, which
strong connectivity forbids.

**Funnel.** Put `K 0 = out v` and `K (n+1) = front (K n)`. Each `K n` has three elements and is
the out-neighbourhood of a vertex of out-degree 3 (if `K (n-1)` has a sink), or is dominated
by every vertex of a directed triangle (if `K (n-1)` is a triangle, by the triangle lemma). In
both cases `|front (K n)| = 3` follows from tightness. Since `out (K n) ⊆ K n ∪ K (n+1)`,
strong connectivity puts every integer in some `K n`. But each `K n` lies in one
out-neighbourhood, so it has diameter at most `2W`. The sets `K n` either repeat (and cover only
finitely many integers) or drift off to one side and leave the other side uncovered.
-/

namespace MseR2H1

open OMA.S_mse_4941096

/-- The out-frontier of a finite set. -/
def front (out : ℤ → Finset ℤ) (S : Finset ℤ) : Finset ℤ := S.biUnion out \ S

/-- The facts about an example graph of minimum out-degree 3 used below. -/
structure Ctx (out : ℤ → Finset ℤ) : Prop where
  loop : ∀ v, v ∉ out v
  anti : ∀ v w, w ∈ out v → v ∉ out w
  tight : ∀ v, (out v).card = (second out v).card
  deg : ∀ v, 3 ≤ (out v).card
  noclosed : ∀ Z : Finset ℤ, Z.Nonempty → (∀ z ∈ Z, out z ⊆ Z) → False

variable {out : ℤ → Finset ℤ}

lemma mem_second_of {x y z : ℤ} (hy : y ∈ out x) (hz : z ∈ out y) (hzx : z ∉ out x) :
    z ∈ second out x := by
  simp only [second, Finset.mem_sdiff, Finset.mem_biUnion]
  exact ⟨⟨y, hy, hz⟩, hzx⟩

lemma out_or_second {x y z : ℤ} (hy : y ∈ out x) (hz : z ∈ out y) :
    z ∈ out x ∨ z ∈ second out x := by
  by_cases h : z ∈ out x
  · exact Or.inl h
  · exact Or.inr (mem_second_of hy hz h)

lemma not_out_of_second {x z : ℤ} (h : z ∈ second out x) : z ∉ out x := by
  simp only [second, Finset.mem_sdiff] at h; exact h.2

lemma exists_of_second {x z : ℤ} (h : z ∈ second out x) : ∃ y ∈ out x, z ∈ out y := by
  simp only [second, Finset.mem_sdiff, Finset.mem_biUnion] at h; exact h.1

lemma third {S : Finset ℤ} (hS : S.card = 3) {a u : ℤ} (ha : a ∈ S) (hu : u ∈ S)
    (hau : a ≠ u) : ∃ w, w ≠ a ∧ w ≠ u ∧ S = {a, u, w} := by
  have hu' : u ∈ S.erase a := Finset.mem_erase.mpr ⟨hau.symm, hu⟩
  have hc : ((S.erase a).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu', Finset.card_erase_of_mem ha, hS]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
  have hwm : w ∈ (S.erase a).erase u := by rw [hw]; exact Finset.mem_singleton_self w
  simp only [Finset.mem_erase] at hwm
  refine ⟨w, hwm.2.1, hwm.1, ?_⟩
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    by_cases h1 : z = a
    · exact Or.inl h1
    by_cases h2 : z = u
    · exact Or.inr (Or.inl h2)
    have : z ∈ (S.erase a).erase u := by simp [Finset.mem_erase, h1, h2, hz]
    rw [hw] at this
    exact Or.inr (Or.inr (Finset.mem_singleton.mp this))
  · rintro (h | h | h)
    · exact h ▸ ha
    · exact h ▸ hu
    · exact h ▸ hwm.2.2

lemma two_of {S : Finset ℤ} (hS : S.card = 3) {u : ℤ} (hu : u ∈ S) :
    ∃ p q, p ≠ q ∧ p ≠ u ∧ q ≠ u ∧ S = {u, p, q} := by
  have hc : (S.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, hS]
  obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp hc
  have hp : p ∈ S.erase u := by rw [he]; simp
  have hq : q ∈ S.erase u := by rw [he]; simp
  rw [Finset.mem_erase] at hp hq
  refine ⟨p, q, hpq, hp.1, hq.1, ?_⟩
  rw [← Finset.insert_erase hu, he]

lemma mem_front3 {a b c z : ℤ} :
    z ∈ front out {a, b, c} ↔
      (z ∈ out a ∨ z ∈ out b ∨ z ∈ out c) ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  simp only [front, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, not_or]
  constructor
  · rintro ⟨⟨y, hy, hz⟩, hn⟩
    refine ⟨?_, hn⟩
    rcases hy with rfl | rfl | rfl
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr hz)
  · rintro ⟨h, hn⟩
    refine ⟨?_, hn⟩
    rcases h with h | h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · exact ⟨b, Or.inr (Or.inl rfl), h⟩
    · exact ⟨c, Or.inr (Or.inr rfl), h⟩

lemma front_rot (a b c : ℤ) : front out {b, c, a} = front out {a, b, c} := by
  have : ({b, c, a} : Finset ℤ) = {a, b, c} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [this]

lemma sub_of3 {p q r : ℤ} {Z : Finset ℤ} (hp : p ∈ Z) (hq : q ∈ Z) (hr : r ∈ Z) :
    ({p, q, r} : Finset ℤ) ⊆ Z := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h | h <;> subst h <;> assumption

namespace Ctx

variable (C : Ctx out)
include C

lemma self_not_second (x : ℤ) : x ∉ second out x := by
  intro h
  obtain ⟨y, hy, hxy⟩ := exists_of_second h
  exact C.anti x y hy hxy

lemma fill3 {x p q r : ℤ} (h : out x ⊆ {p, q, r}) : out x = {p, q, r} :=
  Finset.eq_of_subset_of_card_le h (le_trans Finset.card_le_three (C.deg x))

lemma card3 {x p q r : ℤ} (h : out x = {p, q, r}) : (out x).card = 3 := by
  have h1 := C.deg x
  have h2 : (out x).card ≤ 3 := h ▸ Finset.card_le_three
  omega

lemma no2 {x p q : ℤ} (h : out x ⊆ {p, q}) : False := by
  have h1 := Finset.card_le_card h
  have h2 : ({p, q} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  have := C.deg x
  omega

lemma second_eq3 {x s1 s2 s3 : ℤ} (hc : (out x).card = 3) (h1 : s1 ∈ second out x)
    (h2 : s2 ∈ second out x) (h3 : s3 ∈ second out x) (d12 : s1 ≠ s2) (d13 : s1 ≠ s3)
    (d23 : s2 ≠ s3) : second out x = {s1, s2, s3} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h <;> subst h <;> assumption
  · rw [← C.tight x, hc, Finset.card_eq_three.mpr ⟨s1, s2, s3, d12, d13, d23, rfl⟩]

/-- A finite set closed under arcs is impossible; the closed-set form used in `case222`. -/
lemma closed7 {a b c e1 e2 e3 w : ℤ} {A B Cc E1 E2 E3 Wc : Finset ℤ}
    (ha : out a = A) (hb : out b = B) (hc : out c = Cc) (h1 : out e1 = E1) (h2 : out e2 = E2)
    (h3 : out e3 = E3) (hw : out w = Wc)
    (hsub : A ∪ B ∪ Cc ∪ E1 ∪ E2 ∪ E3 ∪ Wc ⊆ {a, b, c, e1, e2, e3, w}) : False := by
  apply C.noclosed {a, b, c, e1, e2, e3, w} ⟨a, by simp⟩
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  have hs : ∀ T : Finset ℤ, T ⊆ A ∪ B ∪ Cc ∪ E1 ∪ E2 ∪ E3 ∪ Wc →
      T ⊆ {a, b, c, e1, e2, e3, w} := fun T hT => hT.trans hsub
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ha]; exact hs _ (by intro t ht; simp [ht])
  · rw [hb]; exact hs _ (by intro t ht; simp [ht])
  · rw [hc]; exact hs _ (by intro t ht; simp [ht])
  · rw [h1]; exact hs _ (by intro t ht; simp [ht])
  · rw [h2]; exact hs _ (by intro t ht; simp [ht])
  · rw [h3]; exact hs _ (by intro t ht; simp [ht])
  · rw [hw]; exact hs _ (by intro t ht; simp [ht])

section triangle

variable {a b c : ℤ} (hab : b ∈ out a) (hbc : c ∈ out b) (hca : a ∈ out c)
include hab hbc hca

lemma out_sub : out a ⊆ insert b (front out {a, b, c}) := by
  intro z hz
  rw [Finset.mem_insert]
  by_cases hzb : z = b
  · exact Or.inl hzb
  right
  rw [mem_front3]
  refine ⟨Or.inl hz, ?_, hzb, ?_⟩
  · rintro rfl; exact C.loop _ hz
  · rintro rfl; exact C.anti _ _ hca hz

lemma mem_E {z : ℤ} (hz : z ∈ front out {a, b, c}) : z ≠ a ∧ z ≠ b ∧ z ≠ c :=
  (mem_front3.mp hz).2

lemma full_succ (hE : (front out {a, b, c}).card = 3) (hA : front out {a, b, c} ⊆ out a)
    (hC : front out {a, b, c} ⊆ out c) : front out {a, b, c} ⊆ out b := by
  intro u hu
  by_contra hub
  obtain ⟨p, q, hpq, hpu, hqu, hEeq⟩ := two_of hE hu
  have hpE : p ∈ front out {a, b, c} := by rw [hEeq]; simp
  have hqE : q ∈ front out {a, b, c} := by rw [hEeq]; simp
  have hbsub : out b ⊆ insert c (front out {a, b, c}) := by
    have := Ctx.out_sub C hbc hca hab
    rwa [front_rot] at this
  have hb : out b = {c, p, q} := C.fill3 (by
    intro z hz
    have h := hbsub hz
    rw [hEeq] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hz) hub
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))
  have hsa : a ∈ second out b := mem_second_of hbc hca (C.anti _ _ hab)
  have hsu : u ∈ second out b := mem_second_of hbc (hC hu) hub
  have hua : a ≠ u := fun h => (C.mem_E hab hbc hca hu).1 h.symm
  obtain ⟨w, -, -, hsb⟩ := third (by rw [← C.tight b, C.card3 hb]) hsa hsu hua
  have hpb : p ∈ out b := by rw [hb]; simp
  have hqb : q ∈ out b := by rw [hb]; simp
  have hp : out p = {q, u, w} := C.fill3 (by
    intro z hz
    rcases out_or_second hpb hz with h | h
    · rw [hb] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h | h
      · subst h; exact absurd hz (C.anti _ _ (hC hpE))
      · subst h; exact absurd hz (C.loop _)
      · exact Or.inl h
    · rw [hsb] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h | h
      · subst h; exact absurd hz (C.anti _ _ (hA hpE))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
  have hq : out q = {p, u, w} := C.fill3 (by
    intro z hz
    rcases out_or_second hqb hz with h | h
    · rw [hb] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h | h
      · subst h; exact absurd hz (C.anti _ _ (hC hqE))
      · exact Or.inl h
      · subst h; exact absurd hz (C.loop _)
    · rw [hsb] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h | h
      · subst h; exact absurd hz (C.anti _ _ (hA hqE))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
  have h1 : q ∈ out p := by rw [hp]; simp
  have h2 : p ∈ out q := by rw [hq]; simp
  exact C.anti _ _ h1 h2

end triangle

/-- The core of `full_pred`, with the orientation of the pair `p, q` fixed. -/
lemma full_pred_aux {a b c p q u w : ℤ} (hab : b ∈ out a) (hca : a ∈ out c)
    (ha : out a = {b, u, p, q}) (hc : out c = {a, p, q}) (hsc : second out c = {b, u, w})
    (hbsub : out b ⊆ {c, u, p, q}) (hpq' : p ∉ out q)
    (hwc : w ≠ c) (hwp : w ≠ p) (hwq : w ≠ q) (hwu : w ≠ u) (hwa : w ≠ a) (hqa : q ≠ a)
    (hub : u ≠ b) (hpb : p ≠ b) (hqb : q ≠ b) (hup : u ≠ p) (huq : u ≠ q) (hpq : p ≠ q) :
    False := by
  have hqc : q ∈ out c := by rw [hc]; simp
  have hpc : p ∈ out c := by rw [hc]; simp
  have hqa' : q ∈ out a := by rw [ha]; simp
  have hpa' : p ∈ out a := by rw [ha]; simp
  have hua' : u ∈ out a := by rw [ha]; simp
  have hqo : out q = {b, u, w} := C.fill3 (by
    intro z hz
    rcases out_or_second hqc hz with h | h
    · rw [hc] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · subst h; exact absurd hz (C.anti _ _ hqa')
      · subst h; exact absurd hz hpq'
      · subst h; exact absurd hz (C.loop _)
    · rwa [hsc] at h)
  have hqb' : q ∉ out b := C.anti _ _ (by rw [hqo]; simp)
  have hbo : out b = {c, p, u} := C.fill3 (by
    intro z hz
    have h := hbsub hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · subst h; exact absurd hz hqb')
  have hpb' : p ∈ out b := by rw [hbo]; simp
  have hpo : out p = {q, u, w} := C.fill3 (by
    intro z hz
    rcases out_or_second hpc hz with h | h
    · rw [hc] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h | h
      · subst h; exact absurd hz (C.anti _ _ hpa')
      · subst h; exact absurd hz (C.loop _)
      · exact Or.inl h
    · rw [hsc] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h | h
      · subst h; exact absurd hz (C.anti _ _ hpb')
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
  have hcb : c ∈ out b := by rw [hbo]; simp
  have hub' : u ∈ out b := by rw [hbo]; simp
  have hsb : second out b = {q, w, a} := by
    apply C.second_eq3 (C.card3 hbo)
    · exact mem_second_of hcb hqc hqb'
    · refine mem_second_of hpb' (by rw [hpo]; simp) ?_
      rw [hbo]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hwc, hwp, hwu⟩
    · exact mem_second_of hcb hca (C.anti _ _ hab)
    · exact hwq.symm
    · exact hqa
    · exact hwa
  have hsa : second out a ⊆ {c, w} := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := exists_of_second hz
    have hzn := not_out_of_second hz
    rw [ha] at hy hzn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy hzn ⊢
    rcases hy with rfl | rfl | rfl | rfl
    · rw [hbo] at hzy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzy
      rcases hzy with h | h | h
      · exact Or.inl h
      · exact absurd h hzn.2.2.1
      · exact absurd h hzn.2.1
    · rcases out_or_second hub' hzy with h | h
      · rw [hbo] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact Or.inl h
        · exact absurd h hzn.2.2.1
        · exact absurd h hzn.2.1
      · rw [hsb] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact absurd h hzn.2.2.2
        · exact Or.inr h
        · subst h; exact absurd hzy (C.anti _ _ hua')
    · rw [hpo] at hzy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzy
      rcases hzy with h | h | h
      · exact absurd h hzn.2.2.2
      · exact absurd h hzn.2.1
      · exact Or.inr h
    · rw [hqo] at hzy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzy
      rcases hzy with h | h | h
      · exact absurd h hzn.1
      · exact absurd h hzn.2.1
      · exact Or.inr h
  have h4 : (out a).card = 4 := by
    rw [ha, Finset.card_insert_of_notMem, Finset.card_eq_three.mpr ⟨u, p, q, hup, huq, hpq, rfl⟩]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hub.symm, hpb.symm, hqb.symm⟩
  have h5 := Finset.card_le_card hsa
  have h6 : ({c, w} : Finset ℤ).card ≤ 2 := Finset.card_le_two
  have h7 := C.tight a
  omega

section triangle2

variable {a b c : ℤ} (hab : b ∈ out a) (hbc : c ∈ out b) (hca : a ∈ out c)
include hab hbc hca

lemma full_pred (hE : (front out {a, b, c}).card = 3) (hA : front out {a, b, c} ⊆ out a) :
    front out {a, b, c} ⊆ out c := by
  intro u hu
  by_contra huc
  obtain ⟨p, q, hpq, hpu, hqu, hEeq⟩ := two_of hE hu
  have hpE : p ∈ front out {a, b, c} := by rw [hEeq]; simp
  have hqE : q ∈ front out {a, b, c} := by rw [hEeq]; simp
  obtain ⟨hua, hub, huc'⟩ := C.mem_E hab hbc hca hu
  obtain ⟨hpa, hpb, hpc⟩ := C.mem_E hab hbc hca hpE
  obtain ⟨hqa, hqb, hqc⟩ := C.mem_E hab hbc hca hqE
  have hcsub : out c ⊆ insert a (front out {a, b, c}) := by
    have := Ctx.out_sub C hca hab hbc
    rwa [front_rot, front_rot] at this
  have hbsub' : out b ⊆ insert c (front out {a, b, c}) := by
    have := Ctx.out_sub C hbc hca hab
    rwa [front_rot] at this
  have hc : out c = {a, p, q} := C.fill3 (by
    intro z hz
    have h := hcsub hz
    rw [hEeq] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hz) huc
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))
  have ha : out a = {b, u, p, q} := by
    apply Finset.Subset.antisymm
    · have := C.out_sub hab hbc hca
      rwa [hEeq] at this
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h | h | h <;> subst h
      · exact hab
      · exact hA hu
      · exact hA hpE
      · exact hA hqE
  have hsb : b ∈ second out c := mem_second_of hca hab (C.anti _ _ hbc)
  have hsu : u ∈ second out c := mem_second_of hca (hA hu) huc
  obtain ⟨w, hwb, hwu, hsc⟩ := third (by rw [← C.tight c, C.card3 hc]) hsb hsu
    (fun h => hub h.symm)
  have hwo : w ∉ out c := not_out_of_second (by rw [hsc]; simp)
  rw [hc] at hwo
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwo
  have hwc : w ≠ c := by
    rintro rfl
    exact C.self_not_second w (by rw [hsc]; simp)
  have hbsub : out b ⊆ {c, u, p, q} := by rwa [hEeq] at hbsub'
  by_cases hpq' : p ∈ out q
  · have hqp : q ∉ out p := C.anti _ _ hpq'
    have ha' : out a = {b, u, q, p} := by rw [ha, Finset.pair_comm p q]
    have hc' : out c = {a, q, p} := by rw [hc, Finset.pair_comm p q]
    have hbsub2 : out b ⊆ {c, u, q, p} := by rw [Finset.pair_comm q p]; exact hbsub
    exact C.full_pred_aux (p := q) (q := p) hab hca ha' hc' hsc hbsub2 hqp hwc hwo.2.2
      hwo.2.1 hwu hwo.1 hpa hub hqb hpb (fun h => hqu h.symm) (fun h => hpu h.symm) hpq.symm
  · exact C.full_pred_aux hab hca ha hc hsc hbsub hpq' hwc hwo.2.1 hwo.2.2 hwu hwo.1 hqa hub
      hpb hqb (fun h => hpu h.symm) (fun h => hqu h.symm) hpq

end triangle2


section triangle3

variable {a b c : ℤ} (hab : b ∈ out a) (hbc : c ∈ out b) (hca : a ∈ out c)
include hab hbc hca

/-- A finite set closed under arcs, built from seven vertices. -/
lemma closed_of_eqs {e1 e2 e3 w : ℤ} {A B Cc E1 E2 E3 Wc : Finset ℤ}
    (ha : out a = A) (hb : out b = B) (hc : out c = Cc) (h1 : out e1 = E1) (h2 : out e2 = E2)
    (h3 : out e3 = E3) (hw : out w = Wc)
    (hA : A ⊆ {a, b, c, e1, e2, e3, w}) (hB : B ⊆ {a, b, c, e1, e2, e3, w})
    (hC : Cc ⊆ {a, b, c, e1, e2, e3, w}) (hE1 : E1 ⊆ {a, b, c, e1, e2, e3, w})
    (hE2 : E2 ⊆ {a, b, c, e1, e2, e3, w}) (hE3 : E3 ⊆ {a, b, c, e1, e2, e3, w})
    (hW : Wc ⊆ {a, b, c, e1, e2, e3, w}) : False := by
  apply C.noclosed {a, b, c, e1, e2, e3, w} ⟨a, by simp⟩
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h | h | h | h | h | h | h <;> subst h
  · rw [ha]; exact hA
  · rw [hb]; exact hB
  · rw [hc]; exact hC
  · rw [h1]; exact hE1
  · rw [h2]; exact hE2
  · rw [h3]; exact hE3
  · rw [hw]; exact hW

/-- If each triangle vertex misses one element of `E`, and `a`, `b` miss different ones,
the configuration closes up. -/
lemma case222 (hE : (front out {a, b, c}).card = 3) {e1 e2 ec : ℤ}
    (h1 : e1 ∈ front out {a, b, c}) (h1a : e1 ∉ out a) (h2 : e2 ∈ front out {a, b, c})
    (h2b : e2 ∉ out b) (h12 : e1 ≠ e2) (h3 : ec ∈ front out {a, b, c}) (h3c : ec ∉ out c) :
    False := by
  have hab' : a ≠ b := fun h => C.loop b (h ▸ hab)
  have hbc' : b ≠ c := fun h => C.loop c (h ▸ hbc)
  have hca' : c ≠ a := fun h => C.loop a (h ▸ hca)
  obtain ⟨e3, h31, h32, hEeq⟩ := third hE h1 h2 h12
  have he3 : e3 ∈ front out {a, b, c} := by rw [hEeq]; simp
  obtain ⟨n1a, n1b, n1c⟩ := C.mem_E hab hbc hca h1
  obtain ⟨n2a, n2b, n2c⟩ := C.mem_E hab hbc hca h2
  obtain ⟨n3a, n3b, n3c⟩ := C.mem_E hab hbc hca he3
  have hasub := C.out_sub hab hbc hca
  have hbsub : out b ⊆ insert c (front out {a, b, c}) := by
    have := Ctx.out_sub C hbc hca hab
    rwa [front_rot] at this
  have hcsub : out c ⊆ insert a (front out {a, b, c}) := by
    have := Ctx.out_sub C hca hab hbc
    rwa [front_rot, front_rot] at this
  rw [hEeq] at hasub hbsub hcsub h3
  have ha : out a = {b, e2, e3} := C.fill3 (by
    intro z hz
    have h := hasub hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with h | h | h | h
    · exact Or.inl h
    · subst h; exact absurd hz h1a
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))
  have hb : out b = {c, e1, e3} := C.fill3 (by
    intro z hz
    have h := hbsub hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · subst h; exact absurd hz h2b
    · exact Or.inr (Or.inr h))
  have a2 : e2 ∈ out a := by rw [ha]; simp
  have a3 : e3 ∈ out a := by rw [ha]; simp
  have b1 : e1 ∈ out b := by rw [hb]; simp
  have b3 : e3 ∈ out b := by rw [hb]; simp
  have hsa : ∃ w, w ≠ c ∧ w ≠ e1 ∧ second out a = {c, e1, w} :=
    third (by rw [← C.tight a, C.card3 ha]) (mem_second_of hab hbc (C.anti _ _ hca))
      (mem_second_of hab b1 h1a) (fun h => n1c h.symm)
  obtain ⟨w, hwc, hw1, hsa⟩ := hsa
  have hwo : w ∉ out a := not_out_of_second (by rw [hsa]; simp)
  rw [ha] at hwo
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwo
  obtain ⟨hwb, hw2, hw3⟩ := hwo
  have hwa : w ≠ a := by
    rintro rfl
    exact C.self_not_second w (by rw [hsa]; simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3
  rcases h3 with hc1 | hc2 | hc3
  · -- c misses e1
    rw [hc1] at h3c
    have hc : out c = {a, e2, e3} := C.fill3 (by
      intro z hz
      have h := hcsub hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h | h | h
      · exact Or.inl h
      · subst h; exact absurd hz h3c
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h))
    have c2 : e2 ∈ out c := by rw [hc]; simp
    have c3 : e3 ∈ out c := by rw [hc]; simp
    have ho3 : out e3 = {e2, e1, w} := C.fill3 (by
      intro z hz
      rcases out_or_second a3 hz with h | h
      · rw [ha] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ b3)
        · exact Or.inl h
        · subst h; exact absurd hz (C.loop _)
      · rw [hsa] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ c3)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
    have ho2 : out e2 = {b, e1, w} := C.fill3 (by
      intro z hz
      rcases out_or_second a2 hz with h | h
      · rw [ha] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · exact Or.inl h
        · subst h; exact absurd hz (C.loop _)
        · subst h; exact absurd hz (C.anti _ _ (by rw [ho3]; simp))
      · rw [hsa] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ c2)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
    have hsb : second out b = {e2, w, a} := by
      apply C.second_eq3 (C.card3 hb)
      · exact mem_second_of hbc c2 h2b
      · refine mem_second_of b3 (by rw [ho3]; simp) ?_
        rw [hb]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hwc, hw1, hw3⟩
      · exact mem_second_of hbc hca (C.anti _ _ hab)
      · exact fun h => hw2 h.symm
      · exact n2a
      · exact hwa
    have ho1 : out e1 = {c, w, a} := C.fill3 (by
      intro z hz
      rcases out_or_second b1 hz with h | h
      · rw [hb] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · exact Or.inl h
        · subst h; exact absurd hz (C.loop _)
        · subst h; exact absurd hz (C.anti _ _ (by rw [ho3]; simp))
      · rw [hsb] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ (by rw [ho2]; simp))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
    have e1a : a ∈ out e1 := by rw [ho1]; simp
    have hs1 : second out e1 = {b, e2, e3} := by
      have hn : ∀ t, t ≠ c → t ≠ w → t ≠ a → t ∉ out e1 := by
        intro t h1 h2 h3; rw [ho1]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h1, h2, h3⟩
      apply C.second_eq3 (C.card3 ho1)
      · exact mem_second_of e1a hab (hn b hbc' (fun h => hwb h.symm) hab'.symm)
      · exact mem_second_of e1a a2 (hn e2 n2c (fun h => hw2 h.symm) n2a)
      · exact mem_second_of e1a a3 (hn e3 n3c (fun h => hw3 h.symm) n3a)
      · exact fun h => n2b h.symm
      · exact fun h => n3b h.symm
      · exact fun h => h32 h.symm
    have how : out w = {a, b, c} := C.fill3 (by
      intro z hz
      rcases out_or_second (show w ∈ out e1 by rw [ho1]; simp) hz with h | h
      · rw [ho1] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · exact Or.inr (Or.inr h)
        · subst h; exact absurd hz (C.loop _)
        · exact Or.inl h
      · rw [hs1] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · subst h; exact absurd hz (C.anti _ _ (by rw [ho2]; simp))
        · subst h; exact absurd hz (C.anti _ _ (by rw [ho3]; simp)))
    exact C.closed_of_eqs hab hbc hca ha hb hc ho1 ho2 ho3 how
      (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp))
      (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp))
      (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp))
  · -- c misses e2
    rw [hc2] at h3c
    have hc : out c = {a, e1, e3} := C.fill3 (by
      intro z hz
      have h := hcsub hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · subst h; exact absurd hz h3c
      · exact Or.inr (Or.inr h))
    have c1 : e1 ∈ out c := by rw [hc]; simp
    have c3 : e3 ∈ out c := by rw [hc]; simp
    have ho3 : out e3 = {e2, e1, w} := C.fill3 (by
      intro z hz
      rcases out_or_second a3 hz with h | h
      · rw [ha] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ b3)
        · exact Or.inl h
        · subst h; exact absurd hz (C.loop _)
      · rw [hsa] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ c3)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
    have hsc : second out c = {b, e2, w} := by
      apply C.second_eq3 (C.card3 hc)
      · exact mem_second_of hca hab (C.anti _ _ hbc)
      · exact mem_second_of hca a2 h3c
      · refine mem_second_of c3 (by rw [ho3]; simp) ?_
        rw [hc]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hwa, hw1, hw3⟩
      · exact fun h => n2b h.symm
      · exact fun h => hwb h.symm
      · exact fun h => hw2 h.symm
    have ho1 : out e1 = {a, e2, w} := C.fill3 (by
      intro z hz
      rcases out_or_second c1 hz with h | h
      · rw [hc] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · exact Or.inl h
        · subst h; exact absurd hz (C.loop _)
        · subst h; exact absurd hz (C.anti _ _ (by rw [ho3]; simp))
      · rw [hsc] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ b1)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h))
    have ho2 : out e2 = {b, c, w} := C.fill3 (by
      intro z hz
      rcases out_or_second a2 hz with h | h
      · rw [ha] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · exact Or.inl h
        · subst h; exact absurd hz (C.loop _)
        · subst h; exact absurd hz (C.anti _ _ (by rw [ho3]; simp))
      · rw [hsa] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · subst h; exact absurd hz (C.anti _ _ (by rw [ho1]; simp))
        · exact Or.inr (Or.inr h))
    have e1a : a ∈ out e1 := by rw [ho1]; simp
    have hs1 : second out e1 = {b, e3, c} := by
      have hn : ∀ t, t ≠ a → t ≠ e2 → t ≠ w → t ∉ out e1 := by
        intro t h1 h2 h3; rw [ho1]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h1, h2, h3⟩
      apply C.second_eq3 (C.card3 ho1)
      · exact mem_second_of e1a hab (hn b hab'.symm (fun h => n2b h.symm) (fun h => hwb h.symm))
      · exact mem_second_of e1a a3 (hn e3 n3a h32 (fun h => hw3 h.symm))
      · exact mem_second_of (show e2 ∈ out e1 by rw [ho1]; simp) (by rw [ho2]; simp)
          (hn c hca' (fun h => n2c h.symm) (fun h => hwc h.symm))
      · exact fun h => n3b h.symm
      · exact hbc'
      · exact n3c
    have how : out w = {a, b, c} := C.fill3 (by
      intro z hz
      rcases out_or_second (show w ∈ out e1 by rw [ho1]; simp) hz with h | h
      · rw [ho1] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · exact Or.inl h
        · subst h; exact absurd hz (C.anti _ _ (by rw [ho2]; simp))
        · subst h; exact absurd hz (C.loop _)
      · rw [hs1] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · subst h; exact absurd hz (C.anti _ _ (by rw [ho3]; simp))
        · exact Or.inr (Or.inr h))
    exact C.closed_of_eqs hab hbc hca ha hb hc ho1 ho2 ho3 how
      (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp))
      (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp))
      (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp))
  · -- c misses e3
    rw [hc3] at h3c
    have hc : out c = {a, e1, e2} := C.fill3 (by
      intro z hz
      have h := hcsub hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · subst h; exact absurd hz h3c)
    have c1 : e1 ∈ out c := by rw [hc]; simp
    have c2 : e2 ∈ out c := by rw [hc]; simp
    obtain ⟨w', -, -, hsb⟩ := third (by rw [← C.tight b, C.card3 hb])
      (mem_second_of hbc hca (C.anti _ _ hab)) (mem_second_of hbc c2 h2b) (fun h => n2a h.symm)
    obtain ⟨w'', -, -, hsc⟩ := third (by rw [← C.tight c, C.card3 hc])
      (mem_second_of hca hab (C.anti _ _ hbc)) (mem_second_of hca a3 h3c) (fun h => n3b h.symm)
    have L1a : ∀ z ∈ out e1, z = e3 ∨ z = a ∨ z = e2 ∨ z = w' := by
      intro z hz
      rcases out_or_second b1 hz with h | h
      · rw [hb] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ c1)
        · subst h; exact absurd hz (C.loop _)
        · exact Or.inl h
      · rw [hsb] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    have L1b : ∀ z ∈ out e1, z = a ∨ z = e2 ∨ z = e3 ∨ z = w'' := by
      intro z hz
      rcases out_or_second c1 hz with h | h
      · rw [hc] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact Or.inl h
        · subst h; exact absurd hz (C.loop _)
        · exact Or.inr (Or.inl h)
      · rw [hsc] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ b1)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    have L2a : ∀ z ∈ out e2, z = b ∨ z = e3 ∨ z = e1 ∨ z = w := by
      intro z hz
      rcases out_or_second a2 hz with h | h
      · rw [ha] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact Or.inl h
        · subst h; exact absurd hz (C.loop _)
        · exact Or.inr (Or.inl h)
      · rw [hsa] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ c2)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    have L2b : ∀ z ∈ out e2, z = e1 ∨ z = b ∨ z = e3 ∨ z = w'' := by
      intro z hz
      rcases out_or_second c2 hz with h | h
      · rw [hc] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ a2)
        · exact Or.inl h
        · subst h; exact absurd hz (C.loop _)
      · rw [hsc] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    have L3a : ∀ z ∈ out e3, z = e2 ∨ z = c ∨ z = e1 ∨ z = w := by
      intro z hz
      rcases out_or_second a3 hz with h | h
      · rw [ha] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ b3)
        · exact Or.inl h
        · subst h; exact absurd hz (C.loop _)
      · rw [hsa] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    have L3b : ∀ z ∈ out e3, z = c ∨ z = e1 ∨ z = e2 ∨ z = w' := by
      intro z hz
      rcases out_or_second b3 hz with h | h
      · rw [hb] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · subst h; exact absurd hz (C.loop _)
      · rw [hsb] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h | h
        · subst h; exact absurd hz (C.anti _ _ a3)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    -- each vertex of E has an out-neighbour outside K ∪ E
    have X3 : ∃ z ∈ out e3, z ≠ c ∧ z ≠ e1 ∧ z ≠ e2 := by
      by_contra hx
      have ho3 : out e3 = {c, e1, e2} := C.fill3 (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hn; simp only [not_or] at hn; exact hx ⟨z, hz, hn⟩)
      have n31 : e3 ∉ out e1 := C.anti _ _ (by rw [ho3]; simp)
      have n32 : e3 ∉ out e2 := C.anti _ _ (by rw [ho3]; simp)
      have ho1 : out e1 = {a, e2, w''} := C.fill3 (by
        intro z hz
        rcases L1b z hz with h | h | h | h
        · simp [h]
        · simp [h]
        · subst h; exact absurd hz n31
        · simp [h])
      have n21 : e1 ∉ out e2 := C.anti _ _ (by rw [ho1]; simp)
      exact C.no2 (x := e2) (p := b) (q := w) (by
        intro z hz
        rcases L2a z hz with h | h | h | h
        · simp [h]
        · subst h; exact absurd hz n32
        · subst h; exact absurd hz n21
        · simp [h])
    have X1 : ∃ z ∈ out e1, z ≠ a ∧ z ≠ e2 ∧ z ≠ e3 := by
      by_contra hx
      have ho1 : out e1 = {a, e2, e3} := C.fill3 (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hn; simp only [not_or] at hn; exact hx ⟨z, hz, hn⟩)
      have n12 : e1 ∉ out e2 := C.anti _ _ (by rw [ho1]; simp)
      have n13 : e1 ∉ out e3 := C.anti _ _ (by rw [ho1]; simp)
      have ho2 : out e2 = {b, e3, w} := C.fill3 (by
        intro z hz
        rcases L2a z hz with h | h | h | h
        · simp [h]
        · simp [h]
        · subst h; exact absurd hz n12
        · simp [h])
      have n23 : e2 ∉ out e3 := C.anti _ _ (by rw [ho2]; simp)
      exact C.no2 (x := e3) (p := c) (q := w) (by
        intro z hz
        rcases L3a z hz with h | h | h | h
        · subst h; exact absurd hz n23
        · simp [h]
        · subst h; exact absurd hz n13
        · simp [h])
    have X2 : ∃ z ∈ out e2, z ≠ b ∧ z ≠ e1 ∧ z ≠ e3 := by
      by_contra hx
      have ho2 : out e2 = {b, e1, e3} := C.fill3 (by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hn; simp only [not_or] at hn; exact hx ⟨z, hz, hn⟩)
      have n21 : e2 ∉ out e1 := C.anti _ _ (by rw [ho2]; simp)
      have n23 : e2 ∉ out e3 := C.anti _ _ (by rw [ho2]; simp)
      have ho3 : out e3 = {c, e1, w'} := C.fill3 (by
        intro z hz
        rcases L3b z hz with h | h | h | h
        · simp [h]
        · simp [h]
        · subst h; exact absurd hz n23
        · simp [h])
      have n31 : e3 ∉ out e1 := C.anti _ _ (by rw [ho3]; simp)
      exact C.no2 (x := e1) (p := a) (q := w') (by
        intro z hz
        rcases L1a z hz with h | h | h | h
        · subst h; exact absurd hz n31
        · simp [h]
        · subst h; exact absurd hz n21
        · simp [h])
    obtain ⟨z3, hz3, hz3c, hz31, hz32⟩ := X3
    obtain ⟨z1, hz1, hz1a, hz12, hz13⟩ := X1
    obtain ⟨z2, hz2, hz2b, hz21, hz23⟩ := X2
    have hz3w : z3 = w := by
      rcases L3a z3 hz3 with h | h | h | h
      exacts [absurd h hz32, absurd h hz3c, absurd h hz31, h]
    have hz3w' : z3 = w' := by
      rcases L3b z3 hz3 with h | h | h | h
      exacts [absurd h hz3c, absurd h hz31, absurd h hz32, h]
    have hz1w' : z1 = w' := by
      rcases L1a z1 hz1 with h | h | h | h
      exacts [absurd h hz13, absurd h hz1a, absurd h hz12, h]
    have hz1w'' : z1 = w'' := by
      rcases L1b z1 hz1 with h | h | h | h
      exacts [absurd h hz1a, absurd h hz12, absurd h hz13, h]
    have hz2w : z2 = w := by
      rcases L2a z2 hz2 with h | h | h | h
      exacts [absurd h hz2b, absurd h hz23, absurd h hz21, h]
    have hw3 : w ∈ out e3 := hz3w ▸ hz3
    have hw2 : w ∈ out e2 := hz2w ▸ hz2
    have hww' : w' = w := hz3w'.symm.trans hz3w
    have hw1 : w ∈ out e1 := (hz1w'.trans hww') ▸ hz1
    have L1 : ∀ z ∈ out e1, z = a ∨ z = e2 ∨ z = e3 ∨ z = w := by
      intro z hz
      have := L1a z hz
      rw [hww'] at this
      rcases this with h | h | h | h
      exacts [Or.inr (Or.inr (Or.inl h)), Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h))]
    by_cases h12' : e2 ∈ out e1
    · have n12 : e1 ∉ out e2 := C.anti _ _ h12'
      have ho2 : out e2 = {b, e3, w} := C.fill3 (by
        intro z hz
        rcases L2a z hz with h | h | h | h
        · simp [h]
        · simp [h]
        · subst h; exact absurd hz n12
        · simp [h])
      have n23 : e2 ∉ out e3 := C.anti _ _ (by rw [ho2]; simp)
      have ho3 : out e3 = {c, e1, w} := C.fill3 (by
        intro z hz
        rcases L3a z hz with h | h | h | h
        · subst h; exact absurd hz n23
        · simp [h]
        · simp [h]
        · simp [h])
      have n31 : e3 ∉ out e1 := C.anti _ _ (by rw [ho3]; simp)
      have ho1 : out e1 = {a, e2, w} := C.fill3 (by
        intro z hz
        rcases L1 z hz with h | h | h | h
        · simp [h]
        · simp [h]
        · subst h; exact absurd hz n31
        · simp [h])
      have e1a : a ∈ out e1 := by rw [ho1]; simp
      have e2b : b ∈ out e2 := by rw [ho2]; simp
      have e3c : c ∈ out e3 := by rw [ho3]; simp
      obtain ⟨t1, -, -, hs1⟩ := third (by rw [← C.tight e1, C.card3 ho1])
        (mem_second_of e1a hab (by rw [ho1]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab'.symm, fun h => n2b h.symm, fun h => hwb h.symm⟩))
        (mem_second_of e1a a3 n31) (fun h => n3b h.symm)
      obtain ⟨t2, -, -, hs2⟩ := third (by rw [← C.tight e2, C.card3 ho2])
        (mem_second_of e2b hbc (by rw [ho2]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hbc'.symm, fun h => n3c h.symm, fun h => hwc h.symm⟩))
        (mem_second_of e2b b1 n12) (fun h => n1c h.symm)
      obtain ⟨t3, -, -, hs3⟩ := third (by rw [← C.tight e3, C.card3 ho3])
        (mem_second_of e3c hca (by rw [ho3]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hca'.symm, fun h => n1a h.symm, fun h => hwa h.symm⟩))
        (mem_second_of e3c c2 n23) (fun h => n2a h.symm)
      have W1 : ∀ z ∈ out w, z = a ∨ z = b ∨ z = t1 := by
        intro z hz
        rcases out_or_second hw1 hz with h | h
        · rw [ho1] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h
          · exact Or.inl h
          · subst h; exact absurd hz (C.anti _ _ hw2)
          · subst h; exact absurd hz (C.loop _)
        · rw [hs1] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h
          · exact Or.inr (Or.inl h)
          · subst h; exact absurd hz (C.anti _ _ hw3)
          · exact Or.inr (Or.inr h)
      have W2 : ∀ z ∈ out w, z = b ∨ z = c ∨ z = t2 := by
        intro z hz
        rcases out_or_second hw2 hz with h | h
        · rw [ho2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h
          · exact Or.inl h
          · subst h; exact absurd hz (C.anti _ _ hw3)
          · subst h; exact absurd hz (C.loop _)
        · rw [hs2] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h
          · exact Or.inr (Or.inl h)
          · subst h; exact absurd hz (C.anti _ _ hw1)
          · exact Or.inr (Or.inr h)
      have W3 : ∀ z ∈ out w, z = c ∨ z = a ∨ z = t3 := by
        intro z hz
        rcases out_or_second hw3 hz with h | h
        · rw [ho3] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h
          · exact Or.inl h
          · subst h; exact absurd hz (C.anti _ _ hw1)
          · subst h; exact absurd hz (C.loop _)
        · rw [hs3] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h
          · exact Or.inr (Or.inl h)
          · subst h; exact absurd hz (C.anti _ _ hw2)
          · exact Or.inr (Or.inr h)
      have how : out w = {a, b, c} := C.fill3 (by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hK
        simp only [not_or] at hK
        obtain ⟨hKa, hKb, hKc⟩ := hK
        have ht1 : z = t1 := ((W1 z hz).resolve_left hKa).resolve_left hKb
        have ht2 : z = t2 := ((W2 z hz).resolve_left hKb).resolve_left hKc
        have ht3 : z = t3 := ((W3 z hz).resolve_left hKc).resolve_left hKa
        apply C.no2 (x := w) (p := z) (q := z)
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton, or_self]
        rcases W1 y hy with h | h | h
        · rcases W2 y hy with h' | h' | h'
          · exact absurd (h.symm.trans h') hab'
          · exact absurd (h.symm.trans h') hca'.symm
          · exact h'.trans ht2.symm
        · rcases W3 y hy with h' | h' | h'
          · exact absurd (h.symm.trans h') hbc'
          · exact absurd (h.symm.trans h') hab'.symm
          · exact h'.trans ht3.symm
        · exact h.trans ht1.symm)
      exact C.closed_of_eqs hab hbc hca ha hb hc ho1 ho2 ho3 how
        (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp))
        (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp))
        (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp))
    · have ho1 : out e1 = {a, e3, w} := C.fill3 (by
        intro z hz
        rcases L1 z hz with h | h | h | h
        · simp [h]
        · subst h; exact absurd hz h12'
        · simp [h]
        · simp [h])
      have n13 : e1 ∉ out e3 := C.anti _ _ (by rw [ho1]; simp)
      have ho3 : out e3 = {c, e2, w} := C.fill3 (by
        intro z hz
        rcases L3a z hz with h | h | h | h
        · simp [h]
        · simp [h]
        · subst h; exact absurd hz n13
        · simp [h])
      have n32 : e3 ∉ out e2 := C.anti _ _ (by rw [ho3]; simp)
      have ho2 : out e2 = {b, e1, w} := C.fill3 (by
        intro z hz
        rcases L2a z hz with h | h | h | h
        · simp [h]
        · subst h; exact absurd hz n32
        · simp [h]
        · simp [h])
      have e1a : a ∈ out e1 := by rw [ho1]; simp
      have hs1 : second out e1 = {b, e2, c} := by
        have hn : ∀ t, t ≠ a → t ≠ e3 → t ≠ w → t ∉ out e1 := by
          intro t h1 h2 h3; rw [ho1]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h1, h2, h3⟩
        apply C.second_eq3 (C.card3 ho1)
        · exact mem_second_of e1a hab (hn b hab'.symm (fun h => n3b h.symm) (fun h => hwb h.symm))
        · exact mem_second_of e1a a2 h12'
        · exact mem_second_of (show e3 ∈ out e1 by rw [ho1]; simp) (by rw [ho3]; simp)
            (hn c hca' (fun h => n3c h.symm) (fun h => hwc h.symm))
        · exact fun h => n2b h.symm
        · exact hbc'
        · exact n2c
      have how : out w = {a, b, c} := C.fill3 (by
        intro z hz
        rcases out_or_second hw1 hz with h | h
        · rw [ho1] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h | h | h
          · exact Or.inl h
          · subst h; exact absurd hz (C.anti _ _ hw3)
          · subst h; exact absurd hz (C.loop _)
        · rw [hs1] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with h | h | h
          · exact Or.inr (Or.inl h)
          · subst h; exact absurd hz (C.anti _ _ hw2)
          · exact Or.inr (Or.inr h))
      exact C.closed_of_eqs hab hbc hca ha hb hc ho1 ho2 ho3 how
        (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp))
        (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp))
        (sub_of3 (by simp) (by simp) (by simp)) (sub_of3 (by simp) (by simp) (by simp))

end triangle3

section triangle4

variable {a b c : ℤ} (hab : b ∈ out a) (hbc : c ∈ out b) (hca : a ∈ out c)
include hab hbc hca

/-- The triangle lemma: a directed triangle whose frontier has three vertices is an out-module. -/
lemma gml (hE : (front out {a, b, c}).card = 3) :
    out a = insert b (front out {a, b, c}) ∧ out b = insert c (front out {a, b, c}) ∧
      out c = insert a (front out {a, b, c}) := by
  have allfull : ∀ {x y z : ℤ}, y ∈ out x → z ∈ out y → x ∈ out z →
      (front out {x, y, z}).card = 3 → front out {x, y, z} ⊆ out x →
      front out {x, y, z} ⊆ out x ∧ front out {x, y, z} ⊆ out y ∧ front out {x, y, z} ⊆ out z := by
    intro x y z hxy hyz hzx hE' hX
    have hZ := C.full_pred hxy hyz hzx hE' hX
    exact ⟨hX, C.full_succ hxy hyz hzx hE' hX hZ, hZ⟩
  have r1 : front out {b, c, a} = front out {a, b, c} := front_rot a b c
  have r2 : front out {c, a, b} = front out {a, b, c} := (front_rot b c a).trans (front_rot a b c)
  have key : front out {a, b, c} ⊆ out a ∧ front out {a, b, c} ⊆ out b ∧
      front out {a, b, c} ⊆ out c := by
    by_cases hfa : front out {a, b, c} ⊆ out a
    · exact allfull hab hbc hca hE hfa
    by_cases hfb : front out {a, b, c} ⊆ out b
    · have := allfull hbc hca hab (by rw [r1]; exact hE) (by rw [r1]; exact hfb)
      rw [r1] at this
      exact ⟨this.2.2, this.1, this.2.1⟩
    by_cases hfc : front out {a, b, c} ⊆ out c
    · have := allfull hca hab hbc (by rw [r2]; exact hE) (by rw [r2]; exact hfc)
      rw [r2] at this
      exact ⟨this.2.1, this.2.2, this.1⟩
    exfalso
    obtain ⟨e1, h1, h1a⟩ := Finset.not_subset.mp hfa
    obtain ⟨e2, h2, h2b⟩ := Finset.not_subset.mp hfb
    obtain ⟨e3, h3, h3c⟩ := Finset.not_subset.mp hfc
    by_cases h12 : e1 = e2
    · by_cases h23 : e2 = e3
      · rw [← h12] at h2b
        rw [← h23, ← h12] at h3c
        rcases (mem_front3.mp h1).1 with h | h | h
        · exact h1a h
        · exact h2b h
        · exact h3c h
      · exact C.case222 hbc hca hab (by rw [r1]; exact hE) (by rw [r1]; exact h2) h2b
          (by rw [r1]; exact h3) h3c h23 (by rw [r1]; exact h1) h1a
    · exact C.case222 hab hbc hca hE h1 h1a h2 h2b h12 h3 h3c
  have sb : out b ⊆ insert c (front out {a, b, c}) := by
    have := Ctx.out_sub C hbc hca hab
    rwa [r1] at this
  have sc : out c ⊆ insert a (front out {a, b, c}) := by
    have := Ctx.out_sub C hca hab hbc
    rwa [r2] at this
  refine ⟨Finset.Subset.antisymm (C.out_sub hab hbc hca)
      (Finset.insert_subset_iff.mpr ⟨hab, key.1⟩),
    Finset.Subset.antisymm sb (Finset.insert_subset_iff.mpr ⟨hbc, key.2.1⟩),
    Finset.Subset.antisymm sc (Finset.insert_subset_iff.mpr ⟨hca, key.2.2⟩)⟩

end triangle4

lemma cyc_of_nosink {S : Finset ℤ} (hS : S.card = 3) (h : ∀ s ∈ S, ∃ y ∈ S, y ∈ out s) :
    ∃ a b c, S = {a, b, c} ∧ b ∈ out a ∧ c ∈ out b ∧ a ∈ out c := by
  obtain ⟨x, y, z, -, -, -, rfl⟩ := Finset.card_eq_three.mp hS
  obtain ⟨t1, ht1, gx⟩ := h x (by simp)
  obtain ⟨t2, ht2, gy⟩ := h y (by simp)
  obtain ⟨t3, ht3, gz⟩ := h z (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2 ht3
  rcases ht1 with rfl | rfl | rfl
  · exact absurd gx (C.loop _)
  · rcases ht2 with rfl | rfl | rfl
    · exact absurd gy (C.anti _ _ gx)
    · exact absurd gy (C.loop _)
    · rcases ht3 with rfl | rfl | rfl
      · exact ⟨_, _, _, rfl, gx, gy, gz⟩
      · exact absurd gz (C.anti _ _ gy)
      · exact absurd gz (C.loop _)
  · rcases ht3 with rfl | rfl | rfl
    · exact absurd gz (C.anti _ _ gx)
    · rcases ht2 with rfl | rfl | rfl
      · exact ⟨_, _, _, by rw [Finset.pair_comm], gx, gz, gy⟩
      · exact absurd gy (C.loop _)
      · exact absurd gy (C.anti _ _ gz)
    · exact absurd gz (C.loop _)

/-- The funnel invariant: three vertices, all out-neighbours of one vertex of out-degree 3, or
all out-neighbours of every vertex of a directed triangle. -/
def Good (out : ℤ → Finset ℤ) (S : Finset ℤ) : Prop :=
  S.card = 3 ∧ ((∃ u, out u = S) ∨ ∃ p q r, q ∈ out p ∧ r ∈ out q ∧ p ∈ out r ∧
    out p = insert q S ∧ out q = insert r S ∧ out r = insert p S)

lemma good_front {S : Finset ℤ} (hS : Good out S) : Good out (front out S) := by
  obtain ⟨hcard, hT⟩ := hS
  have hfc : (front out S).card = 3 := by
    rcases hT with ⟨u, hu⟩ | ⟨p, q, r, hpq, hqr, hrp, hp, hq, hr⟩
    · have : front out S = second out u := by rw [← hu]; rfl
      rw [this, ← C.tight u, hu, hcard]
    · have hqS : q ∉ S := fun h => C.loop q (by rw [hq]; exact Finset.mem_insert_of_mem h)
      have hrS : r ∉ S := fun h => C.loop r (by rw [hr]; exact Finset.mem_insert_of_mem h)
      have hrF : r ∉ front out S := by
        intro h
        simp only [front, Finset.mem_sdiff, Finset.mem_biUnion] at h
        obtain ⟨⟨y, hy, hry⟩, -⟩ := h
        exact C.anti y r hry (by rw [hr]; exact Finset.mem_insert_of_mem hy)
      have hsec : second out p = insert r (front out S) := by
        rw [show second out p = (insert q S).biUnion out \ insert q S by rw [second, hp]]
        ext z
        simp only [front, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert]
        constructor
        · rintro ⟨⟨y, hy, hzy⟩, hzn⟩
          rcases hy with rfl | hy
          · rw [hq, Finset.mem_insert] at hzy
            rcases hzy with h | h
            · exact Or.inl h
            · exact absurd (Or.inr h) hzn
          · exact Or.inr ⟨⟨y, hy, hzy⟩, fun h => hzn (Or.inr h)⟩
        · rintro (rfl | ⟨⟨y, hy, hzy⟩, hzS⟩)
          · refine ⟨⟨q, Or.inl rfl, hqr⟩, ?_⟩
            rintro (h | h)
            · exact C.loop q (h ▸ hqr)
            · exact hrS h
          · refine ⟨⟨y, Or.inr hy, hzy⟩, ?_⟩
            rintro (h | h)
            · subst h
              exact C.anti _ _ (by rw [hq]; exact Finset.mem_insert_of_mem hy) hzy
            · exact hzS h
      have h1 : (out p).card = 4 := by rw [hp, Finset.card_insert_of_notMem hqS, hcard]
      have h2 : (second out p).card = (front out S).card + 1 := by
        rw [hsec, Finset.card_insert_of_notMem hrF]
      have := C.tight p
      omega
  by_cases hsink : ∃ s ∈ S, ∀ y ∈ S, y ∉ out s
  · obtain ⟨s, hs, hsy⟩ := hsink
    have hsub : out s ⊆ front out S := by
      intro z hz
      simp only [front, Finset.mem_sdiff, Finset.mem_biUnion]
      exact ⟨⟨s, hs, hz⟩, fun h => hsy z h hz⟩
    exact ⟨hfc, Or.inl ⟨s, Finset.eq_of_subset_of_card_le hsub (by rw [hfc]; exact C.deg s)⟩⟩
  · push Not at hsink
    obtain ⟨a, b, c, rfl, hab, hbc, hca⟩ := C.cyc_of_nosink hcard hsink
    obtain ⟨ha, hb, hc⟩ := C.gml hab hbc hca hfc
    exact ⟨hfc, Or.inr ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩⟩

lemma good_center {S : Finset ℤ} (hS : Good out S) : ∃ u, S ⊆ out u := by
  rcases hS.2 with ⟨u, hu⟩ | ⟨p, q, r, -, -, -, hp, -, -⟩
  · exact ⟨u, hu ▸ subset_refl _⟩
  · exact ⟨p, hp ▸ Finset.subset_insert _ _⟩

end Ctx

/-- The funnel: `K 0 = out v`, `K (n+1) = front (K n)`. -/
def Kseq (out : ℤ → Finset ℤ) (v : ℤ) : ℕ → Finset ℤ
  | 0 => out v
  | n + 1 => front out (Kseq out v n)

/-- Bounded sets, each near the previous one and following a fixed rule, cannot cover `ℤ`. -/
lemma endgame (K : ℕ → Finset ℤ) (F : Finset ℤ → Finset ℤ) (hK : ∀ n, K (n + 1) = F (K n))
    (W : ℤ) (hcen : ∀ n, ∃ u : ℤ, ∀ x ∈ K n, u - W ≤ x ∧ x ≤ u + W)
    (hadj : ∀ n, ∀ x ∈ K (n + 1), ∃ y ∈ K n, y - W ≤ x ∧ x ≤ y + W)
    (hne : ∀ n, (K n).Nonempty) (v : ℤ) (hcov : ∀ z : ℤ, z = v ∨ ∃ n, z ∈ K n) : False := by
  by_cases hinj : Function.Injective K
  swap
  · obtain ⟨i, j, hij, hlt⟩ : ∃ i j, K i = K j ∧ i < j := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, hne'⟩ := hinj
      rcases lt_or_gt_of_ne hne' with h | h
      · exact ⟨i, j, hij, h⟩
      · exact ⟨j, i, hij.symm, h⟩
    have hper : ∀ t, K (i + t) = K (j + t) := by
      intro t
      induction t with
      | zero => simpa using hij
      | succ t ih =>
        show K (i + t + 1) = K (j + t + 1)
        rw [hK, hK, ih]
    have hfin : ∀ n, ∃ k < j, K n = K k := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn : n < j
        · exact ⟨n, hn, rfl⟩
        · obtain ⟨t, rfl⟩ : ∃ t, n = j + t := ⟨n - j, by omega⟩
          obtain ⟨k, hk, hkk⟩ := ih (i + t) (by omega)
          exact ⟨k, hk, by rw [← hper t, hkk]⟩
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert v ((Finset.range j).biUnion K))
    rcases hcov z with h | ⟨n, hn⟩
    · exact hz (by rw [h]; exact Finset.mem_insert_self _ _)
    · obtain ⟨k, hk, hkk⟩ := hfin n
      apply hz
      simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
      exact Or.inr ⟨k, hk, hkk ▸ hn⟩
  · have hW0 : 0 ≤ W := by
      obtain ⟨u, hu⟩ := hcen 0
      obtain ⟨x, hx⟩ := hne 0
      have := hu x hx
      omega
    let m : ℕ → ℤ := fun n => (K n).min' (hne n)
    have hm_mem : ∀ n, m n ∈ K n := fun n => Finset.min'_mem _ _
    have hm_le : ∀ n, ∀ x ∈ K n, m n ≤ x := fun n x hx => Finset.min'_le _ _ hx
    have hm_up : ∀ n, ∀ x ∈ K n, x ≤ m n + 2 * W := by
      intro n x hx
      obtain ⟨u, hu⟩ := hcen n
      have h1 := hu x hx
      have h2 := hu (m n) (hm_mem n)
      omega
    have hstep : ∀ n, m (n + 1) ≤ m n + 3 * W ∧ m n ≤ m (n + 1) + 3 * W := by
      intro n
      obtain ⟨y, hy, h1, h2⟩ := hadj n (m (n + 1)) (hm_mem (n + 1))
      have h3 := hm_le n y hy
      have h4 := hm_up n y hy
      constructor <;> omega
    have hfinS : {n | -(3 * W) ≤ m n ∧ m n ≤ 3 * W}.Finite := by
      have hP : (((Finset.Icc (-(3 * W)) (3 * W + 2 * W)).powerset : Finset (Finset ℤ)) :
          Set (Finset ℤ)).Finite := Finset.finite_toSet _
      refine (hP.preimage hinj.injOn).subset ?_
      intro n hn
      simp only [Set.mem_preimage, Finset.coe_powerset]
      intro x hx
      have h1 := hm_le n x hx
      have h2 := hm_up n x hx
      have h3 : -(3 * W) ≤ m n ∧ m n ≤ 3 * W := hn
      simp only [Finset.mem_coe, Finset.mem_Icc]
      omega
    obtain ⟨B, hB⟩ := hfinS.bddAbove
    have hout : ∀ n, B < n → ¬ (-(3 * W) ≤ m n ∧ m n ≤ 3 * W) := by
      intro n hn h
      have := hB h
      omega
    set N0 := B + 1 with hN0
    set Fs := insert v ((Finset.range N0).biUnion K) with hFs
    have hFs_mem : ∀ n, n < N0 → ∀ z ∈ K n, z ∈ Fs := by
      intro n hn z hz
      simp only [hFs, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range]
      exact Or.inr ⟨n, hn, hz⟩
    by_cases hpos : 3 * W < m N0
    · have hall : ∀ t, 3 * W < m (N0 + t) := by
        intro t
        induction t with
        | zero => simpa using hpos
        | succ t ih =>
          have h1 := (hstep (N0 + t)).2
          have h2 := hout (N0 + t + 1) (by omega)
          show 3 * W < m (N0 + t + 1)
          omega
      obtain ⟨L, hL⟩ := Fs.bddBelow
      set z := min L 0 - 1 with hz
      rcases hcov z with h | ⟨n, hn⟩
      · have := hL (show v ∈ (Fs : Set ℤ) by simp [hFs])
        omega
      · by_cases hn0 : n < N0
        · have := hL (show z ∈ (Fs : Set ℤ) from hFs_mem n hn0 z hn)
          omega
        · obtain ⟨t, rfl⟩ : ∃ t, n = N0 + t := ⟨n - N0, by omega⟩
          have h1 := hall t
          have h2 := hm_le _ z hn
          omega
    · have h0 := hout N0 (by omega)
      have hall : ∀ t, m (N0 + t) < -(3 * W) := by
        intro t
        induction t with
        | zero => simp only [add_zero]; omega
        | succ t ih =>
          have h1 := (hstep (N0 + t)).1
          have h2 := hout (N0 + t + 1) (by omega)
          show m (N0 + t + 1) < -(3 * W)
          omega
      obtain ⟨L, hL⟩ := Fs.bddAbove
      set z := max L 0 + 1 with hz
      rcases hcov z with h | ⟨n, hn⟩
      · have := hL (show v ∈ (Fs : Set ℤ) by simp [hFs])
        omega
      · by_cases hn0 : n < N0
        · have := hL (show z ∈ (Fs : Set ℤ) from hFs_mem n hn0 z hn)
          omega
        · obtain ⟨t, rfl⟩ : ∃ t, n = N0 + t := ⟨n - N0, by omega⟩
          have h1 := hall t
          have h2 := hm_up _ z hn
          omega

end MseR2H1

open MseR2H1 in
theorem OMA.solution : OMA.R_mse_4941096_R2.H1 := by
  intro out hG v hmin _ hv3
  obtain ⟨hloop, h2, hconn, ⟨W, hW⟩, htight⟩ := hG
  have C : Ctx out := by
    refine ⟨hloop, h2, htight, fun u => hv3 ▸ hmin u, ?_⟩
    intro Z ⟨z, hz⟩ hcl
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset Z
    have hreach : ∀ t, Relation.ReflTransGen (fun i j => j ∈ out i) z t → t ∈ Z := by
      intro t ht
      induction ht with
      | refl => exact hz
      | tail _ hst ih => exact hcl _ ih hst
    exact hy (hreach y (hconn z y))
  have hgood : ∀ n, Ctx.Good out (Kseq out v n) := by
    intro n
    induction n with
    | zero => exact ⟨hv3, Or.inl ⟨v, rfl⟩⟩
    | succ n ih => exact C.good_front ih
  apply endgame (Kseq out v) (front out) (fun n => rfl) (W : ℤ)
  · intro n
    obtain ⟨u, hu⟩ := C.good_center (hgood n)
    exact ⟨u, fun x hx => hW u x (hu hx)⟩
  · intro n x hx
    have hx' : x ∈ front out (Kseq out v n) := hx
    simp only [front, Finset.mem_sdiff, Finset.mem_biUnion] at hx'
    obtain ⟨⟨y, hy, hxy⟩, -⟩ := hx'
    exact ⟨y, hy, hW y x hxy⟩
  · intro n
    exact Finset.card_pos.mp (by rw [(hgood n).1]; norm_num)
  · intro z
    have hr : ∀ t, Relation.ReflTransGen (fun i j => j ∈ out i) v t →
        t = v ∨ ∃ n, t ∈ Kseq out v n := by
      intro t ht
      induction ht with
      | refl => exact Or.inl rfl
      | @tail y t _ hyt ih =>
        rcases ih with rfl | ⟨n, hn⟩
        · exact Or.inr ⟨0, hyt⟩
        · by_cases ht' : t ∈ Kseq out v n
          · exact Or.inr ⟨n, ht'⟩
          · refine Or.inr ⟨n + 1, ?_⟩
            show t ∈ front out (Kseq out v n)
            simp only [front, Finset.mem_sdiff, Finset.mem_biUnion]
            exact ⟨⟨y, hn, hyt⟩, ht'⟩
    exact hr z (hconn v z)
