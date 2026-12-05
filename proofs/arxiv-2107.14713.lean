import OMAStatements.S_arxiv_2107_14713

namespace CrownPf
open OMA.S_arxiv_2107_14713 Finset

variable {n : ℕ}

def star (E : Finset (Finset (Fin n))) (v : Fin n) : Finset (Finset (Fin n)) :=
  E.filter (fun f => v ∈ f)

lemma mem_star {E : Finset (Finset (Fin n))} {v : Fin n} {f : Finset (Fin n)} :
    f ∈ star E v ↔ f ∈ E ∧ v ∈ f := by
  simp [star]

lemma eq_of_two {E : Finset (Finset (Fin n))} (hL : IsLinear3 E) {f g : Finset (Fin n)}
    (hf : f ∈ E) (hg : g ∈ E) {u v : Fin n} (huv : u ≠ v) (hu : u ∈ f) (hv : v ∈ f)
    (hu' : u ∈ g) (hv' : v ∈ g) : f = g := by
  by_contra h
  have h1 := hL.2 f hf g hg h
  have h2 : ({u, v} : Finset (Fin n)) ⊆ f ∩ g := by
    intro t ht
    rw [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact mem_inter.2 ⟨hu, hu'⟩
    · exact mem_inter.2 ⟨hv, hv'⟩
  have h3 := card_le_card h2
  rw [card_pair huv] at h3
  omega

lemma nmem_of {E : Finset (Finset (Fin n))} (hL : IsLinear3 E) {e g : Finset (Fin n)}
    (he : e ∈ E) (hg : g ∈ E) (hne : g ≠ e) {u v : Fin n} (huv : u ≠ v) (hu : u ∈ e)
    (hv : v ∈ e) (hug : u ∈ g) : v ∉ g := fun hvg => hne (eq_of_two hL hg he huv hug hvg hu hv)

lemma crown_of {E : Finset (Finset (Fin n))} {b j1 j2 j3 : Finset (Fin n)}
    (hb : b ∈ E) (h1 : j1 ∈ E) (h2 : j2 ∈ E) (h3 : j3 ∈ E)
    (d12 : Disjoint j1 j2) (d13 : Disjoint j1 j3) (d23 : Disjoint j2 j3)
    {u1 u2 u3 : Fin n} (hb1 : u1 ∈ b) (hj1 : u1 ∈ j1) (hb2 : u2 ∈ b) (hj2 : u2 ∈ j2)
    (hb3 : u3 ∈ b) (hj3 : u3 ∈ j3) : HasCrown E :=
  ⟨j1, h1, j2, h2, j3, h3, b, hb, d12, d13, d23, ⟨u1, mem_inter.2 ⟨hj1, hb1⟩⟩,
    ⟨u2, mem_inter.2 ⟨hj2, hb2⟩⟩, ⟨u3, mem_inter.2 ⟨hj3, hb3⟩⟩⟩

lemma pick {E : Finset (Finset (Fin n))} (hL : IsLinear3 E) (p : Fin n)
    (S : Finset (Finset (Fin n))) (hS : ∀ f ∈ S, f ∈ E ∧ p ∈ f)
    (T : Finset (Fin n)) (hp : p ∉ T) (hlt : T.card < S.card) :
    ∃ f ∈ S, Disjoint f T := by
  classical
  by_contra hcon
  push_neg at hcon
  have key : ∀ f ∈ S, ∃ t ∈ T, t ∈ f := by
    intro f hf
    have := hcon f hf
    rw [Finset.not_disjoint_iff] at this
    obtain ⟨t, h1, h2⟩ := this
    exact ⟨t, h2, h1⟩
  have hsub : S ⊆ T.biUnion (fun t => S.filter (fun f => t ∈ f)) := by
    intro f hf
    obtain ⟨t, ht, htf⟩ := key f hf
    exact mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨hf, htf⟩⟩
  have hle : ∀ t ∈ T, (S.filter (fun f => t ∈ f)).card ≤ 1 := by
    intro t ht
    apply Finset.card_le_one.2
    intro f1 hf1 f2 hf2
    rw [mem_filter] at hf1 hf2
    have hne : p ≠ t := fun h => hp (h ▸ ht)
    exact eq_of_two hL (hS f1 hf1.1).1 (hS f2 hf2.1).1 hne (hS f1 hf1.1).2 hf1.2
      (hS f2 hf2.1).2 hf2.2
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := T) (t := fun t => S.filter (fun f => t ∈ f))
  have h3 : ∑ t ∈ T, (S.filter (fun f => t ∈ f)).card ≤ ∑ t ∈ T, 1 := sum_le_sum hle
  rw [sum_const, smul_eq_mul, mul_one] at h3
  omega

lemma disj_of_erase {f j : Finset (Fin n)} {x : Fin n} (h : Disjoint f (j.erase x))
    (hx : x ∉ f) : Disjoint f j := by
  rw [Finset.disjoint_left] at *
  intro t htf htj
  exact h htf (mem_erase.2 ⟨fun h' => hx (h' ▸ htf), htj⟩)

lemma disj_of_union_erase {f j k : Finset (Fin n)} {x y : Fin n}
    (h : Disjoint f (j.erase x ∪ k.erase y)) (hx : x ∉ f) (hy : y ∉ f) :
    Disjoint f j ∧ Disjoint f k := by
  rw [Finset.disjoint_union_right] at h
  exact ⟨disj_of_erase h.1 hx, disj_of_erase h.2 hy⟩

lemma card_erase3 {E : Finset (Finset (Fin n))} (hL : IsLinear3 E) {f : Finset (Fin n)}
    (hf : f ∈ E) {x : Fin n} (hx : x ∈ f) : (f.erase x).card = 2 := by
  rw [card_erase_of_mem hx, hL.1 f hf]

lemma card_union_erase_le {E : Finset (Finset (Fin n))} (hL : IsLinear3 E)
    {f g : Finset (Fin n)} (hf : f ∈ E) (hg : g ∈ E) {x y : Fin n} (hx : x ∈ f) (hy : y ∈ g) :
    (f.erase x ∪ g.erase y).card ≤ 4 := by
  have := card_union_le (f.erase x) (g.erase y)
  rw [card_erase3 hL hf hx, card_erase3 hL hg hy] at this
  exact this

lemma star_erase_card {E : Finset (Finset (Fin n))} {e : Finset (Fin n)} (he : e ∈ E)
    {x : Fin n} (hx : x ∈ e) : ((star E x).erase e).card = (star E x).card - 1 :=
  card_erase_of_mem (mem_star.2 ⟨he, hx⟩)

lemma greedy {E : Finset (Finset (Fin n))} (hL : IsLinear3 E) {e : Finset (Fin n)}
    (he : e ∈ E) {x y z : Fin n} (hx : x ∈ e) (hy : y ∈ e) (hz : z ∈ e)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (dx : 2 ≤ (star E x).card) (dy : 4 ≤ (star E y).card) (dz : 6 ≤ (star E z).card) :
    HasCrown E := by
  have hX := star_erase_card he hx
  have hY := star_erase_card he hy
  have hZ := star_erase_card he hz
  obtain ⟨e1, he1⟩ : ((star E x).erase e).Nonempty := by
    rw [← card_pos]; omega
  rw [mem_erase, mem_star] at he1
  obtain ⟨hne1, he1E, hxe1⟩ := he1
  have hye1 : y ∉ e1 := nmem_of hL he he1E hne1 hxy hx hy hxe1
  have hze1 : z ∉ e1 := nmem_of hL he he1E hne1 hxz hx hz hxe1
  have hSy : ∀ f ∈ (star E y).erase e, f ∈ E ∧ y ∈ f := by
    intro f hf; rw [mem_erase, mem_star] at hf; exact hf.2
  obtain ⟨e2, he2, hd2⟩ := pick hL y ((star E y).erase e) hSy (e1.erase x)
    (fun h => hye1 (mem_of_mem_erase h)) (by rw [card_erase3 hL he1E hxe1]; omega)
  rw [mem_erase, mem_star] at he2
  obtain ⟨hne2, he2E, hye2⟩ := he2
  have hxe2 : x ∉ e2 := nmem_of hL he he2E hne2 hxy.symm hy hx hye2
  have hze2 : z ∉ e2 := nmem_of hL he he2E hne2 hyz hy hz hye2
  have d21 : Disjoint e2 e1 := disj_of_erase hd2 hxe2
  have hSz : ∀ f ∈ (star E z).erase e, f ∈ E ∧ z ∈ f := by
    intro f hf; rw [mem_erase, mem_star] at hf; exact hf.2
  obtain ⟨e3, he3, hd3⟩ := pick hL z ((star E z).erase e) hSz (e1.erase x ∪ e2.erase y)
    (by
      intro h
      rcases mem_union.1 h with h | h
      · exact hze1 (mem_of_mem_erase h)
      · exact hze2 (mem_of_mem_erase h))
    (by have := card_union_erase_le hL he1E he2E hxe1 hye2; omega)
  rw [mem_erase, mem_star] at he3
  obtain ⟨hne3, he3E, hze3⟩ := he3
  have hxe3 : x ∉ e3 := nmem_of hL he he3E hne3 hxz.symm hz hx hze3
  have hye3 : y ∉ e3 := nmem_of hL he he3E hne3 hyz.symm hz hy hze3
  obtain ⟨d31, d32⟩ := disj_of_union_erase hd3 hxe3 hye3
  exact crown_of he he1E he2E he3E d21.symm d31.symm d32.symm hx hxe1 hy hye2 hz hze3

lemma double_count (E : Finset (Finset (Fin n))) :
    ∑ f ∈ E, ∑ v ∈ f, (1 / ((star E v).card : ℚ)) = ((E.biUnion id).card : ℚ) := by
  rw [Finset.sum_comm' (t' := E.biUnion id) (s' := fun v => star E v)]
  · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.sum_const, nsmul_eq_mul]
    have : (star E v).card ≠ 0 := by
      rw [mem_biUnion] at hv
      obtain ⟨f, hf, hvf⟩ := hv
      exact (card_pos.2 ⟨f, mem_star.2 ⟨hf, hvf⟩⟩).ne'
    rw [mul_one_div, div_self (by exact_mod_cast this), Nat.cast_one]
  · intro f v
    simp only [mem_star, mem_biUnion, id]
    constructor
    · rintro ⟨hf, hv⟩; exact ⟨⟨hf, hv⟩, f, hf, hv⟩
    · rintro ⟨⟨hf, hv⟩, _⟩; exact ⟨hf, hv⟩

def G3 (p q r : ℕ) : Prop := 2 ≤ p ∧ 4 ≤ q ∧ 6 ≤ r

lemma arith6 (p q r : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 6 ≤ r)
    (h : (1 : ℚ) / p + 1 / q + 1 / r < 2 / 3) : G3 p q r ∨ G3 q p r := by
  have hr0 : (0 : ℚ) ≤ (r : ℚ)⁻¹ := by positivity
  have hq0 : (0 : ℚ) ≤ (q : ℚ)⁻¹ := by positivity
  have hp0 : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
  rw [one_div, one_div, one_div] at h
  rcases lt_or_ge p 4 with hp4 | hp4
  · rcases lt_or_ge q 4 with hq4 | hq4
    · exfalso
      interval_cases p <;> interval_cases q <;> norm_num at h <;> linarith
    · rcases lt_or_ge p 2 with hp2 | hp2
      · exfalso; interval_cases p; norm_num at h; linarith
      · left; exact ⟨hp2, hq4, hr⟩
  · rcases lt_or_ge q 2 with hq2 | hq2
    · exfalso; interval_cases q; norm_num at h; linarith
    · right; exact ⟨hq2, hp4, hr⟩

lemma arith (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : (1 : ℚ) / a + 1 / b + 1 / c < 2 / 3) :
    G3 a b c ∨ G3 b a c ∨ G3 a c b ∨ G3 c a b ∨ G3 b c a ∨ G3 c b a ∨
      (4 ≤ a ∧ a ≤ 5 ∧ 4 ≤ b ∧ b ≤ 5 ∧ 4 ≤ c ∧ c ≤ 5 ∧ 14 ≤ a + b + c) := by
  rcases le_or_gt 6 c with hc6 | hc6
  · rcases arith6 a b c ha hb hc6 h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  rcases le_or_gt 6 b with hb6 | hb6
  · rcases arith6 a c b ha hc hb6 (by linarith) with h1 | h1
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  rcases le_or_gt 6 a with ha6 | ha6
  · rcases arith6 b c a hb hc ha6 (by linarith) with h1 | h1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
  right; right; right; right; right; right
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    first | (exfalso; norm_num at h; done) | (simp)

lemma linear_mono {E E' : Finset (Finset (Fin n))} (h : E' ⊆ E) (hL : IsLinear3 E) :
    IsLinear3 E' :=
  ⟨fun e he => hL.1 e (h he), fun e he f hf hne => hL.2 e (h he) f (h hf) hne⟩

lemma crown_mono {E E' : Finset (Finset (Fin n))} (h : E' ⊆ E) (hC : HasCrown E') :
    HasCrown E := by
  obtain ⟨e1, h1, e2, h2, e3, h3, b, hb, rest⟩ := hC
  exact ⟨e1, h h1, e2, h h2, e3, h h3, b, h hb, rest⟩

end CrownPf
namespace CrownPf
open OMA.S_arxiv_2107_14713 Finset

variable {n : ℕ}

lemma mem_se {E : Finset (Finset (Fin n))} {e f : Finset (Fin n)} {v : Fin n} :
    f ∈ (star E v).erase e ↔ f ≠ e ∧ f ∈ E ∧ v ∈ f := by
  rw [mem_erase, mem_star]

lemma three_of_mem {f : Finset (Fin n)} (hf : f.card = 3) {v : Fin n} (hv : v ∈ f) :
    ∃ a b, a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ f = {v, a, b} := by
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.1 hf
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨q, r, hqr, hpq.symm, hpr.symm, rfl⟩
  · exact ⟨p, r, hpr, hpq, hqr.symm, by ext; simp; tauto⟩
  · exact ⟨p, q, hpq, hpr, hqr, by ext; simp; tauto⟩

lemma three_of_mem2 {f : Finset (Fin n)} (hf : f.card = 3) {v u : Fin n} (hv : v ∈ f)
    (hu : u ∈ f) (hvu : v ≠ u) : ∃ w, w ≠ v ∧ w ≠ u ∧ f = {v, u, w} := by
  obtain ⟨a, b, hab, hav, hbv, rfl⟩ := three_of_mem hf hv
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · exact absurd rfl hvu
  · exact ⟨b, hbv, hab.symm, rfl⟩
  · exact ⟨a, hav, hab, by ext; simp; tauto⟩

lemma eq_three {f : Finset (Fin n)} (hf : f.card = 3) {a b c : Fin n} (ha : a ∈ f) (hb : b ∈ f)
    (hc : c ∈ f) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : f = {a, b, c} := by
  symm
  apply eq_of_subset_of_card_le
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · rw [hf, card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]

lemma no_four {f : Finset (Fin n)} (hf : f.card = 3) {a b c d : Fin n} (ha : a ∈ f)
    (hb : b ∈ f) (hc : c ∈ f) (hd : d ∈ f) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  have hs : ({a, b, c, d} : Finset (Fin n)) ⊆ f := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have h := card_le_card hs
  rw [card_insert_of_notMem (by simp [hab, hac, had]),
    card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd] at h
  omega

lemma ne_via {E : Finset (Finset (Fin n))} (hL : IsLinear3 E) {F G : Finset (Fin n)}
    (hF : F ∈ E) (hG : G ∈ E) (hFG : F ≠ G) {t u v : Fin n} (htF : t ∈ F) (htG : t ∈ G)
    (huF : u ∈ F) (hvG : v ∈ G) (hut : u ≠ t) : u ≠ v := by
  rintro rfl
  exact hFG (eq_of_two hL hF hG hut huF htF hvG htG)

lemma claim1 {E : Finset (Finset (Fin n))} (hL : IsLinear3 E) (hC : ¬ HasCrown E)
    {e : Finset (Fin n)} (he : e ∈ E) {x y z : Fin n} (hx : x ∈ e) (hy : y ∈ e) (hz : z ∈ e)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (dX : 3 ≤ ((star E x).erase e).card) (dZ : 4 ≤ ((star E z).erase e).card)
    {a : Finset (Fin n)} (ha : a ∈ (star E y).erase e) {w : Fin n} (hw : w ∈ a) (hwy : w ≠ y) :
    ∃ b ∈ (star E z).erase e, w ∈ b := by
  by_contra hno
  push_neg at hno
  rw [mem_se] at ha
  obtain ⟨hae, haE, hya⟩ := ha
  have hxa : x ∉ a := nmem_of hL he haE hae hxy.symm hy hx hya
  have hza : z ∉ a := nmem_of hL he haE hae hyz hy hz hya
  obtain ⟨e2, he2, hd2⟩ := pick hL x ((star E x).erase e) (fun f hf => ⟨(mem_se.1 hf).2.1, (mem_se.1 hf).2.2⟩) (a.erase y) (fun h => hxa (mem_of_mem_erase h))
    (by rw [card_erase3 hL haE hya]; omega)
  rw [mem_se] at he2
  obtain ⟨hne2, he2E, hxe2⟩ := he2
  have hye2 : y ∉ e2 := nmem_of hL he he2E hne2 hxy hx hy hxe2
  have hze2 : z ∉ e2 := nmem_of hL he he2E hne2 hxz hx hz hxe2
  have d2a : Disjoint e2 a := disj_of_erase hd2 hye2
  have hwa' : w ∈ a.erase y := mem_erase.2 ⟨hwy, hw⟩
  have hc1 : ((a.erase y).erase w).card = 1 := by
    rw [card_erase_of_mem hwa', card_erase3 hL haE hya]
  obtain ⟨e3, he3, hd3⟩ := pick hL z ((star E z).erase e)
    (fun f hf => ⟨(mem_se.1 hf).2.1, (mem_se.1 hf).2.2⟩) ((a.erase y).erase w ∪ e2.erase x)
    (by
      intro h
      rcases mem_union.1 h with h | h
      · exact hza (mem_of_mem_erase (mem_of_mem_erase h))
      · exact hze2 (mem_of_mem_erase h))
    (by
      have := card_union_le ((a.erase y).erase w) (e2.erase x)
      rw [hc1, card_erase3 hL he2E hxe2] at this
      omega)
  have hno3 := hno e3 he3
  rw [mem_se] at he3
  obtain ⟨hne3, he3E, hze3⟩ := he3
  have hxe3 : x ∉ e3 := nmem_of hL he he3E hne3 hxz.symm hz hx hze3
  have hye3 : y ∉ e3 := nmem_of hL he he3E hne3 hyz.symm hz hy hze3
  rw [disjoint_union_right] at hd3
  have d3a : Disjoint e3 a := by
    rw [disjoint_left]
    intro t ht3 hta
    have hty : t ≠ y := fun h => hye3 (h ▸ ht3)
    have htw : t ≠ w := fun h => hno3 (h ▸ ht3)
    exact disjoint_left.1 hd3.1 ht3 (mem_erase.2 ⟨htw, mem_erase.2 ⟨hty, hta⟩⟩)
  have d32 : Disjoint e3 e2 := disj_of_erase hd3.2 hxe3
  exact hC (crown_of he he2E haE he3E d2a d32.symm d3a.symm hx hxe2 hy hya hz hze3)

lemma stepD {E : Finset (Finset (Fin n))} (hL : IsLinear3 E) (hC : ¬ HasCrown E)
    {e : Finset (Fin n)} (he : e ∈ E) {x y z : Fin n} (hx : x ∈ e) (hy : y ∈ e) (hz : z ∈ e)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (dX : 3 ≤ ((star E x).erase e).card) (dY : 4 ≤ ((star E y).erase e).card)
    (dZ : 4 ≤ ((star E z).erase e).card)
    {c : Finset (Fin n)} (hc : c ∈ (star E x).erase e) {u1 u2 : Fin n} (hu1 : u1 ∈ c)
    (hu2 : u2 ∈ c) (hu12 : u1 ≠ u2) (hu1x : u1 ≠ x) (hu2x : u2 ≠ x)
    {A : Finset (Fin n)} (hA : A ∈ (star E y).erase e) (hu1A : u1 ∈ A) {v : Fin n}
    (hvA : v ∈ A) (hvy : v ≠ y) (hvu1 : v ≠ u1)
    {B : Finset (Fin n)} (hB : B ∈ (star E z).erase e) (hu2B : u2 ∈ B) : v ∈ B := by
  classical
  obtain ⟨A2, hA2, hu2A2⟩ :=
    claim1 hL hC he hz hx hy hxz.symm hyz.symm hxy (by omega) dY hc hu2 hu2x
  obtain ⟨B', hB', hvB'⟩ := claim1 hL hC he hx hy hz hxy hxz hyz dX dZ hA hvA hvy
  by_cases hBB : B' = B
  · exact hBB ▸ hvB'
  exfalso
  have hc' := hc
  rw [mem_se] at hc'
  obtain ⟨hce, hcE, hxc⟩ := hc'
  have hA' := hA
  rw [mem_se] at hA'
  obtain ⟨hAe, hAE, hyA⟩ := hA'
  have hA2' := hA2
  rw [mem_se] at hA2'
  obtain ⟨hA2e, hA2E, hyA2⟩ := hA2'
  have hB'' := hB'
  rw [mem_se] at hB''
  obtain ⟨hB'e, hB'E, hzB'⟩ := hB''
  have hB0 := hB
  rw [mem_se] at hB0
  obtain ⟨hBe, hBE, hzB⟩ := hB0
  have hyc : y ∉ c := nmem_of hL he hcE hce hxy hx hy hxc
  have hzc : z ∉ c := nmem_of hL he hcE hce hxz hx hz hxc
  have hzA : z ∉ A := nmem_of hL he hAE hAe hyz hy hz hyA
  have hxB' : x ∉ B' := nmem_of hL he hB'E hB'e hxz.symm hz hx hzB'
  have hyB' : y ∉ B' := nmem_of hL he hB'E hB'e hyz.symm hz hy hzB'
  have hu1y : u1 ≠ y := fun h => hyc (h ▸ hu1)
  have hu2y : u2 ≠ y := fun h => hyc (h ▸ hu2)
  have hu2z : u2 ≠ z := fun h => hzc (h ▸ hu2)
  have hceq : c = {x, u1, u2} := eq_three (hL.1 c hcE) hxc hu1 hu2 hu1x.symm hu2x.symm hu12
  -- the two remaining y-edges
  have hcard : 1 < ((((star E y).erase e).erase A).erase A2).card := by
    have h1 := pred_card_le_card_erase (s := (star E y).erase e) (a := A)
    have h2 := pred_card_le_card_erase (s := ((star E y).erase e).erase A) (a := A2)
    omega
  obtain ⟨a3, ha3, a4, ha4, h34⟩ := one_lt_card.1 hcard
  have yedge : ∀ a ∈ (((star E y).erase e).erase A).erase A2,
      a ∈ E ∧ y ∈ a ∧ Disjoint a c ∧ ¬ Disjoint a B' := by
    intro a ha
    rw [mem_erase, mem_erase, mem_se] at ha
    obtain ⟨haA2, haA, hae, haE, hya⟩ := ha
    have hxa : x ∉ a := nmem_of hL he haE hae hxy.symm hy hx hya
    have hu1a : u1 ∉ a := fun h => haA (eq_of_two hL haE hAE hu1y.symm hya h hyA hu1A)
    have hu2a : u2 ∉ a := fun h => haA2 (eq_of_two hL haE hA2E hu2y.symm hya h hyA2 hu2A2)
    have hdac : Disjoint a c := by
      rw [hceq, disjoint_left]
      intro t hta htc
      simp only [mem_insert, mem_singleton] at htc
      rcases htc with rfl | rfl | rfl
      · exact hxa hta
      · exact hu1a hta
      · exact hu2a hta
    refine ⟨haE, hya, hdac, ?_⟩
    intro hdaB
    have hu1B' : u1 ∉ B' := by
      intro h
      have := eq_of_two hL hAE hB'E hvu1.symm hu1A hvA h hvB'
      exact hzA (this ▸ hzB')
    have hu2B' : u2 ∉ B' := fun h => hBB (eq_of_two hL hB'E hBE hu2z.symm hzB' h hzB hu2B)
    have hdcB : Disjoint c B' := by
      rw [hceq, disjoint_left]
      intro t htc htB
      simp only [mem_insert, mem_singleton] at htc
      rcases htc with rfl | rfl | rfl
      · exact hxB' htB
      · exact hu1B' htB
      · exact hu2B' htB
    exact hC (crown_of he hcE haE hB'E hdac.symm hdcB hdaB hx hxc hy hya hz hzB')
  obtain ⟨ha3E, hya3, -, hn3⟩ := yedge a3 ha3
  obtain ⟨ha4E, hya4, -, hn4⟩ := yedge a4 ha4
  rw [not_disjoint_iff] at hn3 hn4
  obtain ⟨q3, hq3a, hq3B⟩ := hn3
  obtain ⟨q4, hq4a, hq4B⟩ := hn4
  have ha3A : a3 ≠ A := by
    rw [mem_erase, mem_erase] at ha3; exact ha3.2.1
  have ha4A : a4 ≠ A := by
    rw [mem_erase, mem_erase] at ha4; exact ha4.2.1
  have hzv : z ≠ v := fun h => hzA (h ▸ hvA)
  have hzq3 : z ≠ q3 := fun h => (nmem_of hL he ha3E
    (by rw [mem_erase, mem_erase, mem_se] at ha3; exact ha3.2.2.1) hyz hy hz hya3) (h ▸ hq3a)
  have hzq4 : z ≠ q4 := fun h => (nmem_of hL he ha4E
    (by rw [mem_erase, mem_erase, mem_se] at ha4; exact ha4.2.2.1) hyz hy hz hya4) (h ▸ hq4a)
  have hvq3 : v ≠ q3 := fun h => ha3A (eq_of_two hL ha3E hAE hvy.symm hya3 (h ▸ hq3a) hyA hvA)
  have hvq4 : v ≠ q4 := fun h => ha4A (eq_of_two hL ha4E hAE hvy.symm hya4 (h ▸ hq4a) hyA hvA)
  by_cases hq : q3 = q4
  · have hq3y : q3 ≠ y := fun h => hyB' (h ▸ hq3B)
    exact h34 (eq_of_two hL ha3E ha4E hq3y.symm hya3 hq3a hya4 (hq ▸ hq4a))
  · exact no_four (hL.1 B' hB'E) hzB' hvB' hq3B hq4B hzv hzq3 hzq4 hvq3 hvq4 hq

end CrownPf
namespace CrownPf
open OMA.S_arxiv_2107_14713 Finset

variable {n : ℕ}

lemma two_in {E : Finset (Finset (Fin n))} (hL : IsLinear3 E) {f F : Finset (Fin n)}
    (hf : f ∈ E) (hF : F ∈ E) {a b q : Fin n} (hab : a ≠ b) (ha : a ∈ f) (hb : b ∈ f)
    (ha' : a ∈ F) (hb' : b ∈ F) (hq : q ∈ F) (hqf : q ∉ f) : False := by
  have := eq_of_two hL hf hF hab ha hb ha' hb'
  subst this
  exact hqf hq

lemma pick_g {f G1 G2 : Finset (Fin n)} {z a1 a2 b1 b2 : Fin n} (h1 : G1 = {z, a1, a2})
    (h2 : G2 = {z, b1, b2}) (hz : z ∉ f) (h11 : a1 ∈ f → b1 ∈ f → False)
    (h12 : a1 ∈ f → b2 ∈ f → False) (h21 : a2 ∈ f → b1 ∈ f → False)
    (h22 : a2 ∈ f → b2 ∈ f → False) : Disjoint f G1 ∨ Disjoint f G2 := by
  subst h1 h2
  simp only [disjoint_insert_right, disjoint_singleton_right]
  by_cases ha1 : a1 ∈ f
  · exact Or.inr ⟨hz, h11 ha1, h12 ha1⟩
  by_cases ha2 : a2 ∈ f
  · exact Or.inr ⟨hz, h21 ha2, h22 ha2⟩
  exact Or.inl ⟨hz, ha1, ha2⟩

lemma bad {E : Finset (Finset (Fin n))} (hL : IsLinear3 E) (hC : ¬ HasCrown E)
    {e : Finset (Fin n)} (he : e ∈ E) {x y z : Fin n} (hx : x ∈ e) (hy : y ∈ e) (hz : z ∈ e)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (dx : 4 ≤ (star E x).card) (dy : (star E y).card = 5) (dz : (star E z).card = 5) :
    ∃ S : Finset (Fin n), S ⊆ E.biUnion id ∧ 9 ≤ S.card ∧ x ∈ S ∧
      ∀ f ∈ E, (f ∩ S).Nonempty → (x ∈ f ∨ y ∈ f ∨ z ∈ f) := by
  classical
  have hXc : 3 ≤ ((star E x).erase e).card := by rw [star_erase_card he hx]; omega
  have hYc : ((star E y).erase e).card = 4 := by rw [star_erase_card he hy, dy]
  have hZc : ((star E z).erase e).card = 4 := by rw [star_erase_card he hz, dz]
  have d_x_y := hxy
  have d_x_z := hxz
  have d_y_z := hyz
  have hE_e := he
  have hm_x_e := hx
  have hm_y_e := hy
  have hm_z_e := hz
  have heeq : e = {x, y, z} := eq_three (hL.1 e he) hx hy hz hxy hxz hyz
  obtain ⟨c0, hX_c0⟩ := card_pos.1 (by omega : 0 < ((star E x).erase e).card)
  obtain ⟨hFe_c0, hE_c0, hm_x_c0⟩ := mem_se.1 hX_c0
  obtain ⟨c1, c2, d_c1_c2, hc1x, hc2x, hc0eq⟩ := three_of_mem (hL.1 c0 hE_c0) hm_x_c0
  have d_x_c1 := hc1x.symm
  have d_x_c2 := hc2x.symm
  have hm_c1_c0 : c1 ∈ c0 := by rw [hc0eq]; simp
  have hm_c2_c0 : c2 ∈ c0 := by rw [hc0eq]; simp
  have hn_y_c0 : y ∉ c0 := nmem_of hL he hE_c0 hFe_c0 hxy hx hy hm_x_c0
  have hn_z_c0 : z ∉ c0 := nmem_of hL he hE_c0 hFe_c0 hxz hx hz hm_x_c0
  have d_y_c1 : y ≠ c1 := (ne_of_mem_of_not_mem hm_c1_c0 hn_y_c0).symm
  have d_y_c2 : y ≠ c2 := (ne_of_mem_of_not_mem hm_c2_c0 hn_y_c0).symm
  obtain ⟨A1, hY_A1, hm_c1_A1⟩ := claim1 hL hC he hz hx hy hxz.symm hyz.symm hxy (by omega) (by omega) hX_c0 hm_c1_c0 hc1x
  obtain ⟨hFe_A1, hE_A1, hm_y_A1⟩ := mem_se.1 hY_A1
  obtain ⟨p1, hpy_p1, hpc_p1, hA1eq⟩ := three_of_mem2 (hL.1 A1 hE_A1) hm_y_A1 hm_c1_A1 d_y_c1
  have d_y_p1 := hpy_p1.symm
  have d_c1_p1 := hpc_p1.symm
  have hm_p1_A1 : p1 ∈ A1 := by rw [hA1eq]; simp
  obtain ⟨A2, hY_A2, hm_c2_A2⟩ := claim1 hL hC he hz hx hy hxz.symm hyz.symm hxy (by omega) (by omega) hX_c0 hm_c2_c0 hc2x
  obtain ⟨hFe_A2, hE_A2, hm_y_A2⟩ := mem_se.1 hY_A2
  obtain ⟨p2, hpy_p2, hpc_p2, hA2eq⟩ := three_of_mem2 (hL.1 A2 hE_A2) hm_y_A2 hm_c2_A2 d_y_c2
  have d_y_p2 := hpy_p2.symm
  have d_c2_p2 := hpc_p2.symm
  have hm_p2_A2 : p2 ∈ A2 := by rw [hA2eq]; simp
  obtain ⟨B1, hZ_B1, hm_c1_B1⟩ := claim1 hL hC he hx hy hz hxy hxz hyz (by omega) (by omega) hY_A1 hm_c1_A1 (d_y_c1).symm
  obtain ⟨hFe_B1, hE_B1, hm_z_B1⟩ := mem_se.1 hZ_B1
  obtain ⟨B2, hZ_B2, hm_c2_B2⟩ := claim1 hL hC he hx hy hz hxy hxz hyz (by omega) (by omega) hY_A2 hm_c2_A2 (d_y_c2).symm
  obtain ⟨hFe_B2, hE_B2, hm_z_B2⟩ := mem_se.1 hZ_B2
  have hm_p1_B2 : p1 ∈ B2 := stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hX_c0 hm_c1_c0 hm_c2_c0 d_c1_c2 hc1x hc2x hY_A1 hm_c1_A1 hm_p1_A1 hpy_p1 hpc_p1 hZ_B2 hm_c2_B2
  have hm_p2_B1 : p2 ∈ B1 := stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hX_c0 hm_c2_c0 hm_c1_c0 d_c1_c2.symm hc2x hc1x hY_A2 hm_c2_A2 hm_p2_A2 hpy_p2 hpc_p2 hZ_B1 hm_c1_B1
  have hn_x_A1 : x ∉ A1 := nmem_of hL he hE_A1 hFe_A1 (d_x_y).symm hm_y_e hm_x_e hm_y_A1
  have hn_z_A1 : z ∉ A1 := nmem_of hL he hE_A1 hFe_A1 d_y_z hm_y_e hm_z_e hm_y_A1
  have hn_x_A2 : x ∉ A2 := nmem_of hL he hE_A2 hFe_A2 (d_x_y).symm hm_y_e hm_x_e hm_y_A2
  have hn_z_A2 : z ∉ A2 := nmem_of hL he hE_A2 hFe_A2 d_y_z hm_y_e hm_z_e hm_y_A2
  have hn_x_B1 : x ∉ B1 := nmem_of hL he hE_B1 hFe_B1 (d_x_z).symm hm_z_e hm_x_e hm_z_B1
  have hn_y_B1 : y ∉ B1 := nmem_of hL he hE_B1 hFe_B1 (d_y_z).symm hm_z_e hm_y_e hm_z_B1
  have hn_x_B2 : x ∉ B2 := nmem_of hL he hE_B2 hFe_B2 (d_x_z).symm hm_z_e hm_x_e hm_z_B2
  have hn_y_B2 : y ∉ B2 := nmem_of hL he hE_B2 hFe_B2 (d_y_z).symm hm_z_e hm_y_e hm_z_B2
  have ne_A1_A2 : A1 ≠ A2 := fun h => two_in hL hE_A1 hE_c0 d_c1_c2 hm_c1_A1 (by rw [h]; exact hm_c2_A2) hm_c1_c0 hm_c2_c0 hm_x_c0 hn_x_A1
  have ne_B1_B2 : B1 ≠ B2 := fun h => two_in hL hE_B1 hE_c0 d_c1_c2 hm_c1_B1 (by rw [h]; exact hm_c2_B2) hm_c1_c0 hm_c2_c0 hm_x_c0 hn_x_B1
  obtain ⟨a3, a4, ne_a3_a4, hY34⟩ := card_eq_two.1 (by rw [card_erase_of_mem (mem_erase.2 ⟨(ne_A1_A2).symm, hY_A2⟩), card_erase_of_mem hY_A1, hYc] : ((((star E y).erase e).erase A1).erase A2).card = 2)
  have ha3mem : a3 ∈ (((star E y).erase e).erase A1).erase A2 := by rw [hY34]; simp
  have ha4mem : a4 ∈ (((star E y).erase e).erase A1).erase A2 := by rw [hY34]; simp
  obtain ⟨ne_a3_A2, ha3m1⟩ := mem_erase.1 ha3mem
  obtain ⟨ne_a3_A1, hY_a3⟩ := mem_erase.1 ha3m1
  obtain ⟨ne_a4_A2, ha4m1⟩ := mem_erase.1 ha4mem
  obtain ⟨ne_a4_A1, hY_a4⟩ := mem_erase.1 ha4m1
  obtain ⟨hFe_a3, hE_a3, hm_y_a3⟩ := mem_se.1 hY_a3
  obtain ⟨hFe_a4, hE_a4, hm_y_a4⟩ := mem_se.1 hY_a4
  obtain ⟨b3, b4, ne_b3_b4, hZ34⟩ := card_eq_two.1 (by rw [card_erase_of_mem (mem_erase.2 ⟨(ne_B1_B2).symm, hZ_B2⟩), card_erase_of_mem hZ_B1, hZc] : ((((star E z).erase e).erase B1).erase B2).card = 2)
  have hb3mem : b3 ∈ (((star E z).erase e).erase B1).erase B2 := by rw [hZ34]; simp
  have hb4mem : b4 ∈ (((star E z).erase e).erase B1).erase B2 := by rw [hZ34]; simp
  obtain ⟨ne_b3_B2, hb3m1⟩ := mem_erase.1 hb3mem
  obtain ⟨ne_b3_B1, hZ_b3⟩ := mem_erase.1 hb3m1
  obtain ⟨ne_b4_B2, hb4m1⟩ := mem_erase.1 hb4mem
  obtain ⟨ne_b4_B1, hZ_b4⟩ := mem_erase.1 hb4m1
  obtain ⟨hFe_b3, hE_b3, hm_z_b3⟩ := mem_se.1 hZ_b3
  obtain ⟨hFe_b4, hE_b4, hm_z_b4⟩ := mem_se.1 hZ_b4
  have hn_x_a3 : x ∉ a3 := nmem_of hL he hE_a3 hFe_a3 (d_x_y).symm hm_y_e hm_x_e hm_y_a3
  have hn_z_a3 : z ∉ a3 := nmem_of hL he hE_a3 hFe_a3 d_y_z hm_y_e hm_z_e hm_y_a3
  have hn_x_a4 : x ∉ a4 := nmem_of hL he hE_a4 hFe_a4 (d_x_y).symm hm_y_e hm_x_e hm_y_a4
  have hn_z_a4 : z ∉ a4 := nmem_of hL he hE_a4 hFe_a4 d_y_z hm_y_e hm_z_e hm_y_a4
  have hn_x_b3 : x ∉ b3 := nmem_of hL he hE_b3 hFe_b3 (d_x_z).symm hm_z_e hm_x_e hm_z_b3
  have hn_y_b3 : y ∉ b3 := nmem_of hL he hE_b3 hFe_b3 (d_y_z).symm hm_z_e hm_y_e hm_z_b3
  have hn_x_b4 : x ∉ b4 := nmem_of hL he hE_b4 hFe_b4 (d_x_z).symm hm_z_e hm_x_e hm_z_b4
  have hn_y_b4 : y ∉ b4 := nmem_of hL he hE_b4 hFe_b4 (d_y_z).symm hm_z_e hm_y_e hm_z_b4
  have d_x_p1 : x ≠ p1 := (ne_of_mem_of_not_mem hm_p1_A1 hn_x_A1).symm
  have d_x_p2 : x ≠ p2 := (ne_of_mem_of_not_mem hm_p2_A2 hn_x_A2).symm
  have d_z_c1 : z ≠ c1 := (ne_of_mem_of_not_mem hm_c1_A1 hn_z_A1).symm
  have d_z_c2 : z ≠ c2 := (ne_of_mem_of_not_mem hm_c2_A2 hn_z_A2).symm
  have d_z_p1 : z ≠ p1 := (ne_of_mem_of_not_mem hm_p1_A1 hn_z_A1).symm
  have d_z_p2 : z ≠ p2 := (ne_of_mem_of_not_mem hm_p2_A2 hn_z_A2).symm
  have d_c1_p2 : c1 ≠ p2 := ne_via hL hE_A1 hE_A2 ne_A1_A2 hm_y_A1 hm_y_A2 hm_c1_A1 hm_p2_A2 (d_y_c1).symm
  have d_c2_p1 : c2 ≠ p1 := ne_via hL hE_A2 hE_A1 (ne_A1_A2).symm hm_y_A2 hm_y_A1 hm_c2_A2 hm_p1_A1 (d_y_c2).symm
  have d_p1_p2 : p1 ≠ p2 := ne_via hL hE_A1 hE_A2 ne_A1_A2 hm_y_A1 hm_y_A2 hm_p1_A1 hm_p2_A2 (d_y_p1).symm
  obtain ⟨s1, hs1m⟩ : (a3 ∩ b3).Nonempty := by
    rw [← not_disjoint_iff_nonempty_inter]
    intro hd
    exact hC (crown_of he hE_c0 hE_a3 hE_b3 (by rw [hc0eq]; simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hn_x_a3, nmem_of hL hE_A1 hE_a3 ne_a3_A1 d_y_c1 hm_y_A1 hm_c1_A1 hm_y_a3, nmem_of hL hE_A2 hE_a3 ne_a3_A2 d_y_c2 hm_y_A2 hm_c2_A2 hm_y_a3⟩) (by rw [hc0eq]; simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hn_x_b3, nmem_of hL hE_B1 hE_b3 ne_b3_B1 d_z_c1 hm_z_B1 hm_c1_B1 hm_z_b3, nmem_of hL hE_B2 hE_b3 ne_b3_B2 d_z_c2 hm_z_B2 hm_c2_B2 hm_z_b3⟩) hd hx hm_x_c0 hy hm_y_a3 hz hm_z_b3)
  obtain ⟨hm_s1_a3, hm_s1_b3⟩ := mem_inter.1 hs1m
  obtain ⟨s2, hs2m⟩ : (a3 ∩ b4).Nonempty := by
    rw [← not_disjoint_iff_nonempty_inter]
    intro hd
    exact hC (crown_of he hE_c0 hE_a3 hE_b4 (by rw [hc0eq]; simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hn_x_a3, nmem_of hL hE_A1 hE_a3 ne_a3_A1 d_y_c1 hm_y_A1 hm_c1_A1 hm_y_a3, nmem_of hL hE_A2 hE_a3 ne_a3_A2 d_y_c2 hm_y_A2 hm_c2_A2 hm_y_a3⟩) (by rw [hc0eq]; simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hn_x_b4, nmem_of hL hE_B1 hE_b4 ne_b4_B1 d_z_c1 hm_z_B1 hm_c1_B1 hm_z_b4, nmem_of hL hE_B2 hE_b4 ne_b4_B2 d_z_c2 hm_z_B2 hm_c2_B2 hm_z_b4⟩) hd hx hm_x_c0 hy hm_y_a3 hz hm_z_b4)
  obtain ⟨hm_s2_a3, hm_s2_b4⟩ := mem_inter.1 hs2m
  obtain ⟨s3, hs3m⟩ : (a4 ∩ b3).Nonempty := by
    rw [← not_disjoint_iff_nonempty_inter]
    intro hd
    exact hC (crown_of he hE_c0 hE_a4 hE_b3 (by rw [hc0eq]; simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hn_x_a4, nmem_of hL hE_A1 hE_a4 ne_a4_A1 d_y_c1 hm_y_A1 hm_c1_A1 hm_y_a4, nmem_of hL hE_A2 hE_a4 ne_a4_A2 d_y_c2 hm_y_A2 hm_c2_A2 hm_y_a4⟩) (by rw [hc0eq]; simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hn_x_b3, nmem_of hL hE_B1 hE_b3 ne_b3_B1 d_z_c1 hm_z_B1 hm_c1_B1 hm_z_b3, nmem_of hL hE_B2 hE_b3 ne_b3_B2 d_z_c2 hm_z_B2 hm_c2_B2 hm_z_b3⟩) hd hx hm_x_c0 hy hm_y_a4 hz hm_z_b3)
  obtain ⟨hm_s3_a4, hm_s3_b3⟩ := mem_inter.1 hs3m
  obtain ⟨s4, hs4m⟩ : (a4 ∩ b4).Nonempty := by
    rw [← not_disjoint_iff_nonempty_inter]
    intro hd
    exact hC (crown_of he hE_c0 hE_a4 hE_b4 (by rw [hc0eq]; simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hn_x_a4, nmem_of hL hE_A1 hE_a4 ne_a4_A1 d_y_c1 hm_y_A1 hm_c1_A1 hm_y_a4, nmem_of hL hE_A2 hE_a4 ne_a4_A2 d_y_c2 hm_y_A2 hm_c2_A2 hm_y_a4⟩) (by rw [hc0eq]; simp only [disjoint_insert_left, disjoint_singleton_left]; exact ⟨hn_x_b4, nmem_of hL hE_B1 hE_b4 ne_b4_B1 d_z_c1 hm_z_B1 hm_c1_B1 hm_z_b4, nmem_of hL hE_B2 hE_b4 ne_b4_B2 d_z_c2 hm_z_B2 hm_c2_B2 hm_z_b4⟩) hd hx hm_x_c0 hy hm_y_a4 hz hm_z_b4)
  obtain ⟨hm_s4_a4, hm_s4_b4⟩ := mem_inter.1 hs4m
  have d_x_s1 : x ≠ s1 := (ne_of_mem_of_not_mem hm_s1_a3 hn_x_a3).symm
  have d_x_s2 : x ≠ s2 := (ne_of_mem_of_not_mem hm_s2_a3 hn_x_a3).symm
  have d_x_s3 : x ≠ s3 := (ne_of_mem_of_not_mem hm_s3_a4 hn_x_a4).symm
  have d_x_s4 : x ≠ s4 := (ne_of_mem_of_not_mem hm_s4_a4 hn_x_a4).symm
  have d_y_s1 : y ≠ s1 := (ne_of_mem_of_not_mem hm_s1_b3 hn_y_b3).symm
  have d_y_s2 : y ≠ s2 := (ne_of_mem_of_not_mem hm_s2_b4 hn_y_b4).symm
  have d_y_s3 : y ≠ s3 := (ne_of_mem_of_not_mem hm_s3_b3 hn_y_b3).symm
  have d_y_s4 : y ≠ s4 := (ne_of_mem_of_not_mem hm_s4_b4 hn_y_b4).symm
  have d_z_s1 : z ≠ s1 := (ne_of_mem_of_not_mem hm_s1_a3 hn_z_a3).symm
  have d_z_s2 : z ≠ s2 := (ne_of_mem_of_not_mem hm_s2_a3 hn_z_a3).symm
  have d_z_s3 : z ≠ s3 := (ne_of_mem_of_not_mem hm_s3_a4 hn_z_a4).symm
  have d_z_s4 : z ≠ s4 := (ne_of_mem_of_not_mem hm_s4_a4 hn_z_a4).symm
  have d_c1_s1 : c1 ≠ s1 := ne_via hL hE_A1 hE_a3 (ne_a3_A1).symm hm_y_A1 hm_y_a3 hm_c1_A1 hm_s1_a3 (d_y_c1).symm
  have d_c1_s2 : c1 ≠ s2 := ne_via hL hE_A1 hE_a3 (ne_a3_A1).symm hm_y_A1 hm_y_a3 hm_c1_A1 hm_s2_a3 (d_y_c1).symm
  have d_c1_s3 : c1 ≠ s3 := ne_via hL hE_A1 hE_a4 (ne_a4_A1).symm hm_y_A1 hm_y_a4 hm_c1_A1 hm_s3_a4 (d_y_c1).symm
  have d_c1_s4 : c1 ≠ s4 := ne_via hL hE_A1 hE_a4 (ne_a4_A1).symm hm_y_A1 hm_y_a4 hm_c1_A1 hm_s4_a4 (d_y_c1).symm
  have d_c2_s1 : c2 ≠ s1 := ne_via hL hE_A2 hE_a3 (ne_a3_A2).symm hm_y_A2 hm_y_a3 hm_c2_A2 hm_s1_a3 (d_y_c2).symm
  have d_c2_s2 : c2 ≠ s2 := ne_via hL hE_A2 hE_a3 (ne_a3_A2).symm hm_y_A2 hm_y_a3 hm_c2_A2 hm_s2_a3 (d_y_c2).symm
  have d_c2_s3 : c2 ≠ s3 := ne_via hL hE_A2 hE_a4 (ne_a4_A2).symm hm_y_A2 hm_y_a4 hm_c2_A2 hm_s3_a4 (d_y_c2).symm
  have d_c2_s4 : c2 ≠ s4 := ne_via hL hE_A2 hE_a4 (ne_a4_A2).symm hm_y_A2 hm_y_a4 hm_c2_A2 hm_s4_a4 (d_y_c2).symm
  have d_p1_s1 : p1 ≠ s1 := ne_via hL hE_A1 hE_a3 (ne_a3_A1).symm hm_y_A1 hm_y_a3 hm_p1_A1 hm_s1_a3 (d_y_p1).symm
  have d_p1_s2 : p1 ≠ s2 := ne_via hL hE_A1 hE_a3 (ne_a3_A1).symm hm_y_A1 hm_y_a3 hm_p1_A1 hm_s2_a3 (d_y_p1).symm
  have d_p1_s3 : p1 ≠ s3 := ne_via hL hE_A1 hE_a4 (ne_a4_A1).symm hm_y_A1 hm_y_a4 hm_p1_A1 hm_s3_a4 (d_y_p1).symm
  have d_p1_s4 : p1 ≠ s4 := ne_via hL hE_A1 hE_a4 (ne_a4_A1).symm hm_y_A1 hm_y_a4 hm_p1_A1 hm_s4_a4 (d_y_p1).symm
  have d_p2_s1 : p2 ≠ s1 := ne_via hL hE_A2 hE_a3 (ne_a3_A2).symm hm_y_A2 hm_y_a3 hm_p2_A2 hm_s1_a3 (d_y_p2).symm
  have d_p2_s2 : p2 ≠ s2 := ne_via hL hE_A2 hE_a3 (ne_a3_A2).symm hm_y_A2 hm_y_a3 hm_p2_A2 hm_s2_a3 (d_y_p2).symm
  have d_p2_s3 : p2 ≠ s3 := ne_via hL hE_A2 hE_a4 (ne_a4_A2).symm hm_y_A2 hm_y_a4 hm_p2_A2 hm_s3_a4 (d_y_p2).symm
  have d_p2_s4 : p2 ≠ s4 := ne_via hL hE_A2 hE_a4 (ne_a4_A2).symm hm_y_A2 hm_y_a4 hm_p2_A2 hm_s4_a4 (d_y_p2).symm
  have d_s1_s2 : s1 ≠ s2 := ne_via hL hE_b3 hE_b4 ne_b3_b4 hm_z_b3 hm_z_b4 hm_s1_b3 hm_s2_b4 (d_z_s1).symm
  have d_s1_s3 : s1 ≠ s3 := ne_via hL hE_a3 hE_a4 ne_a3_a4 hm_y_a3 hm_y_a4 hm_s1_a3 hm_s3_a4 (d_y_s1).symm
  have d_s1_s4 : s1 ≠ s4 := ne_via hL hE_a3 hE_a4 ne_a3_a4 hm_y_a3 hm_y_a4 hm_s1_a3 hm_s4_a4 (d_y_s1).symm
  have d_s2_s3 : s2 ≠ s3 := ne_via hL hE_a3 hE_a4 ne_a3_a4 hm_y_a3 hm_y_a4 hm_s2_a3 hm_s3_a4 (d_y_s2).symm
  have d_s2_s4 : s2 ≠ s4 := ne_via hL hE_a3 hE_a4 ne_a3_a4 hm_y_a3 hm_y_a4 hm_s2_a3 hm_s4_a4 (d_y_s2).symm
  have d_s3_s4 : s3 ≠ s4 := ne_via hL hE_b3 hE_b4 ne_b3_b4 hm_z_b3 hm_z_b4 hm_s3_b3 hm_s4_b4 (d_z_s3).symm
  have hB1eq : B1 = {z, c1, p2} := eq_three (hL.1 B1 hE_B1) hm_z_B1 hm_c1_B1 hm_p2_B1 d_z_c1 d_z_p2 d_c1_p2
  have hB2eq : B2 = {z, c2, p1} := eq_three (hL.1 B2 hE_B2) hm_z_B2 hm_c2_B2 hm_p1_B2 d_z_c2 d_z_p1 d_c2_p1
  have ha3eq : a3 = {y, s1, s2} := eq_three (hL.1 a3 hE_a3) hm_y_a3 hm_s1_a3 hm_s2_a3 d_y_s1 d_y_s2 d_s1_s2
  have ha4eq : a4 = {y, s3, s4} := eq_three (hL.1 a4 hE_a4) hm_y_a4 hm_s3_a4 hm_s4_a4 d_y_s3 d_y_s4 d_s3_s4
  have hb3eq : b3 = {z, s1, s3} := eq_three (hL.1 b3 hE_b3) hm_z_b3 hm_s1_b3 hm_s3_b3 d_z_s1 d_z_s3 d_s1_s3
  have hb4eq : b4 = {z, s2, s4} := eq_three (hL.1 b4 hE_b4) hm_z_b4 hm_s2_b4 hm_s4_b4 d_z_s2 d_z_s4 d_s2_s4
  have hYlist : ∀ A ∈ ((star E y).erase e), A = A1 ∨ A = A2 ∨ A = a3 ∨ A = a4 := by
    intro A hA
    by_cases h1 : A = A1
    · exact Or.inl h1
    by_cases h2 : A = A2
    · exact Or.inr (Or.inl h2)
    have h3 : A ∈ (((star E y).erase e).erase A1).erase A2 := mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hA⟩⟩
    rw [hY34] at h3
    simp only [mem_insert, mem_singleton] at h3
    exact Or.inr (Or.inr h3)
  have wname : ∀ c ∈ ((star E x).erase e), ∀ u ∈ c, u ≠ x → u = c1 ∨ u = p1 ∨ u = c2 ∨ u = p2 ∨ u = s1 ∨ u = s2 ∨ u = s3 ∨ u = s4 := by
    intro c hc u hu hux
    obtain ⟨hce, hcE, hxc⟩ := mem_se.1 hc
    have hyc : y ∉ c := nmem_of hL he hcE hce hxy hx hy hxc
    obtain ⟨A, hA, huA⟩ := claim1 hL hC he hz hx hy hxz.symm hyz.symm hxy (by omega) (by omega) hc hu hux
    rcases hYlist A hA with h | h | h | h
    · rw [h, hA1eq] at huA
      simp only [mem_insert, mem_singleton] at huA
      rcases huA with h' | h' | h'
      · exact (hyc (by rw [← h']; exact hu)).elim
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rw [h, hA2eq] at huA
      simp only [mem_insert, mem_singleton] at huA
      rcases huA with h' | h' | h'
      · exact (hyc (by rw [← h']; exact hu)).elim
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · rw [h, ha3eq] at huA
      simp only [mem_insert, mem_singleton] at huA
      rcases huA with h' | h' | h'
      · exact (hyc (by rw [← h']; exact hu)).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
    · rw [h, ha4eq] at huA
      simp only [mem_insert, mem_singleton] at huA
      rcases huA with h' | h' | h'
      · exact (hyc (by rw [← h']; exact hu)).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h')))))))
  have hdiag : ∀ c ∈ ((star E x).erase e), c ≠ c0 → (p1 ∈ c ∧ p2 ∈ c) ∨ (s1 ∈ c ∧ s4 ∈ c) ∨ (s2 ∈ c ∧ s3 ∈ c) := by
    intro c hc hcc0
    obtain ⟨hce, hcE, hxc⟩ := mem_se.1 hc
    have hn_y_c : y ∉ c := nmem_of hL he hcE hce hxy hx hy hxc
    have hn_z_c : z ∉ c := nmem_of hL he hcE hce hxz hx hz hxc
    obtain ⟨u1, u2, hu12, hu1x, hu2x, hceq⟩ := three_of_mem (hL.1 c hcE) hxc
    have hu1 : u1 ∈ c := by rw [hceq]; simp
    have hu2 : u2 ∈ c := by rw [hceq]; simp
    have w1 := wname c hc u1 hu1 hu1x
    have w2 := wname c hc u2 hu2 hu2x
    rcases w1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases w2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
      rw [h1] at hu1 <;> rw [h2] at hu2
    · exact absurd (h1.trans h2.symm) hu12
    · exact (two_in hL hcE hE_A1 d_c1_p1 hu1 hu2 hm_c1_A1 hm_p1_A1 hm_y_A1 hn_y_c).elim
    · exact (hcc0 (eq_of_two hL hcE hE_c0 d_c1_c2 hu1 hu2 hm_c1_c0 hm_c2_c0)).elim
    · exact (two_in hL hcE hE_B1 d_c1_p2 hu1 hu2 hm_c1_B1 hm_p2_B1 hm_z_B1 hn_z_c).elim
    · exact ((ne_b3_B2).symm (eq_of_two hL hE_B2 hE_b3 (d_z_p1).symm hm_p1_B2 hm_z_B2 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_c1_s1 (d_x_c1).symm (d_x_s1).symm hY_A1 hm_c1_A1 hm_p1_A1 (d_y_p1).symm (d_c1_p1).symm hZ_b3 hm_s1_b3) hm_z_b3)).elim
    · exact ((ne_b4_B2).symm (eq_of_two hL hE_B2 hE_b4 (d_z_p1).symm hm_p1_B2 hm_z_B2 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_c1_s2 (d_x_c1).symm (d_x_s2).symm hY_A1 hm_c1_A1 hm_p1_A1 (d_y_p1).symm (d_c1_p1).symm hZ_b4 hm_s2_b4) hm_z_b4)).elim
    · exact ((ne_b3_B2).symm (eq_of_two hL hE_B2 hE_b3 (d_z_p1).symm hm_p1_B2 hm_z_B2 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_c1_s3 (d_x_c1).symm (d_x_s3).symm hY_A1 hm_c1_A1 hm_p1_A1 (d_y_p1).symm (d_c1_p1).symm hZ_b3 hm_s3_b3) hm_z_b3)).elim
    · exact ((ne_b4_B2).symm (eq_of_two hL hE_B2 hE_b4 (d_z_p1).symm hm_p1_B2 hm_z_B2 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_c1_s4 (d_x_c1).symm (d_x_s4).symm hY_A1 hm_c1_A1 hm_p1_A1 (d_y_p1).symm (d_c1_p1).symm hZ_b4 hm_s4_b4) hm_z_b4)).elim
    · exact (two_in hL hcE hE_A1 (d_c1_p1).symm hu1 hu2 hm_p1_A1 hm_c1_A1 hm_y_A1 hn_y_c).elim
    · exact absurd (h1.trans h2.symm) hu12
    · exact (two_in hL hcE hE_B2 (d_c2_p1).symm hu1 hu2 hm_p1_B2 hm_c2_B2 hm_z_B2 hn_z_c).elim
    · exact Or.inl ⟨hu1, hu2⟩
    · exact ((ne_b3_B1).symm (eq_of_two hL hE_B1 hE_b3 (d_z_c1).symm hm_c1_B1 hm_z_B1 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_p1_s1 (d_x_p1).symm (d_x_s1).symm hY_A1 hm_p1_A1 hm_c1_A1 (d_y_c1).symm d_c1_p1 hZ_b3 hm_s1_b3) hm_z_b3)).elim
    · exact ((ne_b4_B1).symm (eq_of_two hL hE_B1 hE_b4 (d_z_c1).symm hm_c1_B1 hm_z_B1 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_p1_s2 (d_x_p1).symm (d_x_s2).symm hY_A1 hm_p1_A1 hm_c1_A1 (d_y_c1).symm d_c1_p1 hZ_b4 hm_s2_b4) hm_z_b4)).elim
    · exact ((ne_b3_B1).symm (eq_of_two hL hE_B1 hE_b3 (d_z_c1).symm hm_c1_B1 hm_z_B1 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_p1_s3 (d_x_p1).symm (d_x_s3).symm hY_A1 hm_p1_A1 hm_c1_A1 (d_y_c1).symm d_c1_p1 hZ_b3 hm_s3_b3) hm_z_b3)).elim
    · exact ((ne_b4_B1).symm (eq_of_two hL hE_B1 hE_b4 (d_z_c1).symm hm_c1_B1 hm_z_B1 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_p1_s4 (d_x_p1).symm (d_x_s4).symm hY_A1 hm_p1_A1 hm_c1_A1 (d_y_c1).symm d_c1_p1 hZ_b4 hm_s4_b4) hm_z_b4)).elim
    · exact (hcc0 (eq_of_two hL hcE hE_c0 (d_c1_c2).symm hu1 hu2 hm_c2_c0 hm_c1_c0)).elim
    · exact (two_in hL hcE hE_B2 d_c2_p1 hu1 hu2 hm_c2_B2 hm_p1_B2 hm_z_B2 hn_z_c).elim
    · exact absurd (h1.trans h2.symm) hu12
    · exact (two_in hL hcE hE_A2 d_c2_p2 hu1 hu2 hm_c2_A2 hm_p2_A2 hm_y_A2 hn_y_c).elim
    · exact ((ne_b3_B1).symm (eq_of_two hL hE_B1 hE_b3 (d_z_p2).symm hm_p2_B1 hm_z_B1 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_c2_s1 (d_x_c2).symm (d_x_s1).symm hY_A2 hm_c2_A2 hm_p2_A2 (d_y_p2).symm (d_c2_p2).symm hZ_b3 hm_s1_b3) hm_z_b3)).elim
    · exact ((ne_b4_B1).symm (eq_of_two hL hE_B1 hE_b4 (d_z_p2).symm hm_p2_B1 hm_z_B1 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_c2_s2 (d_x_c2).symm (d_x_s2).symm hY_A2 hm_c2_A2 hm_p2_A2 (d_y_p2).symm (d_c2_p2).symm hZ_b4 hm_s2_b4) hm_z_b4)).elim
    · exact ((ne_b3_B1).symm (eq_of_two hL hE_B1 hE_b3 (d_z_p2).symm hm_p2_B1 hm_z_B1 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_c2_s3 (d_x_c2).symm (d_x_s3).symm hY_A2 hm_c2_A2 hm_p2_A2 (d_y_p2).symm (d_c2_p2).symm hZ_b3 hm_s3_b3) hm_z_b3)).elim
    · exact ((ne_b4_B1).symm (eq_of_two hL hE_B1 hE_b4 (d_z_p2).symm hm_p2_B1 hm_z_B1 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_c2_s4 (d_x_c2).symm (d_x_s4).symm hY_A2 hm_c2_A2 hm_p2_A2 (d_y_p2).symm (d_c2_p2).symm hZ_b4 hm_s4_b4) hm_z_b4)).elim
    · exact (two_in hL hcE hE_B1 (d_c1_p2).symm hu1 hu2 hm_p2_B1 hm_c1_B1 hm_z_B1 hn_z_c).elim
    · exact Or.inl ⟨hu2, hu1⟩
    · exact (two_in hL hcE hE_A2 (d_c2_p2).symm hu1 hu2 hm_p2_A2 hm_c2_A2 hm_y_A2 hn_y_c).elim
    · exact absurd (h1.trans h2.symm) hu12
    · exact ((ne_b3_B2).symm (eq_of_two hL hE_B2 hE_b3 (d_z_c2).symm hm_c2_B2 hm_z_B2 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_p2_s1 (d_x_p2).symm (d_x_s1).symm hY_A2 hm_p2_A2 hm_c2_A2 (d_y_c2).symm d_c2_p2 hZ_b3 hm_s1_b3) hm_z_b3)).elim
    · exact ((ne_b4_B2).symm (eq_of_two hL hE_B2 hE_b4 (d_z_c2).symm hm_c2_B2 hm_z_B2 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_p2_s2 (d_x_p2).symm (d_x_s2).symm hY_A2 hm_p2_A2 hm_c2_A2 (d_y_c2).symm d_c2_p2 hZ_b4 hm_s2_b4) hm_z_b4)).elim
    · exact ((ne_b3_B2).symm (eq_of_two hL hE_B2 hE_b3 (d_z_c2).symm hm_c2_B2 hm_z_B2 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_p2_s3 (d_x_p2).symm (d_x_s3).symm hY_A2 hm_p2_A2 hm_c2_A2 (d_y_c2).symm d_c2_p2 hZ_b3 hm_s3_b3) hm_z_b3)).elim
    · exact ((ne_b4_B2).symm (eq_of_two hL hE_B2 hE_b4 (d_z_c2).symm hm_c2_B2 hm_z_B2 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 d_p2_s4 (d_x_p2).symm (d_x_s4).symm hY_A2 hm_p2_A2 hm_c2_A2 (d_y_c2).symm d_c2_p2 hZ_b4 hm_s4_b4) hm_z_b4)).elim
    · exact (ne_b4_B1 (eq_of_two hL hE_b4 hE_B1 (d_z_s2).symm hm_s2_b4 hm_z_b4 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_c1_s1).symm (d_x_s1).symm (d_x_c1).symm hY_a3 hm_s1_a3 hm_s2_a3 (d_y_s2).symm (d_s1_s2).symm hZ_B1 hm_c1_B1) hm_z_B1)).elim
    · exact (ne_b4_B2 (eq_of_two hL hE_b4 hE_B2 (d_z_s2).symm hm_s2_b4 hm_z_b4 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_p1_s1).symm (d_x_s1).symm (d_x_p1).symm hY_a3 hm_s1_a3 hm_s2_a3 (d_y_s2).symm (d_s1_s2).symm hZ_B2 hm_p1_B2) hm_z_B2)).elim
    · exact (ne_b4_B2 (eq_of_two hL hE_b4 hE_B2 (d_z_s2).symm hm_s2_b4 hm_z_b4 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_c2_s1).symm (d_x_s1).symm (d_x_c2).symm hY_a3 hm_s1_a3 hm_s2_a3 (d_y_s2).symm (d_s1_s2).symm hZ_B2 hm_c2_B2) hm_z_B2)).elim
    · exact (ne_b4_B1 (eq_of_two hL hE_b4 hE_B1 (d_z_s2).symm hm_s2_b4 hm_z_b4 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_p2_s1).symm (d_x_s1).symm (d_x_p2).symm hY_a3 hm_s1_a3 hm_s2_a3 (d_y_s2).symm (d_s1_s2).symm hZ_B1 hm_p2_B1) hm_z_B1)).elim
    · exact absurd (h1.trans h2.symm) hu12
    · exact (two_in hL hcE hE_a3 d_s1_s2 hu1 hu2 hm_s1_a3 hm_s2_a3 hm_y_a3 hn_y_c).elim
    · exact (two_in hL hcE hE_b3 d_s1_s3 hu1 hu2 hm_s1_b3 hm_s3_b3 hm_z_b3 hn_z_c).elim
    · exact Or.inr (Or.inl ⟨hu1, hu2⟩)
    · exact (ne_b3_B1 (eq_of_two hL hE_b3 hE_B1 (d_z_s1).symm hm_s1_b3 hm_z_b3 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_c1_s2).symm (d_x_s2).symm (d_x_c1).symm hY_a3 hm_s2_a3 hm_s1_a3 (d_y_s1).symm d_s1_s2 hZ_B1 hm_c1_B1) hm_z_B1)).elim
    · exact (ne_b3_B2 (eq_of_two hL hE_b3 hE_B2 (d_z_s1).symm hm_s1_b3 hm_z_b3 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_p1_s2).symm (d_x_s2).symm (d_x_p1).symm hY_a3 hm_s2_a3 hm_s1_a3 (d_y_s1).symm d_s1_s2 hZ_B2 hm_p1_B2) hm_z_B2)).elim
    · exact (ne_b3_B2 (eq_of_two hL hE_b3 hE_B2 (d_z_s1).symm hm_s1_b3 hm_z_b3 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_c2_s2).symm (d_x_s2).symm (d_x_c2).symm hY_a3 hm_s2_a3 hm_s1_a3 (d_y_s1).symm d_s1_s2 hZ_B2 hm_c2_B2) hm_z_B2)).elim
    · exact (ne_b3_B1 (eq_of_two hL hE_b3 hE_B1 (d_z_s1).symm hm_s1_b3 hm_z_b3 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_p2_s2).symm (d_x_s2).symm (d_x_p2).symm hY_a3 hm_s2_a3 hm_s1_a3 (d_y_s1).symm d_s1_s2 hZ_B1 hm_p2_B1) hm_z_B1)).elim
    · exact (two_in hL hcE hE_a3 (d_s1_s2).symm hu1 hu2 hm_s2_a3 hm_s1_a3 hm_y_a3 hn_y_c).elim
    · exact absurd (h1.trans h2.symm) hu12
    · exact Or.inr (Or.inr (⟨hu1, hu2⟩))
    · exact (two_in hL hcE hE_b4 d_s2_s4 hu1 hu2 hm_s2_b4 hm_s4_b4 hm_z_b4 hn_z_c).elim
    · exact (ne_b4_B1 (eq_of_two hL hE_b4 hE_B1 (d_z_s4).symm hm_s4_b4 hm_z_b4 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_c1_s3).symm (d_x_s3).symm (d_x_c1).symm hY_a4 hm_s3_a4 hm_s4_a4 (d_y_s4).symm (d_s3_s4).symm hZ_B1 hm_c1_B1) hm_z_B1)).elim
    · exact (ne_b4_B2 (eq_of_two hL hE_b4 hE_B2 (d_z_s4).symm hm_s4_b4 hm_z_b4 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_p1_s3).symm (d_x_s3).symm (d_x_p1).symm hY_a4 hm_s3_a4 hm_s4_a4 (d_y_s4).symm (d_s3_s4).symm hZ_B2 hm_p1_B2) hm_z_B2)).elim
    · exact (ne_b4_B2 (eq_of_two hL hE_b4 hE_B2 (d_z_s4).symm hm_s4_b4 hm_z_b4 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_c2_s3).symm (d_x_s3).symm (d_x_c2).symm hY_a4 hm_s3_a4 hm_s4_a4 (d_y_s4).symm (d_s3_s4).symm hZ_B2 hm_c2_B2) hm_z_B2)).elim
    · exact (ne_b4_B1 (eq_of_two hL hE_b4 hE_B1 (d_z_s4).symm hm_s4_b4 hm_z_b4 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_p2_s3).symm (d_x_s3).symm (d_x_p2).symm hY_a4 hm_s3_a4 hm_s4_a4 (d_y_s4).symm (d_s3_s4).symm hZ_B1 hm_p2_B1) hm_z_B1)).elim
    · exact (two_in hL hcE hE_b3 (d_s1_s3).symm hu1 hu2 hm_s3_b3 hm_s1_b3 hm_z_b3 hn_z_c).elim
    · exact Or.inr (Or.inr (⟨hu2, hu1⟩))
    · exact absurd (h1.trans h2.symm) hu12
    · exact (two_in hL hcE hE_a4 d_s3_s4 hu1 hu2 hm_s3_a4 hm_s4_a4 hm_y_a4 hn_y_c).elim
    · exact (ne_b3_B1 (eq_of_two hL hE_b3 hE_B1 (d_z_s3).symm hm_s3_b3 hm_z_b3 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_c1_s4).symm (d_x_s4).symm (d_x_c1).symm hY_a4 hm_s4_a4 hm_s3_a4 (d_y_s3).symm d_s3_s4 hZ_B1 hm_c1_B1) hm_z_B1)).elim
    · exact (ne_b3_B2 (eq_of_two hL hE_b3 hE_B2 (d_z_s3).symm hm_s3_b3 hm_z_b3 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_p1_s4).symm (d_x_s4).symm (d_x_p1).symm hY_a4 hm_s4_a4 hm_s3_a4 (d_y_s3).symm d_s3_s4 hZ_B2 hm_p1_B2) hm_z_B2)).elim
    · exact (ne_b3_B2 (eq_of_two hL hE_b3 hE_B2 (d_z_s3).symm hm_s3_b3 hm_z_b3 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_c2_s4).symm (d_x_s4).symm (d_x_c2).symm hY_a4 hm_s4_a4 hm_s3_a4 (d_y_s3).symm d_s3_s4 hZ_B2 hm_c2_B2) hm_z_B2)).elim
    · exact (ne_b3_B1 (eq_of_two hL hE_b3 hE_B1 (d_z_s3).symm hm_s3_b3 hm_z_b3 (stepD hL hC he hx hy hz hxy hxz hyz hXc (by omega) (by omega) hc hu1 hu2 (d_p2_s4).symm (d_x_s4).symm (d_x_p2).symm hY_a4 hm_s4_a4 hm_s3_a4 (d_y_s3).symm d_s3_s4 hZ_B1 hm_p2_B1) hm_z_B1)).elim
    · exact Or.inr (Or.inl ⟨hu2, hu1⟩)
    · exact (two_in hL hcE hE_b4 (d_s2_s4).symm hu1 hu2 hm_s4_b4 hm_s2_b4 hm_z_b4 hn_z_c).elim
    · exact (two_in hL hcE hE_a4 (d_s3_s4).symm hu1 hu2 hm_s4_a4 hm_s3_a4 hm_y_a4 hn_y_c).elim
    · exact absurd (h1.trans h2.symm) hu12
  have hH : (∃ h ∈ E, x ∈ h ∧ s1 ∈ h ∧ s4 ∈ h) ∨ (∃ h ∈ E, x ∈ h ∧ s2 ∈ h ∧ s3 ∈ h) := by
    have hcard : 1 < (((star E x).erase e).erase c0).card := by rw [card_erase_of_mem hX_c0]; omega
    obtain ⟨c, hc, c', hc', hcc'⟩ := one_lt_card.1 hcard
    obtain ⟨hcc0, hcX⟩ := mem_erase.1 hc
    obtain ⟨hcc0', hcX'⟩ := mem_erase.1 hc'
    obtain ⟨_, hcE, hxc⟩ := mem_se.1 hcX
    obtain ⟨_, hcE', hxc'⟩ := mem_se.1 hcX'
    rcases hdiag c hcX hcc0 with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · rcases hdiag c' hcX' hcc0' with ⟨l1, l2⟩ | ⟨l1, l2⟩ | ⟨l1, l2⟩
      · exact absurd (eq_of_two hL hcE hcE' d_p1_p2 k1 k2 l1 l2) hcc'
      · exact Or.inl ⟨c', hcE', hxc', l1, l2⟩
      · exact Or.inr ⟨c', hcE', hxc', l1, l2⟩
    · exact Or.inl ⟨c, hcE, hxc, k1, k2⟩
    · exact Or.inr ⟨c, hcE, hxc, k1, k2⟩
  refine ⟨[x, y, z, c1, c2, p1, p2, s1, s2, s3, s4].toFinset, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at ht
    rw [mem_biUnion]
    rcases ht with h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨e, hE_e, by rw [h]; exact hm_x_e⟩
    · exact ⟨e, hE_e, by rw [h]; exact hm_y_e⟩
    · exact ⟨e, hE_e, by rw [h]; exact hm_z_e⟩
    · exact ⟨A1, hE_A1, by rw [h]; exact hm_c1_A1⟩
    · exact ⟨A2, hE_A2, by rw [h]; exact hm_c2_A2⟩
    · exact ⟨A1, hE_A1, by rw [h]; exact hm_p1_A1⟩
    · exact ⟨A2, hE_A2, by rw [h]; exact hm_p2_A2⟩
    · exact ⟨a3, hE_a3, by rw [h]; exact hm_s1_a3⟩
    · exact ⟨a3, hE_a3, by rw [h]; exact hm_s2_a3⟩
    · exact ⟨a4, hE_a4, by rw [h]; exact hm_s3_a4⟩
    · exact ⟨a4, hE_a4, by rw [h]; exact hm_s4_a4⟩
  · rw [List.toFinset_card_of_nodup (by simp [List.nodup_cons, d_x_y, d_x_z, d_x_c1, d_x_c2, d_x_p1, d_x_p2, d_x_s1, d_x_s2, d_x_s3, d_x_s4, d_y_z, d_y_c1, d_y_c2, d_y_p1, d_y_p2, d_y_s1, d_y_s2, d_y_s3, d_y_s4, d_z_c1, d_z_c2, d_z_p1, d_z_p2, d_z_s1, d_z_s2, d_z_s3, d_z_s4, d_c1_c2, d_c1_p1, d_c1_p2, d_c1_s1, d_c1_s2, d_c1_s3, d_c1_s4, d_c2_p1, d_c2_p2, d_c2_s1, d_c2_s2, d_c2_s3, d_c2_s4, d_p1_p2, d_p1_s1, d_p1_s2, d_p1_s3, d_p1_s4, d_p2_s1, d_p2_s2, d_p2_s3, d_p2_s4, d_s1_s2, d_s1_s3, d_s1_s4, d_s2_s3, d_s2_s4, d_s3_s4])]
    simp
  · simp
  · intro f hf hfS
    obtain ⟨t, ht⟩ := hfS
    obtain ⟨ht, htS⟩ := mem_inter.1 ht
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨hxf, hyf, hzf⟩ := hcon
    by_cases K2 : p1 ∈ f ∧ p2 ∈ f
    · obtain ⟨hf_p1, hf_p2⟩ := K2
      rcases pick_g hb3eq hb4eq hzf (fun ha hb => no_four (hL.1 f hf) hf_p1 hf_p2 ha hb d_p1_p2 d_p1_s1 d_p1_s2 d_p2_s1 d_p2_s2 d_s1_s2) (fun ha hb => no_four (hL.1 f hf) hf_p1 hf_p2 ha hb d_p1_p2 d_p1_s1 d_p1_s4 d_p2_s1 d_p2_s4 d_s1_s4) (fun ha hb => no_four (hL.1 f hf) hf_p1 hf_p2 ha hb d_p1_p2 d_p1_s3 d_p1_s2 d_p2_s3 d_p2_s2 (d_s2_s3).symm) (fun ha hb => no_four (hL.1 f hf) hf_p1 hf_p2 ha hb d_p1_p2 d_p1_s3 d_p1_s4 d_p2_s3 d_p2_s4 d_s3_s4) with hg | hg
      · exact hC (crown_of hE_B2 hf hE_c0 hE_b3 (by rw [hc0eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hxf, (fun hu => two_in hL hf hE_A1 (d_c1_p1).symm hf_p1 hu hm_p1_A1 hm_c1_A1 hm_y_A1 hyf), (fun hu => two_in hL hf hE_B2 (d_c2_p1).symm hf_p1 hu hm_p1_B2 hm_c2_B2 hm_z_B2 hzf)⟩) hg (by rw [hb3eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hc0eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_z).symm, d_z_c1, d_z_c2⟩), (by rw [hc0eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_s1).symm, (d_c1_s1).symm, (d_c2_s1).symm⟩), (by rw [hc0eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_s3).symm, (d_c1_s3).symm, (d_c2_s3).symm⟩)⟩) hm_p1_B2 hf_p1 hm_c2_B2 hm_c2_c0 hm_z_B2 hm_z_b3)
      · exact hC (crown_of hE_B2 hf hE_c0 hE_b4 (by rw [hc0eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hxf, (fun hu => two_in hL hf hE_A1 (d_c1_p1).symm hf_p1 hu hm_p1_A1 hm_c1_A1 hm_y_A1 hyf), (fun hu => two_in hL hf hE_B2 (d_c2_p1).symm hf_p1 hu hm_p1_B2 hm_c2_B2 hm_z_B2 hzf)⟩) hg (by rw [hb4eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hc0eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_z).symm, d_z_c1, d_z_c2⟩), (by rw [hc0eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_s2).symm, (d_c1_s2).symm, (d_c2_s2).symm⟩), (by rw [hc0eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_s4).symm, (d_c1_s4).symm, (d_c2_s4).symm⟩)⟩) hm_p1_B2 hf_p1 hm_c2_B2 hm_c2_c0 hm_z_B2 hm_z_b4)
    by_cases K3a : s1 ∈ f ∧ s4 ∈ f
    · obtain ⟨hf_s1, hf_s4⟩ := K3a
      rcases hH with ⟨h, hhE, hxh, hh1, hh2⟩ | ⟨h, hhE, hxh, hh1, hh2⟩
      · exact two_in hL hf hhE d_s1_s4 hf_s1 hf_s4 hh1 hh2 hxh hxf
      · have hheq : h = {x, s2, s3} := eq_three (hL.1 h hhE) hxh hh1 hh2 d_x_s2 d_x_s3 d_s2_s3
        rcases pick_g hB1eq hB2eq hzf (fun ha hb => no_four (hL.1 f hf) hf_s1 hf_s4 ha hb d_s1_s4 (d_c1_s1).symm (d_c2_s1).symm (d_c1_s4).symm (d_c2_s4).symm d_c1_c2) (fun ha hb => no_four (hL.1 f hf) hf_s1 hf_s4 ha hb d_s1_s4 (d_c1_s1).symm (d_p1_s1).symm (d_c1_s4).symm (d_p1_s4).symm d_c1_p1) (fun ha hb => no_four (hL.1 f hf) hf_s1 hf_s4 ha hb d_s1_s4 (d_p2_s1).symm (d_c2_s1).symm (d_p2_s4).symm (d_c2_s4).symm (d_c2_p2).symm) (fun ha hb => no_four (hL.1 f hf) hf_s1 hf_s4 ha hb d_s1_s4 (d_p2_s1).symm (d_p1_s1).symm (d_p2_s4).symm (d_p1_s4).symm (d_p1_p2).symm) with hg | hg
        · exact hC (crown_of hE_b3 hf hhE hE_B1 (by rw [hheq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hxf, (fun hu => two_in hL hf hE_a3 d_s1_s2 hf_s1 hu hm_s1_a3 hm_s2_a3 hm_y_a3 hyf), (fun hu => two_in hL hf hE_b3 d_s1_s3 hf_s1 hu hm_s1_b3 hm_s3_b3 hm_z_b3 hzf)⟩) hg (by rw [hB1eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hheq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_z).symm, d_z_s2, d_z_s3⟩), (by rw [hheq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_c1).symm, d_c1_s2, d_c1_s3⟩), (by rw [hheq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_p2).symm, d_p2_s2, d_p2_s3⟩)⟩) hm_s1_b3 hf_s1 hm_s3_b3 (by rw [hheq]; simp) hm_z_b3 hm_z_B1)
        · exact hC (crown_of hE_b3 hf hhE hE_B2 (by rw [hheq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hxf, (fun hu => two_in hL hf hE_a3 d_s1_s2 hf_s1 hu hm_s1_a3 hm_s2_a3 hm_y_a3 hyf), (fun hu => two_in hL hf hE_b3 d_s1_s3 hf_s1 hu hm_s1_b3 hm_s3_b3 hm_z_b3 hzf)⟩) hg (by rw [hB2eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hheq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_z).symm, d_z_s2, d_z_s3⟩), (by rw [hheq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_c2).symm, d_c2_s2, d_c2_s3⟩), (by rw [hheq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_p1).symm, d_p1_s2, d_p1_s3⟩)⟩) hm_s1_b3 hf_s1 hm_s3_b3 (by rw [hheq]; simp) hm_z_b3 hm_z_B2)
    by_cases K3b : s2 ∈ f ∧ s3 ∈ f
    · obtain ⟨hf_s2, hf_s3⟩ := K3b
      rcases hH with ⟨h, hhE, hxh, hh1, hh2⟩ | ⟨h, hhE, hxh, hh1, hh2⟩
      · have hheq : h = {x, s1, s4} := eq_three (hL.1 h hhE) hxh hh1 hh2 d_x_s1 d_x_s4 d_s1_s4
        rcases pick_g hB1eq hB2eq hzf (fun ha hb => no_four (hL.1 f hf) hf_s2 hf_s3 ha hb d_s2_s3 (d_c1_s2).symm (d_c2_s2).symm (d_c1_s3).symm (d_c2_s3).symm d_c1_c2) (fun ha hb => no_four (hL.1 f hf) hf_s2 hf_s3 ha hb d_s2_s3 (d_c1_s2).symm (d_p1_s2).symm (d_c1_s3).symm (d_p1_s3).symm d_c1_p1) (fun ha hb => no_four (hL.1 f hf) hf_s2 hf_s3 ha hb d_s2_s3 (d_p2_s2).symm (d_c2_s2).symm (d_p2_s3).symm (d_c2_s3).symm (d_c2_p2).symm) (fun ha hb => no_four (hL.1 f hf) hf_s2 hf_s3 ha hb d_s2_s3 (d_p2_s2).symm (d_p1_s2).symm (d_p2_s3).symm (d_p1_s3).symm (d_p1_p2).symm) with hg | hg
        · exact hC (crown_of hE_b3 hf hhE hE_B1 (by rw [hheq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hxf, (fun hu => two_in hL hf hE_a3 (d_s1_s2).symm hf_s2 hu hm_s2_a3 hm_s1_a3 hm_y_a3 hyf), (fun hu => two_in hL hf hE_b4 d_s2_s4 hf_s2 hu hm_s2_b4 hm_s4_b4 hm_z_b4 hzf)⟩) hg (by rw [hB1eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hheq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_z).symm, d_z_s1, d_z_s4⟩), (by rw [hheq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_c1).symm, d_c1_s1, d_c1_s4⟩), (by rw [hheq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_p2).symm, d_p2_s1, d_p2_s4⟩)⟩) hm_s3_b3 hf_s3 hm_s1_b3 (by rw [hheq]; simp) hm_z_b3 hm_z_B1)
        · exact hC (crown_of hE_b3 hf hhE hE_B2 (by rw [hheq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hxf, (fun hu => two_in hL hf hE_a3 (d_s1_s2).symm hf_s2 hu hm_s2_a3 hm_s1_a3 hm_y_a3 hyf), (fun hu => two_in hL hf hE_b4 d_s2_s4 hf_s2 hu hm_s2_b4 hm_s4_b4 hm_z_b4 hzf)⟩) hg (by rw [hB2eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hheq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_z).symm, d_z_s1, d_z_s4⟩), (by rw [hheq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_c2).symm, d_c2_s1, d_c2_s4⟩), (by rw [hheq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_x_p1).symm, d_p1_s1, d_p1_s4⟩)⟩) hm_s3_b3 hf_s3 hm_s1_b3 (by rw [hheq]; simp) hm_z_b3 hm_z_B2)
      · exact two_in hL hf hhE d_s2_s3 hf_s2 hf_s3 hh1 hh2 hxh hxf
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at htS
    rcases htS with h | h | h | h | h | h | h | h | h | h | h
    · exact hxf (by rw [← h]; exact ht)
    · exact hyf (by rw [← h]; exact ht)
    · exact hzf (by rw [← h]; exact ht)
    · have hf_c1 : c1 ∈ f := by rw [← h]; exact ht
      rcases pick_g hb3eq hb4eq hzf (fun ha hb => (fun hu => two_in hL hf hE_a3 d_s1_s2 ha hu hm_s1_a3 hm_s2_a3 hm_y_a3 hyf) hb) (fun ha hb => (fun hu => K3a ⟨ha, hu⟩) hb) (fun ha hb => (fun hu => K3b ⟨hu, ha⟩) hb) (fun ha hb => (fun hu => two_in hL hf hE_a4 d_s3_s4 ha hu hm_s3_a4 hm_s4_a4 hm_y_a4 hyf) hb) with hg | hg
      · exact hC (crown_of hE_B1 hf hE_A2 hE_b3 (by rw [hA2eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => two_in hL hf hE_c0 d_c1_c2 hf_c1 hu hm_c1_c0 hm_c2_c0 hm_x_c0 hxf), (fun hu => two_in hL hf hE_B1 d_c1_p2 hf_c1 hu hm_c1_B1 hm_p2_B1 hm_z_B1 hzf)⟩) hg (by rw [hb3eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hA2eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_c2, d_z_p2⟩), (by rw [hA2eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s1).symm, (d_c2_s1).symm, (d_p2_s1).symm⟩), (by rw [hA2eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s3).symm, (d_c2_s3).symm, (d_p2_s3).symm⟩)⟩) hm_c1_B1 hf_c1 hm_p2_B1 hm_p2_A2 hm_z_B1 hm_z_b3)
      · exact hC (crown_of hE_B1 hf hE_A2 hE_b4 (by rw [hA2eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => two_in hL hf hE_c0 d_c1_c2 hf_c1 hu hm_c1_c0 hm_c2_c0 hm_x_c0 hxf), (fun hu => two_in hL hf hE_B1 d_c1_p2 hf_c1 hu hm_c1_B1 hm_p2_B1 hm_z_B1 hzf)⟩) hg (by rw [hb4eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hA2eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_c2, d_z_p2⟩), (by rw [hA2eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s2).symm, (d_c2_s2).symm, (d_p2_s2).symm⟩), (by rw [hA2eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s4).symm, (d_c2_s4).symm, (d_p2_s4).symm⟩)⟩) hm_c1_B1 hf_c1 hm_p2_B1 hm_p2_A2 hm_z_B1 hm_z_b4)
    · have hf_c2 : c2 ∈ f := by rw [← h]; exact ht
      rcases pick_g hb3eq hb4eq hzf (fun ha hb => (fun hu => two_in hL hf hE_a3 d_s1_s2 ha hu hm_s1_a3 hm_s2_a3 hm_y_a3 hyf) hb) (fun ha hb => (fun hu => K3a ⟨ha, hu⟩) hb) (fun ha hb => (fun hu => K3b ⟨hu, ha⟩) hb) (fun ha hb => (fun hu => two_in hL hf hE_a4 d_s3_s4 ha hu hm_s3_a4 hm_s4_a4 hm_y_a4 hyf) hb) with hg | hg
      · exact hC (crown_of hE_B2 hf hE_A1 hE_b3 (by rw [hA1eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => two_in hL hf hE_c0 (d_c1_c2).symm hf_c2 hu hm_c2_c0 hm_c1_c0 hm_x_c0 hxf), (fun hu => two_in hL hf hE_B2 d_c2_p1 hf_c2 hu hm_c2_B2 hm_p1_B2 hm_z_B2 hzf)⟩) hg (by rw [hb3eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hA1eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_c1, d_z_p1⟩), (by rw [hA1eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s1).symm, (d_c1_s1).symm, (d_p1_s1).symm⟩), (by rw [hA1eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s3).symm, (d_c1_s3).symm, (d_p1_s3).symm⟩)⟩) hm_c2_B2 hf_c2 hm_p1_B2 hm_p1_A1 hm_z_B2 hm_z_b3)
      · exact hC (crown_of hE_B2 hf hE_A1 hE_b4 (by rw [hA1eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => two_in hL hf hE_c0 (d_c1_c2).symm hf_c2 hu hm_c2_c0 hm_c1_c0 hm_x_c0 hxf), (fun hu => two_in hL hf hE_B2 d_c2_p1 hf_c2 hu hm_c2_B2 hm_p1_B2 hm_z_B2 hzf)⟩) hg (by rw [hb4eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hA1eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_c1, d_z_p1⟩), (by rw [hA1eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s2).symm, (d_c1_s2).symm, (d_p1_s2).symm⟩), (by rw [hA1eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s4).symm, (d_c1_s4).symm, (d_p1_s4).symm⟩)⟩) hm_c2_B2 hf_c2 hm_p1_B2 hm_p1_A1 hm_z_B2 hm_z_b4)
    · have hf_p1 : p1 ∈ f := by rw [← h]; exact ht
      rcases pick_g hb3eq hb4eq hzf (fun ha hb => (fun hu => two_in hL hf hE_a3 d_s1_s2 ha hu hm_s1_a3 hm_s2_a3 hm_y_a3 hyf) hb) (fun ha hb => (fun hu => K3a ⟨ha, hu⟩) hb) (fun ha hb => (fun hu => K3b ⟨hu, ha⟩) hb) (fun ha hb => (fun hu => two_in hL hf hE_a4 d_s3_s4 ha hu hm_s3_a4 hm_s4_a4 hm_y_a4 hyf) hb) with hg | hg
      · exact hC (crown_of hE_B2 hf hE_A2 hE_b3 (by rw [hA2eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => two_in hL hf hE_B2 (d_c2_p1).symm hf_p1 hu hm_p1_B2 hm_c2_B2 hm_z_B2 hzf), (fun hu => K2 ⟨hf_p1, hu⟩)⟩) hg (by rw [hb3eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hA2eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_c2, d_z_p2⟩), (by rw [hA2eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s1).symm, (d_c2_s1).symm, (d_p2_s1).symm⟩), (by rw [hA2eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s3).symm, (d_c2_s3).symm, (d_p2_s3).symm⟩)⟩) hm_p1_B2 hf_p1 hm_c2_B2 hm_c2_A2 hm_z_B2 hm_z_b3)
      · exact hC (crown_of hE_B2 hf hE_A2 hE_b4 (by rw [hA2eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => two_in hL hf hE_B2 (d_c2_p1).symm hf_p1 hu hm_p1_B2 hm_c2_B2 hm_z_B2 hzf), (fun hu => K2 ⟨hf_p1, hu⟩)⟩) hg (by rw [hb4eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hA2eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_c2, d_z_p2⟩), (by rw [hA2eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s2).symm, (d_c2_s2).symm, (d_p2_s2).symm⟩), (by rw [hA2eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s4).symm, (d_c2_s4).symm, (d_p2_s4).symm⟩)⟩) hm_p1_B2 hf_p1 hm_c2_B2 hm_c2_A2 hm_z_B2 hm_z_b4)
    · have hf_p2 : p2 ∈ f := by rw [← h]; exact ht
      rcases pick_g hb3eq hb4eq hzf (fun ha hb => (fun hu => two_in hL hf hE_a3 d_s1_s2 ha hu hm_s1_a3 hm_s2_a3 hm_y_a3 hyf) hb) (fun ha hb => (fun hu => K3a ⟨ha, hu⟩) hb) (fun ha hb => (fun hu => K3b ⟨hu, ha⟩) hb) (fun ha hb => (fun hu => two_in hL hf hE_a4 d_s3_s4 ha hu hm_s3_a4 hm_s4_a4 hm_y_a4 hyf) hb) with hg | hg
      · exact hC (crown_of hE_B1 hf hE_A1 hE_b3 (by rw [hA1eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => two_in hL hf hE_B1 (d_c1_p2).symm hf_p2 hu hm_p2_B1 hm_c1_B1 hm_z_B1 hzf), (fun hu => K2 ⟨hu, hf_p2⟩)⟩) hg (by rw [hb3eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hA1eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_c1, d_z_p1⟩), (by rw [hA1eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s1).symm, (d_c1_s1).symm, (d_p1_s1).symm⟩), (by rw [hA1eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s3).symm, (d_c1_s3).symm, (d_p1_s3).symm⟩)⟩) hm_p2_B1 hf_p2 hm_c1_B1 hm_c1_A1 hm_z_B1 hm_z_b3)
      · exact hC (crown_of hE_B1 hf hE_A1 hE_b4 (by rw [hA1eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => two_in hL hf hE_B1 (d_c1_p2).symm hf_p2 hu hm_p2_B1 hm_c1_B1 hm_z_B1 hzf), (fun hu => K2 ⟨hu, hf_p2⟩)⟩) hg (by rw [hb4eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [hA1eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_c1, d_z_p1⟩), (by rw [hA1eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s2).symm, (d_c1_s2).symm, (d_p1_s2).symm⟩), (by rw [hA1eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_s4).symm, (d_c1_s4).symm, (d_p1_s4).symm⟩)⟩) hm_p2_B1 hf_p2 hm_c1_B1 hm_c1_A1 hm_z_B1 hm_z_b4)
    · have hf_s1 : s1 ∈ f := by rw [← h]; exact ht
      rcases pick_g hB1eq hB2eq hzf (fun ha hb => (fun hu => two_in hL hf hE_c0 d_c1_c2 ha hu hm_c1_c0 hm_c2_c0 hm_x_c0 hxf) hb) (fun ha hb => (fun hu => two_in hL hf hE_A1 d_c1_p1 ha hu hm_c1_A1 hm_p1_A1 hm_y_A1 hyf) hb) (fun ha hb => (fun hu => two_in hL hf hE_A2 (d_c2_p2).symm ha hu hm_p2_A2 hm_c2_A2 hm_y_A2 hyf) hb) (fun ha hb => (fun hu => K2 ⟨hu, ha⟩) hb) with hg | hg
      · exact hC (crown_of hE_b3 hf hE_a4 hE_B1 (by rw [ha4eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => two_in hL hf hE_b3 d_s1_s3 hf_s1 hu hm_s1_b3 hm_s3_b3 hm_z_b3 hzf), (fun hu => K3a ⟨hf_s1, hu⟩)⟩) hg (by rw [hB1eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [ha4eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_s3, d_z_s4⟩), (by rw [ha4eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_c1).symm, d_c1_s3, d_c1_s4⟩), (by rw [ha4eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_p2).symm, d_p2_s3, d_p2_s4⟩)⟩) hm_s1_b3 hf_s1 hm_s3_b3 hm_s3_a4 hm_z_b3 hm_z_B1)
      · exact hC (crown_of hE_b3 hf hE_a4 hE_B2 (by rw [ha4eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => two_in hL hf hE_b3 d_s1_s3 hf_s1 hu hm_s1_b3 hm_s3_b3 hm_z_b3 hzf), (fun hu => K3a ⟨hf_s1, hu⟩)⟩) hg (by rw [hB2eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [ha4eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_s3, d_z_s4⟩), (by rw [ha4eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_c2).symm, d_c2_s3, d_c2_s4⟩), (by rw [ha4eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_p1).symm, d_p1_s3, d_p1_s4⟩)⟩) hm_s1_b3 hf_s1 hm_s3_b3 hm_s3_a4 hm_z_b3 hm_z_B2)
    · have hf_s2 : s2 ∈ f := by rw [← h]; exact ht
      rcases pick_g hB1eq hB2eq hzf (fun ha hb => (fun hu => two_in hL hf hE_c0 d_c1_c2 ha hu hm_c1_c0 hm_c2_c0 hm_x_c0 hxf) hb) (fun ha hb => (fun hu => two_in hL hf hE_A1 d_c1_p1 ha hu hm_c1_A1 hm_p1_A1 hm_y_A1 hyf) hb) (fun ha hb => (fun hu => two_in hL hf hE_A2 (d_c2_p2).symm ha hu hm_p2_A2 hm_c2_A2 hm_y_A2 hyf) hb) (fun ha hb => (fun hu => K2 ⟨hu, ha⟩) hb) with hg | hg
      · exact hC (crown_of hE_b4 hf hE_a4 hE_B1 (by rw [ha4eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => K3b ⟨hf_s2, hu⟩), (fun hu => two_in hL hf hE_b4 d_s2_s4 hf_s2 hu hm_s2_b4 hm_s4_b4 hm_z_b4 hzf)⟩) hg (by rw [hB1eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [ha4eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_s3, d_z_s4⟩), (by rw [ha4eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_c1).symm, d_c1_s3, d_c1_s4⟩), (by rw [ha4eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_p2).symm, d_p2_s3, d_p2_s4⟩)⟩) hm_s2_b4 hf_s2 hm_s4_b4 hm_s4_a4 hm_z_b4 hm_z_B1)
      · exact hC (crown_of hE_b4 hf hE_a4 hE_B2 (by rw [ha4eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => K3b ⟨hf_s2, hu⟩), (fun hu => two_in hL hf hE_b4 d_s2_s4 hf_s2 hu hm_s2_b4 hm_s4_b4 hm_z_b4 hzf)⟩) hg (by rw [hB2eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [ha4eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_s3, d_z_s4⟩), (by rw [ha4eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_c2).symm, d_c2_s3, d_c2_s4⟩), (by rw [ha4eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_p1).symm, d_p1_s3, d_p1_s4⟩)⟩) hm_s2_b4 hf_s2 hm_s4_b4 hm_s4_a4 hm_z_b4 hm_z_B2)
    · have hf_s3 : s3 ∈ f := by rw [← h]; exact ht
      rcases pick_g hB1eq hB2eq hzf (fun ha hb => (fun hu => two_in hL hf hE_c0 d_c1_c2 ha hu hm_c1_c0 hm_c2_c0 hm_x_c0 hxf) hb) (fun ha hb => (fun hu => two_in hL hf hE_A1 d_c1_p1 ha hu hm_c1_A1 hm_p1_A1 hm_y_A1 hyf) hb) (fun ha hb => (fun hu => two_in hL hf hE_A2 (d_c2_p2).symm ha hu hm_p2_A2 hm_c2_A2 hm_y_A2 hyf) hb) (fun ha hb => (fun hu => K2 ⟨hu, ha⟩) hb) with hg | hg
      · exact hC (crown_of hE_b3 hf hE_a3 hE_B1 (by rw [ha3eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => two_in hL hf hE_b3 (d_s1_s3).symm hf_s3 hu hm_s3_b3 hm_s1_b3 hm_z_b3 hzf), (fun hu => K3b ⟨hu, hf_s3⟩)⟩) hg (by rw [hB1eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [ha3eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_s1, d_z_s2⟩), (by rw [ha3eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_c1).symm, d_c1_s1, d_c1_s2⟩), (by rw [ha3eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_p2).symm, d_p2_s1, d_p2_s2⟩)⟩) hm_s3_b3 hf_s3 hm_s1_b3 hm_s1_a3 hm_z_b3 hm_z_B1)
      · exact hC (crown_of hE_b3 hf hE_a3 hE_B2 (by rw [ha3eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => two_in hL hf hE_b3 (d_s1_s3).symm hf_s3 hu hm_s3_b3 hm_s1_b3 hm_z_b3 hzf), (fun hu => K3b ⟨hu, hf_s3⟩)⟩) hg (by rw [hB2eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [ha3eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_s1, d_z_s2⟩), (by rw [ha3eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_c2).symm, d_c2_s1, d_c2_s2⟩), (by rw [ha3eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_p1).symm, d_p1_s1, d_p1_s2⟩)⟩) hm_s3_b3 hf_s3 hm_s1_b3 hm_s1_a3 hm_z_b3 hm_z_B2)
    · have hf_s4 : s4 ∈ f := by rw [← h]; exact ht
      rcases pick_g hB1eq hB2eq hzf (fun ha hb => (fun hu => two_in hL hf hE_c0 d_c1_c2 ha hu hm_c1_c0 hm_c2_c0 hm_x_c0 hxf) hb) (fun ha hb => (fun hu => two_in hL hf hE_A1 d_c1_p1 ha hu hm_c1_A1 hm_p1_A1 hm_y_A1 hyf) hb) (fun ha hb => (fun hu => two_in hL hf hE_A2 (d_c2_p2).symm ha hu hm_p2_A2 hm_c2_A2 hm_y_A2 hyf) hb) (fun ha hb => (fun hu => K2 ⟨hu, ha⟩) hb) with hg | hg
      · exact hC (crown_of hE_b4 hf hE_a3 hE_B1 (by rw [ha3eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => K3a ⟨hu, hf_s4⟩), (fun hu => two_in hL hf hE_b4 (d_s2_s4).symm hf_s4 hu hm_s4_b4 hm_s2_b4 hm_z_b4 hzf)⟩) hg (by rw [hB1eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [ha3eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_s1, d_z_s2⟩), (by rw [ha3eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_c1).symm, d_c1_s1, d_c1_s2⟩), (by rw [ha3eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_p2).symm, d_p2_s1, d_p2_s2⟩)⟩) hm_s4_b4 hf_s4 hm_s2_b4 hm_s2_a3 hm_z_b4 hm_z_B1)
      · exact hC (crown_of hE_b4 hf hE_a3 hE_B2 (by rw [ha3eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨hyf, (fun hu => K3a ⟨hu, hf_s4⟩), (fun hu => two_in hL hf hE_b4 (d_s2_s4).symm hf_s4 hu hm_s4_b4 hm_s2_b4 hm_z_b4 hzf)⟩) hg (by rw [hB2eq]; simp only [disjoint_insert_right, disjoint_singleton_right]; exact ⟨(by rw [ha3eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_z).symm, d_z_s1, d_z_s2⟩), (by rw [ha3eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_c2).symm, d_c2_s1, d_c2_s2⟩), (by rw [ha3eq]; simp only [mem_insert, mem_singleton, not_or]; exact ⟨(d_y_p1).symm, d_p1_s1, d_p1_s2⟩)⟩) hm_s4_b4 hf_s4 hm_s2_b4 hm_s2_a3 hm_z_b4 hm_z_B2)

end CrownPf
namespace CrownPf
open OMA.S_arxiv_2107_14713 Finset

variable {n : ℕ}

lemma reduce_step {E : Finset (Finset (Fin n))} (hL : IsLinear3 E) (hC : ¬ HasCrown E)
    (ih : ∀ E' : Finset (Finset (Fin n)), E'.card < E.card → IsLinear3 E' → ¬ HasCrown E' →
      2 * E'.card ≤ 3 * (E'.biUnion id).card)
    {e : Finset (Fin n)} (he : e ∈ E) {x y z : Fin n} (hx : x ∈ e) (hy : y ∈ e) (hz : z ∈ e)
    (dx5 : (star E x).card ≤ 5) (dy5 : (star E y).card ≤ 5) (dz5 : (star E z).card ≤ 5)
    (S : Finset (Fin n)) (hSV : S ⊆ E.biUnion id) (hS9 : 9 ≤ S.card) (hxS : x ∈ S)
    (hSf : ∀ f ∈ E, (f ∩ S).Nonempty → (x ∈ f ∨ y ∈ f ∨ z ∈ f)) :
    2 * E.card ≤ 3 * (E.biUnion id).card := by
  classical
  set ES := E.filter (fun f => (f ∩ S).Nonempty) with hESdef
  set E' := E.filter (fun f => ¬ (f ∩ S).Nonempty) with hE'def
  have hsplit : ES.card + E'.card = E.card := card_filter_add_card_filter_not _
  have hES : ES ⊆ insert e ((star E x).erase e ∪ (star E y).erase e ∪ (star E z).erase e) := by
    intro f hf
    rw [hESdef, mem_filter] at hf
    by_cases hfe : f = e
    · exact mem_insert.2 (Or.inl hfe)
    · apply mem_insert_of_mem
      rcases hSf f hf.1 hf.2 with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_erase.2 ⟨hfe, mem_star.2 ⟨hf.1, h⟩⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_erase.2 ⟨hfe, mem_star.2 ⟨hf.1, h⟩⟩))
      · exact mem_union_right _ (mem_erase.2 ⟨hfe, mem_star.2 ⟨hf.1, h⟩⟩)
  have hEScard : ES.card ≤ 13 := by
    have h1 := card_le_card hES
    have h2 := card_insert_le e ((star E x).erase e ∪ (star E y).erase e ∪ (star E z).erase e)
    have h3 := card_union_le ((star E x).erase e ∪ (star E y).erase e) ((star E z).erase e)
    have h4 := card_union_le ((star E x).erase e) ((star E y).erase e)
    have := star_erase_card he hx
    have := star_erase_card he hy
    have := star_erase_card he hz
    omega
  have heES : e ∈ ES := by
    rw [hESdef, mem_filter]; exact ⟨he, x, mem_inter.2 ⟨hx, hxS⟩⟩
  have hlt : E'.card < E.card := by
    have := card_pos.2 ⟨e, heES⟩; omega
  have hV' : E'.biUnion id ⊆ (E.biUnion id) \ S := by
    intro v hv
    rw [mem_biUnion] at hv
    obtain ⟨f, hf, hvf⟩ := hv
    rw [hE'def, mem_filter] at hf
    rw [mem_sdiff]
    exact ⟨mem_biUnion.2 ⟨f, hf.1, hvf⟩, fun hvS => hf.2 ⟨v, mem_inter.2 ⟨hvf, hvS⟩⟩⟩
  have h1 := ih E' hlt (linear_mono (filter_subset _ _) hL)
    (fun h => hC (crown_mono (filter_subset _ _) h))
  have h2 := card_le_card hV'
  rw [card_sdiff_of_subset hSV] at h2
  have h3 := card_le_card hSV
  omega

theorem upper : ∀ (k : ℕ) (E : Finset (Finset (Fin n))), E.card = k → IsLinear3 E →
    ¬ HasCrown E → 2 * E.card ≤ 3 * (E.biUnion id).card := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro E hk hL hC
  have ih' : ∀ E' : Finset (Finset (Fin n)), E'.card < E.card → IsLinear3 E' → ¬ HasCrown E' →
      2 * E'.card ≤ 3 * (E'.biUnion id).card := fun E' h => ih E'.card (hk ▸ h) E' rfl
  by_cases hall : ∀ f ∈ E, (2 / 3 : ℚ) ≤ ∑ v ∈ f, 1 / ((star E v).card : ℚ)
  · have h1 := Finset.sum_le_sum hall
    rw [double_count, Finset.sum_const, nsmul_eq_mul] at h1
    have : ((2 * E.card : ℕ) : ℚ) ≤ ((3 * (E.biUnion id).card : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this
  · push_neg at hall
    obtain ⟨f, hf, hlt⟩ := hall
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 (hL.1 f hf)
    have hx : x ∈ ({x, y, z} : Finset (Fin n)) := by simp
    have hy : y ∈ ({x, y, z} : Finset (Fin n)) := by simp
    have hz : z ∈ ({x, y, z} : Finset (Fin n)) := by simp
    rw [sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton,
      ← add_assoc] at hlt
    have dx1 : 1 ≤ (star E x).card := card_pos.2 ⟨_, mem_star.2 ⟨hf, hx⟩⟩
    have dy1 : 1 ≤ (star E y).card := card_pos.2 ⟨_, mem_star.2 ⟨hf, hy⟩⟩
    have dz1 : 1 ≤ (star E z).card := card_pos.2 ⟨_, mem_star.2 ⟨hf, hz⟩⟩
    rcases arith _ _ _ dx1 dy1 dz1 hlt with h | h | h | h | h | h | h
    · exact absurd (greedy hL hf hx hy hz hxy hxz hyz h.1 h.2.1 h.2.2) hC
    · exact absurd (greedy hL hf hy hx hz hxy.symm hyz hxz h.1 h.2.1 h.2.2) hC
    · exact absurd (greedy hL hf hx hz hy hxz hxy hyz.symm h.1 h.2.1 h.2.2) hC
    · exact absurd (greedy hL hf hz hx hy hxz.symm hyz.symm hxy h.1 h.2.1 h.2.2) hC
    · exact absurd (greedy hL hf hy hz hx hyz hxy.symm hxz.symm h.1 h.2.1 h.2.2) hC
    · exact absurd (greedy hL hf hz hy hx hyz.symm hxz.symm hxy.symm h.1 h.2.1 h.2.2) hC
    · obtain ⟨a4, a5, b4, b5, c4, c5, hsum⟩ := h
      by_cases hyy : (star E y).card = 5
      · by_cases hzz : (star E z).card = 5
        · obtain ⟨S, h1, h2, h3, h4⟩ := bad hL hC hf hx hy hz hxy hxz hyz a4 hyy hzz
          exact reduce_step hL hC ih' hf hx hy hz a5 b5 c5 S h1 h2 h3 h4
        · have hxx : (star E x).card = 5 := by omega
          obtain ⟨S, h1, h2, h3, h4⟩ :=
            bad hL hC hf hz hx hy hxz.symm hyz.symm hxy c4 hxx hyy
          exact reduce_step hL hC ih' hf hz hx hy c5 a5 b5 S h1 h2 h3 h4
      · have hxx : (star E x).card = 5 := by omega
        have hzz : (star E z).card = 5 := by omega
        obtain ⟨S, h1, h2, h3, h4⟩ := bad hL hC hf hy hx hz hxy.symm hyz hxz b4 hxx hzz
        exact reduce_step hL hC ih' hf hy hx hz b5 a5 c5 S h1 h2 h3 h4

end CrownPf
namespace CrownPf
open OMA.S_arxiv_2107_14713 Finset

def L7 : Finset (Finset (Fin 7)) := {{0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}

lemma L7_card : L7.card = 6 := by decide +kernel

lemma L7_card3 : ∀ l ∈ L7, l.card = 3 := by decide +kernel

lemma L7_spec : ∀ l ∈ L7, ∀ a ∈ l, ∀ b ∈ l, (a : ℕ) < 3 → (b : ℕ) < 3 → a = b := by decide +kernel

lemma L7_big : ∀ l ∈ L7, ∃ a ∈ l, 3 ≤ (a : ℕ) := by decide +kernel

lemma L7_lin : ∀ l ∈ L7, ∀ l' ∈ L7, l ≠ l' → (l ∩ l').card ≤ 1 := by decide +kernel

lemma L7_crown : ∀ l1 ∈ L7, ∀ l2 ∈ L7, ∀ l ∈ L7, ∀ q1 ∈ l1, ∀ q2 ∈ l2,
    ¬ (l1 ∩ l2 = ∅ ∧ 3 ≤ (q1 : ℕ) ∧ 3 ≤ (q2 : ℕ) ∧ q1 ∈ l ∧ q2 ∈ l) := by decide +kernel

def ι (n : ℕ) (k : Fin ((n - 3) / 4)) : Fin 7 ↪ Fin n :=
  ⟨fun i => ⟨if (i : ℕ) < 3 then i else i + 4 * k, by
      have := k.2; have := i.2; split <;> omega⟩, by
    intro i j h
    have h' := congrArg Fin.val h
    simp only at h'
    apply Fin.ext
    split_ifs at h' <;> omega⟩

lemma ι_val {n : ℕ} (k : Fin ((n - 3) / 4)) (i : Fin 7) :
    ((ι n k i : Fin n) : ℕ) = if (i : ℕ) < 3 then (i : ℕ) else (i : ℕ) + 4 * (k : ℕ) := rfl

lemma ι_big {n : ℕ} {k k' : Fin ((n - 3) / 4)} {i i' : Fin 7} (h : ι n k i = ι n k' i')
    (hi : 3 ≤ (i : ℕ)) : k = k' ∧ i = i' := by
  have h' := congrArg Fin.val h
  rw [ι_val, ι_val] at h'
  have := i.2; have := i'.2
  split_ifs at h' with h1 h2 h2
  · omega
  · omega
  · omega
  · have hk : (k : ℕ) = k' := by omega
    exact ⟨Fin.ext hk, Fin.ext (by omega)⟩

lemma ι_small {n : ℕ} {k k' : Fin ((n - 3) / 4)} {i i' : Fin 7} (h : ι n k i = ι n k' i')
    (hi : (i : ℕ) < 3) : (i' : ℕ) < 3 := by
  have h' := congrArg Fin.val h
  rw [ι_val, ι_val] at h'
  split_ifs at h' <;> omega

def lift (n : ℕ) (k : Fin ((n - 3) / 4)) : Finset (Fin 7) ↪ Finset (Fin n) :=
  ⟨fun l => l.map (ι n k), map_injective _⟩

def Eb (n : ℕ) : Finset (Finset (Fin n)) := univ.biUnion (fun k => L7.map (lift n k))

lemma mem_Eb {n : ℕ} {f : Finset (Fin n)} : f ∈ Eb n ↔ ∃ k, ∃ l ∈ L7, l.map (ι n k) = f := by
  simp [Eb, lift]

lemma Eb_card (n : ℕ) : (Eb n).card = 6 * ((n - 3) / 4) := by
  rw [Eb, card_biUnion]
  · simp [L7_card, mul_comm]
  · intro k _ k' _ hkk'
    rw [Function.onFun, disjoint_left]
    intro f hf hf'
    simp only [mem_map, lift, Function.Embedding.coeFn_mk] at hf hf'
    obtain ⟨l, hl, rfl⟩ := hf
    obtain ⟨l', hl', hll'⟩ := hf'
    obtain ⟨a, ha, ha3⟩ := L7_big l hl
    have : ι n k a ∈ l'.map (ι n k') := hll' ▸ mem_map_of_mem _ ha
    obtain ⟨b, _, hb⟩ := mem_map.1 this
    exact hkk' (ι_big hb.symm ha3).1

lemma Eb_lin (n : ℕ) : IsLinear3 (Eb n) := by
  classical
  refine ⟨?_, ?_⟩
  · intro f hf
    obtain ⟨k, l, hl, rfl⟩ := mem_Eb.1 hf
    rw [card_map, L7_card3 l hl]
  · intro f hf g hg hfg
    obtain ⟨k, l, hl, rfl⟩ := mem_Eb.1 hf
    obtain ⟨k', l', hl', rfl⟩ := mem_Eb.1 hg
    by_cases hk : k = k'
    · subst hk
      rw [← map_inter, card_map]
      exact L7_lin l hl l' hl' (fun h => hfg (h ▸ rfl))
    · rw [card_le_one]
      intro a ha b hb
      obtain ⟨ha1, ha2⟩ := mem_inter.1 ha
      obtain ⟨hb1, hb2⟩ := mem_inter.1 hb
      obtain ⟨qa, hqa, rfl⟩ := mem_map.1 ha1
      obtain ⟨qb, hqb, rfl⟩ := mem_map.1 hb1
      obtain ⟨ra, _, hra⟩ := mem_map.1 ha2
      obtain ⟨rb, _, hrb⟩ := mem_map.1 hb2
      have hqa3 : (qa : ℕ) < 3 := by
        by_contra hc
        exact hk (ι_big hra.symm (by omega)).1
      have hqb3 : (qb : ℕ) < 3 := by
        by_contra hc
        exact hk (ι_big hrb.symm (by omega)).1
      rw [L7_spec l hl qa hqa qb hqb hqa3 hqb3]

lemma core {n : ℕ} {ea eb : Finset (Fin n)} (hea : ea ∈ Eb n) (heb : eb ∈ Eb n)
    (hd : Disjoint ea eb) {k : Fin ((n - 3) / 4)} {l : Finset (Fin 7)} (hl : l ∈ L7)
    {qa qb : Fin 7} (hqa : qa ∈ l) (hqb : qb ∈ l) (ha3 : 3 ≤ (qa : ℕ)) (hb3 : 3 ≤ (qb : ℕ))
    (hpa : ι n k qa ∈ ea) (hpb : ι n k qb ∈ eb) : False := by
  obtain ⟨ka, la, hla, rfl⟩ := mem_Eb.1 hea
  obtain ⟨kb, lb, hlb, rfl⟩ := mem_Eb.1 heb
  obtain ⟨ra, hra, hra'⟩ := mem_map.1 hpa
  obtain ⟨rb, hrb, hrb'⟩ := mem_map.1 hpb
  obtain ⟨hka, hqa'⟩ := ι_big hra'.symm ha3
  obtain ⟨hkb, hqb'⟩ := ι_big hrb'.symm hb3
  subst hka hkb hqa' hqb'
  rw [disjoint_map, disjoint_iff_inter_eq_empty] at hd
  exact L7_crown la hla lb hlb l hl qa hra qb hrb ⟨hd, ha3, hb3, hqa, hqb⟩

lemma Eb_crown (n : ℕ) : ¬ HasCrown (Eb n) := by
  classical
  rintro ⟨e1, h1, e2, h2, e3, h3, b, hb, d12, d13, d23, ⟨p1, hp1⟩, ⟨p2, hp2⟩, ⟨p3, hp3⟩⟩
  obtain ⟨k, l, hl, rfl⟩ := mem_Eb.1 hb
  obtain ⟨hp1e, hp1b⟩ := mem_inter.1 hp1
  obtain ⟨hp2e, hp2b⟩ := mem_inter.1 hp2
  obtain ⟨hp3e, hp3b⟩ := mem_inter.1 hp3
  obtain ⟨q1, hq1, rfl⟩ := mem_map.1 hp1b
  obtain ⟨q2, hq2, rfl⟩ := mem_map.1 hp2b
  obtain ⟨q3, hq3, rfl⟩ := mem_map.1 hp3b
  have ne12 : q1 ≠ q2 := fun h => disjoint_left.1 d12 hp1e (h ▸ hp2e)
  have ne13 : q1 ≠ q3 := fun h => disjoint_left.1 d13 hp1e (h ▸ hp3e)
  have ne23 : q2 ≠ q3 := fun h => disjoint_left.1 d23 hp2e (h ▸ hp3e)
  by_cases c1 : (q1 : ℕ) < 3
  · have c2 : 3 ≤ (q2 : ℕ) := by
      by_contra h; exact ne12 (L7_spec l hl q1 hq1 q2 hq2 c1 (by omega))
    have c3 : 3 ≤ (q3 : ℕ) := by
      by_contra h; exact ne13 (L7_spec l hl q1 hq1 q3 hq3 c1 (by omega))
    exact core h2 h3 d23 hl hq2 hq3 c2 c3 hp2e hp3e
  · by_cases c2 : (q2 : ℕ) < 3
    · have c3 : 3 ≤ (q3 : ℕ) := by
        by_contra h; exact ne23 (L7_spec l hl q2 hq2 q3 hq3 c2 (by omega))
      exact core h1 h3 d13 hl hq1 hq3 (by omega) c3 hp1e hp3e
    · exact core h1 h2 d12 hl hq1 hq2 (by omega) (by omega) hp1e hp2e

lemma set_bdd (n : ℕ) {m : ℕ}
    (hm : m ∈ {m | ∃ E : Finset (Finset (Fin n)), IsLinear3 E ∧ ¬ HasCrown E ∧ E.card = m}) :
    2 * m ≤ 3 * n := by
  obtain ⟨E, hL, hC, rfl⟩ := hm
  have h1 := upper E.card E rfl hL hC
  have h2 : (E.biUnion id).card ≤ n := by
    have := card_le_univ (E.biUnion id)
    simpa using this
  omega

lemma ex_upper (n : ℕ) : 2 * ex n ≤ 3 * n := by
  have hne : ({m | ∃ E : Finset (Finset (Fin n)), IsLinear3 E ∧ ¬ HasCrown E ∧ E.card = m} :
      Set ℕ).Nonempty :=
    ⟨0, ∅, ⟨by simp, by simp⟩, by simp [HasCrown], rfl⟩
  have : ex n ≤ 3 * n / 2 := by
    apply csSup_le hne
    intro m hm
    have := set_bdd n hm
    omega
  omega

lemma ex_lower (n : ℕ) : 3 * n ≤ 2 * ex n + 18 := by
  have hbdd : BddAbove {m | ∃ E : Finset (Finset (Fin n)), IsLinear3 E ∧ ¬ HasCrown E ∧
      E.card = m} := ⟨3 * n, fun m hm => by have := set_bdd n hm; omega⟩
  have h : (Eb n).card ≤ ex n := le_csSup hbdd ⟨Eb n, Eb_lin n, Eb_crown n, rfl⟩
  rw [Eb_card] at h
  omega

end CrownPf

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2107_14713.main := by
  have hlow : Tendsto (fun n : ℕ => (3 / 2 : ℝ) - 9 / (n : ℝ)) atTop (𝓝 (3 / 2)) := by
    simpa using (tendsto_const_nhds (x := (3 / 2 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (9 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := CrownPf.ex_lower n
    have h' : (3 : ℝ) * n ≤ 2 * (OMA.S_arxiv_2107_14713.ex n : ℝ) + 18 := by exact_mod_cast h
    have key : (OMA.S_arxiv_2107_14713.ex n : ℝ) / n - (3 / 2 - 9 / n) =
        (2 * OMA.S_arxiv_2107_14713.ex n + 18 - 3 * n) / (2 * n) := by
      field_simp
      ring
    have : 0 ≤ (OMA.S_arxiv_2107_14713.ex n : ℝ) / n - (3 / 2 - 9 / n) := by
      rw [key]; apply div_nonneg <;> linarith
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := CrownPf.ex_upper n
    have h' : 2 * (OMA.S_arxiv_2107_14713.ex n : ℝ) ≤ 3 * n := by exact_mod_cast h
    rw [div_le_iff₀ hn']
    linarith
