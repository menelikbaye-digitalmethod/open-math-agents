import OMAStatements.S_arxiv_2609_06558
-- Credit: @LordMike. Shortened from the proof by @marcusbuffett.

/-!
Proof for arXiv:2609.06558: the rational nine-member family G9 of Proposition 4.1 of the paper
(Lian, Xue, Yuan) is non-separable and has covering factor 625/591, which exceeds
2/3 + 2/(3 sqrt 3).

Members are given in planar coordinates as corner plus ratio: the paper's parameter vector
x = (x1, x2, x3) gives the corner (x2, x3) and ratio 1 - x1 - x2 - x3. Non-separability follows
the coloring criterion of Lemma 2.2: each of the fifteen segment relations of (4.4) is witnessed
by explicit rational points, a separating line colors every member by its side, and every
coloring compatible with the relations is constant.
-/

namespace OMA.P_arxiv_2609_06558

open OMA.S_arxiv_2609_06558
open scoped Pointwise

lemma mem_hom {ξ : ℝ × ℝ} {τ : ℝ} (hτ : 0 < τ) {p : ℝ × ℝ} :
    p ∈ ξ +ᵥ τ • triangle ↔ ξ.1 ≤ p.1 ∧ ξ.2 ≤ p.2 ∧ p.1 + p.2 ≤ ξ.1 + ξ.2 + τ := by
  rw [Set.mem_vadd_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hy
    obtain ⟨h1, h2, h3⟩ := hz
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨τ • (τ⁻¹ • (p - ξ)), Set.smul_mem_smul_set ?_, ?_⟩
    · simp only [triangle, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul]
      have hi : 0 ≤ τ⁻¹ := inv_nonneg.2 hτ.le
      refine ⟨mul_nonneg hi (by linarith), mul_nonneg hi (by linarith), ?_⟩
      rw [← mul_add, inv_mul_le_iff₀ hτ]
      linarith
    · rw [smul_smul, mul_inv_cancel₀ hτ.ne', one_smul, vadd_eq_add]
      abel

lemma convex_tri : Convex ℝ triangle := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨k1, k2, k3⟩ := hy
  simp only [triangle, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  refine ⟨by nlinarith [mul_nonneg ha h1, mul_nonneg hb k1],
    by nlinarith [mul_nonneg ha h2, mul_nonneg hb k2],
    by nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left k3 hb]⟩

lemma side {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (a : ℝ × ℝ) (b : ℝ)
    (hmiss : ∀ p ∈ S, a.1 * p.1 + a.2 * p.2 ≠ b) {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hpb : a.1 * p.1 + a.2 * p.2 < b) : a.1 * q.1 + a.2 * q.2 < b := by
  by_contra h
  have hq' : b < a.1 * q.1 + a.2 * q.2 :=
    lt_of_le_of_ne (not_lt.mp h) (Ne.symm (hmiss q hq))
  set u := a.1 * q.1 + a.2 * q.2 - b with hu
  set v := b - (a.1 * p.1 + a.2 * p.2) with hv
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have huv : 0 < u + v := by linarith
  have hmem := hS hp hq (div_nonneg hu0.le huv.le) (div_nonneg hv0.le huv.le)
    (by field_simp)
  apply hmiss _ hmem
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp
  rw [hu, hv]
  ring

lemma side_iff {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (a : ℝ × ℝ) (b : ℝ)
    (hmiss : ∀ p ∈ S, a.1 * p.1 + a.2 * p.2 ≠ b) {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S) :
    a.1 * p.1 + a.2 * p.2 < b ↔ a.1 * q.1 + a.2 * q.2 < b :=
  ⟨side hS a b hmiss hp hq, side hS a b hmiss hq hp⟩

lemma rel {S T U : Set (ℝ × ℝ)} (hS : Convex ℝ S) (hT : Convex ℝ T) (hU : Convex ℝ U)
    (a : ℝ × ℝ) (b : ℝ) (mS : ∀ p ∈ S, a.1 * p.1 + a.2 * p.2 ≠ b)
    (mT : ∀ p ∈ T, a.1 * p.1 + a.2 * p.2 ≠ b) (mU : ∀ p ∈ U, a.1 * p.1 + a.2 * p.2 ≠ b)
    {s t w P Q : ℝ × ℝ} (hs : s ∈ S) (ht : t ∈ T) (hw : w ∈ U) {θ : ℝ} (h0 : 0 < θ)
    (h1 : θ < 1) (hP : P ∈ S) (hQ : Q ∈ T) (hR : θ • P + (1 - θ) • Q ∈ U) :
    (a.1 * s.1 + a.2 * s.2 < b ↔ a.1 * t.1 + a.2 * t.2 < b) →
      (a.1 * w.1 + a.2 * w.2 < b ↔ a.1 * s.1 + a.2 * s.2 < b) := by
  intro h
  have eR : a.1 * (θ • P + (1 - θ) • Q).1 + a.2 * (θ • P + (1 - θ) • Q).2 =
      θ * (a.1 * P.1 + a.2 * P.2) + (1 - θ) * (a.1 * Q.1 + a.2 * Q.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have iP := side_iff hS a b mS hs hP
  have iQ := side_iff hT a b mT ht hQ
  have iR := side_iff hU a b mU hw hR
  have nP := mS P hP
  have nQ := mT Q hQ
  have nR := mU _ hR
  set x := a.1 * P.1 + a.2 * P.2
  set y := a.1 * Q.1 + a.2 * Q.2
  by_cases hsb : a.1 * s.1 + a.2 * s.2 < b
  · have hx : x < b := iP.1 hsb
    have hy : y < b := iQ.1 (h.1 hsb)
    have : a.1 * (θ • P + (1 - θ) • Q).1 + a.2 * (θ • P + (1 - θ) • Q).2 < b := by
      rw [eR]
      nlinarith [mul_pos h0 (sub_pos.2 hx), mul_pos (sub_pos.2 h1) (sub_pos.2 hy)]
    exact ⟨fun _ => hsb, fun _ => iR.2 this⟩
  · have hx : b < x := lt_of_le_of_ne (not_lt.mp (fun hh => hsb (iP.2 hh))) (Ne.symm nP)
    have hy : b < y := lt_of_le_of_ne
      (not_lt.mp (fun hh => hsb (h.2 (iQ.2 hh)))) (Ne.symm nQ)
    have : b < a.1 * (θ • P + (1 - θ) • Q).1 + a.2 * (θ • P + (1 - θ) • Q).2 := by
      rw [eR]
      nlinarith [mul_pos h0 (sub_pos.2 hx), mul_pos (sub_pos.2 h1) (sub_pos.2 hy)]
    exact ⟨fun hh => absurd (iR.1 hh) (not_lt.mpr this.le), fun hh => absurd hh hsb⟩

lemma coloring : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      (b3 = b5 → b0 = b3) →
      (b6 = b8 → b0 = b6) →
      (b0 = b5 → b6 = b0) →
      (b0 = b8 → b3 = b0) →
      (b3 = b8 → b4 = b3) →
      (b4 = b3 → b1 = b4) →
      (b7 = b6 → b1 = b7) →
      (b1 = b3 → b7 = b1) →
      (b1 = b6 → b4 = b1) →
      (b4 = b6 → b5 = b4) →
      (b5 = b4 → b2 = b5) →
      (b8 = b7 → b2 = b8) →
      (b2 = b4 → b8 = b2) →
      (b2 = b7 → b5 = b2) →
      (b5 = b7 → b3 = b5) →
      b1 = b0 ∧ b2 = b0 ∧ b3 = b0 ∧ b4 = b0 ∧ b5 = b0 ∧ b6 = b0 ∧ b7 = b0 ∧ b8 = b0 := by
  intro b0 b1 b2 b3 b4 b5 b6 b7 b8
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    cases b7 <;> cases b8 <;> simp

/-- Corners of the nine members, in the order A0 A1 A2 B0 B1 B2 C0 C1 C2. -/
noncomputable def xi : Fin 9 → ℝ × ℝ :=
  ![((252/625 : ℝ), (2971/10000 : ℝ)), ((727/2500 : ℝ), (252/625 : ℝ)), ((2971/10000 : ℝ), (727/2500 : ℝ)), ((4003/10000 : ℝ), (3079/10000 : ℝ)), ((563/2000 : ℝ), (4003/10000 : ℝ)), ((3079/10000 : ℝ), (563/2000 : ℝ)), ((253/625 : ℝ), (0 : ℝ)), ((187/625 : ℝ), (253/625 : ℝ)), ((0 : ℝ), (187/625 : ℝ))]

/-- Ratios of the nine members. -/
noncomputable def tau : Fin 9 → ℝ :=
  ![(89/10000 : ℝ), (89/10000 : ℝ), (89/10000 : ℝ), (103/10000 : ℝ), (103/10000 : ℝ), (103/10000 : ℝ), (37/125 : ℝ), (37/125 : ℝ), (37/125 : ℝ)]


lemma tau_pos : ∀ i, 0 < tau i := by
  intro i
  fin_cases i <;> norm_num [tau]

lemma corner_mem (i : Fin 9) : xi i ∈ xi i +ᵥ tau i • triangle := by
  rw [mem_hom (tau_pos i)]
  refine ⟨le_rfl, le_rfl, ?_⟩
  linarith [tau_pos i]

lemma convex_mem (i : Fin 9) : Convex ℝ (xi i +ᵥ tau i • triangle) :=
  (convex_tri.smul (tau i)).vadd (xi i)

lemma R (a : ℝ × ℝ) (b : ℝ) (hmiss : ∀ i, ∀ p ∈ xi i +ᵥ tau i • triangle, a.1 * p.1 + a.2 * p.2 ≠ b)
    (X Y Z : Fin 9) (θ : ℝ) (P Q : ℝ × ℝ) (h0 : 0 < θ := by norm_num) (h1 : θ < 1 := by norm_num)
    (hP : P ∈ xi X +ᵥ tau X • triangle := by rw [mem_hom (tau_pos _)]; simp [xi, tau]; norm_num)
    (hQ : Q ∈ xi Y +ᵥ tau Y • triangle := by rw [mem_hom (tau_pos _)]; simp [xi, tau]; norm_num)
    (hR : θ • P + (1 - θ) • Q ∈ xi Z +ᵥ tau Z • triangle := by rw [mem_hom (tau_pos _)]; simp [xi, tau]; norm_num) :
    decide (a.1 * (xi X).1 + a.2 * (xi X).2 < b) = decide (a.1 * (xi Y).1 + a.2 * (xi Y).2 < b) →
      decide (a.1 * (xi Z).1 + a.2 * (xi Z).2 < b) = decide (a.1 * (xi X).1 + a.2 * (xi X).2 < b) := fun h =>
  decide_eq_decide.mpr
    (rel (convex_mem X) (convex_mem Y) (convex_mem Z) a b (hmiss X) (hmiss Y) (hmiss Z)
      (corner_mem X) (corner_mem Y) (corner_mem Z) h0 h1 hP hQ hR (decide_eq_decide.mp h))

lemma nonsep : IsNonSeparable (fun i => xi i +ᵥ tau i • triangle) := by
  rintro ⟨a, b, -, hmiss, ⟨i, hi⟩, ⟨j, hj⟩⟩
  have r0 := R a b hmiss 3 5 0 (12/13) ((2667/6500), (3079/10000)) ((2583/8125), (563/2000)) 
  have r1 := R a b hmiss 6 8 0 (211/212) ((53677/132500), (31343/106000)) ((41/132500), (315291/530000)) 
  have r2 := R a b hmiss 0 5 6 (12/13) ((4824801/11710000), (2971/10000)) ((931273/2927500), (563/2000)) 
  have r3 := R a b hmiss 0 8 3 (113/114) ((8758193/21695000), (6627901/21695000)) ((8954/542375), (1569338/2711875)) 
  have r4 := R a b hmiss 3 8 4 (26/37) ((4030447/10068000), (37372579/117460000)) ((407/629250), (4363777/7341250)) 
  have r5 := R a b hmiss 4 3 1 (12/13) ((4577/16250), (2667/6500)) ((2603/6500), (2583/8125)) 
  have r6 := R a b hmiss 7 6 1 (211/212) ((187/625), (53677/132500)) ((253/625), (41/132500)) 
  have r7 := R a b hmiss 1 3 7 (12/13) ((727/2500), (4824801/11710000)) ((4003/10000), (931273/2927500)) 
  have r8 := R a b hmiss 1 6 4 (113/114) ((727/2500), (8758193/21695000)) ((253/625), (8954/542375)) 
  have r9 := R a b hmiss 4 6 5 (26/37) ((563/2000), (4030447/10068000)) ((253/625), (407/629250)) 
  have r10 := R a b hmiss 5 4 2 (12/13) ((3079/10000), (4577/16250)) ((563/2000), (2603/6500)) 
  have r11 := R a b hmiss 8 7 2 (211/212) ((31343/106000), (187/625)) ((315291/530000), (253/625)) 
  have r12 := R a b hmiss 2 4 8 (12/13) ((2971/10000), (727/2500)) ((563/2000), (4003/10000)) 
  have r13 := R a b hmiss 2 7 5 (113/114) ((6627901/21695000), (727/2500)) ((1569338/2711875), (253/625)) 
  have r14 := R a b hmiss 5 7 3 (26/37) ((37372579/117460000), (563/2000)) ((4363777/7341250), (253/625)) 
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := coloring (decide (a.1 * (xi 0).1 + a.2 * (xi 0).2 < b)) (decide (a.1 * (xi 1).1 + a.2 * (xi 1).2 < b)) (decide (a.1 * (xi 2).1 + a.2 * (xi 2).2 < b)) (decide (a.1 * (xi 3).1 + a.2 * (xi 3).2 < b)) (decide (a.1 * (xi 4).1 + a.2 * (xi 4).2 < b)) (decide (a.1 * (xi 5).1 + a.2 * (xi 5).2 < b)) (decide (a.1 * (xi 6).1 + a.2 * (xi 6).2 < b)) (decide (a.1 * (xi 7).1 + a.2 * (xi 7).2 < b)) (decide (a.1 * (xi 8).1 + a.2 * (xi 8).2 < b)) r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14
  have hall : ∀ k : Fin 9, decide (a.1 * (xi k).1 + a.2 * (xi k).2 < b) =
      decide (a.1 * (xi 0).1 + a.2 * (xi 0).2 < b) := by
    intro k
    fin_cases k
    · rfl
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
  have ci := hi (xi i) (corner_mem i)
  have cj := hj (xi j) (corner_mem j)
  have h1 := hall i
  have h2 := hall j
  rw [← h2, decide_eq_decide] at h1
  exact absurd (h1.1 ci) (not_lt.mpr cj.le)

lemma cover_one : (1 : ℝ) ∈ {s : ℝ | 0 < s ∧ ∃ η : ℝ × ℝ,
    (⋃ i, xi i +ᵥ tau i • triangle) ⊆ η +ᵥ s • triangle} := by
  refine ⟨one_pos, 0, ?_⟩
  intro p hp
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
  rw [mem_hom (tau_pos k)] at hk
  rw [mem_hom one_pos]
  obtain ⟨h1, h2, h3⟩ := hk
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :=
    (by decide : ∀ k : Fin 9, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8) k <;>
  simp [xi, tau] at h1 h2 h3 ⊢ <;>
  exact ⟨by linarith, by linarith, by linarith⟩

lemma cover_ge {s : ℝ} (hs : s ∈ {s : ℝ | 0 < s ∧ ∃ η : ℝ × ℝ,
    (⋃ i, xi i +ᵥ tau i • triangle) ⊆ η +ᵥ s • triangle}) : 1 ≤ s := by
  obtain ⟨hs0, η, hcov⟩ := hs
  have m : ∀ (k : Fin 9) (p : ℝ × ℝ), p ∈ xi k +ᵥ tau k • triangle →
      η.1 ≤ p.1 ∧ η.2 ≤ p.2 ∧ p.1 + p.2 ≤ η.1 + η.2 + s := fun k p hp =>
    (mem_hom hs0).1 (hcov (Set.mem_iUnion.mpr ⟨k, hp⟩))
  have m1 := m 8 ((0 : ℝ), (187/625 : ℝ)) (by rw [mem_hom (tau_pos _)]; simp [xi, tau]; norm_num)
  have m2 := m 6 ((253/625 : ℝ), (0 : ℝ)) (by rw [mem_hom (tau_pos _)]; simp [xi, tau]; norm_num)
  have m3 := m 7 ((372/625 : ℝ), (253/625 : ℝ)) (by rw [mem_hom (tau_pos _)]; simp [xi, tau]; norm_num)
  norm_num at m1 m2 m3
  linarith [m1.1, m2.2.1, m3.2.2]

theorem main_proof :
    ∃ (n : ℕ) (ξ : Fin n → ℝ × ℝ) (τ : Fin n → ℝ), (∀ i, 0 < τ i) ∧
      IsNonSeparable (fun i => ξ i +ᵥ τ i • triangle) ∧
      threeMemberBound < coveringFactor triangle ξ τ := by
  refine ⟨9, xi, tau, tau_pos, nonsep, ?_⟩
  have hinf : 1 ≤ sInf {s : ℝ | 0 < s ∧ ∃ η : ℝ × ℝ,
      (⋃ i, xi i +ᵥ tau i • triangle) ⊆ η +ᵥ s • triangle} :=
    le_csInf ⟨1, cover_one⟩ (fun s hs => cover_ge hs)
  have hsum : ∑ i, tau i = 591 / 625 := by
    simp [Fin.sum_univ_succ, tau]
    norm_num
  have h3 : (171 / 100 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hb : threeMemberBound < 625 / 591 := by
    unfold threeMemberBound
    have hpos : (0 : ℝ) < 3 * Real.sqrt 3 := by positivity
    have : 2 / (3 * Real.sqrt 3) < 231 / 591 := by
      rw [div_lt_div_iff₀ hpos (by norm_num)]
      nlinarith
    linarith
  unfold coveringFactor
  rw [hsum]
  calc threeMemberBound < 625 / 591 := hb
    _ = 1 / (591 / 625) := by norm_num
    _ ≤ _ := by gcongr

end OMA.P_arxiv_2609_06558

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_06558.main :=
  OMA.P_arxiv_2609_06558.main_proof
