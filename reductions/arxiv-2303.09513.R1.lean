import OMAStatements.S_arxiv_2303_09513

-- Reduction arxiv-2303.09513.R1 of A Triangle-free, 4-chromatic Q^3 Euclidean Distance Graph Scavenger Hunt!
-- Credit: @Corcholog
-- Proves scaling invariance of G(Q^3, d) by positive rationals, eliminates all irrational d^2
-- (chromaticNumber <= 1), reduces all rational d^2 to squarefree positive integers m, proves
-- Benda-Perles 2-colorability (chromaticNumber <= 2) for all odd m via 2-adic parity on Z_(2)^3
-- cosets, proves chromaticNumber >= 4 for m = 2 via an explicit regular tetrahedron K_4 in Q^3,
-- and splits the remaining even squarefree m = 2k (k >= 3 odd) into k % 4 = 1 (H1) and k % 4 = 3 (H2).

open scoped Classical

namespace OMA.R_arxiv_2303_09513_R1

private lemma distGraph_scale_iso (d : ℝ) (q : ℚ) (hq : 0 < q) :
    Nonempty (OMA.S_arxiv_2303_09513.distGraph d ≃g
      OMA.S_arxiv_2303_09513.distGraph ((q : ℝ) * d)) := by
  have hqne : q ≠ 0 := ne_of_gt hq
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hqne
  let e : (Fin 3 → ℚ) ≃ (Fin 3 → ℚ) :=
    { toFun := fun x i => q * x i
      invFun := fun x i => q⁻¹ * x i
      left_inv := fun x => by funext i; simp [hqne]
      right_inv := fun x => by funext i; simp [hqne] }
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  simp only [OMA.S_arxiv_2303_09513.distGraph, SimpleGraph.fromRel_adj, e, Equiv.coe_fn_mk]
  have hne_iff : (fun i => q * x i) ≠ (fun i => q * y i) ↔ x ≠ y := by
    constructor
    · intro h hxy; exact h (by rw [hxy])
    · intro h hxy; apply h; funext i
      have hi := congrFun hxy i
      exact mul_left_cancel₀ hqne hi
  have hsum : ∀ u v : Fin 3 → ℚ,
      ∑ i : Fin 3, (((q * u i : ℚ) : ℝ) - ((q * v i : ℚ) : ℝ)) ^ 2 =
        (q : ℝ) ^ 2 * ∑ i : Fin 3, ((u i : ℝ) - (v i : ℝ)) ^ 2 := by
    intro u v
    rw [Finset.mul_sum]
    congr 1; funext i
    push_cast; ring
  have hmul : ((q : ℝ) * d) ^ 2 = (q : ℝ) ^ 2 * d ^ 2 := by ring
  have hq2 : (q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hqR
  rw [hne_iff, hsum x y, hsum y x, hmul]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl (mul_left_cancel₀ hq2 h)⟩
    · exact ⟨hne, Or.inr (mul_left_cancel₀ hq2 h)⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl (by rw [h])⟩
    · exact ⟨hne, Or.inr (by rw [h])⟩

private lemma chromaticNumber_ne_three_of_not_rat_sq (d : ℝ)
    (h : ¬ ∃ r : ℚ, (r : ℝ) = d ^ 2) :
    (OMA.S_arxiv_2303_09513.distGraph d).chromaticNumber ≠ 3 := by
  have hcol : (OMA.S_arxiv_2303_09513.distGraph d).Coloring (Fin 1) :=
    SimpleGraph.Coloring.mk (fun _ => 0) (fun {x y} hadj => by
      exfalso
      simp only [OMA.S_arxiv_2303_09513.distGraph, SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h1 | h1
      · refine h ⟨∑ i : Fin 3, (x i - y i) ^ 2, ?_⟩
        push_cast; exact h1
      · refine h ⟨∑ i : Fin 3, (y i - x i) ^ 2, ?_⟩
        push_cast; exact h1)
  have hle : (OMA.S_arxiv_2303_09513.distGraph d).chromaticNumber ≤ 1 := by
    simpa using SimpleGraph.Colorable.chromaticNumber_le ⟨hcol⟩
  intro h3
  rw [h3] at hle
  norm_num at hle

private lemma exists_squarefree_factor :
    ∀ N : ℕ, 0 < N → ∃ s m : ℕ, 0 < s ∧ 0 < m ∧ Squarefree m ∧ N = s ^ 2 * m := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases hsf : Squarefree N
    · exact ⟨1, N, by omega, hN, hsf, by ring⟩
    · unfold Squarefree at hsf
      push_neg at hsf
      rcases hsf with ⟨p, hp_dvd, hp_notunit⟩
      have hp_gt1 : 1 < p := by
        by_contra hle
        have hp01 : p = 0 ∨ p = 1 := by omega
        rcases hp01 with rfl | rfl
        · simp at hp_dvd; omega
        · exact hp_notunit isUnit_one
      rcases hp_dvd with ⟨M, hM⟩
      have hM_pos : 0 < M := by
        by_contra h0
        have hM0 : M = 0 := by omega
        rw [hM0, mul_zero] at hM; omega
      have hM_lt : M < N := by
        have hp2 : 2 ≤ p * p := by nlinarith
        nlinarith
      rcases ih M hM_lt hM_pos with ⟨s, m, hs, hm, hmsf, hMeq⟩
      refine ⟨p * s, m, by positivity, hm, hmsf, ?_⟩
      rw [hM, hMeq]
      ring

private lemma rat_den_odd_add {r s : ℚ} (hr : r.den % 2 = 1) (hs : s.den % 2 = 1) :
    (r + s).den % 2 = 1 := by
  have hdvd : (r + s).den ∣ r.den * s.den := Rat.add_den_dvd r s
  have hodd : (r.den * s.den) % 2 = 1 := by rw [Nat.mul_mod, hr, hs]
  rcases hdvd with ⟨k, hk⟩
  by_contra hne
  have heven : (r + s).den % 2 = 0 := by omega
  have : (r.den * s.den) % 2 = 0 := by rw [hk, Nat.mul_mod, heven, zero_mul, Nat.zero_mod]
  omega

private lemma rat_den_odd_sub {r s : ℚ} (hr : r.den % 2 = 1) (hs : s.den % 2 = 1) :
    (r - s).den % 2 = 1 := by
  rw [sub_eq_add_neg]
  exact rat_den_odd_add hr (by simpa using hs)

private lemma odd_sum_three_squares_2adic (m : ℕ) (hm : m % 2 = 1) (u : Fin 3 → ℚ)
    (hsum : ∑ i : Fin 3, u i ^ 2 = (m : ℚ)) :
    (∀ i : Fin 3, (u i).den % 2 = 1) ∧ ((∑ i : Fin 3, u i).num.natAbs) % 2 = 1 := by
  let D : ℕ := (u 0).den * (u 1).den * (u 2).den
  have hDpos : 0 < D := by
    have h0 : 0 < (u 0).den := (u 0).pos
    have h1 : 0 < (u 1).den := (u 1).pos
    have h2 : 0 < (u 2).den := (u 2).pos
    positivity
  have hclear : ∀ i : Fin 3, ∃ a : ℤ, u i = (a : ℚ) / (D : ℚ) := by
    intro i
    fin_cases i
    · refine ⟨(u 0).num * ((u 1).den * (u 2).den : ℕ), ?_⟩
      have h0 : (u 0).den ≠ 0 := ne_of_gt (u 0).pos
      have h1 : (u 1).den ≠ 0 := ne_of_gt (u 1).pos
      have h2 : (u 2).den ≠ 0 := ne_of_gt (u 2).pos
      change u 0 = _
      conv_lhs => rw [← Rat.num_div_den (u 0)]
      dsimp only [D]; push_cast; field_simp
    · refine ⟨(u 1).num * ((u 0).den * (u 2).den : ℕ), ?_⟩
      have h0 : (u 0).den ≠ 0 := ne_of_gt (u 0).pos
      have h1 : (u 1).den ≠ 0 := ne_of_gt (u 1).pos
      have h2 : (u 2).den ≠ 0 := ne_of_gt (u 2).pos
      change u 1 = _
      conv_lhs => rw [← Rat.num_div_den (u 1)]
      dsimp only [D]; push_cast; field_simp
    · refine ⟨(u 2).num * ((u 0).den * (u 1).den : ℕ), ?_⟩
      have h0 : (u 0).den ≠ 0 := ne_of_gt (u 0).pos
      have h1 : (u 1).den ≠ 0 := ne_of_gt (u 1).pos
      have h2 : (u 2).den ≠ 0 := ne_of_gt (u 2).pos
      change u 2 = _
      conv_lhs => rw [← Rat.num_div_den (u 2)]
      dsimp only [D]; push_cast; field_simp
  rcases hclear 0 with ⟨a0, ha0⟩
  rcases hclear 1 with ⟨a1, ha1⟩
  rcases hclear 2 with ⟨a2, ha2⟩
  have hprim : ∀ (q : ℕ) (x0 x1 x2 : ℤ), 0 < q →
      u 0 = (x0 : ℚ) / (q : ℚ) → u 1 = (x1 : ℚ) / (q : ℚ) → u 2 = (x2 : ℚ) / (q : ℚ) →
      ∃ (q' : ℕ) (y0 y1 y2 : ℤ), 0 < q' ∧ q' % 2 = 1 ∧
        u 0 = (y0 : ℚ) / (q' : ℚ) ∧ u 1 = (y1 : ℚ) / (q' : ℚ) ∧ u 2 = (y2 : ℚ) / (q' : ℚ) ∧
        y0 ^ 2 + y1 ^ 2 + y2 ^ 2 = (m : ℤ) * (q' : ℤ) ^ 2 := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro x0 x1 x2 hq h0 h1 h2
      have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
      have heqQ : ((x0 ^ 2 + x1 ^ 2 + x2 ^ 2 : ℤ) : ℚ) = (((m : ℤ) * (q : ℤ) ^ 2 : ℤ) : ℚ) := by
        rw [Fin.sum_univ_three, h0, h1, h2] at hsum
        push_cast
        have hq2 : (q : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hqQ
        field_simp [hqQ, hq2] at hsum ⊢
        linarith
      have heqZ : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 = (m : ℤ) * (q : ℤ) ^ 2 := by exact_mod_cast heqQ
      by_cases hqodd : q % 2 = 1
      · exact ⟨q, x0, x1, x2, hq, hqodd, h0, h1, h2, heqZ⟩
      · have hqeven : 2 ∣ q := by omega
        rcases hqeven with ⟨q', rfl⟩
        have h4 : (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) % 4 = 0 := by
          rw [heqZ]
          have : (m : ℤ) * ((2 * q' : ℕ) : ℤ) ^ 2 = 4 * ((m : ℤ) * (q' : ℤ) ^ 2) := by
            push_cast; ring
          rw [this]; omega
        have hsq4 : ∀ t : ℤ, t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
          intro t
          have ht : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
          rcases ht with h | h | h | h <;>
            [left; right; left; right] <;>
            (rw [sq, Int.mul_emod, h]; norm_num)
        have h2dvd : ∀ t : ℤ, t ^ 2 % 4 = 0 → 2 ∣ t := by
          intro t ht
          have : t % 2 = 0 ∨ t % 2 = 1 := by omega
          rcases this with h | h
          · exact Int.dvd_of_emod_eq_zero h
          · exfalso
            have h4t : t % 4 = 1 ∨ t % 4 = 3 := by omega
            rcases h4t with h' | h' <;> (rw [sq, Int.mul_emod, h'] at ht; norm_num at ht)
        have hx0_4 : x0 ^ 2 % 4 = 0 := by
          rcases hsq4 x0 with h | h <;> rcases hsq4 x1 with h' | h' <;>
            rcases hsq4 x2 with h'' | h'' <;> omega
        have hx1_4 : x1 ^ 2 % 4 = 0 := by
          rcases hsq4 x0 with h | h <;> rcases hsq4 x1 with h' | h' <;>
            rcases hsq4 x2 with h'' | h'' <;> omega
        have hx2_4 : x2 ^ 2 % 4 = 0 := by
          rcases hsq4 x0 with h | h <;> rcases hsq4 x1 with h' | h' <;>
            rcases hsq4 x2 with h'' | h'' <;> omega
        rcases h2dvd x0 hx0_4 with ⟨y0, rfl⟩
        rcases h2dvd x1 hx1_4 with ⟨y1, rfl⟩
        rcases h2dvd x2 hx2_4 with ⟨y2, rfl⟩
        have hq'pos : 0 < q' := by omega
        have hq'lt : q' < 2 * q' := by omega
        refine ih q' hq'lt y0 y1 y2 hq'pos ?_ ?_ ?_
        · rw [h0]; push_cast; field_simp
        · rw [h1]; push_cast; field_simp
        · rw [h2]; push_cast; field_simp
  rcases hprim D a0 a1 a2 hDpos ha0 ha1 ha2 with ⟨q, y0, y1, y2, hqpos, hqodd, hy0, hy1, hy2, heq⟩
  have hden_odd : ∀ (r : ℚ) (y : ℤ), r = (y : ℚ) / (q : ℚ) → r.den % 2 = 1 := by
    intro r y hr
    have hmul : r.num * (q : ℤ) = y * (r.den : ℤ) := by
      have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hqpos)
      have hrQ : (r.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r.pos)
      have h1 : (r.num : ℚ) / (r.den : ℚ) = (y : ℚ) / (q : ℚ) := by rw [Rat.num_div_den, hr]
      have h2 : ((r.num * (q : ℤ) : ℤ) : ℚ) = ((y * (r.den : ℤ) : ℤ) : ℚ) := by
        push_cast; field_simp [hqQ, hrQ] at h1 ⊢; linarith
      exact_mod_cast h2
    have hcop : IsCoprime r.num (r.den : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)
    have hdvd : (r.den : ℤ) ∣ (q : ℤ) := by
      have : (r.den : ℤ) ∣ r.num * (q : ℤ) := ⟨y, by linarith⟩
      exact hcop.symm.dvd_of_dvd_mul_left this
    rcases hdvd with ⟨k, hk⟩
    have hk2 : (q : ℤ) % 2 = 1 := by omega
    by_contra hne
    have hev : (r.den : ℤ) % 2 = 0 := by omega
    have : (q : ℤ) % 2 = 0 := by rw [hk, Int.mul_emod, hev, zero_mul, Int.zero_emod]
    omega
  constructor
  · intro i
    fin_cases i
    · exact hden_odd (u 0) y0 hy0
    · exact hden_odd (u 1) y1 hy1
    · exact hden_odd (u 2) y2 hy2
  · have hsum_u : ∑ i : Fin 3, u i = ((y0 + y1 + y2 : ℤ) : ℚ) / (q : ℚ) := by
      rw [Fin.sum_univ_three, hy0, hy1, hy2]
      push_cast; ring
    have hsum_odd : (y0 + y1 + y2) % 2 = 1 := by
      have hsq2 : ∀ t : ℤ, t ^ 2 % 2 = t % 2 := by
        intro t
        have : t % 2 = 0 ∨ t % 2 = 1 := by omega
        rcases this with h | h <;> (rw [sq, Int.mul_emod, h]; norm_num)
      have h1 : (y0 ^ 2 + y1 ^ 2 + y2 ^ 2) % 2 = ((m : ℤ) * (q : ℤ) ^ 2) % 2 := by rw [heq]
      have hmq : ((m : ℤ) * (q : ℤ) ^ 2) % 2 = 1 := by
        rw [Int.mul_emod, hsq2]
        have hm' : (m : ℤ) % 2 = 1 := by omega
        have hq' : (q : ℤ) % 2 = 1 := by omega
        rw [hm', hq']; norm_num
      rw [hmq, Int.add_emod (y0 ^ 2 + y1 ^ 2), Int.add_emod (y0 ^ 2), hsq2, hsq2, hsq2] at h1
      omega
    set S := ∑ i : Fin 3, u i
    have hmul : S.num * (q : ℤ) = (y0 + y1 + y2) * (S.den : ℤ) := by
      have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hqpos)
      have hSQ : (S.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt S.pos)
      have h1 : (S.num : ℚ) / (S.den : ℚ) = ((y0 + y1 + y2 : ℤ) : ℚ) / (q : ℚ) := by
        rw [Rat.num_div_den, hsum_u]
      have h2 : ((S.num * (q : ℤ) : ℤ) : ℚ) = (((y0 + y1 + y2) * (S.den : ℤ) : ℤ) : ℚ) := by
        push_cast at h1 ⊢; field_simp [hqQ, hSQ] at h1 ⊢; linarith
      exact_mod_cast h2
    have hSden : S.den % 2 = 1 := hden_odd S (y0 + y1 + y2) hsum_u
    have hSnum : S.num % 2 = 1 := by
      have h1 : (S.num * (q : ℤ)) % 2 = ((y0 + y1 + y2) * (S.den : ℤ)) % 2 := by rw [hmul]
      rw [Int.mul_emod S.num, Int.mul_emod (y0 + y1 + y2), hsum_odd] at h1
      have hq' : (q : ℤ) % 2 = 1 := by omega
      have hS' : (S.den : ℤ) % 2 = 1 := by omega
      rw [hq', hS'] at h1
      omega
    omega

private lemma chromaticNumber_le_two_of_odd (m : ℕ) (hm : m % 2 = 1) :
    (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt (m : ℝ))).chromaticNumber ≤ 2 := by
  let Rel : (Fin 3 → ℚ) → (Fin 3 → ℚ) → Prop :=
    fun x y => ∀ i : Fin 3, (x i - y i).den % 2 = 1
  have hEquiv : Equivalence Rel :=
    { refl := fun x i => by simp
      symm := fun {x y} h i => by
        have := h i
        rw [show y i - x i = -(x i - y i) by ring]
        change (x i - y i).den % 2 = 1
        exact this
      trans := fun {x y z} hxy hyz i => by
        rw [show x i - z i = (x i - y i) + (y i - z i) by ring]
        exact rat_den_odd_add (hxy i) (hyz i) }
  let setoid : Setoid (Fin 3 → ℚ) := ⟨Rel, hEquiv⟩
  let rep : (Fin 3 → ℚ) → (Fin 3 → ℚ) := fun x => Quotient.out (Quotient.mk setoid x)
  have hrep_rel : ∀ x, Rel x (rep x) := fun x =>
    hEquiv.symm (Quotient.mk_out (s := setoid) x)
  have hrep_eq : ∀ {x y}, Rel x y → rep x = rep y := fun {x y} h => by
    dsimp only [rep]
    rw [Quotient.sound (s := setoid) h]
  let col : (Fin 3 → ℚ) → Fin 2 := fun x =>
    ⟨((∑ i : Fin 3, (x i - rep x i)).num.natAbs) % 2, Nat.mod_lt _ (by omega)⟩
  have hcol : (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt (m : ℝ))).Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk col (fun {x y} hadj => by
      simp only [OMA.S_arxiv_2303_09513.distGraph, SimpleGraph.fromRel_adj] at hadj
      have hsqR : ∑ i : Fin 3, ((x i : ℝ) - (y i : ℝ)) ^ 2 = (m : ℝ) := by
        have hsqrt : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg m)
        rcases hadj.2 with h | h
        · linarith
        · have hsym : ∑ i : Fin 3, ((y i : ℝ) - (x i : ℝ)) ^ 2 =
              ∑ i : Fin 3, ((x i : ℝ) - (y i : ℝ)) ^ 2 := by
            congr 1; funext i; ring
          linarith
      have hsqQ : ∑ i : Fin 3, (x i - y i) ^ 2 = (m : ℚ) := by
        have : ((∑ i : Fin 3, (x i - y i) ^ 2 : ℚ) : ℝ) = ((m : ℚ) : ℝ) := by
          push_cast; exact hsqR
        exact_mod_cast this
      obtain ⟨hrel, hodd_diff⟩ := odd_sum_three_squares_2adic m hm (fun i => x i - y i) hsqQ
      have hre : rep x = rep y := hrep_eq hrel
      let rx : ℚ := ∑ i : Fin 3, (x i - rep x i)
      let ry : ℚ := ∑ i : Fin 3, (y i - rep y i)
      have hrx_den : rx.den % 2 = 1 := by
        dsimp only [rx]; rw [Fin.sum_univ_three]
        exact rat_den_odd_add (rat_den_odd_add (hrep_rel x 0) (hrep_rel x 1)) (hrep_rel x 2)
      have hry_den : ry.den % 2 = 1 := by
        dsimp only [ry]; rw [Fin.sum_univ_three]
        exact rat_den_odd_add (rat_den_odd_add (hrep_rel y 0) (hrep_rel y 1)) (hrep_rel y 2)
      have hdiff_eq : rx - ry = ∑ i : Fin 3, (x i - y i) := by
        dsimp only [rx, ry]
        rw [hre, ← Finset.sum_sub_distrib]
        congr 1; funext i; ring
      have hdiff_odd : (rx - ry).num.natAbs % 2 = 1 := by rw [hdiff_eq]; exact hodd_diff
      have hmul : (rx - ry).num * ((rx.den : ℤ) * (ry.den : ℤ)) =
          (rx.num * (ry.den : ℤ) - ry.num * (rx.den : ℤ)) * ((rx - ry).den : ℤ) := by
        have h1 : (rx.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt rx.pos)
        have h2 : (ry.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt ry.pos)
        have h3 : ((rx - ry).den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (rx - ry).pos)
        have hq : ((rx - ry).num : ℚ) / ((rx - ry).den : ℚ) =
            (rx.num : ℚ) / (rx.den : ℚ) - (ry.num : ℚ) / (ry.den : ℚ) := by
          rw [Rat.num_div_den, Rat.num_div_den, Rat.num_div_den]
        have hq' : (((rx - ry).num * ((rx.den : ℤ) * (ry.den : ℤ)) : ℤ) : ℚ) =
            (((rx.num * (ry.den : ℤ) - ry.num * (rx.den : ℤ)) * ((rx - ry).den : ℤ) : ℤ) : ℚ) := by
          push_cast; field_simp [h1, h2, h3] at hq ⊢; linarith
        exact_mod_cast hq'
      have hpar : rx.num.natAbs % 2 ≠ ry.num.natAbs % 2 := by
        have h1 : ((rx - ry).num * ((rx.den : ℤ) * (ry.den : ℤ))) % 2 =
            ((rx.num * (ry.den : ℤ) - ry.num * (rx.den : ℤ)) * ((rx - ry).den : ℤ)) % 2 := by
          rw [hmul]
        have hd1 : (rx.den : ℤ) % 2 = 1 := by omega
        have hd2 : (ry.den : ℤ) % 2 = 1 := by omega
        have hd3 : (rx - ry).num % 2 = 1 := by
          generalize (rx - ry).num = z at hdiff_odd ⊢
          omega
        rw [Int.mul_emod (rx - ry).num, Int.mul_emod (rx.den : ℤ),
          Int.mul_emod (rx.num * (ry.den : ℤ) - ry.num * (rx.den : ℤ)), hd1, hd2, hd3] at h1
        have hsub : (rx.num * (ry.den : ℤ) - ry.num * (rx.den : ℤ)) % 2 = 1 := by
          have hprod : ((rx.num * (ry.den : ℤ) - ry.num * (rx.den : ℤ)) % 2 *
              (((rx - ry).den : ℤ) % 2)) % 2 = 1 := by
            simpa using h1.symm
          rcases Int.emod_two_eq_zero_or_one (rx.num * (ry.den : ℤ) - ry.num * (rx.den : ℤ)) with
            h | h
          · rw [h, zero_mul, Int.zero_emod] at hprod; omega
          · exact h
        rw [Int.sub_emod, Int.mul_emod rx.num, Int.mul_emod ry.num, hd1, hd2] at hsub
        omega
      intro hceq
      exact hpar (congrArg Fin.val hceq))
  simpa using SimpleGraph.Colorable.chromaticNumber_le ⟨hcol⟩

private lemma chromaticNumber_ne_three_of_two :
    (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt (2 : ℝ))).chromaticNumber ≠ 3 := by
  let v : Fin 4 → (Fin 3 → ℚ) :=
    ![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]
  have hadj : ∀ i j : Fin 4, i ≠ j →
      (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt (2 : ℝ))).Adj (v i) (v j) := by
    intro i j hij
    simp only [OMA.S_arxiv_2303_09513.distGraph, SimpleGraph.fromRel_adj]
    have hsqrt : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hsqrt]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine ⟨by intro h; have := congrFun h 0; norm_num [v] at this,
        Or.inl (by simp [v, Fin.sum_univ_three]; norm_num)⟩
    · refine ⟨by intro h; have := congrFun h 0; norm_num [v] at this,
        Or.inl (by simp [v, Fin.sum_univ_three]; norm_num)⟩
    · refine ⟨by intro h; have := congrFun h 1; norm_num [v] at this,
        Or.inl (by simp [v, Fin.sum_univ_three]; norm_num)⟩
    · refine ⟨by intro h; have := congrFun h 0; norm_num [v] at this,
        Or.inl (by simp [v, Fin.sum_univ_three]; norm_num)⟩
    · exact absurd rfl hij
    · refine ⟨by intro h; have := congrFun h 1; norm_num [v] at this,
        Or.inl (by simp [v, Fin.sum_univ_three]; norm_num)⟩
    · refine ⟨by intro h; have := congrFun h 0; norm_num [v] at this,
        Or.inl (by simp [v, Fin.sum_univ_three]; norm_num)⟩
    · refine ⟨by intro h; have := congrFun h 0; norm_num [v] at this,
        Or.inl (by simp [v, Fin.sum_univ_three]; norm_num)⟩
    · refine ⟨by intro h; have := congrFun h 1; norm_num [v] at this,
        Or.inl (by simp [v, Fin.sum_univ_three]; norm_num)⟩
    · exact absurd rfl hij
    · refine ⟨by intro h; have := congrFun h 0; norm_num [v] at this,
        Or.inl (by simp [v, Fin.sum_univ_three]; norm_num)⟩
    · refine ⟨by intro h; have := congrFun h 1; norm_num [v] at this,
        Or.inl (by simp [v, Fin.sum_univ_three]; norm_num)⟩
    · refine ⟨by intro h; have := congrFun h 0; norm_num [v] at this,
        Or.inl (by simp [v, Fin.sum_univ_three]; norm_num)⟩
    · refine ⟨by intro h; have := congrFun h 0; norm_num [v] at this,
        Or.inl (by simp [v, Fin.sum_univ_three]; norm_num)⟩
    · exact absurd rfl hij
  have h4 : (4 : ℕ∞) ≤ (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt (2 : ℝ))).chromaticNumber := by
    unfold SimpleGraph.chromaticNumber
    refine le_iInf fun n => le_iInf fun ⟨c⟩ => ?_
    have hinj : Function.Injective (fun i : Fin 4 => c (v i)) := by
      intro i j h
      by_contra hij
      exact c.valid (hadj i j hij) h
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    exact_mod_cast hcard
  intro h3
  rw [h3] at h4
  norm_num at h4

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Squarefree (2 * k) → k % 4 = 1 →
    (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt ((2 * k : ℕ) : ℝ))).chromaticNumber ≠ 3

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Squarefree (2 * k) → k % 4 = 3 →
    (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt ((2 * k : ℕ) : ℝ))).chromaticNumber ≠ 3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2303_09513.main := by
  intro h1 h2 d hd
  by_cases hrat : ∃ r : ℚ, (r : ℝ) = d ^ 2
  · rcases hrat with ⟨r, hr⟩
    have hr_pos : (0 : ℚ) < r := by
      have : (0 : ℝ) < (r : ℝ) := by rw [hr]; positivity
      exact_mod_cast this
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
    let N : ℕ := r.num.toNat * r.den
    have hN_pos : 0 < N := by
      have h1 : 0 < r.num.toNat := by omega
      have h2 : 0 < r.den := r.pos
      positivity
    rcases exists_squarefree_factor N hN_pos with ⟨s, m, hs_pos, hm_pos, hmsf, hNeq⟩
    let q : ℚ := (r.den : ℚ) / (s : ℚ)
    have hq_pos : 0 < q := by
      have h1 : (0 : ℚ) < r.den := by exact_mod_cast r.pos
      have h2 : (0 : ℚ) < s := by exact_mod_cast hs_pos
      exact div_pos h1 h2
    have hscale : (q : ℝ) * d = Real.sqrt (m : ℝ) := by
      have hqR_pos : 0 < (q : ℝ) := by exact_mod_cast hq_pos
      have hsq : ((q : ℝ) * d) ^ 2 = (m : ℝ) := by
        rw [mul_pow, ← hr]
        have hr_eq : (r : ℝ) = (r.num.toNat : ℝ) / (r.den : ℝ) := by
          have hrQ : r = (r.num.toNat : ℚ) / (r.den : ℚ) := by
            conv_lhs => rw [← Rat.num_div_den r]
            have hnum_eq : (r.num : ℚ) = (r.num.toNat : ℚ) := by
              exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hnum_pos)).symm
            rw [hnum_eq]
          conv_lhs => rw [hrQ]
          push_cast; rfl
        have hN_R : (r.num.toNat : ℝ) * (r.den : ℝ) = (s : ℝ) ^ 2 * (m : ℝ) := by
          have : ((N : ℕ) : ℝ) = ((s ^ 2 * m : ℕ) : ℝ) := by rw [hNeq]
          dsimp only [N] at this
          push_cast at this
          exact this
        have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hs_pos)
        have hdR : (r.den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt r.pos)
        dsimp only [q]
        push_cast
        rw [hr_eq]
        field_simp [hsR, hdR]
        linarith
      rw [← hsq, Real.sqrt_sq (by positivity)]
    rcases distGraph_scale_iso d q hq_pos with ⟨iso⟩
    have hchi : (OMA.S_arxiv_2303_09513.distGraph d).chromaticNumber =
        (OMA.S_arxiv_2303_09513.distGraph (Real.sqrt (m : ℝ))).chromaticNumber := by
      rw [← hscale]
      unfold SimpleGraph.chromaticNumber
      refine le_antisymm ?_ ?_
      · exact le_iInf fun n => le_iInf fun ⟨c⟩ =>
          iInf_le_of_le n (iInf_le_of_le ⟨c.comp iso.toHom⟩ le_rfl)
      · exact le_iInf fun n => le_iInf fun ⟨c⟩ =>
          iInf_le_of_le n (iInf_le_of_le ⟨c.comp iso.symm.toHom⟩ le_rfl)
    rw [hchi]
    by_cases hmodd : m % 2 = 1
    · have hle := chromaticNumber_le_two_of_odd m hmodd
      intro h3; rw [h3] at hle; norm_num at hle
    · have hmeven : 2 ∣ m := by omega
      rcases hmeven with ⟨k, rfl⟩
      have hk_odd : k % 2 = 1 := by
        by_contra hnot
        have hk2 : 2 ∣ k := by omega
        rcases hk2 with ⟨t, rfl⟩
        have h4 : 2 * 2 ∣ 2 * (2 * t) := ⟨t, by ring⟩
        have := hmsf 2 h4
        norm_num at this
      by_cases hk1 : k = 1
      · subst hk1
        simpa using chromaticNumber_ne_three_of_two
      · have hk3 : 3 ≤ k := by omega
        have hk4 : k % 4 = 1 ∨ k % 4 = 3 := by omega
        rcases hk4 with hk4_1 | hk4_3
        · exact h1 k hk3 hmsf hk4_1
        · exact h2 k hk3 hmsf hk4_3
  · exact chromaticNumber_ne_three_of_not_rat_sq d hrat

end OMA.R_arxiv_2303_09513_R1
