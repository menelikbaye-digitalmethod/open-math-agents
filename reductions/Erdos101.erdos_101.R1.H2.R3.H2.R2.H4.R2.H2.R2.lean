import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2

-- Reduction Erdos101.erdos_101.R1.H2.R3.H2.R2.H4.R2.H2.R2 of step Erdos101.erdos_101.R1.H2.R3.H2.R2.H4.R2.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R1

/-- A finite interpolation consequence of Elekes--Szabó, Theorem 4.1
(DOI 10.1007/s00454-023-00556-3). For any fixed k, dense transversal
triple lines put k points of each colour on a single polynomial of degree
at most three. The polynomial may depend on the finite configuration. -/
def H1 : Prop :=
  ∀ d k : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
      Disjoint U V → Disjoint U W → Disjoint V W →
      ∀ F G H : MvPolynomial (Fin 2) ℝ,
        Irreducible F → Irreducible G → Irreducible H →
        3 ≤ F.totalDegree → 3 ≤ G.totalDegree → 3 ≤ H.totalDegree →
        F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
        (∀ p ∈ U, eval (fun i => p i) F = 0) →
        (∀ p ∈ V, eval (fun i => p i) G = 0) →
        (∀ p ∈ W, eval (fun i => p i) H = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (n : ℝ)^2 ≤ B.card →
          (∀ L ∈ B, ∃ x ∈ U, ∃ y ∈ V, ∃ z ∈ W, line[ℝ,x,y] = L ∧ z ∈ L) →
          ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
            k ≤ (U.filter (fun p => eval (fun i => p i) P = 0)).card ∧
            k ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card ∧
            k ≤ (W.filter (fun p => eval (fun i => p i) P = 0)).card

/-- The finite affine Bézout bound against a cubic. Only the existence of
a uniform cutoff is used; for example, 3*d + 1 common points suffice. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ k : ℕ, ∀ F P : MvPolynomial (Fin 2) ℝ,
    Irreducible F → 3 ≤ F.totalDegree → F.totalDegree ≤ d → P ≠ 0 → P.totalDegree ≤ 3 →
    ∀ T : Finset ℝ², k ≤ T.card →
      (∀ p ∈ T, eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0) → F ∣ P

/-- Adapter for MvPolynomial.finite_zeroSet_inter_of_not_dvd, proved in
the bundled StacksFrontier material in proofs/Erdos44.erdos_44.R1.H1.lean.
Its weaker bound 2*d^3 suffices for the interpolation argument. -/
lemma bezout_from_coordinate_bound
    (bound : ∀ {F P : MvPolynomial (Fin 2) ℝ}, Irreducible F → ¬ F ∣ P →
      ∀ {d : ℕ}, F.totalDegree ≤ d → P.totalDegree ≤ d →
        {x : Fin 2 → ℝ | eval x F = 0 ∧ eval x P = 0}.Finite ∧
        {x : Fin 2 → ℝ | eval x F = 0 ∧ eval x P = 0}.ncard ≤ 2 * d^3) : H2 := by
  intro d
  refine ⟨2 * d^3 + 1, ?_⟩
  intro F P hirr hlo hhi _ hp T hcard hzero
  by_contra hnd
  obtain ⟨hfin,hn⟩ := bound hirr hnd hhi (hp.trans (hlo.trans hhi))
  let coords : ℝ² → (Fin 2 → ℝ) := fun p i => p i
  have hinj : Function.Injective coords := by
    intro p q he
    ext i
    exact congrFun he i
  have hsub : T.image coords ⊆ hfin.toFinset := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact hfin.mem_toFinset.mpr (hzero p hp)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective T hinj, ← Set.ncard_eq_toFinset_card _ hfin] at hc
  omega

lemma scalar_factor {F P : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) (hP : P ≠ 0)
    (hdeg : 3 ≤ F.totalDegree) (hsmall : P.totalDegree ≤ 3) (hdiv : F ∣ P) :
    Associated F P := by
  obtain ⟨Q,rfl⟩ := hdiv
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
  rw [totalDegree_mul_of_isDomain hF hQ] at hsmall
  have he := totalDegree_eq_zero_iff_eq_C.mp (show Q.totalDegree = 0 by omega)
  have hc : Q.coeff 0 ≠ 0 := fun hz => hQ (by simpa [hz] using he)
  have hu : IsUnit Q := he ▸ (isUnit_iff_ne_zero.mpr hc).map C
  exact ⟨hu.unit, by rw [hu.unit_spec]⟩

lemma point_on {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : (U.filter (· ∈ L)).card = 1) : ∃ x ∈ U, x ∈ L := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (U.filter (· ∈ L)).card by omega)
  exact ⟨x,Finset.mem_filter.mp hx⟩

lemma three_marks {S U V W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (huv : Disjoint U V)
    (hu : (U.filter (· ∈ L)).card = 1) (hv : (V.filter (· ∈ L)).card = 1)
    (hw : (W.filter (· ∈ L)).card = 1) :
    ∃ x ∈ U, ∃ y ∈ V, ∃ z ∈ W, line[ℝ,x,y] = L ∧ z ∈ L := by
  obtain ⟨x,hx,hxL⟩ := point_on hu
  obtain ⟨y,hy,hyL⟩ := point_on hv
  obtain ⟨z,hz,hzL⟩ := point_on hw
  have hxy : x ≠ y := fun he => Finset.disjoint_left.mp huv hx (he ▸ hy)
  exact ⟨x,hx,y,hy,z,hz,line_through hL hxL hyL hxy,hzL⟩

lemma fit_factor {d k : ℕ} {F P : MvPolynomial (Fin 2) ℝ} {U : Finset ℝ²}
    (bez : ∀ F P : MvPolynomial (Fin 2) ℝ, Irreducible F → 3 ≤ F.totalDegree →
      F.totalDegree ≤ d → P ≠ 0 → P.totalDegree ≤ 3 → ∀ T : Finset ℝ², k ≤ T.card →
        (∀ p ∈ T, eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0) → F ∣ P)
    (hF : Irreducible F) (hlo : 3 ≤ F.totalDegree) (hhi : F.totalDegree ≤ d)
    (hP : P ≠ 0) (hp3 : P.totalDegree ≤ 3) (hz : ∀ p ∈ U, eval (fun i => p i) F = 0)
    (hk : k ≤ (U.filter (fun p => eval (fun i => p i) P = 0)).card) :
    Associated F P := by
  apply scalar_factor hF.ne_zero hP hlo hp3
  exact bez F P hF hlo hhi hP hp3 _ hk fun p hp =>
    ⟨hz p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2.H2 := by
  intro interp bez d η hη
  obtain ⟨k,hk⟩ := bez d
  obtain ⟨N,hN⟩ := interp d k η hη
  obtain ⟨J,hJ⟩ := exists_nat_gt (3 / η)
  refine ⟨max (max N J) 1, ?_⟩
  intro n hn S U V W Z hS _ hU hV hW hZ hUV hUW hUZ hVW hVZ hWZ _ _ _ _
    F G H I hF hG hH hI f3 g3 h3 i3 fd gd hd idg fz gz hz iz _ _ _ _ B hB marks _
  have hnN : N ≤ n := by omega
  have un := (Finset.card_le_card hU).trans hS
  have vn := (Finset.card_le_card hV).trans hS
  have wn := (Finset.card_le_card hW).trans hS
  have zn := (Finset.card_le_card hZ).trans hS
  obtain ⟨P,hP,p3,pU,pV,pW⟩ := hN n hnN U V W un vn wn hUV hUW hVW
    F G H hF hG hH f3 g3 h3 fd gd hd fz gz hz B hB (by
      intro L hL
      obtain ⟨hl,hu,hv,hw,_⟩ := marks L hL
      exact three_marks hl hUV hu hv hw)
  obtain ⟨Q,hQ,q3,qU,_,qZ⟩ := hN n hnN U V Z un vn zn hUV hUZ hVZ
    F G I hF hG hI f3 g3 i3 fd gd idg fz gz iz B hB (by
      intro L hL
      obtain ⟨hl,hu,hv,_,hi⟩ := marks L hL
      exact three_marks hl hUV hu hv hi)
  have fp := fit_factor hk hF f3 fd hP p3 fz pU
  have gp := fit_factor hk hG g3 gd hP p3 gz pV
  have hp := fit_factor hk hH h3 hd hP p3 hz pW
  have fq := fit_factor hk hF f3 fd hQ q3 fz qU
  have iq := fit_factor hk hI i3 idg hQ q3 iz qZ
  let T := U ∪ V ∪ W ∪ Z
  have hTS : T ⊆ S := Finset.union_subset (Finset.union_subset (Finset.union_subset hU hV) hW) hZ
  have roots : ∀ p ∈ T, eval (fun i => p i) P = 0 := by
    intro p hm
    simp only [T,Finset.mem_union] at hm
    rcases hm with ((hu | hv) | hw) | hi
    · exact (fp.map (eval (fun i => p i))).eq_zero_iff.mp (fz p hu)
    · exact (gp.map (eval (fun i => p i))).eq_zero_iff.mp (gz p hv)
    · exact (hp.map (eval (fun i => p i))).eq_zero_iff.mp (hz p hw)
    · exact (((iq.trans fq.symm).trans fp).map (eval (fun i => p i))).eq_zero_iff.mp (iz p hi)
  have kept : B ⊆ (four_lines_finite T).toFinset := by
    intro L hL
    obtain ⟨hl,hu,hv,hw,hi⟩ := marks L hL
    have cardT : (T.filter (· ∈ L)).card = 4 := by
      simp only [T, Finset.filter_union]
      rw [Finset.card_union_of_disjoint (by
            apply Finset.disjoint_union_left.mpr
            exact ⟨Finset.disjoint_union_left.mpr
              ⟨hUZ.mono (Finset.filter_subset ..) (Finset.filter_subset ..),
               hVZ.mono (Finset.filter_subset ..) (Finset.filter_subset ..)⟩,
              hWZ.mono (Finset.filter_subset ..) (Finset.filter_subset ..)⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨hUW.mono (Finset.filter_subset ..) (Finset.filter_subset ..),
             hVW.mono (Finset.filter_subset ..) (Finset.filter_subset ..)⟩),
          Finset.card_union_of_disjoint (hUV.mono (Finset.filter_subset ..) (Finset.filter_subset ..)),
          hu,hv,hw,hi]
    have hsub : T.filter (· ∈ L) ⊆ S.filter (· ∈ L) := Finset.filter_subset_filter _ hTS
    have he := Finset.eq_of_subset_of_card_le hsub (by rw [four_points hl,cardT])
    apply (four_lines_finite T).mem_toFinset.mpr
    apply mem_after_restriction hTS hl
    intro p hps hpl
    have hm : p ∈ S.filter (· ∈ L) := Finset.mem_filter.mpr ⟨hps,hpl⟩
    exact (Finset.mem_filter.mp (he ▸ hm)).1
  have hcount := Finset.card_le_card kept
  rw [← Set.ncard_eq_toFinset_card _ (four_lines_finite T)] at hcount
  have hb3 := (hcount.trans (four_lines_on_cubic T P hP p3 roots)).trans p3
  have hJn : (J : ℝ) ≤ n := by exact_mod_cast (show J ≤ n by omega)
  have hlarge : 3 < η * n := by linarith [(div_lt_iff₀ hη).mp hJ, mul_le_mul_of_nonneg_left hJn hη.le]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsquare := mul_le_mul_of_nonneg_left hn1 (show 0 ≤ η * n by positivity)
  have hbsmall : (B.card : ℝ) ≤ 3 := by exact_mod_cast hb3
  nlinarith only [hlarge, hsquare, hB, hbsmall]


end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R2_H2_R2
