import OMAStatements.S_arxiv_1911_12015

/-!
# Boundedness of the Poljak–Rödl function

We prove that there exists a constant `C` (`C = 256`) such that for every `n : ℕ`, there exist
finite simple graphs `G` and `H` with `χ(G) = χ(H) = n` and `χ(G × H) ≤ C`.
-/

section GraphPrelims

lemma tensor_adj_iff {α β : Type} (G : SimpleGraph α) (H : SimpleGraph β) (p q : α × β) :
    (OMA.S_arxiv_1911_12015.tensor G H).Adj p q ↔ G.Adj p.1 q.1 ∧ H.Adj p.2 q.2 := by
  rw [OMA.S_arxiv_1911_12015.tensor, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨h1, h2⟩
    · exact ⟨G.symm.symm _ _ h1, H.symm.symm _ _ h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, Or.inl ⟨h1, h2⟩⟩
    intro h
    rw [h] at h1
    exact G.loopless.irrefl _ h1

lemma chromaticNumber_le_of_hom {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G →g H) : G.chromaticNumber ≤ H.chromaticNumber := by
  by_cases htop : H.chromaticNumber = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    have hcol : H.Colorable n :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq hn.symm)
    rw [← hn]
    exact (hcol.of_hom f).chromaticNumber_le

lemma chromaticNumber_eq_of_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) : G.chromaticNumber = H.chromaticNumber :=
  le_antisymm (chromaticNumber_le_of_hom e.toHom) (chromaticNumber_le_of_hom e.symm.toHom)

lemma exists_induced_chromaticNumber_eq {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (hn : (n : ℕ∞) ≤ G.chromaticNumber) :
    ∃ S : Finset V, (G.induce (S : Set V)).chromaticNumber = n := by
  suffices h : ∀ k : ℕ, ∀ S : Finset V, S.card ≤ k →
      (n : ℕ∞) ≤ (G.induce (S : Set V)).chromaticNumber →
      ∃ T : Finset V, (G.induce (T : Set V)).chromaticNumber = n by
    refine h (Finset.univ : Finset V).card Finset.univ le_rfl ?_
    have e : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
      { toFun := fun x => x.1
        invFun := fun x => ⟨x, Finset.mem_univ x⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun _ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    rw [chromaticNumber_eq_of_iso e]
    exact hn
  intro k
  induction k with
  | zero =>
    intro S hcard hle
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hS
    have : IsEmpty (({} : Finset V) : Set V) := by simp
    have h0 : (G.induce (({} : Finset V) : Set V)).chromaticNumber = 0 :=
      SimpleGraph.chromaticNumber_eq_zero_of_isEmpty
    rw [h0] at hle
    have hn0 : n = 0 := by simpa using hle
    exact ⟨∅, by simp [hn0]⟩
  | succ k ih =>
    intro S hcard hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact ⟨S, heq.symm⟩
    · have hne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        have : IsEmpty (({} : Finset V) : Set V) := by simp
        rw [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty] at hlt
        exact not_lt_of_ge (by simp) hlt
      rcases hne with ⟨v, hv⟩
      let S' : Finset V := S.erase v
      have hcard' : S'.card ≤ k := by
        have hlt_card : S'.card < S.card := Finset.card_erase_lt_of_mem hv
        omega
      have hstep : (G.induce (S : Set V)).chromaticNumber ≤
          (G.induce (S' : Set V)).chromaticNumber + 1 := by
        by_cases hcol : ∃ m : ℕ, (G.induce (S' : Set V)).Colorable m
        · rcases hcol with ⟨m, hm⟩
          have hfin : (G.induce (S' : Set V)).chromaticNumber ≠ ⊤ := by
            intro htop
            have := hm.chromaticNumber_le
            rw [htop] at this
            simp at this
          obtain ⟨m₀, hm₀⟩ := WithTop.ne_top_iff_exists.mp hfin
          have hm₀_col : (G.induce (S' : Set V)).Colorable m₀ :=
            SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq hm₀.symm)
          obtain ⟨c⟩ := hm₀_col
          have hS_col : (G.induce (S : Set V)).Colorable (m₀ + 1) := by
            refine ⟨SimpleGraph.Coloring.mk
              (fun u => if hu : u.1 = v then Fin.last m₀
                else (c ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩).castSucc) ?_⟩
            intro a b hab
            by_cases ha : a.1 = v <;> by_cases hb : b.1 = v
            · have : a = b := Subtype.ext (ha.trans hb.symm)
              subst this
              exact absurd hab ((G.induce _).loopless.irrefl a)
            · simp [ha, hb, Fin.ext_iff]
              exact (Fin.isLt _).ne'
            · simp [ha, hb, Fin.ext_iff]
              exact (Fin.isLt _).ne
            · simp only [ha, ↓reduceDIte, hb]
              intro hcast
              have hceq : c ⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩ =
                  c ⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩ := Fin.castSucc_inj.mp hcast
              exact c.valid (show (G.induce (S' : Set V)).Adj ⟨a.1, _⟩ ⟨b.1, _⟩ from hab) hceq
          rw [← hm₀]
          exact_mod_cast hS_col.chromaticNumber_le
        · have htop : (G.induce (S' : Set V)).chromaticNumber = ⊤ := by
            by_contra hnt
            obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hnt
            exact hcol ⟨m, SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq hm.symm)⟩
          rw [htop]
          simp
      have hle' : (n : ℕ∞) ≤ (G.induce (S' : Set V)).chromaticNumber := by
        have h1 : (n : ℕ∞) + 1 ≤ (G.induce (S : Set V)).chromaticNumber :=
          Order.add_one_le_of_lt hlt
        have h2 : (n : ℕ∞) + 1 ≤ (G.induce (S' : Set V)).chromaticNumber + 1 :=
          h1.trans hstep
        by_cases htop : (G.induce (S' : Set V)).chromaticNumber = ⊤
        · rw [htop]; exact le_top
        · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
          rw [← hm] at h2 ⊢
          change ((n + 1 : ℕ) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) at h2
          exact Nat.cast_le.mpr (Nat.le_of_succ_le_succ (Nat.cast_le.mp h2))
      exact ih S' hcard' hle'

lemma reduce_to_ge
    (h : ∃ C : ℕ, ∀ n : ℕ, ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W)
      (G : SimpleGraph V) (H : SimpleGraph W),
      (n : ℕ∞) ≤ G.chromaticNumber ∧ (n : ℕ∞) ≤ H.chromaticNumber ∧
      (OMA.S_arxiv_1911_12015.tensor G H).Colorable C) :
    type_of% @OMA.S_arxiv_1911_12015.main := by
  classical
  rcases h with ⟨C, hC⟩
  refine ⟨C, fun n => ?_⟩
  rcases hC n with ⟨V, W, hFV, hFW, G, H, hG, hH, hcol⟩
  obtain ⟨S, hS⟩ := exists_induced_chromaticNumber_eq G n hG
  obtain ⟨T, hT⟩ := exists_induced_chromaticNumber_eq H n hH
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let eT : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let G' : SimpleGraph (Fin (Fintype.card S)) := (G.induce (S : Set V)).comap eS.symm
  let H' : SimpleGraph (Fin (Fintype.card T)) := (H.induce (T : Set W)).comap eT.symm
  have isoG : G' ≃g G.induce (S : Set V) :=
    { toFun := eS.symm
      invFun := eS
      left_inv := eS.apply_symm_apply
      right_inv := eS.symm_apply_apply
      map_rel_iff' := fun {_ _} => Iff.rfl }
  have isoH : H' ≃g H.induce (T : Set W) :=
    { toFun := eT.symm
      invFun := eT
      left_inv := eT.apply_symm_apply
      right_inv := eT.symm_apply_apply
      map_rel_iff' := fun {_ _} => Iff.rfl }
  refine ⟨Fintype.card S, Fintype.card T, G', H', ?_, ?_, ?_⟩
  · rw [chromaticNumber_eq_of_iso isoG, hS]
  · rw [chromaticNumber_eq_of_iso isoH, hT]
  · let φ : OMA.S_arxiv_1911_12015.tensor G' H' →g OMA.S_arxiv_1911_12015.tensor G H :=
      { toFun := fun p => ((eS.symm p.1).1, (eT.symm p.2).1)
        map_rel' := by
          intro p q hpq
          rw [tensor_adj_iff] at hpq ⊢
          exact hpq }
    exact (hcol.of_hom φ).chromaticNumber_le

end GraphPrelims

section SphereAndNullHomotopy

noncomputable def qnormSq (p : ℂ × ℂ) : ℝ :=
  Complex.normSq p.1 + Complex.normSq p.2

lemma qnormSq_apply (p : ℂ × ℂ) :
    qnormSq p = Complex.normSq p.1 + Complex.normSq p.2 := rfl

lemma qnormSq_nonneg (p : ℂ × ℂ) : 0 ≤ qnormSq p :=
  add_nonneg (Complex.normSq_nonneg p.1) (Complex.normSq_nonneg p.2)

lemma qnormSq_eq_zero_iff (p : ℂ × ℂ) : qnormSq p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h1n := Complex.normSq_nonneg p.1
    have h2n := Complex.normSq_nonneg p.2
    have h1 : Complex.normSq p.1 = 0 := by
      have : Complex.normSq p.1 ≤ 0 := by
        calc Complex.normSq p.1 ≤ Complex.normSq p.1 + Complex.normSq p.2 := le_add_of_nonneg_right h2n
          _ = 0 := h
      exact le_antisymm this h1n
    have h2 : Complex.normSq p.2 = 0 := by
      have : Complex.normSq p.2 ≤ 0 := by
        calc Complex.normSq p.2 ≤ Complex.normSq p.1 + Complex.normSq p.2 := le_add_of_nonneg_left h1n
          _ = 0 := h
      exact le_antisymm this h2n
    ext <;> simp [Complex.normSq_eq_zero.mp h1, Complex.normSq_eq_zero.mp h2]
  · rintro rfl
    simp [qnormSq]

lemma qnormSq_pos_iff (p : ℂ × ℂ) : 0 < qnormSq p ↔ p ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  constructor
  · intro h; exact (qnormSq_eq_zero_iff p).not.mp h.2
  · intro h; exact ⟨qnormSq_nonneg p, (qnormSq_eq_zero_iff p).not.mpr h⟩

lemma qnormSq_neg (p : ℂ × ℂ) : qnormSq (-p) = qnormSq p := by
  simp [qnormSq]

lemma qnormSq_smul (r : ℝ) (p : ℂ × ℂ) :
    qnormSq ((r : ℂ) * p.1, (r : ℂ) * p.2) = r ^ 2 * qnormSq p := by
  simp [qnormSq, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

abbrev S3 : Type := { p : ℂ × ℂ // qnormSq p = 1 }

lemma S3.ext {w₁ w₂ : S3} (h : w₁.1 = w₂.1) : w₁ = w₂ := Subtype.ext h

def qmul (p q : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 * q.1 - p.2 * star q.2, p.1 * q.2 + p.2 * star q.1)

def qconj (p : ℂ × ℂ) : ℂ × ℂ := (star p.1, -p.2)

def qone : ℂ × ℂ := (1, 0)

def s3One : S3 := ⟨qone, by simp [qnormSq, qone]⟩

lemma qnormSq_qmul (p q : ℂ × ℂ) : qnormSq (qmul p q) = qnormSq p * qnormSq q := by
  simp only [qnormSq, qmul, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma qnormSq_qconj (p : ℂ × ℂ) : qnormSq (qconj p) = qnormSq p := by
  simp [qnormSq, qconj, Complex.normSq_conj]

lemma qmul_assoc (p q r : ℂ × ℂ) : qmul (qmul p q) r = qmul p (qmul q r) := by
  ext <;> simp only [qmul, star_sub, star_add, star_mul, star_star] <;> ring

lemma qmul_one (p : ℂ × ℂ) : qmul p qone = p := by
  ext <;> simp [qmul, qone]

lemma one_qmul (p : ℂ × ℂ) : qmul qone p = p := by
  ext <;> simp [qmul, qone]

lemma qmul_qconj (p : ℂ × ℂ) : qmul p (qconj p) = ((qnormSq p : ℂ), 0) := by
  ext
  · simp [qmul, qconj, qnormSq, Complex.mul_conj]
  · simp [qmul, qconj]
    ring

lemma qconj_qmul (p : ℂ × ℂ) : qmul (qconj p) p = ((qnormSq p : ℂ), 0) := by
  ext
  · simp only [qmul, qconj, qnormSq, Complex.star_def, mul_comm ((starRingEnd ℂ) p.1) p.1,
      Complex.mul_conj, Complex.ofReal_add, neg_mul, sub_neg_eq_add, Complex.mul_conj]
  · simp [qmul, qconj]
    ring

noncomputable def qnormalize (p : ℂ × ℂ) (hp : p ≠ 0) : S3 :=
  ⟨((((Real.sqrt (qnormSq p))⁻¹ : ℝ) : ℂ) * p.1,
    (((Real.sqrt (qnormSq p))⁻¹ : ℝ) : ℂ) * p.2), by
    have hpos : 0 < qnormSq p := (qnormSq_pos_iff p).mpr hp
    rw [qnormSq_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']⟩

lemma continuous_qnormSq : Continuous qnormSq := by
  unfold qnormSq
  fun_prop

lemma continuous_qnormalize_comp {α : Type*} [TopologicalSpace α] {F : α → ℂ × ℂ}
    (hF : Continuous F) (hne : ∀ a, F a ≠ 0) :
    Continuous (fun a => qnormalize (F a) (hne a)) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun a => (((Real.sqrt (qnormSq (F a)))⁻¹ : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    refine Continuous.inv₀ (Real.continuous_sqrt.comp (continuous_qnormSq.comp hF)) ?_
    intro a
    exact Real.sqrt_ne_zero'.mpr ((qnormSq_pos_iff (F a)).mpr (hne a))
  exact (h1.mul (continuous_fst.comp hF)).prodMk (h1.mul (continuous_snd.comp hF))

lemma qnormalize_smul_pos {p : ℂ × ℂ} {c : ℝ} (hc : 0 < c) (hp : p ≠ 0) :
    qnormalize ((c : ℂ) * p.1, (c : ℂ) * p.2) (by
      intro h
      apply hp
      ext <;> [have := congrArg Prod.fst h; have := congrArg Prod.snd h] <;>
        simp_all [Complex.ofReal_eq_zero.not.mpr hc.ne']) = qnormalize p hp := by
  ext1
  have hpos : 0 < qnormSq p := (qnormSq_pos_iff p).mpr hp
  have hsq : Real.sqrt (qnormSq ((c : ℂ) * p.1, (c : ℂ) * p.2)) = c * Real.sqrt (qnormSq p) := by
    rw [qnormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  dsimp [qnormalize]
  rw [hsq, mul_inv]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  ext <;> push_cast <;> simp [hc', mul_left_comm, mul_assoc]

lemma qnormalize_unit (w : S3) : qnormalize w.1 (by
    intro h; have := w.2; simp [h, qnormSq] at this) = w := by
  ext1
  dsimp [qnormalize]
  rw [w.2]
  simp

def s3Mul (w₁ w₂ : S3) : S3 :=
  ⟨qmul w₁.1 w₂.1, by rw [qnormSq_qmul, w₁.2, w₂.2, mul_one]⟩

def s3Inv (w : S3) : S3 :=
  ⟨qconj w.1, by rw [qnormSq_qconj, w.2]⟩

def s3Neg (w : S3) : S3 :=
  ⟨-w.1, by rw [qnormSq_neg, w.2]⟩

lemma s3Mul_assoc (a b c : S3) : s3Mul (s3Mul a b) c = s3Mul a (s3Mul b c) :=
  S3.ext (qmul_assoc a.1 b.1 c.1)

lemma s3Mul_one (a : S3) : s3Mul a s3One = a := S3.ext (qmul_one a.1)
lemma one_s3Mul (a : S3) : s3Mul s3One a = a := S3.ext (one_qmul a.1)
lemma s3Mul_s3Inv (a : S3) : s3Mul a (s3Inv a) = s3One := by
  ext1; simp [s3Mul, s3Inv, s3One, qone, qmul_qconj, a.2]
lemma s3Inv_s3Mul (a : S3) : s3Mul (s3Inv a) a = s3One := by
  ext1; simp [s3Mul, s3Inv, s3One, qone, qconj_qmul, a.2]

lemma s3Neg_mul (a b : S3) : s3Mul (s3Neg a) (s3Neg b) = s3Mul a b := by
  ext1; ext <;> simp [s3Mul, s3Neg, qmul]

lemma s3Neg_s3Mul_left (a b : S3) : s3Mul (s3Neg a) b = s3Neg (s3Mul a b) := by
  ext1; ext <;> simp [s3Mul, s3Neg, qmul] <;> ring

lemma s3Neg_s3Mul_right (a b : S3) : s3Mul a (s3Neg b) = s3Neg (s3Mul a b) := by
  ext1; ext <;> simp [s3Mul, s3Neg, qmul] <;> ring

lemma continuous_s3Mul : Continuous (fun p : S3 × S3 => s3Mul p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun p : S3 × S3 => p.1.1) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun p : S3 × S3 => p.2.1) := continuous_subtype_val.comp continuous_snd
  unfold qmul
  fun_prop

lemma continuous_s3Inv : Continuous s3Inv := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
  unfold qconj
  fun_prop

lemma continuous_s3Neg : Continuous s3Neg := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val).neg

lemma qnormalize_qmul {p q : ℂ × ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    s3Mul (qnormalize p hp) (qnormalize q hq) =
      qnormalize (qmul p q) (by
        rw [← qnormSq_pos_iff, qnormSq_qmul]
        exact mul_pos ((qnormSq_pos_iff p).mpr hp) ((qnormSq_pos_iff q).mpr hq)) := by
  ext1
  have hp' : 0 < qnormSq p := (qnormSq_pos_iff p).mpr hp
  have hq' : 0 < qnormSq q := (qnormSq_pos_iff q).mpr hq
  have hinv : (Real.sqrt (qnormSq (qmul p q)))⁻¹ =
      (Real.sqrt (qnormSq p))⁻¹ * (Real.sqrt (qnormSq q))⁻¹ := by
    rw [qnormSq_qmul, Real.sqrt_mul hp'.le, mul_inv]
  dsimp [s3Mul, qnormalize]
  rw [hinv]
  ext <;> simp only [qmul, Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal] <;> ring

noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma ω_pow_three : ω ^ 3 = 1 := by
  apply Complex.ext
  · simp only [ω, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re]
    ring_nf; norm_num
  · simp only [ω, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
    ring_nf
    have h3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
      calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
        _ = 3 * Real.sqrt 3 := by rw [Real.sq_sqrt (by norm_num)]
    rw [h3]
    ring

lemma normSq_ω : Complex.normSq ω = 1 := by
  simp [ω, Complex.normSq_apply]; ring_nf; norm_num

lemma normSq_one_sub_ω : Complex.normSq (1 - ω) = 3 := by
  simp [ω, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring_nf; norm_num

noncomputable def actZ6 (g : ZMod 2 × ZMod 3) (p : ℂ × ℂ) : ℂ × ℂ :=
  (((-1 : ℂ) ^ g.1.val) * p.1, (ω ^ g.2.val) * p.2)

lemma qnormSq_actZ6 (g : ZMod 2 × ZMod 3) (p : ℂ × ℂ) : qnormSq (actZ6 g p) = qnormSq p := by
  simp [qnormSq, actZ6, Complex.normSq_mul, normSq_ω]

noncomputable def s3Act (g : ZMod 2 × ZMod 3) (w : S3) : S3 :=
  ⟨actZ6 g w.1, by rw [qnormSq_actZ6, w.2]⟩

lemma s3Act_zero (w : S3) : s3Act 0 w = w := by
  ext1; simp [s3Act, actZ6]

lemma neg_one_pow_zmod2 (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  fin_cases a <;> fin_cases b
  · change (-1 : ℂ) ^ 0 = (-1 : ℂ) ^ 0 * (-1 : ℂ) ^ 0; norm_num
  · change (-1 : ℂ) ^ 1 = (-1 : ℂ) ^ 0 * (-1 : ℂ) ^ 1; norm_num
  · change (-1 : ℂ) ^ 1 = (-1 : ℂ) ^ 1 * (-1 : ℂ) ^ 0; norm_num
  · change (-1 : ℂ) ^ 0 = (-1 : ℂ) ^ 1 * (-1 : ℂ) ^ 1; norm_num

lemma ω_pow_zmod3 (a b : ZMod 3) :
    ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  have h3 : ω ^ 3 = 1 := ω_pow_three
  fin_cases a <;> fin_cases b
  · change ω ^ 0 = ω ^ 0 * ω ^ 0; simp
  · change ω ^ 1 = ω ^ 0 * ω ^ 1; simp
  · change ω ^ 2 = ω ^ 0 * ω ^ 2; simp
  · change ω ^ 1 = ω ^ 1 * ω ^ 0; simp
  · change ω ^ 2 = ω ^ 1 * ω ^ 1; ring
  · change ω ^ 0 = ω ^ 1 * ω ^ 2; simp [← pow_succ', h3]
  · change ω ^ 2 = ω ^ 2 * ω ^ 0; simp
  · change ω ^ 0 = ω ^ 2 * ω ^ 1; simp [← pow_succ, h3]
  · change ω ^ 1 = ω ^ 2 * ω ^ 2
    calc ω ^ 1 = ω * 1 := by ring
      _ = ω * ω ^ 3 := by rw [h3]
      _ = ω ^ 2 * ω ^ 2 := by ring

lemma s3Act_add (g₁ g₂ : ZMod 2 × ZMod 3) (w : S3) :
    s3Act (g₁ + g₂) w = s3Act g₁ (s3Act g₂ w) := by
  ext1
  simp only [s3Act, actZ6, Prod.fst_add, Prod.snd_add, neg_one_pow_zmod2, ω_pow_zmod3]
  ext <;> ring

lemma continuous_s3Act (g : ZMod 2 × ZMod 3) : Continuous (s3Act g) := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
  unfold actZ6
  fun_prop

lemma qnormSq_sub_s3Act (g : ZMod 2 × ZMod 3) (p q : ℂ × ℂ) :
    qnormSq (actZ6 g p - actZ6 g q) = qnormSq (p - q) := by
  simp only [qnormSq, actZ6, Prod.fst_sub, Prod.snd_sub, ← mul_sub,
    Complex.normSq_mul]
  simp [normSq_ω]

noncomputable def αS3 : S3 → S3 := s3Act (1, 1)

lemma three_le_qnormSq_sub_αS3 (w : S3) : 3 ≤ qnormSq (w.1 - (αS3 w).1) := by
  have h1 : w.1.1 - (αS3 w).1.1 = 2 * w.1.1 := by
    simp only [αS3, s3Act, actZ6]
    have hv : (1 : ZMod 2).val = 1 := rfl
    rw [hv]
    ring
  have h2 : w.1.2 - (αS3 w).1.2 = (1 - ω) * w.1.2 := by
    simp only [αS3, s3Act, actZ6]
    have hv : (1 : ZMod 3).val = 1 := rfl
    rw [hv]
    ring
  rw [qnormSq_apply, Prod.fst_sub, Prod.snd_sub, h1, h2, Complex.normSq_mul, Complex.normSq_mul]
  have hn2 : Complex.normSq (2 : ℂ) = 4 := by norm_num
  rw [hn2, normSq_one_sub_ω]
  have hw := w.2
  rw [qnormSq_apply] at hw
  have hpos : 0 ≤ Complex.normSq w.1.1 := Complex.normSq_nonneg _
  linarith

noncomputable def bucket (x : ℝ) : Fin 4 :=
  if x < -1 / 2 then 0 else if x < 0 then 1 else if x < 1 / 2 then 2 else 3

lemma bucket_eq_abs_sub_le {x y : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1)
    (hy1 : -1 ≤ y) (hy2 : y ≤ 1) (heq : bucket x = bucket y) : |x - y| ≤ 1 / 2 := by
  unfold bucket at heq
  split_ifs at heq <;> first | exact absurd heq (by decide) | (rw [abs_le]; constructor <;> linarith)

noncomputable def s3Color (w : S3) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (bucket w.1.1.re, bucket w.1.1.im, bucket w.1.2.re, bucket w.1.2.im)

lemma re_im_bounds_of_S3 (w : S3) :
    -1 ≤ w.1.1.re ∧ w.1.1.re ≤ 1 ∧ -1 ≤ w.1.1.im ∧ w.1.1.im ≤ 1 ∧
    -1 ≤ w.1.2.re ∧ w.1.2.re ≤ 1 ∧ -1 ≤ w.1.2.im ∧ w.1.2.im ≤ 1 := by
  have hw := w.2
  simp only [qnormSq, Complex.normSq_apply] at hw
  have h1 : w.1.1.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.1.1.im, sq_nonneg w.1.2.re, sq_nonneg w.1.2.im]
  have h2 : w.1.1.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.1.1.re, sq_nonneg w.1.2.re, sq_nonneg w.1.2.im]
  have h3 : w.1.2.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.1.1.re, sq_nonneg w.1.1.im, sq_nonneg w.1.2.im]
  have h4 : w.1.2.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg w.1.1.re, sq_nonneg w.1.1.im, sq_nonneg w.1.2.re]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

lemma qnormSq_sub_le_one_of_s3Color_eq {w₁ w₂ : S3} (h : s3Color w₁ = s3Color w₂) :
    qnormSq (w₁.1 - w₂.1) ≤ 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := re_im_bounds_of_S3 w₁
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := re_im_bounds_of_S3 w₂
  simp only [s3Color, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4⟩
  have d1 := bucket_eq_abs_sub_le a1 a2 b1 b2 h1
  have d2 := bucket_eq_abs_sub_le a3 a4 b3 b4 h2
  have d3 := bucket_eq_abs_sub_le a5 a6 b5 b6 h3
  have d4 := bucket_eq_abs_sub_le a7 a8 b7 b8 h4
  have s1 : (w₁.1.1.re - w₂.1.1.re) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp d1]
  have s2 : (w₁.1.1.im - w₂.1.1.im) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp d2]
  have s3 : (w₁.1.2.re - w₂.1.2.re) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp d3]
  have s4 : (w₁.1.2.im - w₂.1.2.im) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp d4]
  simp only [qnormSq, Complex.normSq_apply, Prod.fst_sub, Prod.snd_sub, Complex.sub_re, Complex.sub_im]
  linarith

lemma qnormSq_triangle_le (a b : ℂ × ℂ) :
    Real.sqrt (qnormSq (a + b)) ≤ Real.sqrt (qnormSq a) + Real.sqrt (qnormSq b) := by
  have ha := qnormSq_nonneg a
  have hb := qnormSq_nonneg b
  have hab := qnormSq_nonneg (a + b)
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  -- Cauchy-Schwarz in ℝ^4
  set d := a.1.re * b.1.re + a.1.im * b.1.im + a.2.re * b.2.re + a.2.im * b.2.im
  have hcs : d ^ 2 ≤ qnormSq a * qnormSq b := by
    simp only [qnormSq, Complex.normSq_apply, d]
    nlinarith [sq_nonneg (a.1.re * b.1.im - a.1.im * b.1.re),
      sq_nonneg (a.1.re * b.2.re - a.2.re * b.1.re),
      sq_nonneg (a.1.re * b.2.im - a.2.im * b.1.re),
      sq_nonneg (a.1.im * b.2.re - a.2.re * b.1.im),
      sq_nonneg (a.1.im * b.2.im - a.2.im * b.1.im),
      sq_nonneg (a.2.re * b.2.im - a.2.im * b.2.re)]
  have hd : d ≤ Real.sqrt (qnormSq a) * Real.sqrt (qnormSq b) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le hcs
  have hsum : qnormSq (a + b) = qnormSq a + qnormSq b + 2 * d := by
    simp only [qnormSq, Complex.normSq_apply, Prod.fst_add, Prod.snd_add,
      Complex.add_re, Complex.add_im, d]
    ring
  linarith

lemma s3Color_ne_of_borsuk_adj {w₁ w₂ : S3}
    (hadj : qnormSq (w₁.1 - (αS3 w₂).1) < 1 / 4 ∨ qnormSq (w₂.1 - (αS3 w₁).1) < 1 / 4) :
    s3Color w₁ ≠ s3Color w₂ := by
  intro heq
  have hle1 : qnormSq (w₁.1 - w₂.1) ≤ 1 := qnormSq_sub_le_one_of_s3Color_eq heq
  have hle1_sqrt : Real.sqrt (qnormSq (w₁.1 - w₂.1)) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hle1
  have hcontra : ∀ x y : S3, qnormSq (x.1 - y.1) ≤ 1 → qnormSq (x.1 - (αS3 y).1) < 1 / 4 → False := by
    intro x y hxy hlt
    have h1 : Real.sqrt (qnormSq (x.1 - (αS3 y).1)) < 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      apply Real.sqrt_lt_sqrt (qnormSq_nonneg _)
      linarith
    have h2 : Real.sqrt (qnormSq (y.1 - (αS3 y).1)) ≤
        Real.sqrt (qnormSq (y.1 - x.1)) + Real.sqrt (qnormSq (x.1 - (αS3 y).1)) := by
      have heq_sum : y.1 - (αS3 y).1 = (y.1 - x.1) + (x.1 - (αS3 y).1) := by abel
      rw [heq_sum]
      exact qnormSq_triangle_le _ _
    have h3 : qnormSq (y.1 - x.1) = qnormSq (x.1 - y.1) := by
      have : y.1 - x.1 = -(x.1 - y.1) := by abel
      rw [this, qnormSq_neg]
    have h4 : Real.sqrt (qnormSq (y.1 - x.1)) ≤ 1 := by
      rw [h3]; simpa using Real.sqrt_le_sqrt hxy
    have h5 : Real.sqrt (qnormSq (y.1 - (αS3 y).1)) < 3 / 2 := by linarith
    have h6 : qnormSq (y.1 - (αS3 y).1) < 9 / 4 := by
      have hsq : Real.sqrt (qnormSq (y.1 - (αS3 y).1)) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (qnormSq (y.1 - (αS3 y).1))]
      rw [Real.sq_sqrt (qnormSq_nonneg _)] at hsq
      linarith
    linarith [three_le_qnormSq_sub_αS3 y]
  rcases hadj with h | h
  · exact hcontra w₁ w₂ hle1 h
  · have hle1' : qnormSq (w₂.1 - w₁.1) ≤ 1 := by
      have : w₂.1 - w₁.1 = -(w₁.1 - w₂.1) := by abel
      rw [this, qnormSq_neg]; exact hle1
    exact hcontra w₂ w₁ hle1' h

def HomotopyS3 (f g : S3 → S3) : Prop :=
  ∃ H : S3 × ℝ → S3, Continuous H ∧ (∀ w, H (w, 0) = f w) ∧ (∀ w, H (w, 1) = g w)

lemma HomotopyS3.refl {f : S3 → S3} (hf : Continuous f) : HomotopyS3 f f :=
  ⟨fun p => f p.1, hf.comp continuous_fst, fun _ => rfl, fun _ => rfl⟩

lemma HomotopyS3.symm {f g : S3 → S3} (h : HomotopyS3 f g) : HomotopyS3 g f := by
  rcases h with ⟨H, hC, h0, h1⟩
  refine ⟨fun p => H (p.1, 1 - p.2), hC.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd)), ?_, ?_⟩
  · intro w; simp [h1]
  · intro w; simp [h0]

lemma HomotopyS3.trans {f g k : S3 → S3} (h1 : HomotopyS3 f g) (h2 : HomotopyS3 g k) :
    HomotopyS3 f k := by
  rcases h1 with ⟨H1, hC1, h10, h11⟩
  rcases h2 with ⟨H2, hC2, h20, h21⟩
  refine ⟨fun p => if p.2 ≤ 1 / 2 then H1 (p.1, 2 * p.2) else H2 (p.1, 2 * p.2 - 1), ?_, ?_, ?_⟩
  · refine Continuous.if_le ?_ ?_ continuous_snd continuous_const ?_
    · exact hC1.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
    · exact hC2.comp (continuous_fst.prodMk ((continuous_const.mul continuous_snd).sub continuous_const))
    · intro p hp
      have hp' : p.2 = 1 / 2 := hp
      simp [hp', h11, h20]
  · intro w
    have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hle, ↓reduceIte, mul_zero]
    exact h10 w
  · intro w
    have hnot : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [hnot, ↓reduceIte]
    have h2' : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [h2', h21]

lemma HomotopyS3.mul {f₁ g₁ f₂ g₂ : S3 → S3} (h1 : HomotopyS3 f₁ g₁) (h2 : HomotopyS3 f₂ g₂) :
    HomotopyS3 (fun w => s3Mul (f₁ w) (f₂ w)) (fun w => s3Mul (g₁ w) (g₂ w)) := by
  rcases h1 with ⟨H1, hC1, h10, h11⟩
  rcases h2 with ⟨H2, hC2, h20, h21⟩
  refine ⟨fun p => s3Mul (H1 p) (H2 p), continuous_s3Mul.comp (hC1.prodMk hC2), ?_, ?_⟩
  · intro w; simp [h10, h20]
  · intro w; simp [h11, h21]

lemma HomotopyS3.neg {f g : S3 → S3} (h : HomotopyS3 f g) :
    HomotopyS3 (fun w => s3Neg (f w)) (fun w => s3Neg (g w)) := by
  rcases h with ⟨H, hC, h0, h1⟩
  refine ⟨fun p => s3Neg (H p), continuous_s3Neg.comp hC, ?_, ?_⟩
  · intro w; simp [h0]
  · intro w; simp [h1]

lemma HomotopyS3.inv {f g : S3 → S3} (h : HomotopyS3 f g) :
    HomotopyS3 (fun w => s3Inv (f w)) (fun w => s3Inv (g w)) := by
  rcases h with ⟨H, hC, h0, h1⟩
  refine ⟨fun p => s3Inv (H p), continuous_s3Inv.comp hC, ?_, ?_⟩
  · intro w; simp [h0]
  · intro w; simp [h1]

noncomputable def rsmulC2 (r : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := ((r : ℂ) * p.1, (r : ℂ) * p.2)

lemma homotopyS3_of_no_neg_ray (F G : S3 → ℂ × ℂ) (hFc : Continuous F) (hGc : Continuous G)
    (hF0 : ∀ w, F w ≠ 0) (hG0 : ∀ w, G w ≠ 0)
    (hray : ∀ w, ∀ c : ℝ, 0 < c → F w ≠ rsmulC2 (-c) (G w)) :
    HomotopyS3 (fun w => qnormalize (F w) (hF0 w)) (fun w => qnormalize (G w) (hG0 w)) := by
  let H₀ : S3 × ℝ → ℂ × ℂ := fun p =>
    let t := max 0 (min 1 p.2)
    rsmulC2 (1 - t) (F p.1) + rsmulC2 t (G p.1)
  have hH₀_cont : Continuous H₀ := by
    have ht : Continuous (fun p : S3 × ℝ => max (0 : ℝ) (min 1 p.2)) :=
      continuous_const.max (continuous_const.min continuous_snd)
    have hf : Continuous (fun p : S3 × ℝ => F p.1) := hFc.comp continuous_fst
    have hg : Continuous (fun p : S3 × ℝ => G p.1) := hGc.comp continuous_fst
    dsimp [H₀]
    refine Continuous.add ?_ ?_
    · unfold rsmulC2; fun_prop
    · unfold rsmulC2; fun_prop
  have hH₀_ne : ∀ p : S3 × ℝ, H₀ p ≠ 0 := by
    rintro ⟨w, r⟩ hzero
    set t := max 0 (min 1 r)
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    by_cases h0 : t = 0
    · apply hF0 w
      simpa [H₀, t, h0, rsmulC2] using hzero
    · by_cases h1 : t = 1
      · apply hG0 w
        simpa [H₀, t, h1, rsmulC2] using hzero
      · have hpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h0)
        have hlt1 : t < 1 := lt_of_le_of_ne ht1 h1
        have h1mt : 0 < 1 - t := sub_pos.mpr hlt1
        have heq1 : ((1 - t : ℝ) : ℂ) * (F w).1 = -((t : ℝ) : ℂ) * (G w).1 := by
          have := congrArg Prod.fst hzero
          simp only [H₀, rsmulC2, Prod.fst_add, Prod.fst_zero] at this
          linear_combination this
        have heq2 : ((1 - t : ℝ) : ℂ) * (F w).2 = -((t : ℝ) : ℂ) * (G w).2 := by
          have := congrArg Prod.snd hzero
          simp only [H₀, rsmulC2, Prod.snd_add, Prod.snd_zero] at this
          linear_combination this
        apply hray w (t / (1 - t)) (div_pos hpos h1mt)
        ext
        · calc (F w).1 = ((1 - t : ℝ) : ℂ)⁻¹ * (((1 - t : ℝ) : ℂ) * (F w).1) := by
                rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h1mt.ne'), one_mul]
            _ = ((-(t / (1 - t)) : ℝ) : ℂ) * (G w).1 := by
                rw [heq1]; push_cast; ring
        · calc (F w).2 = ((1 - t : ℝ) : ℂ)⁻¹ * (((1 - t : ℝ) : ℂ) * (F w).2) := by
                rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h1mt.ne'), one_mul]
            _ = ((-(t / (1 - t)) : ℝ) : ℂ) * (G w).2 := by
                rw [heq2]; push_cast; ring
  refine ⟨fun p => qnormalize (H₀ p) (hH₀_ne p), continuous_qnormalize_comp hH₀_cont hH₀_ne, ?_, ?_⟩
  · intro w
    have hEq : H₀ (w, 0) = F w := by simp [H₀, rsmulC2]
    ext1; dsimp [qnormalize]; rw [hEq]
  · intro w
    have hEq : H₀ (w, 1) = G w := by simp [H₀, rsmulC2]
    ext1; dsimp [qnormalize]; rw [hEq]

def qdot (p q : ℂ × ℂ) : ℝ :=
  p.1.re * q.1.re + p.1.im * q.1.im + p.2.re * q.2.re + p.2.im * q.2.im

lemma qdot_rsmul_right (c : ℝ) (p q : ℂ × ℂ) :
    qdot p (rsmulC2 c q) = c * qdot p q := by
  simp only [qdot, rsmulC2, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma qdot_rsmul_left (c : ℝ) (p q : ℂ × ℂ) :
    qdot (rsmulC2 c p) q = c * qdot p q := by
  simp only [qdot, rsmulC2, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma qdot_self (p : ℂ × ℂ) : qdot p p = qnormSq p := by
  simp only [qdot, qnormSq, Complex.normSq_apply]
  ring

lemma homotopyS3_of_nonneg_dot (F G : S3 → ℂ × ℂ) (hFc : Continuous F) (hGc : Continuous G)
    (hF0 : ∀ w, F w ≠ 0) (hG0 : ∀ w, G w ≠ 0)
    (hdot : ∀ w, 0 ≤ qdot (F w) (G w)) :
    HomotopyS3 (fun w => qnormalize (F w) (hF0 w)) (fun w => qnormalize (G w) (hG0 w)) := by
  refine homotopyS3_of_no_neg_ray F G hFc hGc hF0 hG0 ?_
  intro w c hc hray
  have h1 : qdot (F w) (G w) = -c * qnormSq (G w) := by
    rw [hray, qdot_rsmul_left, qdot_self]
  have hpos : 0 < qnormSq (G w) := (qnormSq_pos_iff (G w)).mpr (hG0 w)
  have hneg : qdot (F w) (G w) < 0 := by
    rw [h1]
    nlinarith
  linarith [hdot w]

end SphereAndNullHomotopy

section EquivariantNullHomotopicMap

lemma HomotopyS3.comp_right {f g k : S3 → S3} (h : HomotopyS3 f g) (hk : Continuous k) :
    HomotopyS3 (f ∘ k) (g ∘ k) := by
  rcases h with ⟨H, hC, h0, h1⟩
  refine ⟨fun p => H (k p.1, p.2), hC.comp ((hk.comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩
  · intro w; simp [h0]
  · intro w; simp [h1]

lemma HomotopyS3.comp_left {f g k : S3 → S3} (hk : Continuous k) (h : HomotopyS3 f g) :
    HomotopyS3 (k ∘ f) (k ∘ g) := by
  rcases h with ⟨H, hC, h0, h1⟩
  refine ⟨fun p => k (H p), hk.comp hC, ?_, ?_⟩
  · intro w; simp [h0]
  · intro w; simp [h1]

lemma s3Act_qnormalize (g : ZMod 2 × ZMod 3) (p : ℂ × ℂ) (hp : p ≠ 0) :
    qnormalize (actZ6 g p) (by
      rwa [← qnormSq_pos_iff, qnormSq_actZ6, qnormSq_pos_iff]) =
      s3Act g (qnormalize p hp) := by
  have hq := qnormSq_actZ6 g p
  ext1
  dsimp [qnormalize, s3Act]
  rw [hq]
  dsimp [actZ6]
  ext <;> ring

lemma s3Inv_qnormalize (p : ℂ × ℂ) (hp : p ≠ 0) :
    s3Inv (qnormalize p hp) =
      qnormalize (qconj p) (by
        rwa [← qnormSq_pos_iff, qnormSq_qconj, qnormSq_pos_iff]) := by
  have hq := qnormSq_qconj p
  ext1
  dsimp [s3Inv, qnormalize]
  rw [hq]
  dsimp [qconj]
  ext <;> simp

lemma star_ω_sq : (star ω) ^ 2 = ω := by
  apply Complex.ext
  · simp only [ω, Complex.star_def, Complex.conj_re, Complex.conj_im, pow_two,
      Complex.mul_re]
    ring_nf; norm_num
  · simp only [ω, Complex.star_def, Complex.conj_re, Complex.conj_im, pow_two,
      Complex.mul_im]
    ring_nf

lemma cpow_eq_zero {z : ℂ} {n : ℕ} (h : z ^ n = 0) : z = 0 :=
  by_contra fun hz => pow_ne_zero n hz h

lemma S3.val_ne_zero (w : S3) : w.1 ≠ 0 := by
  intro h
  have := w.2
  simp [h, qnormSq] at this

lemma homotopyS3_s3Neg_id : HomotopyS3 s3Neg id := by
  let F1 : S3 → ℂ × ℂ := fun w => -w.1
  let F2 : S3 → ℂ × ℂ := fun w => (Complex.I * w.1.1, Complex.I * w.1.2)
  let F3 : S3 → ℂ × ℂ := fun w => w.1
  have hF1c : Continuous F1 := continuous_subtype_val.neg
  have hF2c : Continuous F2 := by
    unfold F2
    have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
    fun_prop
  have hF3c : Continuous F3 := continuous_subtype_val
  have hF10 : ∀ w, F1 w ≠ 0 := fun w h => S3.val_ne_zero w (neg_eq_zero.mp h)
  have hF20 : ∀ w, F2 w ≠ 0 := by
    intro w h
    apply S3.val_ne_zero w
    have h1 : w.1.1 = 0 := mul_eq_zero.mp (congrArg Prod.fst h) |>.resolve_left Complex.I_ne_zero
    have h2 : w.1.2 = 0 := mul_eq_zero.mp (congrArg Prod.snd h) |>.resolve_left Complex.I_ne_zero
    ext <;> simp [h1, h2]
  have hF30 : ∀ w, F3 w ≠ 0 := S3.val_ne_zero
  have h12 : HomotopyS3 (fun w => qnormalize (F1 w) (hF10 w)) (fun w => qnormalize (F2 w) (hF20 w)) := by
    refine homotopyS3_of_nonneg_dot F1 F2 hF1c hF2c hF10 hF20 ?_
    intro w
    simp [qdot, F1, F2, Complex.mul_re, Complex.mul_im]
    linarith
  have h23 : HomotopyS3 (fun w => qnormalize (F2 w) (hF20 w)) (fun w => qnormalize (F3 w) (hF30 w)) := by
    refine homotopyS3_of_nonneg_dot F2 F3 hF2c hF3c hF20 hF30 ?_
    intro w
    simp [qdot, F2, F3, Complex.mul_re, Complex.mul_im]
    linarith
  have h13 := h12.trans h23
  have eq1 : (fun w => qnormalize (F1 w) (hF10 w)) = s3Neg := by
    funext w; exact qnormalize_unit (s3Neg w)
  have eq3 : (fun w => qnormalize (F3 w) (hF30 w)) = id := by
    funext w; exact qnormalize_unit w
  rwa [eq1, eq3] at h13

def s3Swap (w : S3) : S3 :=
  ⟨(w.1.2, -w.1.1), by
    have hw := w.2
    rw [qnormSq_apply] at hw ⊢
    simp only [Complex.normSq_neg]
    linarith⟩

def s3SwapInv (w : S3) : S3 :=
  ⟨(-w.1.2, w.1.1), by
    have hw := w.2
    rw [qnormSq_apply] at hw ⊢
    simp only [Complex.normSq_neg]
    linarith⟩

lemma continuous_s3Swap : Continuous s3Swap := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
  fun_prop

lemma continuous_s3SwapInv : Continuous s3SwapInv := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
  fun_prop

lemma homotopyS3_id_s3Swap : HomotopyS3 id s3Swap := by
  let F : S3 → ℂ × ℂ := fun w => w.1
  let G : S3 → ℂ × ℂ := fun w => (s3Swap w).1
  have hF0 : ∀ w, F w ≠ 0 := S3.val_ne_zero
  have hG0 : ∀ w, G w ≠ 0 := fun w => S3.val_ne_zero (s3Swap w)
  have h := homotopyS3_of_nonneg_dot F G continuous_subtype_val
    (continuous_subtype_val.comp continuous_s3Swap) hF0 hG0 (fun w => by
      simp [qdot, F, G, s3Swap]
      ring_nf; norm_num)
  have eqF : (fun w => qnormalize (F w) (hF0 w)) = id := funext qnormalize_unit
  have eqG : (fun w => qnormalize (G w) (hG0 w)) = s3Swap :=
    funext (fun w => qnormalize_unit (s3Swap w))
  rwa [eqF, eqG] at h

lemma homotopyS3_id_s3SwapInv : HomotopyS3 id s3SwapInv := by
  let F : S3 → ℂ × ℂ := fun w => w.1
  let G : S3 → ℂ × ℂ := fun w => (s3SwapInv w).1
  have hF0 : ∀ w, F w ≠ 0 := S3.val_ne_zero
  have hG0 : ∀ w, G w ≠ 0 := fun w => S3.val_ne_zero (s3SwapInv w)
  have h := homotopyS3_of_nonneg_dot F G continuous_subtype_val
    (continuous_subtype_val.comp continuous_s3SwapInv) hF0 hG0 (fun w => by
      simp [qdot, F, G, s3SwapInv]
      ring_nf; norm_num)
  have eqF : (fun w => qnormalize (F w) (hF0 w)) = id := funext qnormalize_unit
  have eqG : (fun w => qnormalize (G w) (hG0 w)) = s3SwapInv :=
    funext (fun w => qnormalize_unit (s3SwapInv w))
  rwa [eqF, eqG] at h

lemma pair_pow_ne_zero (n : ℕ) (w : S3) : (w.1.1 ^ n, w.1.2) ≠ 0 := by
  intro h
  have h1 : w.1.1 ^ n = 0 := congrArg Prod.fst h
  have h2 : w.1.2 = 0 := congrArg Prod.snd h
  have h1' : w.1.1 = 0 := cpow_eq_zero h1
  apply S3.val_ne_zero w
  ext <;> simp [h1', h2]

lemma pair_pow_neg_ne_zero (n : ℕ) (w : S3) : (w.1.1 ^ n, -w.1.2) ≠ 0 := by
  intro h
  have h1 : w.1.1 ^ n = 0 := congrArg Prod.fst h
  have h2 : -w.1.2 = 0 := congrArg Prod.snd h
  have h1' : w.1.1 = 0 := cpow_eq_zero h1
  have h2' : w.1.2 = 0 := neg_eq_zero.mp h2
  apply S3.val_ne_zero w
  ext <;> simp [h1', h2']

lemma pair_pow_I_ne_zero (n : ℕ) (w : S3) : (w.1.1 ^ n, Complex.I * w.1.2) ≠ 0 := by
  intro h
  have h1 : w.1.1 ^ n = 0 := congrArg Prod.fst h
  have h2 : Complex.I * w.1.2 = 0 := congrArg Prod.snd h
  have h1' : w.1.1 = 0 := cpow_eq_zero h1
  have h2' : w.1.2 = 0 := (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
  apply S3.val_ne_zero w
  ext <;> simp [h1', h2']

lemma homotopyS3_sq :
    HomotopyS3 (fun w => qnormalize (w.1.1 ^ 2, w.1.2) (pair_pow_ne_zero 2 w))
      (fun w => s3Mul w w) := by
  let F1 : S3 → ℂ × ℂ := fun w => (w.1.1 ^ 2, w.1.2)
  let F2 : S3 → ℂ × ℂ := fun w => (w.1.1 ^ 2, Complex.I * w.1.2)
  let F3 : S3 → ℂ × ℂ := fun w => qmul w.1 w.1
  have hF1c : Continuous F1 := by
    have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
    unfold F1; fun_prop
  have hF2c : Continuous F2 := by
    have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
    unfold F2; fun_prop
  have hF3c : Continuous F3 := by
    have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
    unfold F3 qmul; fun_prop
  have hF10 : ∀ w, F1 w ≠ 0 := pair_pow_ne_zero 2
  have hF20 : ∀ w, F2 w ≠ 0 := pair_pow_I_ne_zero 2
  have hF30 : ∀ w, F3 w ≠ 0 := by
    intro w h
    have hq : qnormSq (F3 w) = qnormSq w.1 * qnormSq w.1 := qnormSq_qmul w.1 w.1
    rw [h, show qnormSq 0 = 0 by simp [qnormSq], w.2] at hq
    norm_num at hq
  have h12 : HomotopyS3 (fun w => qnormalize (F1 w) (hF10 w)) (fun w => qnormalize (F2 w) (hF20 w)) := by
    refine homotopyS3_of_nonneg_dot F1 F2 hF1c hF2c hF10 hF20 ?_
    intro w
    simp only [qdot, F1, F2, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith [sq_nonneg (w.1.1 ^ 2).re, sq_nonneg (w.1.1 ^ 2).im]
  have h23 : HomotopyS3 (fun w => qnormalize (F2 w) (hF20 w)) (fun w => qnormalize (F3 w) (hF30 w)) := by
    refine homotopyS3_of_no_neg_ray F2 F3 hF2c hF3c hF20 hF30 ?_
    intro w c hc hray
    have h2 : Complex.I * w.1.2 = -((c : ℂ)) * (w.1.1 * w.1.2 + w.1.2 * star w.1.1) := by
      have := congrArg Prod.snd hray
      simpa [F2, F3, rsmulC2, qmul] using this
    by_cases hz2 : w.1.2 = 0
    · have h1 : w.1.1 ^ 2 = -((c : ℂ)) * (w.1.1 * w.1.1 - w.1.2 * star w.1.2) := by
        have := congrArg Prod.fst hray
        simpa [F2, F3, rsmulC2, qmul, pow_two] using this
      rw [hz2, zero_mul, sub_zero] at h1
      have hfac : ((1 + c : ℝ) : ℂ) * w.1.1 ^ 2 = 0 := by
        push_cast; linear_combination h1
      have hc1 : ((1 + c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hz1 : w.1.1 = 0 := cpow_eq_zero ((mul_eq_zero.mp hfac).resolve_left hc1)
      apply S3.val_ne_zero w
      ext <;> simp [hz1, hz2]
    · have hid : Complex.I = -((c : ℂ)) * (w.1.1 + star w.1.1) := by
        apply mul_right_cancel₀ hz2
        linear_combination h2
      have him := congrArg Complex.im hid
      simp only [Complex.I_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im] at him
      linarith
  have eq3 : (fun w => qnormalize (F3 w) (hF30 w)) = (fun w => s3Mul w w) := by
    funext w
    exact qnormalize_unit (s3Mul w w)
  rw [eq3] at h23
  exact h12.trans h23

lemma homotopyS3_cube_neg :
    HomotopyS3 (fun w => qnormalize (w.1.1 ^ 3, -w.1.2) (pair_pow_neg_ne_zero 3 w))
      (fun w => s3Mul (s3Mul w w) w) := by
  let F1 : S3 → ℂ × ℂ := fun w => (w.1.1 ^ 3, -w.1.2)
  let F2 : S3 → ℂ × ℂ := fun w => (w.1.1 ^ 3, Complex.I * w.1.2)
  let F3 : S3 → ℂ × ℂ := fun w => qmul (w.1.1 ^ 2, w.1.2) w.1
  have hF1c : Continuous F1 := by
    have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
    unfold F1; fun_prop
  have hF2c : Continuous F2 := by
    have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
    unfold F2; fun_prop
  have hF3c : Continuous F3 := by
    have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
    unfold F3 qmul; fun_prop
  have hF10 : ∀ w, F1 w ≠ 0 := pair_pow_neg_ne_zero 3
  have hF20 : ∀ w, F2 w ≠ 0 := pair_pow_I_ne_zero 3
  have hF30 : ∀ w, F3 w ≠ 0 := by
    intro w h
    have hpos : 0 < qnormSq (w.1.1 ^ 2, w.1.2) :=
      (qnormSq_pos_iff _).mpr (pair_pow_ne_zero 2 w)
    have hposw : 0 < qnormSq w.1 := (qnormSq_pos_iff _).mpr (S3.val_ne_zero w)
    have hq : qnormSq (F3 w) = qnormSq (w.1.1 ^ 2, w.1.2) * qnormSq w.1 :=
      qnormSq_qmul (w.1.1 ^ 2, w.1.2) w.1
    rw [h, show qnormSq 0 = 0 by simp [qnormSq]] at hq
    nlinarith
  have h12 : HomotopyS3 (fun w => qnormalize (F1 w) (hF10 w)) (fun w => qnormalize (F2 w) (hF20 w)) := by
    refine homotopyS3_of_nonneg_dot F1 F2 hF1c hF2c hF10 hF20 ?_
    intro w
    simp only [qdot, F1, F2, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    nlinarith [sq_nonneg (w.1.1 ^ 3).re, sq_nonneg (w.1.1 ^ 3).im]
  have h23 : HomotopyS3 (fun w => qnormalize (F2 w) (hF20 w)) (fun w => qnormalize (F3 w) (hF30 w)) := by
    refine homotopyS3_of_no_neg_ray F2 F3 hF2c hF3c hF20 hF30 ?_
    intro w c hc hray
    have h1 : w.1.1 ^ 3 = -((c : ℂ)) * (w.1.1 ^ 2 * w.1.1 - w.1.2 * star w.1.2) := by
      have := congrArg Prod.fst hray
      simpa [F2, F3, rsmulC2, qmul] using this
    have h2 : Complex.I * w.1.2 = -((c : ℂ)) * (w.1.1 ^ 2 * w.1.2 + w.1.2 * star w.1.1) := by
      have := congrArg Prod.snd hray
      simpa [F2, F3, rsmulC2, qmul] using this
    by_cases hz2 : w.1.2 = 0
    · rw [hz2, zero_mul, sub_zero] at h1
      have hfac : ((1 + c : ℝ) : ℂ) * w.1.1 ^ 3 = 0 := by
        push_cast; linear_combination h1
      have hc1 : ((1 + c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hz1 : w.1.1 = 0 := cpow_eq_zero ((mul_eq_zero.mp hfac).resolve_left hc1)
      apply S3.val_ne_zero w
      ext <;> simp [hz1, hz2]
    · have hid : Complex.I = -((c : ℂ)) * (w.1.1 ^ 2 + star w.1.1) := by
        apply mul_right_cancel₀ hz2
        linear_combination h2
      have hre := congrArg Complex.re hid
      have him := congrArg Complex.im hid
      simp only [Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, pow_two, Complex.star_def,
        Complex.conj_re, Complex.conj_im] at hre him
      have hsq : w.1.1.re ^ 2 - w.1.1.im ^ 2 + w.1.1.re = 0 := by
        nlinarith
      have hyne : w.1.1.im ≠ 0 := by
        intro hy0
        rw [hy0] at him
        linarith
      have h2xne : 2 * w.1.1.re - 1 ≠ 0 := by
        intro hx0
        have : w.1.1.re = 1 / 2 := by linarith
        rw [this] at him
        linarith
      have hreal : ((1 + c : ℝ) : ℂ) * w.1.1 ^ 3 = ((c * Complex.normSq w.1.2 : ℝ) : ℂ) := by
        have hmc : w.1.2 * star w.1.2 = (Complex.normSq w.1.2 : ℂ) := Complex.mul_conj w.1.2
        rw [hmc] at h1
        push_cast
        linear_combination h1
      have hcube_im := congrArg Complex.im hreal
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im,
        zero_mul, add_zero, pow_succ, pow_zero, one_mul, Complex.mul_re] at hcube_im
      have h3xy : 3 * w.1.1.re ^ 2 - w.1.1.im ^ 2 = 0 := by
        have hfac : (1 + c) * w.1.1.im * (3 * w.1.1.re ^ 2 - w.1.1.im ^ 2) = 0 := by
          linarith
        have hc1 : (1 + c) * w.1.1.im ≠ 0 := mul_ne_zero (by linarith) hyne
        exact (mul_eq_zero.mp hfac).resolve_left hc1
      have hx_eq : w.1.1.re * (2 * w.1.1.re - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hx_eq with hx0 | hx_half
      · rw [hx0] at h3xy
        have : w.1.1.im = 0 := by nlinarith
        exact hyne this
      · exact h2xne hx_half
  have h34 : HomotopyS3 (fun w => qnormalize (F3 w) (hF30 w))
      (fun w => s3Mul (s3Mul w w) w) := by
    have hmul : HomotopyS3 (fun w => s3Mul (qnormalize (w.1.1 ^ 2, w.1.2) (pair_pow_ne_zero 2 w)) w)
        (fun w => s3Mul (s3Mul w w) w) :=
      homotopyS3_sq.mul (HomotopyS3.refl continuous_id)
    have hfun : (fun w => qnormalize (F3 w) (hF30 w)) =
        (fun w => s3Mul (qnormalize (w.1.1 ^ 2, w.1.2) (pair_pow_ne_zero 2 w)) w) := by
      funext w
      have := qnormalize_qmul (pair_pow_ne_zero 2 w) (S3.val_ne_zero w)
      rw [qnormalize_unit] at this
      exact (S3.ext (congrArg Subtype.val this)).symm
    rw [hfun]
    exact hmul
  exact (h12.trans h23).trans h34

lemma pair_neg_conjSq_ne_zero (w : S3) : (-w.1.1, (star w.1.2) ^ 2) ≠ 0 := by
  intro h
  have h1 : w.1.1 = 0 := neg_eq_zero.mp (congrArg Prod.fst h)
  have h2 : w.1.2 = 0 := star_eq_zero.mp (cpow_eq_zero (congrArg Prod.snd h))
  apply S3.val_ne_zero w
  ext <;> simp [h1, h2]

lemma homotopyS3_neg_conjSq :
    HomotopyS3 (fun w => qnormalize (-w.1.1, (star w.1.2) ^ 2) (pair_neg_conjSq_ne_zero w))
      (fun w => s3Inv (s3Mul w w)) := by
  let g : S3 → S3 := fun w => s3Inv (qnormalize (w.1.1 ^ 2, w.1.2) (pair_pow_ne_zero 2 w))
  have hg_cont : Continuous g := by
    refine continuous_s3Inv.comp (continuous_qnormalize_comp ?_ (pair_pow_ne_zero 2))
    have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
    fun_prop
  have hg_eq : (fun w => qnormalize (-w.1.1, (star w.1.2) ^ 2) (pair_neg_conjSq_ne_zero w)) =
      s3SwapInv ∘ g ∘ s3Swap := by
    funext w
    have hnorm : qnormSq (w.1.2 ^ 2, -w.1.1) = qnormSq (-w.1.1, (star w.1.2) ^ 2) := by
      simp [qnormSq, pow_two, Complex.normSq_mul, Complex.normSq_conj]
      ring
    ext1
    dsimp [s3SwapInv, g, s3Swap, s3Inv, qnormalize, qconj]
    rw [hnorm]
    ext <;> simp
  have hA : HomotopyS3 (s3SwapInv ∘ g ∘ s3Swap) (g ∘ s3Swap) :=
    homotopyS3_id_s3SwapInv.symm.comp_right (hg_cont.comp continuous_s3Swap)
  have hB : HomotopyS3 (g ∘ s3Swap) g :=
    homotopyS3_id_s3Swap.symm.comp_left hg_cont
  have hC : HomotopyS3 g (fun w => s3Inv (s3Mul w w)) := homotopyS3_sq.inv
  rw [hg_eq]
  exact (hA.trans hB).trans hC

noncomputable def p1 (z : ℂ) : ℂ :=
  let r := Complex.normSq z
  if r ≤ 1 / 2 then -z
  else ((2 - 2 * r : ℝ) : ℂ) * (-z) + ((2 * r - 1 : ℝ) : ℂ) * z ^ 3

noncomputable def q1 (z : ℂ) : ℂ :=
  let s := Complex.normSq z
  if s ≤ 1 / 2 then -z
  else ((2 - 2 * s : ℝ) : ℂ) * (-z) + ((2 * s - 1 : ℝ) : ℂ) * (star z) ^ 2

lemma continuous_p1 : Continuous p1 := by
  unfold p1
  refine Continuous.if_le ?_ ?_ (Complex.continuous_normSq) continuous_const ?_
  · fun_prop
  · have hn : Continuous (fun z : ℂ => Complex.normSq z) := Complex.continuous_normSq
    fun_prop
  · intro z hz
    have : Complex.normSq z = 1 / 2 := hz
    rw [this]
    norm_num

lemma continuous_q1 : Continuous q1 := by
  unfold q1
  refine Continuous.if_le ?_ ?_ (Complex.continuous_normSq) continuous_const ?_
  · fun_prop
  · have hn : Continuous (fun z : ℂ => Complex.normSq z) := Complex.continuous_normSq
    fun_prop
  · intro z hz
    have : Complex.normSq z = 1 / 2 := hz
    rw [this]
    norm_num

lemma p1_neg (z : ℂ) : p1 (-z) = -p1 z := by
  simp only [p1, Complex.normSq_neg]
  split_ifs
  · ring
  · ring

lemma q1_mul_ω (z : ℂ) : q1 (ω * z) = ω * q1 z := by
  simp only [q1, Complex.normSq_mul, normSq_ω, one_mul]
  split_ifs
  · ring
  · have hstar : (star (ω * z)) ^ 2 = ω * (star z) ^ 2 := by
      calc (star (ω * z)) ^ 2 = (star ω) ^ 2 * (star z) ^ 2 := by rw [star_mul]; ring
        _ = ω * (star z) ^ 2 := by rw [star_ω_sq]
    rw [hstar]
    ring

lemma ψS3_ne_zero (w : S3) : (p1 w.1.1, q1 w.1.2) ≠ 0 := by
  intro h
  have hp : p1 w.1.1 = 0 := congrArg Prod.fst h
  have hq : q1 w.1.2 = 0 := congrArg Prod.snd h
  have hw := w.2
  rw [qnormSq_apply] at hw
  set r := Complex.normSq w.1.1
  set s := Complex.normSq w.1.2
  by_cases hr : r ≤ 1 / 2
  · have hp' : p1 w.1.1 = -w.1.1 := by dsimp [p1]; exact if_pos hr
    rw [hp', neg_eq_zero] at hp
    have hr0 : r = 0 := by simp [r, hp]
    have hs1 : s = 1 := by linarith
    have hs_not : ¬ s ≤ 1 / 2 := by linarith
    have hq' : q1 w.1.2 = (star w.1.2) ^ 2 := by
      dsimp [q1]; rw [if_neg hs_not, show Complex.normSq w.1.2 = 1 from hs1]; norm_num
    rw [hq'] at hq
    have hz2 : w.1.2 = 0 := star_eq_zero.mp (cpow_eq_zero hq)
    simp [s, hz2] at hs1
  · have hs : s ≤ 1 / 2 := by linarith
    have hq' : q1 w.1.2 = -w.1.2 := by dsimp [q1]; exact if_pos hs
    rw [hq', neg_eq_zero] at hq
    have hs0 : s = 0 := by simp [s, hq]
    have hr1 : r = 1 := by linarith
    have hp' : p1 w.1.1 = w.1.1 ^ 3 := by
      dsimp [p1]; rw [if_neg hr, show Complex.normSq w.1.1 = 1 from hr1]; norm_num
    rw [hp'] at hp
    have hz1 : w.1.1 = 0 := cpow_eq_zero hp
    simp [r, hz1] at hr1

noncomputable def ψS3 (w : S3) : S3 :=
  qnormalize (p1 w.1.1, q1 w.1.2) (ψS3_ne_zero w)

lemma continuous_ψS3 : Continuous ψS3 := by
  refine continuous_qnormalize_comp ?_ ψS3_ne_zero
  have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
  exact (continuous_p1.comp (continuous_fst.comp h)).prodMk
    (continuous_q1.comp (continuous_snd.comp h))

lemma ψS3_equivariant (g : ZMod 2 × ZMod 3) (w : S3) :
    ψS3 (s3Act g w) = s3Act g (ψS3 w) := by
  have heq : (p1 (s3Act g w).1.1, q1 (s3Act g w).1.2) = actZ6 g (p1 w.1.1, q1 w.1.2) := by
    rcases g with ⟨a, b⟩
    dsimp [s3Act, actZ6]
    ext
    · fin_cases a
      · change p1 ((-1 : ℂ) ^ 0 * w.1.1) = (-1 : ℂ) ^ 0 * p1 w.1.1
        simp
      · change p1 ((-1 : ℂ) ^ 1 * w.1.1) = (-1 : ℂ) ^ 1 * p1 w.1.1
        simp [p1_neg]
    · fin_cases b
      · change q1 (ω ^ 0 * w.1.2) = ω ^ 0 * q1 w.1.2
        simp
      · change q1 (ω ^ 1 * w.1.2) = ω ^ 1 * q1 w.1.2
        simp [q1_mul_ω]
      · change q1 (ω ^ 2 * w.1.2) = ω ^ 2 * q1 w.1.2
        calc q1 (ω ^ 2 * w.1.2) = q1 (ω * (ω * w.1.2)) := by ring_nf
          _ = ω * q1 (ω * w.1.2) := q1_mul_ω _
          _ = ω * (ω * q1 w.1.2) := by rw [q1_mul_ω]
          _ = ω ^ 2 * q1 w.1.2 := by ring
  unfold ψS3
  rw [← s3Act_qnormalize g (p1 w.1.1, q1 w.1.2) (ψS3_ne_zero w)]
  have hq : qnormSq (p1 (s3Act g w).1.1, q1 (s3Act g w).1.2) =
      qnormSq (actZ6 g (p1 w.1.1, q1 w.1.2)) := by rw [heq]
  have hf1 : p1 (s3Act g w).1.1 = (actZ6 g (p1 w.1.1, q1 w.1.2)).1 := congrArg Prod.fst heq
  have hf2 : q1 (s3Act g w).1.2 = (actZ6 g (p1 w.1.1, q1 w.1.2)).2 := congrArg Prod.snd heq
  ext1
  dsimp [qnormalize]
  rw [hq, hf1, hf2]

lemma F_A_ne_zero (w : S3) : (p1 w.1.1, -w.1.2) ≠ 0 := by
  intro h
  have hp : p1 w.1.1 = 0 := congrArg Prod.fst h
  have h2 : w.1.2 = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
  have hnorm : Complex.normSq w.1.1 = 1 := by
    have := w.2; simp [qnormSq, h2] at this; exact this
  have hr_not : ¬ Complex.normSq w.1.1 ≤ 1 / 2 := by linarith
  have hp' : p1 w.1.1 = w.1.1 ^ 3 := by
    dsimp [p1]; rw [if_neg hr_not, hnorm]; norm_num
  rw [hp'] at hp
  have h1 : w.1.1 = 0 := cpow_eq_zero hp
  simp [h1] at hnorm

lemma F_B_ne_zero (w : S3) : (-w.1.1, q1 w.1.2) ≠ 0 := by
  intro h
  have h1 : w.1.1 = 0 := neg_eq_zero.mp (congrArg Prod.fst h)
  have hq : q1 w.1.2 = 0 := congrArg Prod.snd h
  have hnorm : Complex.normSq w.1.2 = 1 := by
    have := w.2; simp [qnormSq, h1] at this; exact this
  have hs_not : ¬ Complex.normSq w.1.2 ≤ 1 / 2 := by linarith
  have hq' : q1 w.1.2 = (star w.1.2) ^ 2 := by
    dsimp [q1]; rw [if_neg hs_not, hnorm]; norm_num
  rw [hq'] at hq
  have h2 : w.1.2 = 0 := star_eq_zero.mp (cpow_eq_zero hq)
  simp [h2] at hnorm

lemma homotopyS3_ψS3_const : HomotopyS3 ψS3 (fun _ => s3One) := by
  let FA : S3 → S3 := fun w => qnormalize (p1 w.1.1, -w.1.2) (F_A_ne_zero w)
  let FB : S3 → S3 := fun w => qnormalize (-w.1.1, q1 w.1.2) (F_B_ne_zero w)
  let A : S3 → S3 := fun w => s3Mul (FA w) (s3Inv (s3Neg w))
  let B : S3 → S3 := fun w => s3Mul (FB w) (s3Inv (s3Neg w))
  have hψ_eq : ψS3 = fun w => s3Mul (s3Mul (A w) (B w)) (s3Neg w) := by
    funext w
    by_cases hr : Complex.normSq w.1.1 ≤ 1 / 2
    · have hp : p1 w.1.1 = -w.1.1 := by dsimp [p1]; exact if_pos hr
      have hFA : FA w = s3Neg w := by
        have hn : qnormSq (p1 w.1.1, -w.1.2) = 1 := by
          rw [hp]; simpa [qnormSq] using w.2
        ext1; dsimp [FA, qnormalize, s3Neg]; rw [hn, hp]; simp; rfl
      have hFB : FB w = ψS3 w := by
        have hq : qnormSq (-w.1.1, q1 w.1.2) = qnormSq (p1 w.1.1, q1 w.1.2) := by rw [hp]
        ext1; dsimp [FB, ψS3, qnormalize]; rw [hq, hp]
      have hA : A w = s3One := by simp [A, hFA, s3Mul_s3Inv]
      have hB : s3Mul (B w) (s3Neg w) = ψS3 w := by
        simp [B, hFB, s3Mul_assoc, s3Inv_s3Mul, s3Mul_one]
      rw [hA, one_s3Mul, hB]
    · have hs : Complex.normSq w.1.2 ≤ 1 / 2 := by
        have := w.2; rw [qnormSq_apply] at this; linarith
      have hq : q1 w.1.2 = -w.1.2 := by dsimp [q1]; exact if_pos hs
      have hFB : FB w = s3Neg w := by
        have hn : qnormSq (-w.1.1, q1 w.1.2) = 1 := by
          rw [hq]; simpa [qnormSq] using w.2
        ext1; dsimp [FB, qnormalize, s3Neg]; rw [hn, hq]; simp; rfl
      have hFA : FA w = ψS3 w := by
        have hq' : qnormSq (p1 w.1.1, -w.1.2) = qnormSq (p1 w.1.1, q1 w.1.2) := by rw [hq]
        ext1; dsimp [FA, ψS3, qnormalize]; rw [hq', hq]
      have hB : B w = s3One := by simp [B, hFB, s3Mul_s3Inv]
      rw [hB, s3Mul_one]
      simp [A, hFA, s3Mul_assoc, s3Inv_s3Mul, s3Mul_one]
  have hFA_hom : HomotopyS3 FA (fun w => qnormalize (w.1.1 ^ 3, -w.1.2) (pair_pow_neg_ne_zero 3 w)) := by
    refine homotopyS3_of_no_neg_ray _ _ ?_ ?_ F_A_ne_zero (pair_pow_neg_ne_zero 3) ?_
    · have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
      exact (continuous_p1.comp (continuous_fst.comp h)).prodMk (continuous_snd.comp h).neg
    · have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
      fun_prop
    · intro w c hc hray
      have h2 : -w.1.2 = -((c : ℂ)) * (-w.1.2) := by
        have := congrArg Prod.snd hray
        simpa [rsmulC2] using this
      have hz2 : w.1.2 = 0 := by
        have hfac : ((1 + c : ℝ) : ℂ) * w.1.2 = 0 := by push_cast; linear_combination -h2
        exact (mul_eq_zero.mp hfac).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith))
      have hnorm : Complex.normSq w.1.1 = 1 := by
        have := w.2; simp [qnormSq, hz2] at this; exact this
      have h1 : p1 w.1.1 = -((c : ℂ)) * (w.1.1 ^ 3) := by
        have := congrArg Prod.fst hray
        simpa [rsmulC2] using this
      have hr_not : ¬ Complex.normSq w.1.1 ≤ 1 / 2 := by linarith
      have hp' : p1 w.1.1 = w.1.1 ^ 3 := by
        dsimp [p1]; rw [if_neg hr_not, hnorm]; norm_num
      rw [hp'] at h1
      have hfac : ((1 + c : ℝ) : ℂ) * w.1.1 ^ 3 = 0 := by
        push_cast; linear_combination h1
      have hz1 : w.1.1 = 0 :=
        cpow_eq_zero ((mul_eq_zero.mp hfac).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith)))
      simp [hz1] at hnorm
  have hFB_hom : HomotopyS3 FB (fun w => qnormalize (-w.1.1, (star w.1.2) ^ 2) (pair_neg_conjSq_ne_zero w)) := by
    refine homotopyS3_of_no_neg_ray _ _ ?_ ?_ F_B_ne_zero pair_neg_conjSq_ne_zero ?_
    · have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
      exact (continuous_fst.comp h).neg.prodMk (continuous_q1.comp (continuous_snd.comp h))
    · have h : Continuous (Subtype.val : S3 → ℂ × ℂ) := continuous_subtype_val
      fun_prop
    · intro w c hc hray
      have h1 : -w.1.1 = -((c : ℂ)) * (-w.1.1) := by
        have := congrArg Prod.fst hray
        simpa [rsmulC2] using this
      have hz1 : w.1.1 = 0 := by
        have hfac : ((1 + c : ℝ) : ℂ) * w.1.1 = 0 := by push_cast; linear_combination -h1
        exact (mul_eq_zero.mp hfac).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith))
      have hnorm : Complex.normSq w.1.2 = 1 := by
        have := w.2; simp [qnormSq, hz1] at this; exact this
      have h2 : q1 w.1.2 = -((c : ℂ)) * (star w.1.2) ^ 2 := by
        have := congrArg Prod.snd hray
        simpa [rsmulC2] using this
      have hs_not : ¬ Complex.normSq w.1.2 ≤ 1 / 2 := by linarith
      have hq' : q1 w.1.2 = (star w.1.2) ^ 2 := by
        dsimp [q1]; rw [if_neg hs_not, hnorm]; norm_num
      rw [hq'] at h2
      have hfac : ((1 + c : ℝ) : ℂ) * (star w.1.2) ^ 2 = 0 := by
        push_cast; linear_combination h2
      have hz2 : w.1.2 = 0 :=
        star_eq_zero.mp (cpow_eq_zero ((mul_eq_zero.mp hfac).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith))))
      simp [hz2] at hnorm
  have hA_hom : HomotopyS3 A (fun w => s3Mul w w) := by
    have h1 := (hFA_hom.trans homotopyS3_cube_neg).mul homotopyS3_s3Neg_id.inv
    convert h1 using 2 with w
    dsimp only [id_eq]
    rw [s3Mul_assoc, s3Mul_s3Inv, s3Mul_one]
  have hB_hom : HomotopyS3 B (fun w => s3Mul (s3Inv (s3Mul w w)) (s3Inv w)) :=
    (hFB_hom.trans homotopyS3_neg_conjSq).mul homotopyS3_s3Neg_id.inv
  have hψ_hom : HomotopyS3 ψS3
      (fun w => s3Mul (s3Mul (s3Mul w w) (s3Mul (s3Inv (s3Mul w w)) (s3Inv w))) w) := by
    rw [hψ_eq]
    exact (hA_hom.mul hB_hom).mul homotopyS3_s3Neg_id
  convert hψ_hom using 2 with w
  rw [← s3Mul_assoc (s3Mul w w) (s3Inv (s3Mul w w)) (s3Inv w), s3Mul_s3Inv, one_s3Mul, s3Inv_s3Mul]

end EquivariantNullHomotopicMap

section JoinSpacesAndProductMap

abbrev JoinSpace (m : ℕ) (G : Type) [Fintype G] : Type :=
  { w : Fin m × G → ℝ //
    (∀ p, 0 ≤ w p) ∧
    (∑ p, w p = 1) ∧
    (∀ i g₁ g₂, g₁ ≠ g₂ → w (i, g₁) * w (i, g₂) = 0) }

lemma JoinSpace.ext {m : ℕ} {G : Type} [Fintype G] {x y : JoinSpace m G}
    (h : ∀ p, x.1 p = y.1 p) : x = y := Subtype.ext (funext h)

instance {m : ℕ} {G : Type} [Fintype G] : CompactSpace (JoinSpace m G) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hbox : IsCompact (Set.univ.pi fun _ : Fin m × G => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed { w : Fin m × G → ℝ | ∀ p, 0 ≤ w p } := by
      rw [show { w : Fin m × G → ℝ | ∀ p, 0 ≤ w p } = ⋂ p, { w | 0 ≤ w p } by ext; simp]
      exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)
    have h2 : IsClosed { w : Fin m × G → ℝ | ∑ p, w p = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun p _ => continuous_apply p) continuous_const
    have h3 : IsClosed { w : Fin m × G → ℝ | ∀ i g₁ g₂, g₁ ≠ g₂ → w (i, g₁) * w (i, g₂) = 0 } := by
      rw [show { w : Fin m × G → ℝ | ∀ i g₁ g₂, g₁ ≠ g₂ → w (i, g₁) * w (i, g₂) = 0 } =
          ⋂ i, ⋂ g₁, ⋂ g₂, ⋂ (_ : g₁ ≠ g₂), { w | w (i, g₁) * w (i, g₂) = 0 } by ext; simp]
      exact isClosed_iInter fun i => isClosed_iInter fun g₁ => isClosed_iInter fun g₂ =>
        isClosed_iInter fun _ =>
          isClosed_eq ((continuous_apply (i, g₁)).mul (continuous_apply (i, g₂))) continuous_const
    exact h1.inter (h2.inter h3)
  · intro w ⟨hnn, hsum, _⟩ p _
    refine ⟨hnn p, ?_⟩
    have hle : w p ≤ ∑ q, w q := Finset.single_le_sum (fun q _ => hnn q) (Finset.mem_univ p)
    linarith

def joinAct {m : ℕ} {G : Type} [Fintype G] [AddCommGroup G] (h : G) (w : JoinSpace m G) :
    JoinSpace m G :=
  ⟨fun p => w.1 (p.1, p.2 - h), by
    refine ⟨fun p => w.2.1 _, ?_, fun i g₁ g₂ hne =>
      w.2.2.2 i (g₁ - h) (g₂ - h) (fun heq => hne (by simpa using heq))⟩
    let e : (Fin m × G) ≃ (Fin m × G) :=
      Equiv.prodCongr (Equiv.refl (Fin m)) (Equiv.subRight h)
    calc ∑ p : Fin m × G, w.1 (p.1, p.2 - h)
        = ∑ p : Fin m × G, w.1 (e p) := rfl
      _ = ∑ p : Fin m × G, w.1 p := Fintype.sum_equiv e (fun p => w.1 (e p)) w.1 (fun _ => rfl)
      _ = 1 := w.2.2.1⟩

lemma joinAct_zero {m : ℕ} {G : Type} [Fintype G] [AddCommGroup G] (w : JoinSpace m G) :
    joinAct 0 w = w := by
  apply JoinSpace.ext; intro p; simp [joinAct]

lemma joinAct_add {m : ℕ} {G : Type} [Fintype G] [AddCommGroup G] (h₁ h₂ : G) (w : JoinSpace m G) :
    joinAct (h₁ + h₂) w = joinAct h₁ (joinAct h₂ w) := by
  apply JoinSpace.ext; intro p
  simp [joinAct, sub_sub]

lemma continuous_joinAct {m : ℕ} {G : Type} [Fintype G] [AddCommGroup G] (h : G) :
    Continuous (joinAct (m := m) h) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun p => ?_
  exact (continuous_apply (p.1, p.2 - h)).comp continuous_subtype_val

def prodJoin {m : ℕ} (p : JoinSpace m (ZMod 2) × JoinSpace m (ZMod 3)) :
    JoinSpace (m * m) (ZMod 2 × ZMod 3) :=
  ⟨fun q =>
    let ij := finProdFinEquiv.symm q.1
    p.1.1 (ij.1, q.2.1) * p.2.1 (ij.2, q.2.2), by
    refine ⟨fun q => mul_nonneg (p.1.2.1 _) (p.2.2.1 _), ?_, ?_⟩
    · let e : (Fin (m * m) × (ZMod 2 × ZMod 3)) ≃ ((Fin m × ZMod 2) × (Fin m × ZMod 3)) :=
        { toFun := fun q => (((finProdFinEquiv.symm q.1).1, q.2.1), ((finProdFinEquiv.symm q.1).2, q.2.2))
          invFun := fun r => (finProdFinEquiv (r.1.1, r.2.1), (r.1.2, r.2.2))
          left_inv := fun q => Prod.ext (finProdFinEquiv.apply_symm_apply q.1) rfl
          right_inv := fun r => by ext <;> simp }
      calc ∑ q : Fin (m * m) × (ZMod 2 × ZMod 3),
              p.1.1 ((finProdFinEquiv.symm q.1).1, q.2.1) * p.2.1 ((finProdFinEquiv.symm q.1).2, q.2.2)
          = ∑ r : (Fin m × ZMod 2) × (Fin m × ZMod 3), p.1.1 r.1 * p.2.1 r.2 := by
              refine Fintype.sum_equiv e _ _ (fun q => ?_)
              rfl
        _ = (∑ a : Fin m × ZMod 2, p.1.1 a) * (∑ b : Fin m × ZMod 3, p.2.1 b) := by
              rw [Fintype.sum_prod_type, Finset.sum_mul]
              congr 1; ext a
              rw [Finset.mul_sum]
        _ = 1 * 1 := by rw [p.1.2.2.1, p.2.2.2.1]
        _ = 1 := mul_one 1
    · intro k g₁ g₂ hne
      by_cases h1 : g₁.1 = g₂.1
      · have h2 : g₁.2 ≠ g₂.2 := fun h2 => hne (Prod.ext h1 h2)
        have hz : p.2.1 ((finProdFinEquiv.symm k).2, g₁.2) *
            p.2.1 ((finProdFinEquiv.symm k).2, g₂.2) = 0 := p.2.2.2.2 _ _ _ h2
        calc (p.1.1 ((finProdFinEquiv.symm k).1, g₁.1) * p.2.1 ((finProdFinEquiv.symm k).2, g₁.2)) *
              (p.1.1 ((finProdFinEquiv.symm k).1, g₂.1) * p.2.1 ((finProdFinEquiv.symm k).2, g₂.2))
            = (p.1.1 ((finProdFinEquiv.symm k).1, g₁.1) * p.1.1 ((finProdFinEquiv.symm k).1, g₂.1)) *
              (p.2.1 ((finProdFinEquiv.symm k).2, g₁.2) * p.2.1 ((finProdFinEquiv.symm k).2, g₂.2)) := by ring
          _ = 0 := by rw [hz, mul_zero]
      · have hz : p.1.1 ((finProdFinEquiv.symm k).1, g₁.1) *
            p.1.1 ((finProdFinEquiv.symm k).1, g₂.1) = 0 := p.1.2.2.2 _ _ _ h1
        calc (p.1.1 ((finProdFinEquiv.symm k).1, g₁.1) * p.2.1 ((finProdFinEquiv.symm k).2, g₁.2)) *
              (p.1.1 ((finProdFinEquiv.symm k).1, g₂.1) * p.2.1 ((finProdFinEquiv.symm k).2, g₂.2))
            = (p.1.1 ((finProdFinEquiv.symm k).1, g₁.1) * p.1.1 ((finProdFinEquiv.symm k).1, g₂.1)) *
              (p.2.1 ((finProdFinEquiv.symm k).2, g₁.2) * p.2.1 ((finProdFinEquiv.symm k).2, g₂.2)) := by ring
          _ = 0 := by rw [hz, zero_mul]⟩

lemma continuous_prodJoin {m : ℕ} :
    Continuous (prodJoin (m := m)) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun q => ?_
  exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)).mul
    ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd))

lemma prodJoin_equivariant {m : ℕ} (h₁ : ZMod 2) (h₂ : ZMod 3)
    (x : JoinSpace m (ZMod 2)) (y : JoinSpace m (ZMod 3)) :
    prodJoin (joinAct h₁ x, joinAct h₂ y) = joinAct (h₁, h₂) (prodJoin (x, y)) := by
  apply JoinSpace.ext; intro q
  rfl

noncomputable def Hψ : S3 × ℝ → S3 := Classical.choose homotopyS3_ψS3_const

lemma Hψ_continuous : Continuous Hψ := (Classical.choose_spec homotopyS3_ψS3_const).1
lemma Hψ_zero (w : S3) : Hψ (w, 0) = ψS3 w := (Classical.choose_spec homotopyS3_ψS3_const).2.1 w
lemma Hψ_one (w : S3) : Hψ (w, 1) = s3One := (Classical.choose_spec homotopyS3_ψS3_const).2.2 w

noncomputable def Hclamp (u : S3) (t : ℝ) : S3 :=
  Hψ (u, max 0 (min 1 (3 * t - 1)))

lemma continuous_Hclamp : Continuous (fun p : S3 × ℝ => Hclamp p.1 p.2) := by
  unfold Hclamp
  refine Hψ_continuous.comp (continuous_fst.prodMk ?_)
  exact continuous_const.max (continuous_const.min ((continuous_const.mul continuous_snd).sub continuous_const))

lemma Hclamp_of_le_third (u : S3) {t : ℝ} (ht : t ≤ 1 / 3) : Hclamp u t = ψS3 u := by
  have h1 : 3 * t - 1 ≤ 0 := by linarith
  have h2 : min 1 (3 * t - 1) ≤ 0 := min_le_of_right_le h1
  have h3 : max 0 (min 1 (3 * t - 1)) = 0 := max_eq_left h2
  dsimp [Hclamp]
  rw [h3, Hψ_zero]

lemma Hclamp_of_ge_two_thirds (u : S3) {t : ℝ} (ht : 2 / 3 ≤ t) : Hclamp u t = s3One := by
  have h1 : 1 ≤ 3 * t - 1 := by linarith
  have h2 : min 1 (3 * t - 1) = 1 := min_eq_left h1
  have h3 : max 0 (min 1 (3 * t - 1)) = 1 := by rw [h2]; norm_num
  dsimp [Hclamp]
  rw [h3, Hψ_one]

lemma exists_unique_of_join_one {G : Type} [Fintype G] (w : JoinSpace 1 G) :
    ∃! g : G, w.1 (0, g) = 1 := by
  have hsum : ∑ g : G, w.1 (0, g) = 1 := by
    simpa [Fintype.sum_prod_type] using w.2.2.1
  have hne : ∃ g : G, w.1 (0, g) ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ g : G, w.1 (0, g) = 0 := Finset.sum_eq_zero fun g _ => hall g
    linarith
  rcases hne with ⟨g₀, hg₀⟩
  refine ⟨g₀, ?_, ?_⟩
  · have hzero : ∀ g ∈ Finset.univ, g ≠ g₀ → w.1 (0, g) = 0 := by
      intro g _ hne'
      have hmul := w.2.2.2 0 g₀ g hne'.symm
      exact (mul_eq_zero.mp hmul).resolve_left hg₀
    rw [Finset.sum_eq_single g₀ hzero (fun h => absurd (Finset.mem_univ g₀) h)] at hsum
    exact hsum
  · intro g hg
    by_contra hne'
    have hmul := w.2.2.2 0 g₀ g (Ne.symm hne')
    rw [hg, mul_one] at hmul
    exact hg₀ hmul

noncomputable def tLast {k : ℕ} {G : Type} [Fintype G] (w : JoinSpace (k + 2) G) : ℝ :=
  ∑ g : G, w.1 (Fin.last (k + 1), g)

lemma continuous_tLast {k : ℕ} {G : Type} [Fintype G] :
    Continuous (tLast (k := k) (G := G)) := by
  unfold tLast
  exact continuous_finsetSum _ fun g _ => (continuous_apply (Fin.last (k + 1), g)).comp continuous_subtype_val

lemma tLast_nonneg {k : ℕ} {G : Type} [Fintype G] (w : JoinSpace (k + 2) G) : 0 ≤ tLast w :=
  Finset.sum_nonneg fun _ _ => w.2.1 _

lemma tLast_le_one {k : ℕ} {G : Type} [Fintype G] (w : JoinSpace (k + 2) G) : tLast w ≤ 1 := by
  have hsum := w.2.2.1
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc] at hsum
  have hpos : 0 ≤ ∑ i : Fin (k + 1), ∑ g : G, w.1 (i.castSucc, g) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun g _ => w.2.1 _
  change (∑ i : Fin (k + 1), ∑ g : G, w.1 (i.castSucc, g)) + tLast w = 1 at hsum
  linarith

lemma tLast_joinAct {k : ℕ} {G : Type} [Fintype G] [AddCommGroup G] (h : G)
    (w : JoinSpace (k + 2) G) : tLast (joinAct h w) = tLast w := by
  dsimp [tLast, joinAct]
  exact Fintype.sum_equiv (Equiv.subRight h) _ _ fun _ => rfl

lemma exists_unique_pos_last {k : ℕ} {G : Type} [Fintype G] (w : JoinSpace (k + 2) G)
    (ht : 0 < tLast w) : ∃! g : G, 0 < w.1 (Fin.last (k + 1), g) := by
  have hne : ∃ g : G, 0 < w.1 (Fin.last (k + 1), g) := by
    by_contra hall
    push Not at hall
    have hle : tLast w ≤ 0 := Finset.sum_nonpos fun g _ => hall g
    linarith
  rcases hne with ⟨g₀, hg₀⟩
  refine ⟨g₀, hg₀, fun g hg => ?_⟩
  by_contra hne'
  have hmul := w.2.2.2 (Fin.last (k + 1)) g₀ g (Ne.symm hne')
  nlinarith

lemma pos_last_eq_tLast {k : ℕ} {G : Type} [Fintype G] (w : JoinSpace (k + 2) G)
    {g : G} (hg : 0 < w.1 (Fin.last (k + 1), g)) : w.1 (Fin.last (k + 1), g) = tLast w := by
  dsimp [tLast]
  symm
  refine Finset.sum_eq_single g (fun g' _ hne => ?_) (fun h => absurd (Finset.mem_univ g) h)
  have hmul := w.2.2.2 (Fin.last (k + 1)) g g' hne.symm
  exact (mul_eq_zero.mp hmul).resolve_left hg.ne'

noncomputable def projInit {k : ℕ} {G : Type} [Fintype G] (w : JoinSpace (k + 2) G) (ht : tLast w < 1) :
    JoinSpace (k + 1) G :=
  ⟨fun p => w.1 (p.1.castSucc, p.2) / (1 - tLast w), by
    have hden : 0 < 1 - tLast w := sub_pos.mpr ht
    refine ⟨fun p => div_nonneg (w.2.1 _) hden.le, ?_, ?_⟩
    · have hsum := w.2.2.1
      rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc] at hsum
      change (∑ i : Fin (k + 1), ∑ g : G, w.1 (i.castSucc, g)) + tLast w = 1 at hsum
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_div]
      rw [show (∑ i : Fin (k + 1), ∑ g : G, w.1 (i.castSucc, g)) = 1 - tLast w by linarith]
      exact div_self hden.ne'
    · intro i g₁ g₂ hne
      have hz := w.2.2.2 i.castSucc g₁ g₂ hne
      calc (w.1 (i.castSucc, g₁) / (1 - tLast w)) * (w.1 (i.castSucc, g₂) / (1 - tLast w))
          = (w.1 (i.castSucc, g₁) * w.1 (i.castSucc, g₂)) * ((1 - tLast w)⁻¹ * (1 - tLast w)⁻¹) := by ring
        _ = 0 := by rw [hz, zero_mul]⟩

lemma projInit_joinAct {k : ℕ} {G : Type} [Fintype G] [AddCommGroup G] (h : G)
    (w : JoinSpace (k + 2) G) (ht : tLast w < 1) :
    projInit (joinAct h w) (by rw [tLast_joinAct]; exact ht) = joinAct h (projInit w ht) := by
  apply JoinSpace.ext; intro p
  have ht' := tLast_joinAct h w
  dsimp [projInit, joinAct]
  change w.1 (p.1.castSucc, p.2 - h) / (1 - tLast (joinAct h w)) =
    w.1 (p.1.castSucc, p.2 - h) / (1 - tLast w)
  rw [ht']

lemma exists_joinMapToS3 (k : ℕ) :
    ∃ f : JoinSpace (k + 1) (ZMod 2 × ZMod 3) → S3,
      Continuous f ∧ ∀ g w, f (joinAct g w) = s3Act g (f w) := by
  induction k with
  | zero =>
    let F0_raw : JoinSpace 1 (ZMod 2 × ZMod 3) → ℂ × ℂ := fun w =>
      (∑ g : ZMod 2 × ZMod 3, ((w.1 (0, g) : ℝ) : ℂ) * (s3Act g s3One).1.1,
       ∑ g : ZMod 2 × ZMod 3, ((w.1 (0, g) : ℝ) : ℂ) * (s3Act g s3One).1.2)
    have hF0_val : ∀ w (g₀ : ZMod 2 × ZMod 3), w.1 (0, g₀) = 1 →
        F0_raw w = (s3Act g₀ s3One).1 := by
      intro w g₀ hg₀
      have hzero : ∀ g : ZMod 2 × ZMod 3, g ≠ g₀ → w.1 (0, g) = 0 := by
        intro g hne
        have hmul := w.2.2.2 0 g₀ g hne.symm
        rw [hg₀, one_mul] at hmul
        exact hmul
      ext <;> dsimp [F0_raw] <;>
        rw [Finset.sum_eq_single g₀
          (fun g _ hne => by simp [hzero g hne])
          (fun h => absurd (Finset.mem_univ g₀) h)] <;>
        simp [hg₀]
    have hF0_ne : ∀ w, F0_raw w ≠ 0 := by
      intro w
      rcases exists_unique_of_join_one w with ⟨g₀, hg₀, _⟩
      rw [hF0_val w g₀ hg₀]
      exact S3.val_ne_zero _
    have hF0_cont : Continuous F0_raw := by
      refine Continuous.prodMk ?_ ?_
      · refine continuous_finsetSum _ fun g _ => ?_
        exact (Complex.continuous_ofReal.comp ((continuous_apply (0, g)).comp continuous_subtype_val)).mul continuous_const
      · refine continuous_finsetSum _ fun g _ => ?_
        exact (Complex.continuous_ofReal.comp ((continuous_apply (0, g)).comp continuous_subtype_val)).mul continuous_const
    refine ⟨fun w => qnormalize (F0_raw w) (hF0_ne w),
      continuous_qnormalize_comp hF0_cont hF0_ne, ?_⟩
    intro g w
    rcases exists_unique_of_join_one w with ⟨g₀, hg₀, _⟩
    have hg₀' : (joinAct g w).1 (0, g₀ + g) = 1 := by
      simpa [joinAct] using hg₀
    have h1 : qnormalize (F0_raw (joinAct g w)) (hF0_ne (joinAct g w)) = s3Act (g₀ + g) s3One := by
      have hne' : (s3Act (g₀ + g) s3One).1 ≠ 0 := S3.val_ne_zero _
      have heq : qnormalize (F0_raw (joinAct g w)) (hF0_ne (joinAct g w)) =
          qnormalize (s3Act (g₀ + g) s3One).1 hne' := by
        ext1; dsimp [qnormalize]; rw [hF0_val (joinAct g w) (g₀ + g) hg₀']
      rw [heq, qnormalize_unit]
    have h2 : qnormalize (F0_raw w) (hF0_ne w) = s3Act g₀ s3One := by
      have hne' : (s3Act g₀ s3One).1 ≠ 0 := S3.val_ne_zero _
      have heq : qnormalize (F0_raw w) (hF0_ne w) = qnormalize (s3Act g₀ s3One).1 hne' := by
        ext1; dsimp [qnormalize]; rw [hF0_val w g₀ hg₀]
      rw [heq, qnormalize_unit]
    dsimp only
    rw [h1, h2, add_comm g₀ g, s3Act_add]
  | succ k ih =>
    rcases ih with ⟨f, hf_cont, hf_eq⟩
    let G := ZMod 2 × ZMod 3
    let f' : JoinSpace (k + 2) G → S3 := fun w =>
      if ht1 : tLast w ≤ 1 / 3 then
        ψS3 (f (projInit w (by linarith)))
      else if ht2 : 2 / 3 ≤ tLast w then
        let g := Classical.choose (exists_unique_pos_last w (by linarith))
        s3Act g s3One
      else
        let g := Classical.choose (exists_unique_pos_last w (by linarith))
        s3Act g (Hclamp (s3Act (-g) (f (projInit w (by linarith)))) (tLast w))
    have hf'_mid : ∀ (w : JoinSpace (k + 2) G) (g : G),
        0 < w.1 (Fin.last (k + 1), g) → ∀ (ht : tLast w < 1),
        f' w = s3Act g (Hclamp (s3Act (-g) (f (projInit w ht))) (tLast w)) := by
      intro w g hg ht
      dsimp only [f']
      by_cases ht1 : tLast w ≤ 1 / 3
      · rw [dif_pos ht1]
        rw [Hclamp_of_le_third _ ht1, ← ψS3_equivariant, ← s3Act_add, add_neg_cancel, s3Act_zero]
      · rw [dif_neg ht1]
        have hpos : 0 < tLast w := by linarith
        have hspec := Classical.choose_spec (exists_unique_pos_last w hpos)
        have hgeq : g = Classical.choose (exists_unique_pos_last w hpos) := hspec.2 g hg
        by_cases ht2 : 2 / 3 ≤ tLast w
        · rw [dif_pos ht2, Hclamp_of_ge_two_thirds _ ht2, hgeq]
        · rw [dif_neg ht2, hgeq]
    have hf'_top : ∀ (w : JoinSpace (k + 2) G) (g : G),
        2 / 3 ≤ w.1 (Fin.last (k + 1), g) → f' w = s3Act g s3One := by
      intro w g hg
      have hle : w.1 (Fin.last (k + 1), g) ≤ tLast w :=
        Finset.single_le_sum (fun g' _ => w.2.1 _) (Finset.mem_univ g)
      have ht2 : 2 / 3 ≤ tLast w := by linarith
      have ht1 : ¬ tLast w ≤ 1 / 3 := by linarith
      dsimp only [f']
      rw [dif_neg ht1, dif_pos ht2]
      have hpos : 0 < tLast w := by linarith
      have hspec := Classical.choose_spec (exists_unique_pos_last w hpos)
      have hgeq : g = Classical.choose (exists_unique_pos_last w hpos) :=
        hspec.2 g (by linarith)
      rw [hgeq]
    have hf'_cont : Continuous f' := by
      rw [continuous_iff_continuousAt]
      intro w
      by_cases ht1 : tLast w < 1 / 3
      · let U : Set (JoinSpace (k + 2) G) := { w' | tLast w' < 1 / 3 }
        have hU_open : IsOpen U := isOpen_lt continuous_tLast continuous_const
        have hU_mem : w ∈ U := ht1
        let projU : U → JoinSpace (k + 1) G := fun u =>
          projInit u.1 (lt_trans u.2 (by norm_num))
        have hprojU_cont : Continuous projU := by
          refine Continuous.subtype_mk ?_ _
          refine continuous_pi fun p => ?_
          have hnum : Continuous (fun u : U => u.1.1 (p.1.castSucc, p.2)) :=
            (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
          have hden : Continuous (fun u : U => 1 - tLast u.1) :=
            continuous_const.sub (continuous_tLast.comp continuous_subtype_val)
          exact hnum.div hden fun u => sub_ne_zero.mpr (lt_trans u.2 (by norm_num)).ne'
        have hcomp : Continuous (fun u : U => ψS3 (f (projU u))) :=
          continuous_ψS3.comp (hf_cont.comp hprojU_cont)
        have hcontOn : ContinuousOn f' U := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hres : U.domRestrict f' = fun u : U => ψS3 (f (projU u)) := by
            funext u
            dsimp [Set.domRestrict, f', projU]
            exact dif_pos u.2.le
          rw [hres]
          exact hcomp
        exact hcontOn.continuousAt (hU_open.mem_nhds hU_mem)
      · by_cases ht2 : 2 / 3 < tLast w
        · have hpos : 0 < tLast w := by linarith
          rcases exists_unique_pos_last w hpos with ⟨g, hg, _⟩
          have hval : w.1 (Fin.last (k + 1), g) = tLast w := pos_last_eq_tLast w hg
          let U : Set (JoinSpace (k + 2) G) := { w' | 2 / 3 < w'.1 (Fin.last (k + 1), g) }
          have hU_open : IsOpen U :=
            isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)
          have hU_mem : w ∈ U := by change 2 / 3 < w.1 (Fin.last (k + 1), g); linarith
          have hcontOn : ContinuousOn f' U := by
            rw [continuousOn_iff_continuous_domRestrict]
            have hres : U.domRestrict f' = fun _ : U => s3Act g s3One := by
              funext u
              exact hf'_top u.1 g u.2.le
            rw [hres]
            exact continuous_const
          exact hcontOn.continuousAt (hU_open.mem_nhds hU_mem)
        · have hpos : 0 < tLast w := by linarith
          rcases exists_unique_pos_last w hpos with ⟨g, hg, _⟩
          have hval : w.1 (Fin.last (k + 1), g) = tLast w := pos_last_eq_tLast w hg
          let U : Set (JoinSpace (k + 2) G) :=
            { w' | 1 / 4 < w'.1 (Fin.last (k + 1), g) ∧ tLast w' < 3 / 4 }
          have hU_open : IsOpen U :=
            (isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)).inter
              (isOpen_lt continuous_tLast continuous_const)
          have hU_mem : w ∈ U := ⟨by linarith, by linarith⟩
          let projU : U → JoinSpace (k + 1) G := fun u =>
            projInit u.1 (lt_trans u.2.2 (by norm_num))
          have hprojU_cont : Continuous projU := by
            refine Continuous.subtype_mk ?_ _
            refine continuous_pi fun p => ?_
            have hnum : Continuous (fun u : U => u.1.1 (p.1.castSucc, p.2)) :=
              (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
            have hden : Continuous (fun u : U => 1 - tLast u.1) :=
              continuous_const.sub (continuous_tLast.comp continuous_subtype_val)
            exact hnum.div hden fun u => sub_ne_zero.mpr (lt_trans u.2.2 (by norm_num)).ne'
          have hcomp : Continuous (fun u : U =>
              s3Act g (Hclamp (s3Act (-g) (f (projU u))) (tLast u.1))) := by
            refine (continuous_s3Act g).comp (continuous_Hclamp.comp (Continuous.prodMk ?_ ?_))
            · exact (continuous_s3Act (-g)).comp (hf_cont.comp hprojU_cont)
            · exact continuous_tLast.comp continuous_subtype_val
          have hcontOn : ContinuousOn f' U := by
            rw [continuousOn_iff_continuous_domRestrict]
            have hres : U.domRestrict f' = fun u : U =>
                s3Act g (Hclamp (s3Act (-g) (f (projU u))) (tLast u.1)) := by
              funext u
              exact hf'_mid u.1 g (by linarith [u.2.1]) (lt_trans u.2.2 (by norm_num))
            rw [hres]
            exact hcomp
          exact hcontOn.continuousAt (hU_open.mem_nhds hU_mem)
    refine ⟨f', hf'_cont, ?_⟩
    intro h w
    by_cases ht1 : tLast w ≤ 1 / 3
    · have ht1' : tLast (joinAct h w) ≤ 1 / 3 := by rw [tLast_joinAct]; exact ht1
      dsimp only [f']
      rw [dif_pos ht1', dif_pos ht1, projInit_joinAct h w (by linarith), hf_eq, ψS3_equivariant]
    · have hpos : 0 < tLast w := by linarith
      rcases exists_unique_pos_last w hpos with ⟨g, hg, _⟩
      have hg' : 0 < (joinAct h w).1 (Fin.last (k + 1), g + h) := by
        simpa [joinAct] using hg
      by_cases ht2 : 2 / 3 ≤ tLast w
      · have hval : w.1 (Fin.last (k + 1), g) = tLast w := pos_last_eq_tLast w hg
        have htop1 : 2 / 3 ≤ w.1 (Fin.last (k + 1), g) := by linarith
        have htop2 : 2 / 3 ≤ (joinAct h w).1 (Fin.last (k + 1), g + h) := by
          simpa [joinAct] using htop1
        rw [hf'_top (joinAct h w) (g + h) htop2, hf'_top w g htop1, add_comm g h, s3Act_add]
      · have ht_lt : tLast w < 1 := by linarith
        have ht_lt' : tLast (joinAct h w) < 1 := by rw [tLast_joinAct]; exact ht_lt
        rw [hf'_mid (joinAct h w) (g + h) hg' ht_lt', hf'_mid w g hg ht_lt]
        rw [tLast_joinAct, projInit_joinAct h w ht_lt, hf_eq]
        have harg : s3Act (-(g + h)) (s3Act h (f (projInit w ht_lt))) =
            s3Act (-g) (f (projInit w ht_lt)) := by
          rw [← s3Act_add]
          congr 1
          abel
        rw [harg, add_comm g h, s3Act_add]

noncomputable def joinMapToS3 (k : ℕ) : JoinSpace (k + 1) (ZMod 2 × ZMod 3) → S3 :=
  Classical.choose (exists_joinMapToS3 k)

lemma continuous_joinMapToS3 (k : ℕ) : Continuous (joinMapToS3 k) :=
  (Classical.choose_spec (exists_joinMapToS3 k)).1

lemma joinMapToS3_equivariant (k : ℕ) (g : ZMod 2 × ZMod 3)
    (w : JoinSpace (k + 1) (ZMod 2 × ZMod 3)) :
    joinMapToS3 k (joinAct g w) = s3Act g (joinMapToS3 k w) :=
  (Classical.choose_spec (exists_joinMapToS3 k)).2 g w

def reindexJoin {a b : ℕ} (e : Fin a ≃ Fin b) {G : Type} [Fintype G]
    (w : JoinSpace a G) : JoinSpace b G :=
  ⟨fun p => w.1 (e.symm p.1, p.2), by
    refine ⟨fun p => w.2.1 _, ?_, fun i g₁ g₂ hne => w.2.2.2 (e.symm i) g₁ g₂ hne⟩
    let eqv : (Fin b × G) ≃ (Fin a × G) := Equiv.prodCongr e.symm (Equiv.refl G)
    calc ∑ p : Fin b × G, w.1 (e.symm p.1, p.2)
        = ∑ p : Fin b × G, w.1 (eqv p) := rfl
      _ = ∑ q : Fin a × G, w.1 q := Fintype.sum_equiv eqv _ _ (fun _ => rfl)
      _ = 1 := w.2.2.1⟩

lemma continuous_reindexJoin {a b : ℕ} (e : Fin a ≃ Fin b) {G : Type} [Fintype G] :
    Continuous (reindexJoin e (G := G)) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun p => ?_
  exact (continuous_apply (e.symm p.1, p.2)).comp continuous_subtype_val

lemma reindexJoin_joinAct {a b : ℕ} (e : Fin a ≃ Fin b) {G : Type} [Fintype G] [AddCommGroup G]
    (h : G) (w : JoinSpace a G) :
    reindexJoin e (joinAct h w) = joinAct h (reindexJoin e w) := by
  apply JoinSpace.ext; intro p; rfl

noncomputable def Φ (m : ℕ) (hm : 0 < m) :
    JoinSpace m (ZMod 2) × JoinSpace m (ZMod 3) → S3 :=
  let e : Fin (m * m) ≃ Fin ((m * m - 1) + 1) :=
    Fin.castOrderIso (Nat.sub_add_cancel (Nat.mul_pos hm hm)).symm |>.toEquiv
  fun p => joinMapToS3 (m * m - 1) (reindexJoin e (prodJoin p))

lemma continuous_Φ (m : ℕ) (hm : 0 < m) : Continuous (Φ m hm) := by
  unfold Φ
  exact (continuous_joinMapToS3 _).comp
    ((continuous_reindexJoin _).comp continuous_prodJoin)

lemma Φ_equivariant (m : ℕ) (hm : 0 < m) (h₁ : ZMod 2) (h₂ : ZMod 3)
    (x : JoinSpace m (ZMod 2)) (y : JoinSpace m (ZMod 3)) :
    Φ m hm (joinAct h₁ x, joinAct h₂ y) = s3Act (h₁, h₂) (Φ m hm (x, y)) := by
  dsimp [Φ]
  rw [prodJoin_equivariant, reindexJoin_joinAct, joinMapToS3_equivariant]

end JoinSpacesAndProductMap

section SimplicialSubdivisionAndChains

structure GSimpComplex (p : ℕ) where
  V : Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  IsSimplex : Finset V → Prop
  [decSimplex : DecidablePred IsSimplex]
  nonempty_of_isSimplex : ∀ {σ}, IsSimplex σ → σ.Nonempty
  subset_of_isSimplex : ∀ {σ τ}, IsSimplex σ → τ.Nonempty → τ ⊆ σ → IsSimplex τ
  singleton_isSimplex : ∀ v : V, IsSimplex {v}
  step : V ≃ V
  step_isSimplex : ∀ {σ}, IsSimplex σ → IsSimplex (σ.image step)
  step_pow_p : ∀ v, (step^[p]) v = v
  step_free : ∀ {σ}, IsSimplex σ → ∀ u ∈ σ, step u ∉ σ

instance {p : ℕ} (K : GSimpComplex p) : Fintype K.V := K.finV
instance {p : ℕ} (K : GSimpComplex p) : DecidableEq K.V := K.decV
instance {p : ℕ} (K : GSimpComplex p) : DecidablePred K.IsSimplex := K.decSimplex

lemma GSimpComplex.step_iterate_isSimplex {p : ℕ} (K : GSimpComplex p) (k : ℕ)
    {σ : Finset K.V} (hσ : K.IsSimplex σ) : K.IsSimplex (σ.image (K.step^[k])) := by
  induction k with
  | zero => simpa using hσ
  | succ k ih =>
    rw [Function.iterate_succ']
    have heq : σ.image (K.step ∘ (K.step^[k])) = (σ.image (K.step^[k])).image K.step := by
      rw [Finset.image_image]
    rw [heq]
    exact K.step_isSimplex ih

lemma GSimpComplex.step_iterate_add {p : ℕ} (K : GSimpComplex p) (a b : ℕ) (v : K.V) :
    (K.step^[a + b]) v = (K.step^[a]) ((K.step^[b]) v) :=
  Function.iterate_add_apply K.step a b v

lemma GSimpComplex.step_iterate_mod {p : ℕ} (K : GSimpComplex p) (k : ℕ) (v : K.V) :
    (K.step^[k]) v = (K.step^[k % p]) v := by
  have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
  suffices h : ∀ q u, (K.step^[p * q]) u = u by
    rw [h]
  intro q
  induction q with
  | zero => intro u; simp
  | succ q ih =>
    intro u
    rw [Nat.mul_succ, Function.iterate_add_apply, K.step_pow_p, ih]

lemma GSimpComplex.step_iterate_zmod {p : ℕ} (hp : 0 < p) (K : GSimpComplex p)
    (a b : ZMod p) (v : K.V) :
    (K.step^[a.val]) ((K.step^[b.val]) v) = (K.step^[(a + b).val]) v := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [← Function.iterate_add_apply, K.step_iterate_mod, ZMod.val_add]

lemma GSimpComplex.step_symm_eq {p : ℕ} (hp : 1 ≤ p) (K : GSimpComplex p) (v : K.V) :
    K.step.symm v = (K.step^[p - 1]) v := by
  apply K.step.injective
  rw [K.step.apply_symm_apply, ← Function.iterate_succ_apply' K.step (p - 1) v,
    Nat.succ_eq_add_one, Nat.sub_add_cancel hp, K.step_pow_p]

def baseStep (m p : ℕ) : (Fin m × ZMod p) ≃ (Fin m × ZMod p) :=
  Equiv.prodCongr (Equiv.refl (Fin m)) (Equiv.addRight (1 : ZMod p))

lemma baseStep_iterate (m p k : ℕ) (v : Fin m × ZMod p) :
    ((baseStep m p)^[k]) v = (v.1, v.2 + (k : ZMod p)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext
    · rfl
    · simp [baseStep, Nat.cast_succ, add_assoc]

abbrev baseComplex (m p : ℕ) (hp : 2 ≤ p) [NeZero p] : GSimpComplex p where
  V := Fin m × ZMod p
  IsSimplex σ := σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, a.1 = b.1 → a = b
  nonempty_of_isSimplex h := h.1
  subset_of_isSimplex h hne hsub := ⟨hne, fun a ha b hb => h.2 a (hsub ha) b (hsub hb)⟩
  singleton_isSimplex v := ⟨⟨v, Finset.mem_singleton_self v⟩, fun a ha b hb _ => by
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩
  step := baseStep m p
  step_isSimplex {σ} hσ := by
    refine ⟨hσ.1.image (baseStep m p), fun a ha b hb hfst => ?_⟩
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    have hfst' : a'.1 = b'.1 := hfst
    rw [hσ.2 a' ha' b' hb' hfst']
  step_pow_p v := by
    rw [baseStep_iterate, ZMod.natCast_self, add_zero]
  step_free {σ} hσ u hu hmem := by
    have heq := hσ.2 u hu (baseStep m p u) hmem rfl
    have h1 : (1 : ZMod p) = 0 := by
      have h2 : u.2 = u.2 + 1 := congrArg Prod.snd heq
      linear_combination -h2
    have : Fact (1 < p) := ⟨by omega⟩
    exact one_ne_zero h1

def baryStep {p : ℕ} (hp : 2 ≤ p) (K : GSimpComplex p) :
    { σ : Finset K.V // K.IsSimplex σ } ≃ { σ : Finset K.V // K.IsSimplex σ } where
  toFun σ := ⟨σ.1.image K.step, K.step_isSimplex σ.2⟩
  invFun σ := ⟨σ.1.image K.step.symm, by
    have himg : σ.1.image K.step.symm = σ.1.image (K.step^[p - 1]) := by
      ext x; simp [K.step_symm_eq (by omega : 1 ≤ p)]
    rw [himg]
    exact K.step_iterate_isSimplex (p - 1) σ.2⟩
  left_inv σ := by ext x; simp
  right_inv σ := by ext x; simp

lemma baryStep_iterate {p : ℕ} (hp : 2 ≤ p) (K : GSimpComplex p) (k : ℕ)
    (u : { σ : Finset K.V // K.IsSimplex σ }) :
    (((baryStep hp K)^[k]) u).1 = u.1.image (K.step^[k]) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((((baryStep hp K)^[k]) u).1.image K.step) = _
    rw [ih, Finset.image_image, ← Function.iterate_succ' K.step k]

abbrev barySubdiv {p : ℕ} (hp : 2 ≤ p) (K : GSimpComplex p) : GSimpComplex p where
  V := { σ : Finset K.V // K.IsSimplex σ }
  IsSimplex τ := τ.Nonempty ∧ ∀ a ∈ τ, ∀ b ∈ τ, a.1 ⊆ b.1 ∨ b.1 ⊆ a.1
  nonempty_of_isSimplex h := h.1
  subset_of_isSimplex h hne hsub := ⟨hne, fun a ha b hb => h.2 a (hsub ha) b (hsub hb)⟩
  singleton_isSimplex v := ⟨⟨v, Finset.mem_singleton_self v⟩, fun a ha b hb => by
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact Or.inl Finset.Subset.rfl⟩
  step := baryStep hp K
  step_isSimplex {τ} hτ := by
    refine ⟨hτ.1.image _, fun a ha b hb => ?_⟩
    rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
    rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
    rcases hτ.2 a' ha' b' hb' with hsub | hsub
    · exact Or.inl (Finset.image_subset_image hsub)
    · exact Or.inr (Finset.image_subset_image hsub)
  step_pow_p v := by
    ext1
    rw [baryStep_iterate]
    ext x
    simp [K.step_pow_p]
  step_free {τ} hτ u hu hmem := by
    rcases hτ.2 u hu _ hmem with hsub | hsub
    · have hcard : (u.1.image K.step).card = u.1.card :=
        Finset.card_image_of_injective u.1 K.step.injective
      have heq : u.1 = u.1.image K.step := Finset.eq_of_subset_of_card_le hsub hcard.le
      rcases K.nonempty_of_isSimplex u.2 with ⟨x, hx⟩
      have hx' : K.step x ∈ u.1 := by rw [heq]; exact Finset.mem_image_of_mem _ hx
      exact K.step_free u.2 x hx hx'
    · have hcard : (u.1.image K.step).card = u.1.card :=
        Finset.card_image_of_injective u.1 K.step.injective
      have heq : u.1.image K.step = u.1 := Finset.eq_of_subset_of_card_le hsub hcard.ge
      rcases K.nonempty_of_isSimplex u.2 with ⟨x, hx⟩
      have hx' : K.step x ∈ u.1 := by rw [← heq]; exact Finset.mem_image_of_mem _ hx
      exact K.step_free u.2 x hx hx'

abbrev iterSubdiv {p : ℕ} (hp : 2 ≤ p) : ℕ → GSimpComplex p → GSimpComplex p
  | 0, K => K
  | r + 1, K => barySubdiv hp (iterSubdiv hp r K)

lemma exists_max_of_chain {α : Type*} [DecidableEq α] (τ : Finset (Finset α))
    (hne : τ.Nonempty) (hchain : ∀ a ∈ τ, ∀ b ∈ τ, a ⊆ b ∨ b ⊆ a) :
    ∃ m ∈ τ, ∀ a ∈ τ, a ⊆ m := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image τ Finset.card hne
  refine ⟨m, hm, fun a ha => ?_⟩
  rcases hchain a ha m hm with hsub | hsub
  · exact hsub
  · have heq : a = m := (Finset.eq_of_subset_of_card_le hsub (hmax a ha)).symm
    rw [heq]

def supp (m p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    ∀ r, (iterSubdiv hp r (baseComplex m p hp)).V → Finset (Fin m × ZMod p)
  | 0, v => {v}
  | r + 1, σ => σ.1.biUnion (supp m p hp r)

lemma supp_nonempty (m p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    ∀ r (v : (iterSubdiv hp r (baseComplex m p hp)).V), (supp m p hp r v).Nonempty
  | 0, v => Finset.singleton_nonempty v
  | r + 1, σ => by
    rcases (iterSubdiv hp r (baseComplex m p hp)).nonempty_of_isSimplex σ.2 with ⟨u, hu⟩
    rcases supp_nonempty m p hp r u with ⟨x, hx⟩
    exact ⟨x, Finset.mem_biUnion.mpr ⟨u, hu, hx⟩⟩

lemma iterSubdiv_simplex_bound (m p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    ∀ r (τ : Finset (iterSubdiv hp r (baseComplex m p hp)).V),
      (iterSubdiv hp r (baseComplex m p hp)).IsSimplex τ →
      (baseComplex m p hp).IsSimplex (τ.biUnion (supp m p hp r)) ∧ τ.card ≤ m
  | 0, τ, hτ => by
    have hbi : τ.biUnion (supp m p hp 0) = τ := by
      ext x; simp [supp]
    refine ⟨by rw [hbi]; exact hτ, ?_⟩
    have hinj : Set.InjOn (fun x : Fin m × ZMod p => x.1) (τ : Set (Fin m × ZMod p)) :=
      fun a ha b hb heq => hτ.2 a ha b hb heq
    have hcard := Finset.card_le_card_of_injOn (fun x : Fin m × ZMod p => x.1)
      (fun (x : Fin m × ZMod p) _ => Finset.mem_univ x.1) hinj
    simpa using hcard
  | r + 1, τ, hτ => by
    set K := iterSubdiv hp r (baseComplex m p hp)
    let τ' : Finset (Finset K.V) := τ.image Subtype.val
    have hτ'_ne : τ'.Nonempty := hτ.1.image _
    have hchain : ∀ a ∈ τ', ∀ b ∈ τ', a ⊆ b ∨ b ⊆ a := by
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      exact hτ.2 a' ha' b' hb'
    obtain ⟨m₀, hm₀, hm₀_max⟩ := exists_max_of_chain τ' hτ'_ne hchain
    rcases Finset.mem_image.mp hm₀ with ⟨σ_max, hσ_max_mem, hm₀_eq⟩
    have hsub_all : ∀ a ∈ τ, a.1 ⊆ σ_max.1 := by
      intro a ha
      rw [hm₀_eq]
      exact hm₀_max a.1 (Finset.mem_image_of_mem Subtype.val ha)
    have ih := iterSubdiv_simplex_bound m p hp r σ_max.1 σ_max.2
    have hbi_eq : τ.biUnion (supp m p hp (r + 1)) = σ_max.1.biUnion (supp m p hp r) := by
      ext x
      simp only [Finset.mem_biUnion, supp]
      constructor
      · rintro ⟨a, ha, u, hu, hxu⟩
        exact ⟨u, hsub_all a ha hu, hxu⟩
      · rintro ⟨u, hu, hxu⟩
        exact ⟨σ_max, hσ_max_mem, u, hu, hxu⟩
    refine ⟨by rw [hbi_eq]; exact ih.1, ?_⟩
    have hinj : Set.InjOn (fun a : (iterSubdiv hp (r + 1) (baseComplex m p hp)).V => a.1.card)
        (τ : Set _) := by
      intro a ha b hb hcard
      rcases hτ.2 a ha b hb with hsub | hsub
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.ge)
      · exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
    have hmaps : ∀ a ∈ τ, a.1.card ∈ Finset.Icc 1 σ_max.1.card := fun a ha =>
      Finset.mem_Icc.mpr ⟨(K.nonempty_of_isSimplex a.2).card_pos, Finset.card_le_card (hsub_all a ha)⟩
    have hle := Finset.card_le_card_of_injOn
      (fun (a : (iterSubdiv hp (r + 1) (baseComplex m p hp)).V) => a.1.card)
      (fun a ha => Finset.mem_coe.mpr (hmaps a ha)) hinj
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact hle.trans ih.2

noncomputable def geomRaw (m p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    ∀ r, (iterSubdiv hp r (baseComplex m p hp)).V → (Fin m × ZMod p → ℝ)
  | 0, v, q => if v = q then 1 else 0
  | r + 1, σ, q => ((σ.1.card : ℝ)⁻¹) * ∑ v ∈ σ.1, geomRaw m p hp r v q

lemma geomRaw_nonneg (m p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    ∀ r (v : (iterSubdiv hp r (baseComplex m p hp)).V) q, 0 ≤ geomRaw m p hp r v q
  | 0, v, q => by dsimp [geomRaw]; split_ifs <;> norm_num
  | r + 1, σ, q => by
    dsimp [geomRaw]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun v _ => geomRaw_nonneg m p hp r v q)

lemma geomRaw_sum (m p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    ∀ r (v : (iterSubdiv hp r (baseComplex m p hp)).V), ∑ q, geomRaw m p hp r v q = 1
  | 0, v => by simp [geomRaw]
  | r + 1, σ => by
    dsimp [geomRaw]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum : ∀ v ∈ σ.1, ∑ q, geomRaw m p hp r v q = 1 := fun v _ => geomRaw_sum m p hp r v
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hpos : (σ.1.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr ((iterSubdiv hp r (baseComplex m p hp)).nonempty_of_isSimplex σ.2).card_pos.ne'
    exact inv_mul_cancel₀ hpos

lemma geomRaw_eq_zero_of_not_mem_supp (m p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    ∀ r (v : (iterSubdiv hp r (baseComplex m p hp)).V) q,
      q ∉ supp m p hp r v → geomRaw m p hp r v q = 0
  | 0, v, q, hq => by
    dsimp [supp] at hq
    have hne : v ≠ q := fun h => hq (by simp [h])
    simp [geomRaw, hne]
  | r + 1, σ, q, hq => by
    dsimp [supp] at hq
    rw [Finset.mem_biUnion] at hq
    push Not at hq
    dsimp [geomRaw]
    have hzero : ∀ v ∈ σ.1, geomRaw m p hp r v q = 0 :=
      fun v hv => geomRaw_eq_zero_of_not_mem_supp m p hp r v q (hq v hv)
    rw [Finset.sum_eq_zero hzero, mul_zero]

noncomputable def geom (m p : ℕ) (hp : 2 ≤ p) [NeZero p] (r : ℕ)
    (v : (iterSubdiv hp r (baseComplex m p hp)).V) : JoinSpace m (ZMod p) :=
  ⟨geomRaw m p hp r v,
    geomRaw_nonneg m p hp r v,
    geomRaw_sum m p hp r v,
    fun i g₁ g₂ hne => by
      by_cases h1 : (i, g₁) ∈ supp m p hp r v
      · have h2 : (i, g₂) ∉ supp m p hp r v := by
          intro h2
          have hsimp := (iterSubdiv_simplex_bound m p hp r {v}
            ((iterSubdiv hp r (baseComplex m p hp)).singleton_isSimplex v)).1
          have hmem1 : (i, g₁) ∈ ({v} : Finset _).biUnion (supp m p hp r) := by
            simpa using h1
          have hmem2 : (i, g₂) ∈ ({v} : Finset _).biUnion (supp m p hp r) := by
            simpa using h2
          have heq := hsimp.2 (i, g₁) hmem1 (i, g₂) hmem2 rfl
          exact hne (congrArg Prod.snd heq)
        rw [geomRaw_eq_zero_of_not_mem_supp m p hp r v (i, g₂) h2, mul_zero]
      · rw [geomRaw_eq_zero_of_not_mem_supp m p hp r v (i, g₁) h1, zero_mul]⟩

lemma geomRaw_step (m p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    ∀ r (v : (iterSubdiv hp r (baseComplex m p hp)).V) q,
      geomRaw m p hp r ((iterSubdiv hp r (baseComplex m p hp)).step v) q =
        geomRaw m p hp r v (q.1, q.2 - 1)
  | 0, v, q => by
    have heqv : (baseStep m p) v = q ↔ v = (q.1, q.2 - 1) := by
      change (v.1, v.2 + 1) = q ↔ v = (q.1, q.2 - 1)
      rw [Prod.ext_iff, Prod.ext_iff]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
      · linear_combination h2
      · linear_combination h2
    dsimp [iterSubdiv, baseComplex, geomRaw]
    simp only [heqv]
  | r + 1, σ, q => by
    dsimp [iterSubdiv, barySubdiv, baryStep, geomRaw]
    have hcard : (σ.1.image (iterSubdiv hp r (baseComplex m p hp)).step).card = σ.1.card :=
      Finset.card_image_of_injective σ.1 (iterSubdiv hp r (baseComplex m p hp)).step.injective
    rw [hcard, Finset.sum_image (fun x _ y _ hxy =>
      (iterSubdiv hp r (baseComplex m p hp)).step.injective hxy)]
    congr 1
    exact Finset.sum_congr rfl fun v _ => geomRaw_step m p hp r v q

lemma geom_step (m p : ℕ) (hp : 2 ≤ p) [NeZero p] (r : ℕ)
    (v : (iterSubdiv hp r (baseComplex m p hp)).V) :
    geom m p hp r ((iterSubdiv hp r (baseComplex m p hp)).step v) =
      joinAct (1 : ZMod p) (geom m p hp r v) := by
  apply JoinSpace.ext; intro q
  exact geomRaw_step m p hp r v q

lemma geom_dist_le (m p : ℕ) (hm : 1 ≤ m) (hp : 2 ≤ p) [NeZero p] :
    ∀ r (τ : Finset (iterSubdiv hp r (baseComplex m p hp)).V),
      (iterSubdiv hp r (baseComplex m p hp)).IsSimplex τ →
      ∀ u ∈ τ, ∀ v ∈ τ,
      dist (geom m p hp r u) (geom m p hp r v) ≤ ((m - 1 : ℝ) / m) ^ r
  | 0, τ, hτ, u, hu, v, hv => by
    have hpow : (((m - 1 : ℝ) / m) ^ 0) = 1 := pow_zero _
    rw [hpow]
    change dist (geomRaw m p hp 0 u) (geomRaw m p hp 0 v) ≤ 1
    rw [dist_pi_le_iff (by norm_num)]
    intro q
    rw [Real.dist_eq]
    dsimp [geomRaw]
    split_ifs <;> norm_num
  | r + 1, τ, hτ, u, hu, v, hv => by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hratio_nn : 0 ≤ (m - 1 : ℝ) / m :=
      div_nonneg (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm]) hm_pos.le
    have hpow_nn : 0 ≤ ((m - 1 : ℝ) / m) ^ (r + 1) := pow_nonneg hratio_nn _
    have hsub_le : ∀ a b : (iterSubdiv hp (r + 1) (baseComplex m p hp)).V,
        a.1 ⊆ b.1 →
        ∀ q, |geomRaw m p hp (r + 1) b q - geomRaw m p hp (r + 1) a q| ≤ ((m - 1 : ℝ) / m) ^ (r + 1) := by
      intro a b hab q
      have ha_pos : 0 < a.1.card :=
        ((iterSubdiv hp r (baseComplex m p hp)).nonempty_of_isSimplex a.2).card_pos
      have hb_pos : 0 < b.1.card :=
        ((iterSubdiv hp r (baseComplex m p hp)).nonempty_of_isSimplex b.2).card_pos
      have ha_r : (0 : ℝ) < a.1.card := Nat.cast_pos.mpr ha_pos
      have hb_r : (0 : ℝ) < b.1.card := Nat.cast_pos.mpr hb_pos
      have hb_le_m : b.1.card ≤ m := (iterSubdiv_simplex_bound m p hp r b.1 b.2).2
      have hdiff : geomRaw m p hp (r + 1) b q - geomRaw m p hp (r + 1) a q =
          ((a.1.card : ℝ) * b.1.card)⁻¹ *
            ∑ x ∈ a.1, ∑ y ∈ b.1, (geomRaw m p hp r y q - geomRaw m p hp r x q) := by
        dsimp [geomRaw]
        have hsum1 : ∑ x ∈ a.1, ∑ y ∈ b.1, geomRaw m p hp r y q =
            (a.1.card : ℝ) * ∑ y ∈ b.1, geomRaw m p hp r y q := by
          rw [Finset.sum_const, nsmul_eq_mul]
        have hsum2 : ∑ x ∈ a.1, ∑ _y ∈ b.1, geomRaw m p hp r x q =
            (b.1.card : ℝ) * ∑ x ∈ a.1, geomRaw m p hp r x q := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        simp_rw [Finset.sum_sub_distrib]
        rw [hsum1, hsum2]
        field_simp [ha_r.ne', hb_r.ne']
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ha_r hb_r))]
      have hterm : ∀ x ∈ a.1,
          |∑ y ∈ b.1, (geomRaw m p hp r y q - geomRaw m p hp r x q)| ≤
            ((b.1.card : ℝ) - 1) * ((m - 1 : ℝ) / m) ^ r := by
        intro x hx
        have hxb : x ∈ b.1 := hab hx
        rw [← Finset.sum_erase_add _ _ hxb, sub_self, add_zero]
        have hle1 : |∑ y ∈ b.1.erase x, (geomRaw m p hp r y q - geomRaw m p hp r x q)| ≤
            ∑ y ∈ b.1.erase x, |geomRaw m p hp r y q - geomRaw m p hp r x q| :=
          Finset.abs_sum_le_sum_abs _ _
        have hle2 : ∑ y ∈ b.1.erase x, |geomRaw m p hp r y q - geomRaw m p hp r x q| ≤
            ∑ _y ∈ b.1.erase x, ((m - 1 : ℝ) / m) ^ r := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hyb : y ∈ b.1 := Finset.mem_of_mem_erase hy
          have hd := geom_dist_le m p hm hp r b.1 b.2 y hyb x hxb
          change dist (geomRaw m p hp r y) (geomRaw m p hp r x) ≤ _ at hd
          rw [dist_pi_le_iff (pow_nonneg hratio_nn r)] at hd
          simpa [Real.dist_eq] using hd q
        have hcard_erase : ((b.1.erase x).card : ℝ) = (b.1.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hxb, Nat.cast_sub hb_pos]
          simp
        rw [Finset.sum_const, nsmul_eq_mul, hcard_erase] at hle2
        exact hle1.trans hle2
      have hsum_abs : |∑ x ∈ a.1, ∑ y ∈ b.1, (geomRaw m p hp r y q - geomRaw m p hp r x q)| ≤
          (a.1.card : ℝ) * (((b.1.card : ℝ) - 1) * ((m - 1 : ℝ) / m) ^ r) := by
        calc |∑ x ∈ a.1, ∑ y ∈ b.1, (geomRaw m p hp r y q - geomRaw m p hp r x q)|
            ≤ ∑ x ∈ a.1, |∑ y ∈ b.1, (geomRaw m p hp r y q - geomRaw m p hp r x q)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x ∈ a.1, ((b.1.card : ℝ) - 1) * ((m - 1 : ℝ) / m) ^ r :=
              Finset.sum_le_sum hterm
          _ = (a.1.card : ℝ) * (((b.1.card : ℝ) - 1) * ((m - 1 : ℝ) / m) ^ r) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hbound1 : ((a.1.card : ℝ) * b.1.card)⁻¹ *
          |∑ x ∈ a.1, ∑ y ∈ b.1, (geomRaw m p hp r y q - geomRaw m p hp r x q)| ≤
          (((b.1.card : ℝ) - 1) / b.1.card) * ((m - 1 : ℝ) / m) ^ r := by
        have hmul := mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr (mul_pos ha_r hb_r).le)
        refine hmul.trans_eq ?_
        field_simp [ha_r.ne', hb_r.ne']
      have hratio_le : ((b.1.card : ℝ) - 1) / b.1.card ≤ (m - 1 : ℝ) / m := by
        have hb_le_r : (b.1.card : ℝ) ≤ m := by exact_mod_cast hb_le_m
        rw [div_le_div_iff₀ hb_r hm_pos]
        nlinarith
      have hmul2 := mul_le_mul_of_nonneg_right hratio_le (pow_nonneg hratio_nn r)
      exact hbound1.trans (hmul2.trans_eq (by rw [pow_succ']))
    change dist (geomRaw m p hp (r + 1) u) (geomRaw m p hp (r + 1) v) ≤ _
    rw [dist_pi_le_iff hpow_nn]
    intro q
    rw [Real.dist_eq]
    rcases hτ.2 u hu v hv with huv | hvu
    · rw [abs_sub_comm]
      exact hsub_le u v huv q
    · exact hsub_le v u hvu q

def borsukGraph {p : ℕ} (K : GSimpComplex p) : SimpleGraph K.V :=
  SimpleGraph.fromRel fun u v => ∃ σ, K.IsSimplex σ ∧ u ∈ σ ∧ K.step v ∈ σ

lemma borsukGraph_adj_iff {p : ℕ} (K : GSimpComplex p) (u v : K.V) :
    (borsukGraph K).Adj u v ↔
      (∃ σ, K.IsSimplex σ ∧ u ∈ σ ∧ K.step v ∈ σ) ∨
      (∃ σ, K.IsSimplex σ ∧ v ∈ σ ∧ K.step u ∈ σ) := by
  rw [borsukGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro (⟨σ, hσ, hu, hv⟩ | ⟨σ, hσ, hv, hu⟩)
    · refine ⟨?_, Or.inl ⟨σ, hσ, hu, hv⟩⟩
      intro heq; subst heq; exact K.step_free hσ u hu hv
    · refine ⟨?_, Or.inr ⟨σ, hσ, hv, hu⟩⟩
      intro heq; subst heq; exact K.step_free hσ u hv hu

lemma borsukGraph_adj_step {p : ℕ} (K : GSimpComplex p) (u : K.V) :
    (borsukGraph K).Adj u (K.step u) := by
  rw [borsukGraph_adj_iff]
  exact Or.inr ⟨{K.step u}, K.singleton_isSimplex _, Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩

lemma coloring_gives_equivariant_simplicial_map {p : ℕ} (hp : p = 2 ∨ p = 3)
    (K : GSimpComplex p) {c : ℕ} (col : (borsukGraph K).Coloring (Fin c)) :
    ∃ f : K.V → Fin c × ZMod p,
      (∀ v, f (K.step v) = ((f v).1, (f v).2 + 1)) ∧
      (∀ {σ}, K.IsSimplex σ → ∀ u ∈ σ, ∀ v ∈ σ, (f u).1 = (f v).1 → f u = f v) := by
  have hp0 : 0 < p := by rcases hp with rfl | rfl <;> omega
  have : NeZero p := ⟨hp0.ne'⟩
  have horbit_inj : ∀ v (a b : ZMod p),
      col ((K.step^[a.val]) v) = col ((K.step^[b.val]) v) → a = b := by
    intro v a b heq
    rcases hp with rfl | rfl
    · fin_cases a <;> fin_cases b
      · rfl
      · exact absurd heq (col.valid (borsukGraph_adj_step K v))
      · exact absurd heq.symm (col.valid (borsukGraph_adj_step K v))
      · rfl
    · fin_cases a <;> fin_cases b
      · rfl
      · exact absurd heq (col.valid (borsukGraph_adj_step K v))
      · have h3 : (K.step^[3]) v = v := K.step_pow_p v
        have hadj : (borsukGraph K).Adj ((K.step^[2]) v) v := by
          have h := borsukGraph_adj_step K ((K.step^[2]) v)
          rwa [← Function.iterate_succ_apply' K.step 2 v, h3] at h
        exact absurd heq.symm (col.valid hadj)
      · exact absurd heq.symm (col.valid (borsukGraph_adj_step K v))
      · rfl
      · exact absurd heq (col.valid (borsukGraph_adj_step K (K.step v)))
      · have h3 : (K.step^[3]) v = v := K.step_pow_p v
        have hadj : (borsukGraph K).Adj ((K.step^[2]) v) v := by
          have h := borsukGraph_adj_step K ((K.step^[2]) v)
          rwa [← Function.iterate_succ_apply' K.step 2 v, h3] at h
        exact absurd heq (col.valid hadj)
      · exact absurd heq.symm (col.valid (borsukGraph_adj_step K (K.step v)))
      · rfl
  let orbitColors (v : K.V) : Finset (Fin c) :=
    Finset.univ.image fun j : ZMod p => col ((K.step^[j.val]) v)
  have horbit_ne : ∀ v, (orbitColors v).Nonempty := by
    intro v
    exact ⟨col ((K.step^[(0 : ZMod p).val]) v), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  let minCol (v : K.V) : Fin c := (orbitColors v).min' (horbit_ne v)
  have hex_j : ∀ v, ∃ j : ZMod p, col ((K.step^[j.val]) v) = minCol v := by
    intro v
    have hmem := Finset.min'_mem (orbitColors v) (horbit_ne v)
    simpa [orbitColors] using hmem
  let jMin (v : K.V) : ZMod p := Classical.choose (hex_j v)
  have hjMin_spec (v : K.V) : col ((K.step^[(jMin v).val]) v) = minCol v :=
    Classical.choose_spec (hex_j v)
  have horbit_eq : ∀ v, orbitColors (K.step v) = orbitColors v := by
    intro v
    ext k
    simp only [orbitColors, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j + 1, ?_⟩
      rw [← K.step_iterate_zmod hp0 j 1 v]
      have h1 : (1 : ZMod p).val = 1 := by
        rcases hp with rfl | rfl <;> rfl
      rw [h1, Function.iterate_one]
    · rintro ⟨j, rfl⟩
      refine ⟨j - 1, ?_⟩
      have h1 : (1 : ZMod p).val = 1 := by
        rcases hp with rfl | rfl <;> rfl
      have hstep : K.step v = (K.step^[(1 : ZMod p).val]) v := by
        rw [h1, Function.iterate_one]
      rw [hstep, K.step_iterate_zmod hp0 (j - 1) 1 v, sub_add_cancel]
  have hminCol_step : ∀ v, minCol (K.step v) = minCol v := by
    intro v
    dsimp [minCol]
    congr 1
    exact horbit_eq v
  let f : K.V → Fin c × ZMod p := fun v => (minCol v, -(jMin v))
  refine ⟨f, ?_, ?_⟩
  · intro v
    ext1
    · exact hminCol_step v
    · dsimp [f]
      have h1 : col ((K.step^[(jMin (K.step v) + 1).val]) v) = minCol v := by
        rw [← K.step_iterate_zmod hp0 (jMin (K.step v)) 1 v]
        have hval1 : (1 : ZMod p).val = 1 := by rcases hp with rfl | rfl <;> rfl
        rw [hval1, Function.iterate_one, hjMin_spec (K.step v), hminCol_step v]
      have hj_eq : jMin (K.step v) + 1 = jMin v :=
        horbit_inj v _ _ (h1.trans (hjMin_spec v).symm)
      linear_combination -hj_eq
  · intro σ hσ u hu v hv hcol_eq
    by_contra hne
    have hgu_gv : (f u).2 ≠ (f v).2 := fun h2 => hne (Prod.ext hcol_eq h2)
    have h1 : (1 : ZMod p).val = 1 := by rcases hp with rfl | rfl <;> rfl
    have hcol_uv : col ((K.step^[(jMin u).val]) u) = col ((K.step^[(jMin v).val]) v) := by
      rw [hjMin_spec u, hjMin_spec v]
      exact hcol_eq
    have hdiff : jMin u - jMin v = 1 ∨ jMin v - jMin u = 1 := by
      have hne' : jMin u ≠ jMin v := by
        intro heq; apply hgu_gv; dsimp [f]; rw [heq]
      rcases hp with rfl | rfl
      · have hz2 : ∀ a b : ZMod 2, a ≠ b → a - b = 1 ∨ b - a = 1 := by decide
        exact hz2 _ _ hne'
      · have hz3 : ∀ a b : ZMod 3, a ≠ b → a - b = 1 ∨ b - a = 1 := by decide
        exact hz3 _ _ hne'
    rcases hdiff with hdiff | hdiff
    · have hadj : (borsukGraph K).Adj ((K.step^[(jMin u).val]) u) ((K.step^[(jMin v).val]) v) := by
        rw [borsukGraph_adj_iff]
        refine Or.inl ⟨σ.image (K.step^[(jMin u).val]), K.step_iterate_isSimplex _ hσ,
          Finset.mem_image_of_mem _ hu, ?_⟩
        rw [← Function.iterate_succ_apply' K.step (jMin v).val v,
          show (jMin v).val.succ = 1 + (jMin v).val by omega,
          K.step_iterate_mod]
        have heq_val : (1 + (jMin v).val) % p = (jMin u).val := by
          rw [← ZMod.val_natCast p (1 + (jMin v).val)]
          push_cast
          rw [ZMod.natCast_zmod_val, show (1 : ZMod p) + jMin v = jMin u by linear_combination -hdiff]
        rw [heq_val]
        exact Finset.mem_image_of_mem _ hv
      exact col.valid hadj hcol_uv
    · have hadj : (borsukGraph K).Adj ((K.step^[(jMin u).val]) u) ((K.step^[(jMin v).val]) v) := by
        rw [borsukGraph_adj_iff]
        refine Or.inr ⟨σ.image (K.step^[(jMin v).val]), K.step_iterate_isSimplex _ hσ,
          Finset.mem_image_of_mem _ hv, ?_⟩
        rw [← Function.iterate_succ_apply' K.step (jMin u).val u,
          show (jMin u).val.succ = 1 + (jMin u).val by omega,
          K.step_iterate_mod]
        have heq_val : (1 + (jMin u).val) % p = (jMin v).val := by
          rw [← ZMod.val_natCast p (1 + (jMin u).val)]
          push_cast
          rw [ZMod.natCast_zmod_val, show (1 : ZMod p) + jMin u = jMin v by linear_combination -hdiff]
        rw [heq_val]
        exact Finset.mem_image_of_mem _ hu
      exact col.valid hadj hcol_uv

/-! ### Simplicial Chains over ZMod p -/

abbrev SimpChain {p : ℕ} (K : GSimpComplex p) (k : ℕ) : Type :=
  (Fin (k + 1) → K.V) → ZMod p

def simpBasis {p : ℕ} {K : GSimpComplex p} {k : ℕ} (u : Fin (k + 1) → K.V) : SimpChain K k :=
  fun w => if w = u then 1 else 0

lemma simpBasis_self {p : ℕ} {K : GSimpComplex p} {k : ℕ} (u : Fin (k + 1) → K.V) :
    simpBasis (K := K) u u = 1 := by
  simp [simpBasis]

lemma simpBasis_ne {p : ℕ} {K : GSimpComplex p} {k : ℕ} {u w : Fin (k + 1) → K.V}
    (h : w ≠ u) : simpBasis (K := K) u w = 0 := by
  simp [simpBasis, h]

def linExt {p : ℕ} {K : GSimpComplex p} {k : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M]
    (F : (Fin (k + 1) → K.V) → M) (c : SimpChain K k) : M :=
  ∑ u : Fin (k + 1) → K.V, c u • F u

lemma linExt_basis {p : ℕ} {K : GSimpComplex p} {k : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M]
    (F : (Fin (k + 1) → K.V) → M) (u : Fin (k + 1) → K.V) :
    linExt F (simpBasis u) = F u := by
  dsimp [linExt, simpBasis]
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp

lemma linExt_zero {p : ℕ} {K : GSimpComplex p} {k : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] (F : (Fin (k + 1) → K.V) → M) :
    linExt F (0 : SimpChain K k) = 0 := by
  simp [linExt]

lemma linExt_add {p : ℕ} {K : GSimpComplex p} {k : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] (F : (Fin (k + 1) → K.V) → M)
    (c₁ c₂ : SimpChain K k) :
    linExt F (c₁ + c₂) = linExt F c₁ + linExt F c₂ := by
  simp [linExt, add_smul, Finset.sum_add_distrib]

lemma linExt_sub {p : ℕ} {K : GSimpComplex p} {k : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] (F : (Fin (k + 1) → K.V) → M)
    (c₁ c₂ : SimpChain K k) :
    linExt F (c₁ - c₂) = linExt F c₁ - linExt F c₂ := by
  simp [linExt, sub_smul, Finset.sum_sub_distrib]

lemma linExt_neg {p : ℕ} {K : GSimpComplex p} {k : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] (F : (Fin (k + 1) → K.V) → M)
    (c : SimpChain K k) :
    linExt F (-c) = -linExt F c := by
  simp [linExt, Finset.sum_neg_distrib]

lemma linExt_smul {p : ℕ} {K : GSimpComplex p} {k : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] (F : (Fin (k + 1) → K.V) → M)
    (a : ZMod p) (c : SimpChain K k) :
    linExt F (a • c) = a • linExt F c := by
  simp [linExt, mul_smul, Finset.smul_sum]

lemma linExt_sum {p : ℕ} {K : GSimpComplex p} {k : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] (F : (Fin (k + 1) → K.V) → M)
    {ι : Type*} (s : Finset ι) (g : ι → SimpChain K k) :
    linExt F (∑ i ∈ s, g i) = ∑ i ∈ s, linExt F (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linExt_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, linExt_add, ih, Finset.sum_insert ha]

lemma linExt_comp {p : ℕ} {K L : GSimpComplex p} {k k' : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M]
    (G : (Fin (k' + 1) → L.V) → M) (F : (Fin (k + 1) → K.V) → SimpChain L k')
    (c : SimpChain K k) :
    linExt G (linExt F c) = linExt (fun u => linExt G (F u)) c := by
  dsimp [linExt]
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.smul_sum]

lemma linExt_simpBasis {p : ℕ} {K : GSimpComplex p} {k : ℕ} (c : SimpChain K k) :
    linExt (simpBasis (K := K) (k := k)) c = c := by
  ext w
  simp [linExt, simpBasis]

lemma linExt_congr_support {p : ℕ} {K : GSimpComplex p} {k : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M]
    (F G : (Fin (k + 1) → K.V) → M) (c : SimpChain K k)
    (h : ∀ u, c u ≠ 0 → F u = G u) :
    linExt F c = linExt G c := by
  dsimp [linExt]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hcu : c u = 0
  · simp [hcu]
  · rw [h u hcu]

def ValidTuple {p : ℕ} (K : GSimpComplex p) (k : ℕ) (u : Fin (k + 1) → K.V) : Prop :=
  K.IsSimplex (Finset.univ.image u)

def ValidChain {p : ℕ} (K : GSimpComplex p) (k : ℕ) (c : SimpChain K k) : Prop :=
  ∀ u, c u ≠ 0 → ValidTuple K k u

lemma validChain_basis {p : ℕ} {K : GSimpComplex p} {k : ℕ} {u : Fin (k + 1) → K.V}
    (hu : ValidTuple K k u) : ValidChain K k (simpBasis u) := by
  intro w hw
  by_cases hwu : w = u
  · subst hwu; exact hu
  · exact absurd (simpBasis_ne hwu) hw

lemma validChain_zero {p : ℕ} (K : GSimpComplex p) (k : ℕ) :
    ValidChain K k (0 : SimpChain K k) := fun _ h => absurd rfl h

lemma validChain_add {p : ℕ} {K : GSimpComplex p} {k : ℕ} {c₁ c₂ : SimpChain K k}
    (h₁ : ValidChain K k c₁) (h₂ : ValidChain K k c₂) : ValidChain K k (c₁ + c₂) := by
  intro u hu
  by_cases hc1 : c₁ u = 0
  · apply h₂ u
    intro hc2
    apply hu
    simp [hc1, hc2]
  · exact h₁ u hc1

lemma validChain_sub {p : ℕ} {K : GSimpComplex p} {k : ℕ} {c₁ c₂ : SimpChain K k}
    (h₁ : ValidChain K k c₁) (h₂ : ValidChain K k c₂) : ValidChain K k (c₁ - c₂) := by
  intro u hu
  by_cases hc1 : c₁ u = 0
  · apply h₂ u
    intro hc2
    apply hu
    simp [hc1, hc2]
  · exact h₁ u hc1

lemma validChain_smul {p : ℕ} {K : GSimpComplex p} {k : ℕ} (a : ZMod p)
    {c : SimpChain K k} (hc : ValidChain K k c) : ValidChain K k (a • c) := by
  intro u hu
  apply hc u
  intro h0
  apply hu
  simp [h0]

lemma validChain_sum {p : ℕ} {K : GSimpComplex p} {k : ℕ} {ι : Type*}
    (s : Finset ι) (g : ι → SimpChain K k) (hg : ∀ i ∈ s, ValidChain K k (g i)) :
    ValidChain K k (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using validChain_zero K k
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact validChain_add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma validChain_linExt {p : ℕ} {K L : GSimpComplex p} {k k' : ℕ}
    (F : (Fin (k + 1) → K.V) → SimpChain L k') {c : SimpChain K k}
    (hc : ValidChain K k c) (hF : ∀ u, ValidTuple K k u → ValidChain L k' (F u)) :
    ValidChain L k' (linExt F c) := by
  refine validChain_sum Finset.univ _ fun u _ => ?_
  by_cases hcu : c u = 0
  · rw [hcu, zero_smul]; exact validChain_zero L k'
  · exact validChain_smul (c u) (hF u (hc u hcu))

def pushChain {p : ℕ} {K L : GSimpComplex p} (f : K.V → L.V) (k : ℕ) :
    SimpChain K k → SimpChain L k :=
  linExt (fun u => simpBasis (f ∘ u))

lemma pushChain_basis {p : ℕ} {K L : GSimpComplex p} (f : K.V → L.V) (k : ℕ)
    (u : Fin (k + 1) → K.V) :
    pushChain (K := K) (L := L) f k (simpBasis u) = simpBasis (f ∘ u) :=
  linExt_basis _ u

lemma pushChain_zero {p : ℕ} {K L : GSimpComplex p} (f : K.V → L.V) (k : ℕ) :
    pushChain (K := K) (L := L) f k 0 = 0 := linExt_zero _

lemma pushChain_add {p : ℕ} {K L : GSimpComplex p} (f : K.V → L.V) (k : ℕ)
    (c₁ c₂ : SimpChain K k) :
    pushChain (K := K) (L := L) f k (c₁ + c₂) =
      pushChain (K := K) (L := L) f k c₁ + pushChain (K := K) (L := L) f k c₂ :=
  linExt_add _ c₁ c₂

lemma pushChain_sub {p : ℕ} {K L : GSimpComplex p} (f : K.V → L.V) (k : ℕ)
    (c₁ c₂ : SimpChain K k) :
    pushChain (K := K) (L := L) f k (c₁ - c₂) =
      pushChain (K := K) (L := L) f k c₁ - pushChain (K := K) (L := L) f k c₂ :=
  linExt_sub _ c₁ c₂

lemma pushChain_smul {p : ℕ} {K L : GSimpComplex p} (f : K.V → L.V) (k : ℕ)
    (a : ZMod p) (c : SimpChain K k) :
    pushChain (K := K) (L := L) f k (a • c) = a • pushChain (K := K) (L := L) f k c :=
  linExt_smul _ a c

lemma pushChain_sum {p : ℕ} {K L : GSimpComplex p} (f : K.V → L.V) (k : ℕ)
    {ι : Type*} (s : Finset ι) (g : ι → SimpChain K k) :
    pushChain (K := K) (L := L) f k (∑ i ∈ s, g i) =
      ∑ i ∈ s, pushChain (K := K) (L := L) f k (g i) :=
  linExt_sum _ s g

lemma pushChain_id {p : ℕ} (K : GSimpComplex p) (k : ℕ) (c : SimpChain K k) :
    pushChain (K := K) (L := K) id k c = c := by
  change linExt (simpBasis (K := K) (k := k)) c = c
  exact linExt_simpBasis c

lemma pushChain_comp {p : ℕ} {K L M : GSimpComplex p}
    (g : L.V → M.V) (f : K.V → L.V) (k : ℕ) (c : SimpChain K k) :
    pushChain (K := L) (L := M) g k (pushChain (K := K) (L := L) f k c) =
      pushChain (K := K) (L := M) (g ∘ f) k c := by
  dsimp [pushChain]
  rw [linExt_comp]
  refine congrArg (fun F => linExt F c) ?_
  ext u
  rw [linExt_basis]
  rfl

lemma pushChain_valid {p : ℕ} {K L : GSimpComplex p} (f : K.V → L.V)
    (hf : ∀ {σ}, K.IsSimplex σ → L.IsSimplex (σ.image f)) (k : ℕ)
    {c : SimpChain K k} (hc : ValidChain K k c) :
    ValidChain L k (pushChain (K := K) (L := L) f k c) := by
  refine validChain_linExt _ hc fun u hu => validChain_basis ?_
  dsimp [ValidTuple] at hu ⊢
  rw [show Finset.univ.image (f ∘ u) = (Finset.univ.image u).image f by
    rw [Finset.image_image]]
  exact hf hu

def chainAug {p : ℕ} (K : GSimpComplex p) (c : SimpChain K 0) : ZMod p :=
  ∑ u : Fin 1 → K.V, c u

lemma chainAug_eq_linExt {p : ℕ} (K : GSimpComplex p) (c : SimpChain K 0) :
    chainAug K c = linExt (fun _ => (1 : ZMod p)) c := by
  simp [chainAug, linExt]

lemma chainAug_basis {p : ℕ} (K : GSimpComplex p) (u : Fin 1 → K.V) :
    chainAug K (simpBasis u) = 1 := by
  rw [chainAug_eq_linExt, linExt_basis]

lemma chainAug_zero {p : ℕ} (K : GSimpComplex p) :
    chainAug K (0 : SimpChain K 0) = 0 := by
  simp [chainAug]

lemma chainAug_add {p : ℕ} (K : GSimpComplex p) (c₁ c₂ : SimpChain K 0) :
    chainAug K (c₁ + c₂) = chainAug K c₁ + chainAug K c₂ := by
  simp [chainAug, Finset.sum_add_distrib]

lemma chainAug_sub {p : ℕ} (K : GSimpComplex p) (c₁ c₂ : SimpChain K 0) :
    chainAug K (c₁ - c₂) = chainAug K c₁ - chainAug K c₂ := by
  simp [chainAug, Finset.sum_sub_distrib]

lemma chainAug_smul {p : ℕ} (K : GSimpComplex p) (a : ZMod p) (c : SimpChain K 0) :
    chainAug K (a • c) = a * chainAug K c := by
  rw [chainAug_eq_linExt, linExt_smul, ← chainAug_eq_linExt, smul_eq_mul]

lemma chainAug_pushChain {p : ℕ} {K L : GSimpComplex p} (f : K.V → L.V) (c : SimpChain K 0) :
    chainAug L (pushChain (K := K) (L := L) f 0 c) = chainAug K c := by
  rw [chainAug_eq_linExt, pushChain, linExt_comp, chainAug_eq_linExt]
  refine congrArg (fun F => linExt F c) ?_
  ext u
  exact linExt_basis _ (f ∘ u)

def bdryBasis {p : ℕ} {K : GSimpComplex p} {k : ℕ} (u : Fin (k + 2) → K.V) : SimpChain K k :=
  ∑ i : Fin (k + 2), ((-1 : ZMod p) ^ (i : ℕ)) • simpBasis (u ∘ i.succAbove)

def chainBdry {p : ℕ} (K : GSimpComplex p) (k : ℕ) : SimpChain K (k + 1) → SimpChain K k :=
  linExt bdryBasis

lemma chainBdry_basis {p : ℕ} (K : GSimpComplex p) (k : ℕ) (u : Fin (k + 2) → K.V) :
    chainBdry K k (simpBasis u) = bdryBasis u :=
  linExt_basis _ u

lemma chainBdry_zero {p : ℕ} (K : GSimpComplex p) (k : ℕ) :
    chainBdry K k 0 = 0 := linExt_zero _

lemma chainBdry_add {p : ℕ} (K : GSimpComplex p) (k : ℕ) (c₁ c₂ : SimpChain K (k + 1)) :
    chainBdry K k (c₁ + c₂) = chainBdry K k c₁ + chainBdry K k c₂ := linExt_add _ c₁ c₂

lemma chainBdry_sub {p : ℕ} (K : GSimpComplex p) (k : ℕ) (c₁ c₂ : SimpChain K (k + 1)) :
    chainBdry K k (c₁ - c₂) = chainBdry K k c₁ - chainBdry K k c₂ := linExt_sub _ c₁ c₂

lemma chainBdry_smul {p : ℕ} (K : GSimpComplex p) (k : ℕ) (a : ZMod p)
    (c : SimpChain K (k + 1)) :
    chainBdry K k (a • c) = a • chainBdry K k c := linExt_smul _ a c

lemma chainBdry_sum {p : ℕ} (K : GSimpComplex p) (k : ℕ) {ι : Type*}
    (s : Finset ι) (g : ι → SimpChain K (k + 1)) :
    chainBdry K k (∑ i ∈ s, g i) = ∑ i ∈ s, chainBdry K k (g i) := linExt_sum _ s g

lemma chainAug_bdry {p : ℕ} (K : GSimpComplex p) (c : SimpChain K 1) :
    chainAug K (chainBdry K 0 c) = 0 := by
  rw [chainAug_eq_linExt, chainBdry, linExt_comp]
  have hzero : ∀ u : Fin 2 → K.V, linExt (fun _ => (1 : ZMod p)) (bdryBasis u) = 0 := by
    intro u
    dsimp [bdryBasis]
    rw [linExt_sum, Fin.sum_univ_two]
    simp only [linExt_smul, linExt_basis, Fin.val_zero, Fin.val_one, pow_zero, pow_one, smul_eq_mul]
    ring
  calc linExt (fun u => linExt (fun _ => (1 : ZMod p)) (bdryBasis u)) c
      = linExt (fun _ => (0 : ZMod p)) c := by
          congr 1; funext u; exact hzero u
    _ = 0 := by simp [linExt]

lemma chainBdry_pushChain {p : ℕ} {K L : GSimpComplex p} (f : K.V → L.V) (k : ℕ)
    (c : SimpChain K (k + 1)) :
    chainBdry L k (pushChain (K := K) (L := L) f (k + 1) c) =
      pushChain (K := K) (L := L) f k (chainBdry K k c) := by
  dsimp [chainBdry, pushChain]
  rw [linExt_comp, linExt_comp]
  refine congrArg (fun F => linExt F c) ?_
  funext u
  rw [linExt_basis]
  dsimp [bdryBasis]
  rw [linExt_sum (M := SimpChain L k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [linExt_smul, linExt_basis]
  rfl

lemma validTuple_comp_succAbove {p : ℕ} {K : GSimpComplex p} {k : ℕ}
    {u : Fin (k + 2) → K.V} (hu : ValidTuple K (k + 1) u) (i : Fin (k + 2)) :
    ValidTuple K k (u ∘ i.succAbove) := by
  dsimp [ValidTuple] at hu ⊢
  refine K.subset_of_isSimplex hu ?_ ?_
  · exact ⟨u (i.succAbove 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma bdryBasis_valid {p : ℕ} {K : GSimpComplex p} {k : ℕ} {u : Fin (k + 2) → K.V}
    (hu : ValidTuple K (k + 1) u) : ValidChain K k (bdryBasis u) := by
  refine validChain_sum Finset.univ _ fun i _ => ?_
  exact validChain_smul _ (validChain_basis (validTuple_comp_succAbove hu i))

lemma chainBdry_valid {p : ℕ} {K : GSimpComplex p} {k : ℕ} {c : SimpChain K (k + 1)}
    (hc : ValidChain K (k + 1) c) : ValidChain K k (chainBdry K k c) :=
  validChain_linExt _ hc fun _ hu => bdryBasis_valid hu

private lemma succAbove_comm_of_le {k : ℕ} (a : Fin (k + 3)) (b : Fin (k + 2))
    (hab : a.val ≤ b.val) :
    a.succAbove ∘ b.succAbove =
      b.succ.succAbove ∘ (⟨a.val, by omega⟩ : Fin (k + 2)).succAbove := by
  ext x
  simp only [Function.comp_apply, Fin.succAbove]
  split_ifs <;> simp_all [Fin.lt_def] <;> omega

lemma chainBdry_bdry {p : ℕ} (K : GSimpComplex p) (k : ℕ) (c : SimpChain K (k + 2)) :
    chainBdry K k (chainBdry K (k + 1) c) = 0 := by
  dsimp [chainBdry]
  rw [linExt_comp]
  have hzero : ∀ u : Fin (k + 3) → K.V, linExt bdryBasis (bdryBasis u) = 0 := by
    intro u
    dsimp [bdryBasis]
    rw [linExt_sum]
    simp_rw [linExt_smul, linExt_basis, bdryBasis, Finset.smul_sum, smul_smul]
    rw [← Fintype.sum_prod_type']
    let s : Finset (Fin (k + 3) × Fin (k + 2)) := Finset.univ
    let f : Fin (k + 3) × Fin (k + 2) → SimpChain K k := fun q =>
      (((-1 : ZMod p) ^ (q.1 : ℕ)) * ((-1 : ZMod p) ^ (q.2 : ℕ))) •
        simpBasis (u ∘ q.1.succAbove ∘ q.2.succAbove)
    change (∑ q ∈ s, f q) = 0
    rw [← Finset.sum_filter_add_sum_filter_not s (fun q => q.1.val ≤ q.2.val)]
    have hmatch :
        ∑ q ∈ s.filter (fun q => q.1.val ≤ q.2.val), f q =
          - ∑ q ∈ s.filter (fun q => ¬ q.1.val ≤ q.2.val), f q := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij'
        (fun q => (q.2.succ, ⟨min q.1.val (k + 1), by omega⟩))
        (fun q => (⟨q.2.val, by have := q.2.isLt; omega⟩, ⟨q.1.val - 1, by
          have h1 := q.1.isLt
          omega⟩))
        ?_ ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp
        omega
      · intro q hq
        rw [Finset.mem_filter] at hq
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp
        omega
      · intro q hq
        rw [Finset.mem_filter] at hq
        have h1 : q.1.val ≤ k + 1 := Nat.le_trans hq.2 (Nat.lt_succ_iff.mp q.2.isLt)
        ext <;> simp [min_eq_left h1]
      · intro q hq
        rw [Finset.mem_filter] at hq
        have hlt : q.2.val < q.1.val := Nat.lt_of_not_le hq.2
        have hle : q.1.val - 1 ≤ k + 1 := by have := q.1.isLt; omega
        ext <;> simp [min_eq_left (Nat.le_trans (Nat.le_pred_of_lt hlt) hle)]
        omega
      · intro q hq
        rw [Finset.mem_filter] at hq
        dsimp [f]
        have h1 : q.1.val ≤ k + 1 := Nat.le_trans hq.2 (Nat.lt_succ_iff.mp q.2.isLt)
        have hcomp := succAbove_comm_of_le q.1 q.2 hq.2
        have hucomp : u ∘ q.1.succAbove ∘ q.2.succAbove =
            u ∘ q.2.succ.succAbove ∘ (⟨min q.1.val (k + 1), by omega⟩ : Fin (k + 2)).succAbove := by
          have heq : (⟨min q.1.val (k + 1), by omega⟩ : Fin (k + 2)) =
              ⟨q.1.val, by have := q.2.isLt; omega⟩ := by
            ext; exact min_eq_left h1
          rw [heq, hcomp]
        rw [hucomp, ← neg_smul]
        congr 1
        simp only [pow_succ, min_eq_left h1]
        ring
    rw [hmatch, neg_add_cancel]
  calc linExt (fun u => linExt bdryBasis (bdryBasis u)) c
      = linExt (fun _ => (0 : SimpChain K k)) c := by
          congr 1; funext u; exact hzero u
    _ = 0 := by simp [linExt]

def chainCone {p : ℕ} {K : GSimpComplex p} (v : K.V) (k : ℕ) :
    SimpChain K k → SimpChain K (k + 1) :=
  linExt (fun u => simpBasis (Fin.cons v u))

lemma chainCone_basis {p : ℕ} {K : GSimpComplex p} (v : K.V) (k : ℕ) (u : Fin (k + 1) → K.V) :
    chainCone (K := K) v k (simpBasis u) = simpBasis (Fin.cons v u) :=
  linExt_basis _ u

lemma chainCone_zero {p : ℕ} {K : GSimpComplex p} (v : K.V) (k : ℕ) :
    chainCone (K := K) v k 0 = 0 := linExt_zero _

lemma chainCone_add {p : ℕ} {K : GSimpComplex p} (v : K.V) (k : ℕ) (c₁ c₂ : SimpChain K k) :
    chainCone (K := K) v k (c₁ + c₂) = chainCone v k c₁ + chainCone v k c₂ := linExt_add _ c₁ c₂

lemma chainCone_sub {p : ℕ} {K : GSimpComplex p} (v : K.V) (k : ℕ) (c₁ c₂ : SimpChain K k) :
    chainCone (K := K) v k (c₁ - c₂) = chainCone v k c₁ - chainCone v k c₂ := linExt_sub _ c₁ c₂

lemma chainCone_smul {p : ℕ} {K : GSimpComplex p} (v : K.V) (k : ℕ)
    (a : ZMod p) (c : SimpChain K k) :
    chainCone (K := K) v k (a • c) = a • chainCone v k c := linExt_smul _ a c

lemma chainCone_sum {p : ℕ} {K : GSimpComplex p} (v : K.V) (k : ℕ)
    {ι : Type*} (s : Finset ι) (g : ι → SimpChain K k) :
    chainCone (K := K) v k (∑ i ∈ s, g i) = ∑ i ∈ s, chainCone v k (g i) := linExt_sum _ s g

lemma pushChain_cone {p : ℕ} {K L : GSimpComplex p} (f : K.V → L.V) (v : K.V) (k : ℕ)
    (c : SimpChain K k) :
    pushChain (K := K) (L := L) f (k + 1) (chainCone v k c) =
      chainCone (f v) k (pushChain (K := K) (L := L) f k c) := by
  dsimp [pushChain, chainCone]
  rw [linExt_comp, linExt_comp]
  refine congrArg (fun F => linExt F c) ?_
  ext u
  rw [linExt_basis, linExt_basis]
  congr 1
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

lemma chainBdry_cone_zero {p : ℕ} (K : GSimpComplex p) (v : K.V) (c : SimpChain K 0) :
    chainBdry K 0 (chainCone v 0 c) = c - chainAug K c • simpBasis (fun _ => v) := by
  dsimp [chainBdry, chainCone]
  rw [linExt_comp]
  have h1 : ∀ u : Fin 1 → K.V,
      bdryBasis (Fin.cons v u) = simpBasis (K := K) u - simpBasis (fun _ => v) := by
    intro u
    dsimp [bdryBasis]
    rw [Fin.sum_univ_two]
    have h0 : (Fin.cons v u) ∘ (0 : Fin 2).succAbove = u := by
      ext i
      rw [Subsingleton.elim i 0]
      rfl
    have h1' : (Fin.cons v u) ∘ (1 : Fin 2).succAbove = fun _ => v := by
      ext i
      rw [Subsingleton.elim i 0]
      rfl
    rw [h0, h1']
    simp [sub_eq_add_neg]
  simp_rw [linExt_basis, h1, linExt, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact linExt_simpBasis c
  · rw [← Finset.sum_smul]
    rfl

private lemma fin_cons_comp_succ_succAbove {α : Type*} {k : ℕ} (v : α)
    (u : Fin (k + 2) → α) (j : Fin (k + 2)) :
    (Fin.cons v u) ∘ j.succ.succAbove = Fin.cons v (u ∘ j.succAbove) := by
  ext i
  refine Fin.cases ?_ (fun x => ?_) i
  · dsimp [Function.comp]
    have h0 : j.succ.succAbove 0 = 0 := by simp
    rw [h0]
    rfl
  · dsimp [Function.comp]
    have hx : j.succ.succAbove x.succ = (j.succAbove x).succ := by
      ext
      simp only [Fin.succAbove]
      split_ifs <;> (simp_all [Fin.lt_def]; try omega)
    rw [hx]
    rfl

lemma chainBdry_cone_succ {p : ℕ} (K : GSimpComplex p) (v : K.V) (k : ℕ)
    (c : SimpChain K (k + 1)) :
    chainBdry K (k + 1) (chainCone v (k + 1) c) = c - chainCone v k (chainBdry K k c) := by
  dsimp [chainBdry, chainCone]
  rw [linExt_comp, linExt_comp]
  have h1 : ∀ u : Fin (k + 2) → K.V,
      bdryBasis (Fin.cons v u) = simpBasis (K := K) u - linExt (fun w => simpBasis (Fin.cons v w)) (bdryBasis u) := by
    intro u
    dsimp [bdryBasis]
    rw [Fin.sum_univ_succ]
    have h0 : (Fin.cons v u) ∘ (0 : Fin (k + 3)).succAbove = u := by
      ext i; rfl
    rw [h0, Fin.val_zero, pow_zero, one_smul]
    rw [linExt_sum]
    simp_rw [linExt_smul, linExt_basis, fin_cons_comp_succ_succAbove]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, pow_succ', neg_one_mul, neg_smul]
  simp_rw [linExt_basis, h1, linExt, smul_sub, Finset.sum_sub_distrib]
  congr 1
  exact linExt_simpBasis c

def stepChain {p : ℕ} (K : GSimpComplex p) (k : ℕ) : SimpChain K k → SimpChain K k :=
  pushChain K.step k

def diffChain {p : ℕ} (K : GSimpComplex p) (k : ℕ) (c : SimpChain K k) : SimpChain K k :=
  stepChain K k c - c

def normChain {p : ℕ} (K : GSimpComplex p) [NeZero p] (k : ℕ) (c : SimpChain K k) :
    SimpChain K k :=
  ∑ j : ZMod p, pushChain (K.step^[j.val]) k c

def DChain {p : ℕ} (K : GSimpComplex p) [NeZero p] (d k : ℕ) : SimpChain K k → SimpChain K k :=
  if d % 2 = 0 then diffChain K k else normChain K k

lemma stepChain_normChain {p : ℕ} (hp : 2 ≤ p) [NeZero p] (K : GSimpComplex p) (k : ℕ)
    (c : SimpChain K k) :
    stepChain K k (normChain K k c) = normChain K k c := by
  have hp0 : 0 < p := by omega
  have hval1 : (1 : ZMod p).val = 1 := by
    have : Fact (1 < p) := ⟨by omega⟩
    exact ZMod.val_one p
  have hstep : ∀ x : K.V, K.step x = (K.step^[(1 : ZMod p).val]) x := fun x => by
    rw [hval1, Function.iterate_one]
  dsimp [stepChain, normChain]
  rw [pushChain_sum]
  have hterm : ∀ j : ZMod p,
      pushChain (K := K) (L := K) K.step k (pushChain (K := K) (L := K) (K.step^[j.val]) k c) =
        pushChain (K := K) (L := K) (K.step^[(1 + j).val]) k c := by
    intro j
    rw [pushChain_comp]
    refine congrArg (fun f => pushChain (K := K) (L := K) f k c) ?_
    ext v
    change K.step ((K.step^[j.val]) v) = (K.step^[(1 + j).val]) v
    rw [hstep ((K.step^[j.val]) v), K.step_iterate_zmod hp0 1 j v]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ (fun _ => rfl)

lemma normChain_stepChain {p : ℕ} (hp : 2 ≤ p) [NeZero p] (K : GSimpComplex p) (k : ℕ)
    (c : SimpChain K k) :
    normChain K k (stepChain K k c) = normChain K k c := by
  have hp0 : 0 < p := by omega
  have hval1 : (1 : ZMod p).val = 1 := by
    have : Fact (1 < p) := ⟨by omega⟩
    exact ZMod.val_one p
  have hstep : ∀ x : K.V, K.step x = (K.step^[(1 : ZMod p).val]) x := fun x => by
    rw [hval1, Function.iterate_one]
  dsimp [stepChain, normChain]
  have hterm : ∀ j : ZMod p,
      pushChain (K := K) (L := K) (K.step^[j.val]) k (pushChain (K := K) (L := K) K.step k c) =
        pushChain (K := K) (L := K) (K.step^[(j + 1).val]) k c := by
    intro j
    rw [pushChain_comp]
    refine congrArg (fun f => pushChain (K := K) (L := K) f k c) ?_
    ext v
    change (K.step^[j.val]) (K.step v) = (K.step^[(j + 1).val]) v
    rw [hstep v, K.step_iterate_zmod hp0 j 1 v]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)

lemma DChain_succ_DChain {p : ℕ} (hp : 2 ≤ p) [NeZero p] (K : GSimpComplex p) (d k : ℕ)
    (c : SimpChain K k) :
    DChain K (d + 1) k (DChain K d k c) = 0 := by
  dsimp [DChain]
  by_cases hd : d % 2 = 0
  · have hd1 : (d + 1) % 2 ≠ 0 := by omega
    rw [if_pos hd, if_neg hd1]
    dsimp [diffChain, normChain]
    have hsub : ∀ j : ZMod p,
        pushChain (K := K) (L := K) (K.step^[j.val]) k (stepChain K k c - c) =
          pushChain (K := K) (L := K) (K.step^[j.val]) k (stepChain K k c) -
            pushChain (K := K) (L := K) (K.step^[j.val]) k c := fun j => pushChain_sub _ _ _ _
    simp_rw [hsub, Finset.sum_sub_distrib]
    change normChain K k (stepChain K k c) - normChain K k c = 0
    rw [normChain_stepChain hp, sub_self]
  · have hd1 : (d + 1) % 2 = 0 := by omega
    rw [if_neg hd, if_pos hd1]
    dsimp [diffChain]
    rw [stepChain_normChain hp, sub_self]

lemma chainAug_diffChain {p : ℕ} (K : GSimpComplex p) (c : SimpChain K 0) :
    chainAug K (diffChain K 0 c) = 0 := by
  dsimp [diffChain, stepChain]
  rw [chainAug_sub, chainAug_pushChain, sub_self]

lemma chainBdry_stepChain {p : ℕ} (K : GSimpComplex p) (k : ℕ)
    (c : SimpChain K (k + 1)) :
    chainBdry K k (stepChain K (k + 1) c) = stepChain K k (chainBdry K k c) :=
  chainBdry_pushChain K.step k c

lemma chainBdry_diffChain {p : ℕ} (K : GSimpComplex p) (k : ℕ)
    (c : SimpChain K (k + 1)) :
    chainBdry K k (diffChain K (k + 1) c) = diffChain K k (chainBdry K k c) := by
  dsimp [diffChain]
  rw [chainBdry_sub, chainBdry_stepChain]

lemma chainBdry_normChain {p : ℕ} [NeZero p] (K : GSimpComplex p) (k : ℕ)
    (c : SimpChain K (k + 1)) :
    chainBdry K k (normChain K (k + 1) c) = normChain K k (chainBdry K k c) := by
  dsimp [normChain]
  rw [chainBdry_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact chainBdry_pushChain (K.step^[j.val]) k c

lemma chainBdry_DChain {p : ℕ} [NeZero p] (K : GSimpComplex p) (d k : ℕ)
    (c : SimpChain K (k + 1)) :
    chainBdry K k (DChain K d (k + 1) c) = DChain K d k (chainBdry K k c) := by
  dsimp [DChain]
  split_ifs
  · exact chainBdry_diffChain K k c
  · exact chainBdry_normChain K k c

lemma DChain_valid {p : ℕ} [NeZero p] (K : GSimpComplex p) (d k : ℕ)
    {c : SimpChain K k} (hc : ValidChain K k c) :
    ValidChain K k (DChain K d k c) := by
  dsimp [DChain]
  split_ifs
  · exact validChain_sub (pushChain_valid K.step (fun h => K.step_isSimplex h) k hc) hc
  · exact validChain_sum Finset.univ _ fun j _ =>
      pushChain_valid (K.step^[j.val]) (fun h => K.step_iterate_isSimplex j.val h) k hc

private lemma eq_step_iterate_of_equiv {p : ℕ} {K L : GSimpComplex p} (f : K.V → L.V)
    (hf : ∀ v, f (K.step v) = L.step (f v)) (n : ℕ) (v : K.V) :
    f ((K.step^[n]) v) = (L.step^[n]) (f v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]

lemma pushChain_DChain {p : ℕ} [NeZero p] {K L : GSimpComplex p} (f : K.V → L.V)
    (hf : ∀ v, f (K.step v) = L.step (f v)) (d k : ℕ) (c : SimpChain K k) :
    pushChain (K := K) (L := L) f k (DChain K d k c) =
      DChain L d k (pushChain (K := K) (L := L) f k c) := by
  dsimp [DChain]
  split_ifs
  · dsimp [diffChain, stepChain]
    rw [pushChain_sub, pushChain_comp, pushChain_comp]
    congr 1
    refine congrArg (fun g => pushChain (K := K) (L := L) g k c) ?_
    ext v; exact hf v
  · dsimp [normChain]
    rw [pushChain_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pushChain_comp, pushChain_comp]
    refine congrArg (fun g => pushChain (K := K) (L := L) g k c) ?_
    ext v; exact eq_step_iterate_of_equiv f hf j.val v

/-! ### Barycentric Subdivision Chain Map -/

lemma GSimpComplex.isSimplex_image_step_iff {p : ℕ} (hp : 1 ≤ p) (K : GSimpComplex p)
    (σ : Finset K.V) : K.IsSimplex (σ.image K.step) ↔ K.IsSimplex σ := by
  constructor
  · intro h
    have h2 := K.step_iterate_isSimplex (p - 1) h
    have heq : (σ.image K.step).image (K.step^[p - 1]) = σ := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        rw [← Function.iterate_succ_apply K.step (p - 1) z,
          Nat.succ_eq_add_one, Nat.sub_add_cancel hp, K.step_pow_p]
        exact hz
      · intro hx
        refine ⟨K.step x, ⟨x, hx, rfl⟩, ?_⟩
        rw [← Function.iterate_succ_apply K.step (p - 1) x,
          Nat.succ_eq_add_one, Nat.sub_add_cancel hp, K.step_pow_p]
    rwa [heq] at h2
  · exact K.step_isSimplex

def barySdBasis {p : ℕ} (hp : 2 ≤ p) (K : GSimpComplex p) :
    (k : ℕ) → (Fin (k + 1) → K.V) → SimpChain (barySubdiv hp K) k
  | 0, u =>
    if h : K.IsSimplex (Finset.univ.image u) then
      simpBasis (fun _ => ⟨Finset.univ.image u, h⟩)
    else 0
  | k + 1, u =>
    if h : K.IsSimplex (Finset.univ.image u) then
      chainCone (K := barySubdiv hp K) ⟨Finset.univ.image u, h⟩ k
        (linExt (barySdBasis hp K k) (bdryBasis u))
    else 0

def barySd {p : ℕ} (hp : 2 ≤ p) (K : GSimpComplex p) (k : ℕ) :
    SimpChain K k → SimpChain (barySubdiv hp K) k :=
  linExt (barySdBasis hp K k)

lemma barySdBasis_support {p : ℕ} (hp : 2 ≤ p) (K : GSimpComplex p) :
    ∀ k (u : Fin (k + 1) → K.V) (w : Fin (k + 1) → (barySubdiv hp K).V),
      barySdBasis hp K k u w ≠ 0 →
      ValidTuple (barySubdiv hp K) k w ∧ ∀ j, (w j).1 ⊆ Finset.univ.image u
  | 0, u, w, hw => by
    dsimp [barySdBasis] at hw
    split_ifs at hw with h
    · have hwu : w = fun _ => ⟨Finset.univ.image u, h⟩ := by
        by_contra hne
        exact hw (simpBasis_ne hne)
      subst hwu
      refine ⟨⟨⟨⟨Finset.univ.image u, h⟩, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩, ?_⟩,
        fun _ => Finset.Subset.rfl⟩
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨_, _, rfl⟩
      exact Or.inl Finset.Subset.rfl
    · exact absurd rfl hw
  | k + 1, u, w, hw => by
    dsimp [barySdBasis] at hw
    split_ifs at hw with h
    · dsimp [chainCone, linExt] at hw
      rw [Finset.sum_apply] at hw
      obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      rw [Pi.smul_apply, smul_eq_mul] at hz
      have hlin : linExt (barySdBasis hp K k) (bdryBasis u) z ≠ 0 := by
        intro h0
        apply hz
        change linExt (barySdBasis hp K k) (bdryBasis u) z *
          simpBasis (Fin.cons (⟨Finset.univ.image u, h⟩ : (barySubdiv hp K).V) z) w = 0
        rw [h0, zero_mul]
      have hwz : w = Fin.cons (⟨Finset.univ.image u, h⟩ : (barySubdiv hp K).V) z := by
        by_contra hne
        apply hz
        rw [simpBasis_ne hne, mul_zero]
      subst hwz
      dsimp [linExt] at hlin
      rw [Finset.sum_apply] at hlin
      obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlin
      rw [Pi.smul_apply, smul_eq_mul] at hy
      have hby : barySdBasis hp K k y z ≠ 0 := fun h0 => by apply hy; simp [h0]
      have hbdry : bdryBasis (K := K) u y ≠ 0 := fun h0 => by apply hy; simp [h0]
      have hy_sub : Finset.univ.image y ⊆ Finset.univ.image u := by
        dsimp [bdryBasis] at hbdry
        rw [Finset.sum_apply] at hbdry
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbdry
        rw [Pi.smul_apply, smul_eq_mul] at hi
        have hyi : y = u ∘ i.succAbove := by
          by_contra hne
          apply hi
          rw [simpBasis_ne hne, mul_zero]
        subst hyi
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have ih := barySdBasis_support hp K k y z hby
      have hsub_all : ∀ j,
          ((Fin.cons (α := fun _ => (barySubdiv hp K).V)
            ⟨Finset.univ.image u, h⟩ z) j).1 ⊆ Finset.univ.image u := by
        intro j
        refine Fin.cases Finset.Subset.rfl (fun j' => (ih.2 j').trans hy_sub) j
      refine ⟨⟨⟨⟨Finset.univ.image u, h⟩, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩, ?_⟩,
        hsub_all⟩
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨ia, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨ib, _, rfl⟩
      refine Fin.cases ?_ (fun ia' => ?_) ia <;> refine Fin.cases ?_ (fun ib' => ?_) ib
      · exact Or.inl Finset.Subset.rfl
      · exact Or.inr (hsub_all ib'.succ)
      · exact Or.inl (hsub_all ia'.succ)
      · exact ih.1.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ ia')) _
          (Finset.mem_image_of_mem _ (Finset.mem_univ ib'))
    · exact absurd rfl hw

lemma barySd_valid {p : ℕ} (hp : 2 ≤ p) (K : GSimpComplex p) (k : ℕ)
    {c : SimpChain K k} (hc : ValidChain K k c) :
    ValidChain (barySubdiv hp K) k (barySd hp K k c) :=
  validChain_linExt _ hc fun u _ w hw => (barySdBasis_support hp K k u w hw).1

lemma chainAug_barySd {p : ℕ} (hp : 2 ≤ p) (K : GSimpComplex p) (c : SimpChain K 0) :
    chainAug (barySubdiv hp K) (barySd hp K 0 c) = chainAug K c := by
  rw [chainAug_eq_linExt, barySd, linExt_comp, chainAug_eq_linExt]
  refine congrArg (fun F => linExt F c) ?_
  ext u
  have hsimp : K.IsSimplex (Finset.univ.image u) := by
    have himg : Finset.univ.image u = {u 0} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; rw [Fin.eq_zero i]
      · intro h; exact ⟨0, h.symm⟩
    rw [himg]
    exact K.singleton_isSimplex (u 0)
  dsimp [barySdBasis]
  rw [dif_pos hsimp, linExt_basis]

lemma chainBdry_barySd {p : ℕ} (hp : 2 ≤ p) (K : GSimpComplex p) :
    ∀ k (c : SimpChain K (k + 1)), ValidChain K (k + 1) c →
      chainBdry (barySubdiv hp K) k (barySd hp K (k + 1) c) =
        barySd hp K k (chainBdry K k c)
  | 0, c, hc => by
    dsimp [chainBdry, barySd]
    rw [linExt_comp, linExt_comp]
    refine linExt_congr_support _ _ c fun u hcu => ?_
    have hu : K.IsSimplex (Finset.univ.image u) := hc u hcu
    have hlhs : barySdBasis hp K 1 u =
        chainCone (K := barySubdiv hp K) ⟨Finset.univ.image u, hu⟩ 0
          (barySd hp K 0 (bdryBasis u)) := by
      simp [barySdBasis, barySd, hu]
    rw [hlhs]
    change chainBdry (barySubdiv hp K) 0 (chainCone _ 0 _) = barySd hp K 0 (bdryBasis u)
    rw [chainBdry_cone_zero, chainAug_barySd]
    have haug : chainAug K (bdryBasis u) = 0 := by
      rw [← chainBdry_basis K 0 u]
      exact chainAug_bdry K (simpBasis u)
    rw [haug, zero_smul, sub_zero]
  | k + 1, c, hc => by
    dsimp [chainBdry, barySd]
    rw [linExt_comp, linExt_comp]
    refine linExt_congr_support _ _ c fun u hcu => ?_
    have hu : K.IsSimplex (Finset.univ.image u) := hc u hcu
    have hlhs : barySdBasis hp K (k + 2) u =
        chainCone (K := barySubdiv hp K) ⟨Finset.univ.image u, hu⟩ (k + 1)
          (barySd hp K (k + 1) (bdryBasis u)) := by
      simp [barySdBasis, barySd, hu]
    rw [hlhs]
    change chainBdry (barySubdiv hp K) (k + 1) (chainCone _ (k + 1) _) =
      barySd hp K (k + 1) (bdryBasis u)
    rw [chainBdry_cone_succ]
    rw [chainBdry_barySd hp K k (bdryBasis u) (bdryBasis_valid hu)]
    have hbd : chainBdry K k (bdryBasis u) = 0 := by
      rw [← chainBdry_basis K (k + 1) u]
      exact chainBdry_bdry K k (simpBasis u)
    rw [hbd]
    dsimp [barySd]
    rw [linExt_zero, chainCone_zero, sub_zero]

lemma barySdBasis_step {p : ℕ} (hp : 2 ≤ p) (K : GSimpComplex p) :
    ∀ k (u : Fin (k + 1) → K.V),
      barySdBasis hp K k (K.step ∘ u) = stepChain (barySubdiv hp K) k (barySdBasis hp K k u)
  | 0, u => by
    dsimp [barySdBasis, stepChain]
    have himg : Finset.univ.image (K.step ∘ u) = (Finset.univ.image u).image K.step := by
      rw [Finset.image_image]
    by_cases h : K.IsSimplex (Finset.univ.image u)
    · have h' : K.IsSimplex (Finset.univ.image (K.step ∘ u)) := by
        rw [himg]; exact K.step_isSimplex h
      rw [dif_pos h', dif_pos h, pushChain_basis]
      congr 1
    · have h' : ¬ K.IsSimplex (Finset.univ.image (K.step ∘ u)) := by
        rw [himg, K.isSimplex_image_step_iff (by omega)]
        exact h
      rw [dif_neg h', dif_neg h, pushChain_zero]
  | k + 1, u => by
    dsimp [barySdBasis, stepChain]
    have himg : Finset.univ.image (K.step ∘ u) = (Finset.univ.image u).image K.step := by
      rw [Finset.image_image]
    by_cases h : K.IsSimplex (Finset.univ.image u)
    · have h' : K.IsSimplex (Finset.univ.image (K.step ∘ u)) := by
        rw [himg]; exact K.step_isSimplex h
      rw [dif_pos h', dif_pos h, pushChain_cone]
      have hcon : (barySubdiv hp K).step ⟨Finset.univ.image u, h⟩ =
          ⟨Finset.univ.image (K.step ∘ u), h'⟩ := Subtype.ext himg.symm
      rw [hcon]
      congr 1
      have hbd : bdryBasis (K := K) (K.step ∘ u) = pushChain (K := K) (L := K) K.step k (bdryBasis u) := by
        rw [← chainBdry_basis K k (K.step ∘ u), ← pushChain_basis K.step (k + 1) u,
          chainBdry_pushChain, chainBdry_basis]
      rw [hbd]
      change barySd hp K k (pushChain (K := K) (L := K) K.step k (bdryBasis u)) =
        pushChain (K := barySubdiv hp K) (L := barySubdiv hp K) (barySubdiv hp K).step k
          (barySd hp K k (bdryBasis u))
      dsimp [barySd, pushChain]
      rw [linExt_comp, linExt_comp]
      refine congrArg (fun F => linExt F (bdryBasis u)) ?_
      funext w
      rw [linExt_basis]
      exact barySdBasis_step hp K k w
    · have h' : ¬ K.IsSimplex (Finset.univ.image (K.step ∘ u)) := by
        rw [himg, K.isSimplex_image_step_iff (by omega)]
        exact h
      rw [dif_neg h', dif_neg h, pushChain_zero]

lemma barySd_stepChain {p : ℕ} (hp : 2 ≤ p) (K : GSimpComplex p) (k : ℕ)
    (c : SimpChain K k) :
    barySd hp K k (stepChain K k c) = stepChain (barySubdiv hp K) k (barySd hp K k c) := by
  dsimp [barySd, stepChain, pushChain]
  rw [linExt_comp, linExt_comp]
  refine congrArg (fun F => linExt F c) ?_
  funext u
  rw [linExt_basis]
  exact barySdBasis_step hp K k u

lemma barySd_push_step_iterate {p : ℕ} (hp : 2 ≤ p) (K : GSimpComplex p) (k : ℕ) :
    ∀ n (c : SimpChain K k),
      barySd hp K k (pushChain (K := K) (L := K) (K.step^[n]) k c) =
        pushChain (K := barySubdiv hp K) (L := barySubdiv hp K)
          ((barySubdiv hp K).step^[n]) k (barySd hp K k c)
  | 0, c => by
    simp only [Function.iterate_zero]
    rw [pushChain_id, pushChain_id]
  | n + 1, c => by
    have h1 : (K.step^[n + 1]) = K.step ∘ (K.step^[n]) := Function.iterate_succ' K.step n
    have h2 : ((barySubdiv hp K).step^[n + 1]) =
        (barySubdiv hp K).step ∘ ((barySubdiv hp K).step^[n]) :=
      Function.iterate_succ' (barySubdiv hp K).step n
    rw [h1, h2, ← pushChain_comp, ← pushChain_comp]
    change barySd hp K k (stepChain K k _) = stepChain (barySubdiv hp K) k _
    rw [barySd_stepChain, barySd_push_step_iterate hp K k n c]

lemma barySd_DChain {p : ℕ} (hp : 2 ≤ p) [NeZero p] (K : GSimpComplex p) (d k : ℕ)
    (c : SimpChain K k) :
    barySd hp K k (DChain K d k c) = DChain (barySubdiv hp K) d k (barySd hp K k c) := by
  dsimp [DChain]
  split_ifs
  · dsimp [barySd, diffChain]
    rw [linExt_sub]
    exact congrArg (· - barySd hp K k c) (barySd_stepChain hp K k c)
  · dsimp [barySd, normChain]
    rw [linExt_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact barySd_push_step_iterate hp K k j.val c

def iterSd {p : ℕ} (hp : 2 ≤ p) :
    (r : ℕ) → (K : GSimpComplex p) → (k : ℕ) → SimpChain K k → SimpChain (iterSubdiv hp r K) k
  | 0, _, _, c => c
  | r + 1, K, k, c => barySd hp (iterSubdiv hp r K) k (iterSd hp r K k c)

lemma iterSd_valid {p : ℕ} (hp : 2 ≤ p) :
    ∀ r (K : GSimpComplex p) k {c : SimpChain K k},
      ValidChain K k c → ValidChain (iterSubdiv hp r K) k (iterSd hp r K k c)
  | 0, _, _, _, hc => hc
  | r + 1, K, k, _, hc => barySd_valid hp (iterSubdiv hp r K) k (iterSd_valid hp r K k hc)

lemma chainAug_iterSd {p : ℕ} (hp : 2 ≤ p) :
    ∀ r (K : GSimpComplex p) (c : SimpChain K 0),
      chainAug (iterSubdiv hp r K) (iterSd hp r K 0 c) = chainAug K c
  | 0, _, _ => rfl
  | r + 1, K, c => by
    dsimp [iterSd]
    rw [chainAug_barySd, chainAug_iterSd hp r K c]

lemma chainBdry_iterSd {p : ℕ} (hp : 2 ≤ p) :
    ∀ r (K : GSimpComplex p) k (c : SimpChain K (k + 1)),
      ValidChain K (k + 1) c →
      chainBdry (iterSubdiv hp r K) k (iterSd hp r K (k + 1) c) =
        iterSd hp r K k (chainBdry K k c)
  | 0, _, _, _, _ => rfl
  | r + 1, K, k, c, hc => by
    dsimp [iterSd]
    rw [chainBdry_barySd hp (iterSubdiv hp r K) k _ (iterSd_valid hp r K (k + 1) hc),
      chainBdry_iterSd hp r K k c hc]

lemma iterSd_DChain {p : ℕ} (hp : 2 ≤ p) [NeZero p] :
    ∀ r (K : GSimpComplex p) d k (c : SimpChain K k),
      iterSd hp r K k (DChain K d k c) = DChain (iterSubdiv hp r K) d k (iterSd hp r K k c)
  | 0, _, _, _, _ => rfl
  | r + 1, K, d, k, c => by
    dsimp [iterSd]
    rw [iterSd_DChain hp r K d k c, barySd_DChain]

/-! ### Equivariant Join Chains on baseComplex -/

lemma base_push_step_iterate_fst_le (m p : ℕ) (hp : 2 ≤ p) [NeZero p] (k n B : ℕ)
    (c : SimpChain (baseComplex m p hp) k)
    (hc : ∀ u, c u ≠ 0 → ∀ j, (u j).1.val ≤ B) :
    ∀ u, pushChain (K := baseComplex m p hp) (L := baseComplex m p hp)
      ((baseComplex m p hp).step^[n]) k c u ≠ 0 → ∀ j, (u j).1.val ≤ B := by
  intro u hu j
  dsimp [pushChain, linExt] at hu
  rw [Finset.sum_apply] at hu
  obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  rw [Pi.smul_apply, smul_eq_mul] at hw
  have hcw : c w ≠ 0 := fun h0 => by apply hw; simp [h0]
  have huw : u = ((baseComplex m p hp).step^[n]) ∘ w := by
    by_contra hne
    apply hw
    rw [simpBasis_ne hne, mul_zero]
  subst huw
  change (((baseStep m p)^[n]) (w j)).1.val ≤ B
  rw [baseStep_iterate]
  exact hc w hcw j

lemma base_DChain_fst_le (m p : ℕ) (hp : 2 ≤ p) [NeZero p] (d k B : ℕ)
    (c : SimpChain (baseComplex m p hp) k)
    (hc : ∀ u, c u ≠ 0 → ∀ j, (u j).1.val ≤ B) :
    ∀ u, DChain (baseComplex m p hp) d k c u ≠ 0 → ∀ j, (u j).1.val ≤ B := by
  intro u hu j
  dsimp [DChain] at hu
  split_ifs at hu
  · dsimp [diffChain, stepChain] at hu
    by_cases h0 : pushChain (K := baseComplex m p hp) (L := baseComplex m p hp)
        (baseComplex m p hp).step k c u = 0
    · apply hc u _ j
      intro hcu
      apply hu
      simp [h0, hcu]
    · have h1 : ((baseComplex m p hp).step^[1]) = (baseComplex m p hp).step :=
        Function.iterate_one _
      rw [← h1] at h0
      exact base_push_step_iterate_fst_le m p hp k 1 B c hc u h0 j
  · dsimp [normChain] at hu
    rw [Finset.sum_apply] at hu
    obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    exact base_push_step_iterate_fst_le m p hp k t.val B c hc u ht j

def baseZ (m p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    (k : ℕ) → (hk : k < m) → SimpChain (baseComplex m p hp) k
  | 0, hk => simpBasis (fun _ => (⟨0, hk⟩, 0))
  | k + 1, hk =>
    chainCone (K := baseComplex m p hp) (⟨k + 1, hk⟩, 0) k
      (DChain (baseComplex m p hp) k k (baseZ m p hp k (by omega)))

lemma baseZ_support (m p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    ∀ k (hk : k < m) (u : Fin (k + 1) → (baseComplex m p hp).V),
      baseZ m p hp k hk u ≠ 0 →
      ValidTuple (baseComplex m p hp) k u ∧ ∀ j, (u j).1.val ≤ k
  | 0, hk, u, hu => by
    dsimp [baseZ] at hu
    have hu_eq : u = fun _ => (⟨0, hk⟩, 0) := by
      by_contra hne
      exact hu (simpBasis_ne hne)
    subst hu_eq
    refine ⟨⟨⟨(⟨0, hk⟩, 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩, ?_⟩,
      fun _ => le_rfl⟩
    intro a ha b hb _
    rcases Finset.mem_image.mp ha with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨_, _, rfl⟩
    rfl
  | k + 1, hk, u, hu => by
    dsimp [baseZ, chainCone, linExt] at hu
    rw [Finset.sum_apply] at hu
    obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    rw [Pi.smul_apply, smul_eq_mul] at hz
    have hDz : DChain (baseComplex m p hp) k k (baseZ m p hp k (by omega)) z ≠ 0 := by
      intro h0
      apply hz
      change DChain (baseComplex m p hp) k k (baseZ m p hp k (by omega)) z *
        simpBasis (Fin.cons (α := fun _ => (baseComplex m p hp).V)
          ((⟨k + 1, hk⟩, 0) : (baseComplex m p hp).V) z) u = 0
      rw [h0, zero_mul]
    have hu_eq : u = Fin.cons (α := fun _ => (baseComplex m p hp).V)
        ((⟨k + 1, hk⟩, 0) : (baseComplex m p hp).V) z := by
      by_contra hne
      apply hz
      rw [simpBasis_ne hne, mul_zero]
    have hvalid_prev : ValidChain (baseComplex m p hp) k (baseZ m p hp k (by omega)) :=
      fun w hw => (baseZ_support m p hp k (by omega) w hw).1
    have hvalid_D : ValidTuple (baseComplex m p hp) k z :=
      DChain_valid (baseComplex m p hp) k k hvalid_prev z hDz
    have hbound_prev : ∀ w, baseZ m p hp k (by omega) w ≠ 0 → ∀ j, (w j).1.val ≤ k :=
      fun w hw => (baseZ_support m p hp k (by omega) w hw).2
    have hbound_z : ∀ j, (z j).1.val ≤ k :=
      base_DChain_fst_le m p hp k k k _ hbound_prev z hDz
    subst hu_eq
    have hbound_u : ∀ j,
        ((Fin.cons (α := fun _ => (baseComplex m p hp).V)
          ((⟨k + 1, hk⟩, 0) : (baseComplex m p hp).V) z) j).1.val ≤ k + 1 := by
      intro j
      refine Fin.cases le_rfl (fun j' => Nat.le_succ_of_le (hbound_z j')) j
    refine ⟨⟨⟨(⟨k + 1, hk⟩, 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩, ?_⟩, hbound_u⟩
    intro a ha b hb hfst
    rcases Finset.mem_image.mp ha with ⟨ia, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨ib, _, rfl⟩
    refine Fin.cases (fun h => ?_) (fun ia' h => ?_) ia hfst <;>
      refine Fin.cases (fun h => ?_) (fun ib' h => ?_) ib h
    · rfl
    · exfalso
      have hb_le := hbound_z ib'
      have heq : (k + 1) = (z ib').1.val := congrArg Fin.val h
      omega
    · exfalso
      have ha_le := hbound_z ia'
      have heq : (z ia').1.val = k + 1 := congrArg Fin.val h
      omega
    · exact hvalid_D.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ ia')) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ ib')) h

lemma baseZ_valid (m p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ) (hk : k < m) :
    ValidChain (baseComplex m p hp) k (baseZ m p hp k hk) :=
  fun u hu => (baseZ_support m p hp k hk u hu).1

lemma chainAug_baseZ (m p : ℕ) (hp : 2 ≤ p) [NeZero p] (h0 : 0 < m) :
    chainAug (baseComplex m p hp) (baseZ m p hp 0 h0) = 1 := by
  dsimp [baseZ]
  exact chainAug_basis _ _

lemma chainBdry_baseZ (m p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    ∀ (k : ℕ) (hk : k + 1 < m),
      chainBdry (baseComplex m p hp) k (baseZ m p hp (k + 1) hk) =
        DChain (baseComplex m p hp) k k (baseZ m p hp k (by omega))
  | 0, hk => by
    change chainBdry (baseComplex m p hp) 0 (chainCone _ 0
      (DChain (baseComplex m p hp) 0 0 (baseZ m p hp 0 (by omega)))) = _
    rw [chainBdry_cone_zero]
    have hD0 : DChain (baseComplex m p hp) 0 0 (baseZ m p hp 0 (by omega)) =
        diffChain (baseComplex m p hp) 0 (baseZ m p hp 0 (by omega)) := by
      simp [DChain]
    rw [hD0, chainAug_diffChain, zero_smul, sub_zero]
  | k + 1, hk => by
    dsimp [baseZ]
    rw [chainBdry_cone_succ]
    change _ - chainCone (K := baseComplex m p hp) _ k
      (chainBdry (baseComplex m p hp) k
        (DChain (baseComplex m p hp) (k + 1) (k + 1) (baseZ m p hp (k + 1) (by omega)))) = _
    rw [chainBdry_DChain, chainBdry_baseZ m p hp k (by omega), DChain_succ_DChain hp,
      chainCone_zero, sub_zero]

/-! ### Canonical Sorting Chain Map on baseComplex -/

noncomputable def sortBasis (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ)
    (u : Fin (k + 1) → Fin c × ZMod p) : SimpChain (baseComplex c p hp) k :=
  if Function.Injective (Prod.fst ∘ u) then
    let π := Tuple.sort (Prod.fst ∘ u)
    ((Equiv.Perm.sign π : ℤ) : ZMod p) • simpBasis (u ∘ π)
  else 0

noncomputable def sortChain (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ) :
    SimpChain (baseComplex c p hp) k → SimpChain (baseComplex c p hp) k :=
  linExt (sortBasis c p hp k)

lemma sortBasis_comp_perm (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ)
    (u : Fin (k + 1) → Fin c × ZMod p) (π : Equiv.Perm (Fin (k + 1))) :
    sortBasis c p hp k (u ∘ π) =
      ((Equiv.Perm.sign π : ℤ) : ZMod p) • sortBasis c p hp k u := by
  dsimp [sortBasis]
  have hinj_iff : Function.Injective (Prod.fst ∘ (u ∘ π)) ↔
      Function.Injective (Prod.fst ∘ u) := by
    constructor
    · intro h x y hxy
      rw [← π.apply_symm_apply x, ← π.apply_symm_apply y]
      apply congrArg π
      exact h (by simpa using hxy)
    · intro h x y hxy
      exact π.injective (h hxy)
  by_cases h : Function.Injective (Prod.fst ∘ u)
  · have h' : Function.Injective (Prod.fst ∘ (u ∘ π)) := hinj_iff.mpr h
    rw [if_pos h', if_pos h]
    have hsort : (Prod.fst ∘ u ∘ π) ∘ Tuple.sort (Prod.fst ∘ u ∘ π) =
        (Prod.fst ∘ u) ∘ Tuple.sort (Prod.fst ∘ u) := by
      simpa [Function.comp_assoc] using
        (Tuple.comp_perm_comp_sort_eq_comp_sort (f := Prod.fst ∘ u) (σ := π))
    have hperm : π * Tuple.sort (Prod.fst ∘ (u ∘ π)) = Tuple.sort (Prod.fst ∘ u) :=
      Equiv.ext fun i => h (congrFun hsort i)
    have hsort_eq : Tuple.sort (Prod.fst ∘ (u ∘ π)) = π⁻¹ * Tuple.sort (Prod.fst ∘ u) := by
      rw [← hperm, inv_mul_cancel_left]
    have hcomp_u : (u ∘ π) ∘ Tuple.sort (Prod.fst ∘ (u ∘ π)) =
        u ∘ Tuple.sort (Prod.fst ∘ u) := by
      rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, hperm]
    rw [hcomp_u, hsort_eq, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul,
      Int.cast_mul, mul_smul]
  · have h' : ¬ Function.Injective (Prod.fst ∘ (u ∘ π)) := fun hp' => h (hinj_iff.mp hp')
    rw [if_neg h', if_neg h, smul_zero]

private lemma adj_swap_comp_succAbove {k : ℕ} (t : Fin (k + 1)) :
    (Equiv.swap t.castSucc t.succ : Equiv.Perm (Fin (k + 2))) ∘ t.succ.succAbove =
      t.castSucc.succAbove := by
  funext x
  dsimp [Function.comp]
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have h1 : x.castSucc < t.succ := Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    have h2 : x.castSucc < t.castSucc := Fin.lt_def.mpr (by simp only [Fin.val_castSucc]; omega)
    have hn1 : x.castSucc ≠ t.castSucc := Fin.ne_of_lt h2
    have hn2 : x.castSucc ≠ t.succ := Fin.ne_of_lt h1
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
      Equiv.swap_apply_of_ne_of_ne hn1 hn2]
  · have h1 : x.castSucc < x.succ := Fin.castSucc_lt_succ
    rw [Fin.succAbove_of_castSucc_lt _ _ h1, Equiv.swap_apply_left,
      Fin.succAbove_of_le_castSucc _ _ le_rfl]
  · have h1 : t.succ ≤ x.castSucc := Fin.le_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    have h2 : t.castSucc ≤ x.castSucc := Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)
    have hn1 : x.succ ≠ t.castSucc := Fin.ne_of_gt (Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
    have hn2 : x.succ ≠ t.succ := Fin.ne_of_gt (Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega))
    rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2,
      Equiv.swap_apply_of_ne_of_ne hn1 hn2]

private lemma adj_swap_comp_castSucc_succAbove {k : ℕ} (t : Fin (k + 1)) :
    (Equiv.swap t.castSucc t.succ : Equiv.Perm (Fin (k + 2))) ∘ t.castSucc.succAbove =
      t.succ.succAbove := by
  rw [← adj_swap_comp_succAbove t, ← Function.comp_assoc]
  have hsq : ((Equiv.swap t.castSucc t.succ : Equiv.Perm (Fin (k + 2))) ∘
      Equiv.swap t.castSucc t.succ) = id := by
    ext x; simp
  rw [hsq, Function.id_comp]

private lemma exists_succAbove_eq_of_ne {k : ℕ} (i a : Fin (k + 2)) (h : a ≠ i) :
    ∃ x : Fin (k + 1), i.succAbove x = a := by
  have hmem : a ∈ Set.range i.succAbove := by
    rw [Fin.range_succAbove]
    exact h
  exact hmem

private lemma sortChain_bdry_comp_adj_swap (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ)
    (u : Fin (k + 2) → Fin c × ZMod p) (t : Fin (k + 1)) :
    sortChain c p hp k (bdryBasis (u ∘ Equiv.swap t.castSucc t.succ)) =
      - sortChain c p hp k (bdryBasis u) := by
  let s : Equiv.Perm (Fin (k + 2)) := Equiv.swap t.castSucc t.succ
  dsimp [sortChain, bdryBasis]
  rw [linExt_sum, linExt_sum]
  simp_rw [linExt_smul, linExt_basis]
  have hreidx :
      ∑ i : Fin (k + 2), ((-1 : ZMod p) ^ (i : ℕ)) • sortBasis c p hp k ((u ∘ s) ∘ i.succAbove) =
      ∑ i : Fin (k + 2), ((-1 : ZMod p) ^ ((s i : Fin (k + 2)) : ℕ)) •
        sortBasis c p hp k ((u ∘ s) ∘ (s i).succAbove) :=
    (Fintype.sum_equiv s _ _ (fun _ => rfl)).symm
  rw [hreidx]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi1 : i = t.castSucc
  · subst hi1
    have hs : s t.castSucc = t.succ := Equiv.swap_apply_left _ _
    have hcomp : (u ∘ s) ∘ t.succ.succAbove = u ∘ t.castSucc.succAbove := by
      rw [Function.comp_assoc, adj_swap_comp_succAbove t]
    rw [hs, hcomp, Fin.val_succ, Fin.val_castSucc, pow_succ', neg_one_mul, neg_smul]
  · by_cases hi2 : i = t.succ
    · subst hi2
      have hs : s t.succ = t.castSucc := Equiv.swap_apply_right _ _
      have hcomp : (u ∘ s) ∘ t.castSucc.succAbove = u ∘ t.succ.succAbove := by
        rw [Function.comp_assoc, adj_swap_comp_castSucc_succAbove t]
      rw [hs, hcomp, Fin.val_succ, Fin.val_castSucc, pow_succ', neg_one_mul, neg_smul, neg_neg]
    · have hs : s i = i := Equiv.swap_apply_of_ne_of_ne hi1 hi2
      obtain ⟨x₁, hx1⟩ := exists_succAbove_eq_of_ne i t.castSucc (Ne.symm hi1)
      obtain ⟨x₂, hx2⟩ := exists_succAbove_eq_of_ne i t.succ (Ne.symm hi2)
      have hxne : x₁ ≠ x₂ := by
        intro heq
        exact Fin.ne_of_lt (Fin.castSucc_lt_succ (i := t)) (by rw [← hx1, ← hx2, heq])
      have hswap_comp : s ∘ i.succAbove = i.succAbove ∘ Equiv.swap x₁ x₂ := by
        funext y
        dsimp [Function.comp]
        by_cases hy1 : y = x₁
        · subst hy1; rw [hx1, Equiv.swap_apply_left, Equiv.swap_apply_left, hx2]
        · by_cases hy2 : y = x₂
          · subst hy2; rw [hx2, Equiv.swap_apply_right, Equiv.swap_apply_right, hx1]
          · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
            apply Equiv.swap_apply_of_ne_of_ne
            · intro h; apply hy1; exact Fin.succAbove_right_injective (h.trans hx1.symm)
            · intro h; apply hy2; exact Fin.succAbove_right_injective (h.trans hx2.symm)
      have hucomp : (u ∘ s) ∘ i.succAbove = (u ∘ i.succAbove) ∘ Equiv.swap x₁ x₂ := by
        rw [Function.comp_assoc, hswap_comp, ← Function.comp_assoc]
      rw [hs, hucomp, sortBasis_comp_perm, Equiv.Perm.sign_swap hxne]
      simp [neg_smul]

private lemma sortChain_bdry_comp_swap_lt (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ) :
    ∀ d (a b : Fin (k + 2)), a < b → b.val - a.val = d →
      ∀ u : Fin (k + 2) → Fin c × ZMod p,
        sortChain c p hp k (bdryBasis (u ∘ Equiv.swap a b)) =
          - sortChain c p hp k (bdryBasis u) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b hab hd u
    by_cases h1 : b.val = a.val + 1
    · let t : Fin (k + 1) := ⟨a.val, by have := b.isLt; omega⟩
      have ha : t.castSucc = a := by ext; rfl
      have hb : t.succ = b := by ext; exact h1.symm
      rw [← ha, ← hb]
      exact sortChain_bdry_comp_adj_swap c p hp k u t
    · have hgap : a.val + 1 < b.val := by
        have hlt : a.val < b.val := hab
        omega
      let m : Fin (k + 2) := ⟨a.val + 1, by have := b.isLt; omega⟩
      have ham : a < m := by change a.val < a.val + 1; omega
      have hmb : m < b := by change a.val + 1 < b.val; omega
      have hdm : m.val - a.val < d := by change (a.val + 1) - a.val < d; omega
      have hdb : b.val - m.val < d := by change b.val - (a.val + 1) < d; omega
      have hswap_eq : (Equiv.swap a b : Equiv.Perm (Fin (k + 2))) =
          Equiv.swap a m * Equiv.swap m b * Equiv.swap a m := by
        ext x
        dsimp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxm : x = m <;>
          simp [hxa, hxb, hxm, ham.ne, ham.ne', hmb.ne, hmb.ne', hab.ne, hab.ne']
      rw [hswap_eq]
      have hcomp1 : u ∘ ⇑(Equiv.swap a m * Equiv.swap m b * Equiv.swap a m) =
          ((u ∘ ⇑(Equiv.swap a m)) ∘ ⇑(Equiv.swap m b)) ∘ ⇑(Equiv.swap a m) := rfl
      rw [hcomp1, ih _ hdm a m ham rfl, ih _ hdb m b hmb rfl, ih _ hdm a m ham rfl]
      ring

private lemma sortChain_bdry_comp_swap (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ)
    (a b : Fin (k + 2)) (hab : a ≠ b) (u : Fin (k + 2) → Fin c × ZMod p) :
    sortChain c p hp k (bdryBasis (u ∘ Equiv.swap a b)) =
      - sortChain c p hp k (bdryBasis u) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact sortChain_bdry_comp_swap_lt c p hp k (b.val - a.val) a b hlt rfl u
  · rw [Equiv.swap_comm]
    exact sortChain_bdry_comp_swap_lt c p hp k (a.val - b.val) b a hgt rfl u

lemma sortChain_bdry_comp_perm (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ)
    (π : Equiv.Perm (Fin (k + 2))) (u : Fin (k + 2) → Fin c × ZMod p) :
    sortChain c p hp k (bdryBasis (u ∘ π)) =
      ((Equiv.Perm.sign π : ℤ) : ZMod p) • sortChain c p hp k (bdryBasis u) := by
  induction π using Equiv.Perm.swap_induction_on' generalizing u with
  | one => simp
  | @mul_swap f x y hxy ih =>
    have hcomp : u ∘ ⇑(f * Equiv.swap x y) = (u ∘ f) ∘ ⇑(Equiv.swap x y) := rfl
    rw [hcomp, sortChain_bdry_comp_swap c p hp k x y hxy (u ∘ f), ih u]
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, Units.val_mul, Units.val_neg,
      Units.val_one, mul_neg_one, Int.cast_neg, neg_smul]

private lemma fin_succAbove_zero_eq_one {k : ℕ} (x : Fin (k + 1)) :
    (0 : Fin (k + 2)).succAbove x = x.succ := by
  ext
  simp [Fin.succAbove]

private lemma fin_succAbove_one_zero {k : ℕ} :
    (1 : Fin (k + 2)).succAbove (0 : Fin (k + 1)) = 0 := by
  ext
  simp [Fin.succAbove]

private lemma fin_succAbove_one_succ {k : ℕ} (y : Fin k) :
    (1 : Fin (k + 2)).succAbove y.succ = y.succ.succ := by
  ext
  simp [Fin.succAbove]

lemma chainBdry_sortChain (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ)
    (ch : SimpChain (baseComplex c p hp) (k + 1))
    (hch : ValidChain (baseComplex c p hp) (k + 1) ch) :
    chainBdry (baseComplex c p hp) k (sortChain c p hp (k + 1) ch) =
      sortChain c p hp k (chainBdry (baseComplex c p hp) k ch) := by
  dsimp [chainBdry, sortChain]
  rw [linExt_comp, linExt_comp]
  refine linExt_congr_support _ _ ch fun u hcu => ?_
  have hu : ValidTuple (baseComplex c p hp) (k + 1) u := hch u hcu
  by_cases hinj : Function.Injective (Prod.fst ∘ u)
  · let π := Tuple.sort (Prod.fst ∘ u)
    have hlhs : sortBasis c p hp (k + 1) u =
        ((Equiv.Perm.sign π : ℤ) : ZMod p) • simpBasis (u ∘ π) := by
      dsimp [sortBasis]
      rw [if_pos hinj]
    rw [hlhs, linExt_smul, linExt_basis]
    have hperm_u : u = (u ∘ π) ∘ ⇑π⁻¹ := by
      funext i; simp
    conv_rhs => rw [hperm_u]
    change _ = sortChain c p hp k (bdryBasis ((u ∘ π) ∘ ⇑π⁻¹))
    rw [sortChain_bdry_comp_perm, Equiv.Perm.sign_inv]
    congr 1
    dsimp [sortChain, bdryBasis]
    rw [linExt_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [linExt_smul, linExt_basis]
    congr 1
    have hmono : Monotone (Prod.fst ∘ ((u ∘ π) ∘ i.succAbove)) :=
      (Tuple.monotone_sort (Prod.fst ∘ u)).comp (Fin.strictMono_succAbove i).monotone
    have hinj_i : Function.Injective (Prod.fst ∘ ((u ∘ π) ∘ i.succAbove)) :=
      (hinj.comp π.injective).comp Fin.succAbove_right_injective
    dsimp [sortBasis]
    rw [if_pos hinj_i, Tuple.sort_eq_refl_iff_monotone.mpr hmono, Equiv.Perm.sign_refl]
    simp
  · have hlhs : sortBasis c p hp (k + 1) u = 0 := by
      dsimp [sortBasis]; rw [if_neg hinj]
    rw [hlhs, linExt_zero]
    symm
    obtain ⟨i, j, hij_fst, hij_ne⟩ := Function.not_injective_iff.mp hinj
    have hij_eq : u i = u j :=
      hu.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hij_fst
    let s₁ : Equiv.Perm (Fin (k + 2)) := Equiv.swap (0 : Fin (k + 2)) i
    let j' : Fin (k + 2) := s₁ j
    have hj'_ne : j' ≠ 0 := by
      intro h0
      apply hij_ne
      have h1 : s₁ j' = s₁ 0 := congrArg s₁ h0
      simpa [j', s₁] using h1.symm
    let π : Equiv.Perm (Fin (k + 2)) := s₁ * Equiv.swap (1 : Fin (k + 2)) j'
    have hπ0 : π 0 = i := by
      change s₁ (Equiv.swap (1 : Fin (k + 2)) j' 0) = i
      rw [Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hj'_ne.symm]
      exact Equiv.swap_apply_left (0 : Fin (k + 2)) i
    have hπ1 : π 1 = j := by
      change s₁ (Equiv.swap (1 : Fin (k + 2)) j' 1) = j
      rw [Equiv.swap_apply_left]
      simp [j', s₁]
    let v : Fin (k + 2) → Fin c × ZMod p := u ∘ π
    have hv01 : v 0 = v 1 := by
      dsimp [v]
      rw [hπ0, hπ1, hij_eq]
    have hperm_u : u = v ∘ ⇑π⁻¹ := by
      funext x; simp [v]
    rw [hperm_u]
    change sortChain c p hp k (bdryBasis (v ∘ ⇑π⁻¹)) = 0
    rw [sortChain_bdry_comp_perm]
    suffices hzero : sortChain c p hp k (bdryBasis v) = 0 by
      rw [hzero, smul_zero]
    dsimp [sortChain, bdryBasis]
    rw [linExt_sum]
    simp_rw [linExt_smul, linExt_basis]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hv_comp01 : v ∘ (0 : Fin (k + 2)).succAbove =
        v ∘ (Fin.succ (0 : Fin (k + 1))).succAbove := by
      funext x
      refine Fin.cases ?_ (fun y => ?_) x
      · dsimp [Function.comp]
        change v ((0 : Fin (k + 2)).succAbove 0) = v ((1 : Fin (k + 2)).succAbove 0)
        rw [fin_succAbove_zero_eq_one, fin_succAbove_one_zero]
        exact hv01.symm
      · dsimp [Function.comp]
        change v ((0 : Fin (k + 2)).succAbove y.succ) = v ((1 : Fin (k + 2)).succAbove y.succ)
        rw [fin_succAbove_zero_eq_one, fin_succAbove_one_succ]
    have hrest : ∀ m : Fin k,
        sortBasis c p hp k (v ∘ (m.succ.succ : Fin (k + 2)).succAbove) = 0 := by
      intro m
      have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) m.isLt
      let one' : Fin (k + 1) := ⟨1, by omega⟩
      dsimp [sortBasis]
      rw [if_neg]
      intro hinjm
      have h01 : (0 : Fin (k + 1)) = one' := by
        apply hinjm
        dsimp [Function.comp]
        have h0 : m.succ.succ.succAbove (0 : Fin (k + 1)) = 0 := by
          ext; simp [Fin.succAbove]
        have h1 : m.succ.succ.succAbove one' = 1 := by
          have h1lt : one'.castSucc < m.succ.succ := by
            change (1 : ℕ) < m.val + 2
            omega
          rw [Fin.succAbove_of_castSucc_lt _ _ h1lt]
          ext
          change (1 : ℕ) = (1 : Fin (k + 2)).val
          simp [Nat.mod_eq_of_lt (by omega : 1 < k + 2)]
        rw [h0, h1, hv01]
      have h01_ne : (0 : Fin (k + 1)) ≠ one' := by
        intro h
        have := congrArg Fin.val h
        dsimp [one'] at this
        omega
      exact h01_ne h01
    have hsum_rest : ∑ m : Fin k,
        ((-1 : ZMod p) ^ ((m.succ.succ : Fin (k + 2)) : ℕ)) •
          sortBasis c p hp k (v ∘ (m.succ.succ : Fin (k + 2)).succAbove) = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [hrest m, smul_zero]
    rw [hv_comp01, hsum_rest, add_zero]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, pow_zero, pow_one, one_smul,
      neg_one_smul, add_neg_cancel]

lemma sortChain_zero (c p : ℕ) (hp : 2 ≤ p) [NeZero p]
    (ch : SimpChain (baseComplex c p hp) 0) :
    sortChain c p hp 0 ch = ch := by
  dsimp [sortChain]
  have h0 : ∀ u : Fin 1 → Fin c × ZMod p, sortBasis c p hp 0 u = simpBasis u := by
    intro u
    have hinj : Function.Injective (Prod.fst ∘ u) := fun x y _ => by
      rw [Fin.eq_zero x, Fin.eq_zero y]
    have hmono : Monotone (Prod.fst ∘ u) := fun x y _ => by
      rw [Fin.eq_zero x, Fin.eq_zero y]
    dsimp [sortBasis]
    rw [if_pos hinj, Tuple.sort_eq_refl_iff_monotone.mpr hmono, Equiv.Perm.sign_refl]
    simp only [Units.val_one, Int.cast_one, one_smul]
    rfl
  rw [show sortBasis c p hp 0 = simpBasis (K := baseComplex c p hp) from funext h0]
  exact linExt_simpBasis ch

private lemma sortBasis_push_step_iterate (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k n : ℕ)
    (u : Fin (k + 1) → Fin c × ZMod p) :
    sortBasis c p hp k ((baseComplex c p hp).step^[n] ∘ u) =
      pushChain (K := baseComplex c p hp) (L := baseComplex c p hp)
        ((baseComplex c p hp).step^[n]) k (sortBasis c p hp k u) := by
  have hfst : Prod.fst ∘ ((baseComplex c p hp).step^[n] ∘ u) = Prod.fst ∘ u := by
    funext i
    change (((baseStep c p)^[n]) (u i)).1 = (u i).1
    rw [baseStep_iterate]
  dsimp [sortBasis]
  rw [hfst]
  by_cases hinj : Function.Injective (Prod.fst ∘ u)
  · rw [if_pos hinj, if_pos hinj, pushChain_smul, pushChain_basis]
    rfl
  · rw [if_neg hinj, if_neg hinj, pushChain_zero]

lemma sortChain_DChain (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (d k : ℕ)
    (ch : SimpChain (baseComplex c p hp) k) :
    sortChain c p hp k (DChain (baseComplex c p hp) d k ch) =
      DChain (baseComplex c p hp) d k (sortChain c p hp k ch) := by
  have hstep_it : ∀ n (x : SimpChain (baseComplex c p hp) k),
      sortChain c p hp k (pushChain (K := baseComplex c p hp) (L := baseComplex c p hp)
        ((baseComplex c p hp).step^[n]) k x) =
      pushChain (K := baseComplex c p hp) (L := baseComplex c p hp)
        ((baseComplex c p hp).step^[n]) k (sortChain c p hp k x) := by
    intro n x
    dsimp [sortChain, pushChain]
    rw [linExt_comp, linExt_comp]
    refine congrArg (fun F => linExt F x) ?_
    funext u
    rw [linExt_basis]
    exact sortBasis_push_step_iterate c p hp k n u
  dsimp [DChain]
  split_ifs
  · dsimp [diffChain, stepChain]
    have h1 : (baseComplex c p hp).step = ((baseComplex c p hp).step^[1]) :=
      (Function.iterate_one _).symm
    have hsub : sortChain c p hp k (pushChain (K := baseComplex c p hp) (L := baseComplex c p hp)
        (baseComplex c p hp).step k ch - ch) =
        sortChain c p hp k (pushChain (K := baseComplex c p hp) (L := baseComplex c p hp)
          (baseComplex c p hp).step k ch) - sortChain c p hp k ch :=
      linExt_sub _ _ _
    rw [hsub]
    congr 1
    rw [h1]
    exact hstep_it 1 ch
  · dsimp [normChain]
    dsimp [sortChain]
    rw [linExt_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact hstep_it j.val ch

lemma sortChain_top_eq_zero (c p : ℕ) (hp : 2 ≤ p) [NeZero p]
    (ch : SimpChain (baseComplex c p hp) c) :
    sortChain c p hp c ch = 0 := by
  dsimp [sortChain]
  have h0 : ∀ u : Fin (c + 1) → Fin c × ZMod p, sortBasis c p hp c u = 0 := by
    intro u
    dsimp [sortBasis]
    rw [if_neg]
    intro hinj
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard
  dsimp [linExt]
  exact Finset.sum_eq_zero fun u _ => by rw [h0 u, smul_zero]

/-! ### Periodic ZMod p Resolution and Equivariant Chain Map -/

abbrev PChain (p : ℕ) : Type := ZMod p → ZMod p

def pBasis {p : ℕ} (g : ZMod p) : PChain p := fun h => if h = g then 1 else 0

def pShift {p : ℕ} (a : ZMod p) (x : PChain p) : PChain p := fun h => x (h - a)

def pStep {p : ℕ} (x : PChain p) : PChain p := pShift 1 x

def pDiff {p : ℕ} (x : PChain p) : PChain p := pStep x - x

def pNorm {p : ℕ} [NeZero p] (x : PChain p) : PChain p := ∑ t : ZMod p, pShift t x

def pAug {p : ℕ} [NeZero p] (x : PChain p) : ZMod p := ∑ g : ZMod p, x g

def pD {p : ℕ} [NeZero p] (k : ℕ) : PChain p → PChain p :=
  if k % 2 = 0 then pDiff else pNorm

def pHomEven {p : ℕ} [NeZero p] (x : PChain p) : PChain p :=
  ∑ g : ZMod p, x g • (∑ a ∈ Finset.range g.val, pBasis (a : ZMod p))

def pHomOdd {p : ℕ} (x : PChain p) : PChain p := x 0 • pBasis 0

def pHom {p : ℕ} [NeZero p] (k : ℕ) : PChain p → PChain p :=
  if k % 2 = 0 then pHomEven else pHomOdd

lemma pShift_pBasis {p : ℕ} (a g : ZMod p) :
    pShift a (pBasis g) = pBasis (g + a) := by
  ext h
  dsimp [pShift, pBasis]
  have heq : h - a = g ↔ h = g + a := sub_eq_iff_eq_add
  simp only [heq]

lemma pShift_zero {p : ℕ} (a : ZMod p) : pShift a (0 : PChain p) = 0 := rfl

lemma pShift_add {p : ℕ} (a : ZMod p) (x y : PChain p) :
    pShift a (x + y) = pShift a x + pShift a y := rfl

lemma pShift_sub {p : ℕ} (a : ZMod p) (x y : PChain p) :
    pShift a (x - y) = pShift a x - pShift a y := rfl

lemma pShift_smul {p : ℕ} (a c : ZMod p) (x : PChain p) :
    pShift a (c • x) = c • pShift a x := rfl

lemma pShift_sum {p : ℕ} (a : ZMod p) {ι : Type*} (s : Finset ι) (g : ι → PChain p) :
    pShift a (∑ i ∈ s, g i) = ∑ i ∈ s, pShift a (g i) := by
  ext h
  simp [pShift]

lemma pShift_pShift {p : ℕ} (a b : ZMod p) (x : PChain p) :
    pShift a (pShift b x) = pShift (b + a) x := by
  ext h
  simp [pShift, sub_sub, add_comm]

lemma pNorm_apply {p : ℕ} [NeZero p] (x : PChain p) (h : ZMod p) :
    pNorm x h = pAug x := by
  dsimp [pNorm, pAug]
  rw [Finset.sum_apply]
  exact Fintype.sum_equiv (Equiv.subLeft h) _ _ (fun _ => rfl)

lemma pD_pShift {p : ℕ} [NeZero p] (k : ℕ) (a : ZMod p) (x : PChain p) :
    pD k (pShift a x) = pShift a (pD k x) := by
  dsimp [pD]
  split_ifs
  · dsimp [pDiff, pStep]
    rw [pShift_sub, pShift_pShift, pShift_pShift, add_comm a 1]
  · ext h
    rw [pNorm_apply, pShift, pNorm_apply]
    dsimp [pAug]
    exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)

lemma pDiff_add {p : ℕ} (x y : PChain p) : pDiff (x + y) = pDiff x + pDiff y := by
  ext h; simp [pDiff, pStep, pShift]; ring

lemma pDiff_sub {p : ℕ} (x y : PChain p) : pDiff (x - y) = pDiff x - pDiff y := by
  ext h; simp [pDiff, pStep, pShift]; ring

lemma pDiff_smul {p : ℕ} (a : ZMod p) (x : PChain p) : pDiff (a • x) = a • pDiff x := by
  ext h; simp [pDiff, pStep, pShift]; ring

lemma pDiff_sum {p : ℕ} {ι : Type*} (s : Finset ι) (g : ι → PChain p) :
    pDiff (∑ i ∈ s, g i) = ∑ i ∈ s, pDiff (g i) := by
  ext h; simp [pDiff, pStep, pShift, Finset.sum_sub_distrib]

lemma pDiff_pBasis {p : ℕ} (g : ZMod p) :
    pDiff (pBasis g) = pBasis (g + 1) - pBasis g := by
  dsimp [pDiff, pStep]
  rw [pShift_pBasis]

lemma pDiff_range {p : ℕ} (n : ℕ) :
    pDiff (∑ a ∈ Finset.range n, pBasis (a : ZMod p)) = pBasis (n : ZMod p) - pBasis 0 := by
  induction n with
  | zero => simp [pDiff, pStep, pShift_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, pDiff_add, ih, pDiff_pBasis, Nat.cast_succ]
    abel

lemma pDiff_pHomEven {p : ℕ} [NeZero p] (x : PChain p) :
    pDiff (pHomEven x) = x - pAug x • pBasis 0 := by
  dsimp [pHomEven]
  rw [pDiff_sum]
  simp_rw [pDiff_smul, pDiff_range, ZMod.natCast_zmod_val, smul_sub, Finset.sum_sub_distrib]
  congr 1
  · ext h
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, pBasis, mul_ite, mul_one, mul_zero]
    simp
  · rw [← Finset.sum_smul]
    rfl

lemma eq_const_of_pDiff_eq_zero {p : ℕ} [NeZero p] (x : PChain p) (hx : pDiff x = 0) :
    ∀ g : ZMod p, x g = x 0 := by
  have hnat : ∀ n : ℕ, x (n : ZMod p) = x 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hdiff := congrFun hx ((n : ZMod p) + 1)
      dsimp [pDiff, pStep, pShift] at hdiff
      simp only [add_sub_cancel_right] at hdiff
      have heq : x ((n : ZMod p) + 1) = x (n : ZMod p) := by linear_combination -hdiff
      rw [Nat.cast_succ, heq, ih]
  intro g
  rw [← ZMod.natCast_zmod_val g]
  exact hnat g.val

lemma pD_pHom_zero {p : ℕ} [NeZero p] (x : PChain p) (hx : pAug x = 0) :
    pD 0 (pHom 0 x) = x := by
  dsimp [pD, pHom]
  rw [pDiff_pHomEven, hx, zero_smul, sub_zero]

lemma pD_pHom_succ {p : ℕ} [NeZero p] (k : ℕ) (x : PChain p) (hx : pD k x = 0) :
    pD (k + 1) (pHom (k + 1) x) = x := by
  dsimp [pD, pHom] at hx ⊢
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 ≠ 0 := by omega
    rw [if_pos hk] at hx
    rw [if_neg hk1, if_neg hk1]
    ext h
    rw [pNorm_apply]
    simp [pHomOdd, pAug, pBasis]
    exact (eq_const_of_pDiff_eq_zero x hx h).symm
  · have hk1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg hk] at hx
    rw [if_pos hk1, if_pos hk1, pDiff_pHomEven]
    have haug : pAug x = 0 := by
      have h0 := congrFun hx 0
      simpa [pNorm_apply] using h0
    rw [haug, zero_smul, sub_zero]

lemma pAug_eq_of_pD_eq {p : ℕ} [NeZero p] (k : ℕ) (y x : PChain p) (h : pD k y = pD k x) :
    pAug y = pAug x := by
  dsimp [pD] at h
  by_cases hk : k % 2 = 0
  · rw [if_pos hk] at h
    have hdiff : pDiff (y - x) = 0 := by rw [pDiff_sub, h, sub_self]
    have hconst := eq_const_of_pDiff_eq_zero (y - x) hdiff
    have hsum : pAug (y - x) = 0 := by
      dsimp [pAug]
      have hterm : ∀ g : ZMod p, y g - x g = y 0 - x 0 := hconst
      rw [Finset.sum_congr rfl fun g _ => hterm g, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hsub : pAug (y - x) = pAug y - pAug x := by
      dsimp [pAug]; simp [Finset.sum_sub_distrib]
    rw [hsub] at hsum
    exact sub_eq_zero.mp hsum
  · rw [if_neg hk] at h
    have h0 := congrFun h 0
    simpa [pNorm_apply] using h0

def shiftTuple {c p k : ℕ} (g : ZMod p) (u : Fin (k + 1) → Fin c × ZMod p) :
    Fin (k + 1) → Fin c × ZMod p :=
  fun i => ((u i).1, (u i).2 + g)

def normTuple {c p k : ℕ} (u : Fin (k + 1) → Fin c × ZMod p) :
    Fin (k + 1) → Fin c × ZMod p :=
  shiftTuple (-(u 0).2) u

lemma shiftTuple_add {c p k : ℕ} (g₁ g₂ : ZMod p) (u : Fin (k + 1) → Fin c × ZMod p) :
    shiftTuple g₁ (shiftTuple g₂ u) = shiftTuple (g₂ + g₁) u := by
  ext i
  · rfl
  · simp [shiftTuple, add_assoc]

lemma normTuple_shiftTuple {c p k : ℕ} (g : ZMod p) (u : Fin (k + 1) → Fin c × ZMod p) :
    normTuple (shiftTuple g u) = normTuple u := by
  ext i
  · rfl
  · simp [normTuple, shiftTuple]

lemma shiftTuple_normTuple {c p k : ℕ} (u : Fin (k + 1) → Fin c × ZMod p) :
    shiftTuple (u 0).2 (normTuple u) = u := by
  ext i
  · rfl
  · simp [normTuple, shiftTuple]

def toPeriodicBasis (c p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    (k : ℕ) → (Fin (k + 1) → Fin c × ZMod p) → PChain p
  | 0, u => pBasis (u 0).2
  | k + 1, u =>
    pShift (u 0).2 (pHom k (linExt (toPeriodicBasis c p hp k)
      (bdryBasis (K := baseComplex c p hp) (normTuple u))))

def toPeriodic (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ) :
    SimpChain (baseComplex c p hp) k → PChain p :=
  linExt (toPeriodicBasis c p hp k)

lemma pAug_toPeriodic_zero (c p : ℕ) (hp : 2 ≤ p) [NeZero p]
    (ch : SimpChain (baseComplex c p hp) 0) :
    pAug (toPeriodic c p hp 0 ch) = chainAug (baseComplex c p hp) ch := by
  rw [chainAug_eq_linExt]
  dsimp [toPeriodic, linExt, pAug]
  simp_rw [Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, toPeriodicBasis, pBasis,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma toPeriodicBasis_shiftTuple (c p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    ∀ k (g : ZMod p) (u : Fin (k + 1) → Fin c × ZMod p),
      toPeriodicBasis c p hp k (shiftTuple g u) = pShift g (toPeriodicBasis c p hp k u)
  | 0, g, u => by
    dsimp [toPeriodicBasis, shiftTuple]
    rw [pShift_pBasis]
  | k + 1, g, u => by
    dsimp [toPeriodicBasis]
    rw [normTuple_shiftTuple, pShift_pShift]
    rfl

lemma toPeriodic_push_shift (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ) (g : ZMod p)
    (ch : SimpChain (baseComplex c p hp) k) :
    toPeriodic c p hp k (pushChain (K := baseComplex c p hp) (L := baseComplex c p hp)
      (fun v => (v.1, v.2 + g)) k ch) = pShift g (toPeriodic c p hp k ch) := by
  dsimp [toPeriodic, pushChain]
  rw [linExt_comp]
  dsimp [linExt]
  rw [pShift_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hb : linExt (K := baseComplex c p hp) (toPeriodicBasis c p hp k)
      (simpBasis (K := baseComplex c p hp) ((fun v => (v.1, v.2 + g)) ∘ u)) =
      toPeriodicBasis c p hp k ((fun v => (v.1, v.2 + g)) ∘ u) :=
    linExt_basis (K := baseComplex c p hp) (toPeriodicBasis c p hp k) _
  dsimp [linExt] at hb
  rw [hb, pShift_smul]
  congr 1
  exact toPeriodicBasis_shiftTuple c p hp k g u

lemma toPeriodic_push_iterate (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ) (j : ZMod p)
    (ch : SimpChain (baseComplex c p hp) k) :
    toPeriodic c p hp k (pushChain (K := baseComplex c p hp) (L := baseComplex c p hp)
      ((baseComplex c p hp).step^[j.val]) k ch) =
      pShift j (toPeriodic c p hp k ch) := by
  have hf : ((baseComplex c p hp).step^[j.val]) = fun v => (v.1, v.2 + j) := by
    funext v
    apply Prod.ext
    · change (((baseStep c p)^[j.val]) v).1 = v.1
      rw [baseStep_iterate]
    · change (((baseStep c p)^[j.val]) v).2 = v.2 + j
      rw [baseStep_iterate, ZMod.natCast_zmod_val]
  rw [hf]
  exact toPeriodic_push_shift c p hp k j ch

lemma toPeriodic_DChain (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (d k : ℕ)
    (ch : SimpChain (baseComplex c p hp) k) :
    toPeriodic c p hp k (DChain (baseComplex c p hp) d k ch) =
      pD d (toPeriodic c p hp k ch) := by
  have hval1 : (1 : ZMod p).val = 1 := by
    have : Fact (1 < p) := ⟨by omega⟩
    exact ZMod.val_one p
  dsimp [DChain, pD]
  split_ifs
  · dsimp [diffChain, stepChain, pDiff, pStep, toPeriodic]
    rw [linExt_sub]
    have hstep : (baseComplex c p hp).step = ((baseComplex c p hp).step^[(1 : ZMod p).val]) := by
      rw [hval1, Function.iterate_one]
    rw [hstep]
    change toPeriodic c p hp k _ - toPeriodic c p hp k ch = _
    rw [toPeriodic_push_iterate]
    rfl
  · dsimp [normChain, pNorm, toPeriodic]
    rw [linExt_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact toPeriodic_push_iterate c p hp k j ch

lemma pD_sum {p : ℕ} [NeZero p] (k : ℕ) {ι : Type*} (s : Finset ι) (g : ι → PChain p) :
    pD k (∑ i ∈ s, g i) = ∑ i ∈ s, pD k (g i) := by
  dsimp [pD]
  split_ifs
  · exact pDiff_sum s g
  · dsimp [pNorm]
    simp_rw [pShift_sum]
    exact Finset.sum_comm

lemma pD_smul {p : ℕ} [NeZero p] (k : ℕ) (a : ZMod p) (x : PChain p) :
    pD k (a • x) = a • pD k x := by
  dsimp [pD]
  split_ifs
  · exact pDiff_smul a x
  · dsimp [pNorm]
    simp_rw [pShift_smul, ← Finset.smul_sum]

private lemma bdryBasis_shiftTuple (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ) (g : ZMod p)
    (w : Fin (k + 2) → Fin c × ZMod p) :
    pushChain (K := baseComplex c p hp) (L := baseComplex c p hp)
      (fun v => (v.1, v.2 + g)) k (bdryBasis (K := baseComplex c p hp) w) =
      bdryBasis (K := baseComplex c p hp) (shiftTuple g w) := by
  dsimp [pushChain, bdryBasis]
  rw [linExt_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [linExt_smul, linExt_basis]
  rfl

private lemma pD_toPeriodic_lin (c p : ℕ) (hp : 2 ≤ p) [NeZero p] (k : ℕ)
    (hbasis : ∀ u : Fin (k + 2) → (baseComplex c p hp).V,
      pD k (toPeriodicBasis c p hp (k + 1) u) =
        toPeriodic c p hp k (bdryBasis (K := baseComplex c p hp) u))
    (ch : SimpChain (baseComplex c p hp) (k + 1)) :
    pD k (toPeriodic c p hp (k + 1) ch) =
      toPeriodic c p hp k (chainBdry (baseComplex c p hp) k ch) := by
  dsimp [toPeriodic, chainBdry]
  rw [linExt_comp]
  dsimp [linExt]
  rw [pD_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pD_smul, hbasis u]
  rfl

lemma pD_toPeriodic (c p : ℕ) (hp : 2 ≤ p) [NeZero p] :
    ∀ k (ch : SimpChain (baseComplex c p hp) (k + 1)),
      pD k (toPeriodic c p hp (k + 1) ch) =
        toPeriodic c p hp k (chainBdry (baseComplex c p hp) k ch) := by
  intro k
  induction k with
  | zero =>
    refine pD_toPeriodic_lin c p hp 0 fun u => ?_
    change pD 0 (pShift (u 0).2 (pHom 0 (toPeriodic c p hp 0
      (bdryBasis (K := baseComplex c p hp) (normTuple u))))) = _
    rw [pD_pShift]
    have haug : pAug (toPeriodic c p hp 0 (bdryBasis (K := baseComplex c p hp) (normTuple u))) = 0 := by
      rw [pAug_toPeriodic_zero, ← chainBdry_basis (baseComplex c p hp) 0 (normTuple u), chainAug_bdry]
    rw [pD_pHom_zero _ haug, ← toPeriodic_push_shift, bdryBasis_shiftTuple, shiftTuple_normTuple]
  | succ k ih =>
    refine pD_toPeriodic_lin c p hp (k + 1) fun u => ?_
    change pD (k + 1) (pShift (u 0).2 (pHom (k + 1) (toPeriodic c p hp (k + 1)
      (bdryBasis (K := baseComplex c p hp) (normTuple u))))) = _
    rw [pD_pShift]
    have hcycle : pD k (toPeriodic c p hp (k + 1)
        (bdryBasis (K := baseComplex c p hp) (normTuple u))) = 0 := by
      rw [ih, ← chainBdry_basis (baseComplex c p hp) (k + 1) (normTuple u), chainBdry_bdry]
      exact linExt_zero _
    rw [pD_pHom_succ k _ hcycle, ← toPeriodic_push_shift, bdryBasis_shiftTuple, shiftTuple_normTuple]

lemma no_equivariant_chain_on_baseComplex (c p : ℕ) (hp : 2 ≤ p) [NeZero p]
    (w : (k : ℕ) → k ≤ c → SimpChain (baseComplex c p hp) k)
    (hw_valid : ∀ k (hk : k ≤ c), ValidChain (baseComplex c p hp) k (w k hk))
    (hw_aug : chainAug (baseComplex c p hp) (w 0 (Nat.zero_le c)) = 1)
    (hw_bdry : ∀ k (hk : k + 1 ≤ c),
      chainBdry (baseComplex c p hp) k (w (k + 1) hk) =
        DChain (baseComplex c p hp) k k (w k (Nat.le_of_succ_le hk))) :
    False := by
  let y : (k : ℕ) → k ≤ c → SimpChain (baseComplex c p hp) k := fun k hk =>
    sortChain c p hp k (w k hk)
  let x : (k : ℕ) → k ≤ c → PChain p := fun k hk =>
    toPeriodic c p hp k (y k hk)
  have haug : ∀ k (hk : k ≤ c), pAug (x k hk) = 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      dsimp [x, y]
      rw [pAug_toPeriodic_zero, sortChain_zero]
      exact hw_aug
    | succ k ih =>
      intro hk
      have hk0 : k ≤ c := Nat.le_of_succ_le hk
      have hbd : pD k (x (k + 1) hk) = pD k (x k hk0) := by
        dsimp [x, y]
        rw [pD_toPeriodic, chainBdry_sortChain c p hp k _ (hw_valid (k + 1) hk),
          hw_bdry k hk, sortChain_DChain, toPeriodic_DChain]
      rw [pAug_eq_of_pD_eq k (x (k + 1) hk) (x k hk0) hbd]
      exact ih hk0
  have h1 : pAug (x c le_rfl) = 1 := haug c le_rfl
  have h0 : pAug (x c le_rfl) = 0 := by
    dsimp [x, y]
    rw [sortChain_top_eq_zero]
    dsimp [toPeriodic]
    rw [linExt_zero]
    simp [pAug]
  have h10 : (1 : ZMod p) = 0 := h1.symm.trans h0
  have : Fact (1 < p) := ⟨by omega⟩
  exact one_ne_zero h10

private lemma no_equivariant_map_of_chains (c p : ℕ) (hp : 2 ≤ p) [NeZero p]
    (K : GSimpComplex p)
    (z : (k : ℕ) → k ≤ c → SimpChain K k)
    (hz_valid : ∀ k (hk : k ≤ c), ValidChain K k (z k hk))
    (hz_aug : chainAug K (z 0 (Nat.zero_le c)) = 1)
    (hz_bdry : ∀ k (hk : k + 1 ≤ c),
      chainBdry K k (z (k + 1) hk) = DChain K k k (z k (Nat.le_of_succ_le hk)))
    (f : K.V → (baseComplex c p hp).V)
    (hf_eq : ∀ v, f (K.step v) = (baseComplex c p hp).step (f v))
    (hf_simp : ∀ {σ}, K.IsSimplex σ → (baseComplex c p hp).IsSimplex (σ.image f)) :
    False := by
  refine no_equivariant_chain_on_baseComplex c p hp
    (fun k hk => pushChain (K := K) (L := baseComplex c p hp) f k (z k hk))
    (fun k hk => pushChain_valid f hf_simp k (hz_valid k hk))
    ?_ ?_
  · rw [chainAug_pushChain, hz_aug]
  · intro k hk
    rw [chainBdry_pushChain, hz_bdry k hk, pushChain_DChain _ hf_eq]

private lemma iterSd_chains {p : ℕ} (hp : 2 ≤ p) [NeZero p] (r c : ℕ)
    (M : GSimpComplex p)
    (z : (k : ℕ) → k ≤ c → SimpChain M k)
    (hz_valid : ∀ k (hk : k ≤ c), ValidChain M k (z k hk))
    (hz_aug : chainAug M (z 0 (Nat.zero_le c)) = 1)
    (hz_bdry : ∀ k (hk : k + 1 ≤ c),
      chainBdry M k (z (k + 1) hk) = DChain M k k (z k (Nat.le_of_succ_le hk))) :
    (∀ k (hk : k ≤ c), ValidChain (iterSubdiv hp r M) k (iterSd hp r M k (z k hk))) ∧
    (chainAug (iterSubdiv hp r M) (iterSd hp r M 0 (z 0 (Nat.zero_le c))) = 1) ∧
    (∀ k (hk : k + 1 ≤ c),
      chainBdry (iterSubdiv hp r M) k (iterSd hp r M (k + 1) (z (k + 1) hk)) =
        DChain (iterSubdiv hp r M) k k
          (iterSd hp r M k (z k (Nat.le_of_succ_le hk)))) := by
  refine ⟨fun k hk => iterSd_valid hp r M k (hz_valid k hk), ?_, ?_⟩
  · rw [chainAug_iterSd, hz_aug]
  · intro k hk
    rw [chainBdry_iterSd hp r M k _ (hz_valid (k + 1) hk), hz_bdry k hk, iterSd_DChain]

lemma no_equivariant_simplicial_map_iterSubdiv
    (m p : ℕ) (hp : 2 ≤ p) [NeZero p] (c : ℕ) (hcm : c < m) (r : ℕ) :
    ¬ ∃ f : (iterSubdiv hp r (baseComplex m p hp)).V → Fin c × ZMod p,
      (∀ v, f ((iterSubdiv hp r (baseComplex m p hp)).step v) = ((f v).1, (f v).2 + 1)) ∧
      (∀ {σ}, (iterSubdiv hp r (baseComplex m p hp)).IsSimplex σ →
        ∀ u ∈ σ, ∀ v ∈ σ, (f u).1 = (f v).1 → f u = f v) := by
  rintro ⟨f, hf_eq, hf_simp⟩
  let f' : (iterSubdiv hp r (baseComplex m p hp)).V → (baseComplex c p hp).V := f
  have hf_simp' : ∀ {σ}, (iterSubdiv hp r (baseComplex m p hp)).IsSimplex σ →
      (baseComplex c p hp).IsSimplex (σ.image f') := by
    intro σ hσ
    refine ⟨((iterSubdiv hp r (baseComplex m p hp)).nonempty_of_isSimplex hσ).image f', ?_⟩
    intro a ha b hb hfst
    rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
    exact hf_simp hσ u hu v hv hfst
  obtain ⟨hsd_valid, hsd_aug, hsd_bdry⟩ := iterSd_chains hp r c (baseComplex m p hp)
    (fun k hk => baseZ m p hp k (Nat.lt_of_le_of_lt hk hcm))
    (fun k hk => baseZ_valid m p hp k (Nat.lt_of_le_of_lt hk hcm))
    (chainAug_baseZ m p hp (Nat.lt_of_le_of_lt (Nat.zero_le c) hcm))
    (fun k hk => chainBdry_baseZ m p hp k (Nat.lt_of_le_of_lt hk hcm))
  exact no_equivariant_map_of_chains c p hp (iterSubdiv hp r (baseComplex m p hp))
    (fun k hk => iterSd hp r (baseComplex m p hp) k (baseZ m p hp k (Nat.lt_of_le_of_lt hk hcm)))
    hsd_valid hsd_aug hsd_bdry f' hf_eq hf_simp'

lemma chromaticNumber_ge_of_iterSubdiv (m p : ℕ) (hp : p = 2 ∨ p = 3)
    (hp2 : 2 ≤ p) [NeZero p] (r : ℕ) :
    (m : ℕ∞) ≤ (borsukGraph (iterSubdiv hp2 r (baseComplex m p hp2))).chromaticNumber := by
  set K := iterSubdiv hp2 r (baseComplex m p hp2)
  by_cases htop : (borsukGraph K).chromaticNumber = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp htop
    have hcol : (borsukGraph K).Colorable c :=
      SimpleGraph.chromaticNumber_le_iff_colorable.mp (le_of_eq hc.symm)
    obtain ⟨col⟩ := hcol
    obtain ⟨f, hf_eq, hf_simp⟩ := coloring_gives_equivariant_simplicial_map hp K col
    have hge : m ≤ c := by
      by_contra hlt
      push Not at hlt
      exact no_equivariant_simplicial_map_iterSubdiv m p hp2 c hlt r ⟨f, hf_eq, hf_simp⟩
    rw [← hc]
    exact Nat.cast_le.mpr hge

end SimplicialSubdivisionAndChains

section MainTheorem

lemma qnormSq_sub_lt_quarter_of_dist_lt {a b : ℂ × ℂ} (h : dist a b < 1 / 4) :
    qnormSq (a - b) < 1 / 4 := by
  rw [Prod.dist_eq] at h
  have h1 : ‖a.1 - b.1‖ < 1 / 4 := by
    simpa [Complex.dist_eq] using lt_of_le_of_lt (le_max_left _ _) h
  have h2 : ‖a.2 - b.2‖ < 1 / 4 := by
    simpa [Complex.dist_eq] using lt_of_le_of_lt (le_max_right _ _) h
  have hn1 : Complex.normSq (a.1 - b.1) < 1 / 16 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (a.1 - b.1)]
  have hn2 : Complex.normSq (a.2 - b.2) < 1 / 16 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (a.2 - b.2)]
  rw [qnormSq_apply]
  dsimp
  linarith

lemma borsukGraph_adj_step_mem {p : ℕ} (K : GSimpComplex p) (hp2 : p = 2)
    {u u' : K.V} (h : (∃ σ, K.IsSimplex σ ∧ u ∈ σ ∧ K.step u' ∈ σ) ∨
      (∃ σ, K.IsSimplex σ ∧ u' ∈ σ ∧ K.step u ∈ σ)) :
    ∃ σ, K.IsSimplex σ ∧ u ∈ σ ∧ K.step u' ∈ σ := by
  rcases h with h | ⟨σ, hσ, hu', hu⟩
  · exact h
  · refine ⟨σ.image K.step, K.step_isSimplex hσ, ?_, Finset.mem_image_of_mem _ hu'⟩
    have h2 : K.step (K.step u) = u := by subst hp2; exact K.step_pow_p u
    rw [← h2]
    exact Finset.mem_image_of_mem _ hu

lemma exists_high_chi_product_256 :
    ∀ n : ℕ, ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W)
      (G : SimpleGraph V) (H : SimpleGraph W),
      (n : ℕ∞) ≤ G.chromaticNumber ∧ (n : ℕ∞) ≤ H.chromaticNumber ∧
      (OMA.S_arxiv_1911_12015.tensor G H).Colorable 256 := by
  intro n
  let m := max n 2
  have hm2 : 2 ≤ m := le_max_right n 2
  have hm1 : 1 ≤ m := by omega
  have hm0 : 0 < m := by omega
  have hnm : n ≤ m := le_max_left n 2
  let F : JoinSpace m (ZMod 2) × JoinSpace m (ZMod 3) → ℂ × ℂ := fun p => (Φ m hm0 p).1
  have hFc : Continuous F := continuous_subtype_val.comp (continuous_Φ m hm0)
  have hFuc : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hFc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hFuc (1 / 4) (by norm_num)
  have hratio_nn : 0 ≤ (m - 1 : ℝ) / m :=
    div_nonneg (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm1]) (by positivity)
  have hratio_lt : (m - 1 : ℝ) / m < 1 := by
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [div_lt_one hm_pos]
    linarith
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ_pos hratio_lt
  let K₂ := iterSubdiv (by norm_num : 2 ≤ 2) r (baseComplex m 2 (by norm_num))
  let K₃ := iterSubdiv (by norm_num : 2 ≤ 3) r (baseComplex m 3 (by norm_num))
  let G := borsukGraph K₂
  let H := borsukGraph K₃
  refine ⟨K₂.V, K₃.V, K₂.finV, K₃.finV, G, H, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr hnm).trans
      (chromaticNumber_ge_of_iterSubdiv m 2 (Or.inl rfl) (by norm_num) r)
  · exact (Nat.cast_le.mpr hnm).trans
      (chromaticNumber_ge_of_iterSubdiv m 3 (Or.inr rfl) (by norm_num) r)
  · let e256 : (Fin 4 × Fin 4 × Fin 4 × Fin 4) ≃ Fin 256 :=
      (Fintype.equivFin (Fin 4 × Fin 4 × Fin 4 × Fin 4)).trans
        (Fin.castOrderIso (by simp)).toEquiv
    refine ⟨SimpleGraph.Coloring.mk
      (fun uv => e256 (s3Color (Φ m hm0 (geom m 2 (by norm_num) r uv.1, geom m 3 (by norm_num) r uv.2)))) ?_⟩
    rintro ⟨u, v⟩ ⟨u', v'⟩ hadj heq
    rw [tensor_adj_iff] at hadj
    have hG := (borsukGraph_adj_iff K₂ u u').mp hadj.1
    have hH := (borsukGraph_adj_iff K₃ v v').mp hadj.2
    have hU1 : ∃ σ, K₂.IsSimplex σ ∧ u ∈ σ ∧ K₂.step u' ∈ σ :=
      borsukGraph_adj_step_mem K₂ rfl hG
    have hU2 : ∃ σ, K₂.IsSimplex σ ∧ u' ∈ σ ∧ K₂.step u ∈ σ :=
      borsukGraph_adj_step_mem K₂ rfl hG.symm
    have hborsuk : qnormSq ((Φ m hm0 (geom m 2 (by norm_num) r u, geom m 3 (by norm_num) r v)).1 -
          (αS3 (Φ m hm0 (geom m 2 (by norm_num) r u', geom m 3 (by norm_num) r v'))).1) < 1 / 4 ∨
        qnormSq ((Φ m hm0 (geom m 2 (by norm_num) r u', geom m 3 (by norm_num) r v')).1 -
          (αS3 (Φ m hm0 (geom m 2 (by norm_num) r u, geom m 3 (by norm_num) r v))).1) < 1 / 4 := by
      rcases hH with ⟨τ, hτ, hv, hv'⟩ | ⟨τ, hτ, hv', hv⟩
      · left
        rcases hU1 with ⟨σ, hσ, hu, hu'⟩
        have hd1 : dist (geom m 2 (by norm_num) r u) (geom m 2 (by norm_num) r (K₂.step u')) < δ :=
          (geom_dist_le m 2 hm1 (by norm_num) r σ hσ u hu (K₂.step u') hu').trans_lt hr
        have hd2 : dist (geom m 3 (by norm_num) r v) (geom m 3 (by norm_num) r (K₃.step v')) < δ :=
          (geom_dist_le m 3 hm1 (by norm_num) r τ hτ v hv (K₃.step v') hv').trans_lt hr
        have hd : dist (geom m 2 (by norm_num) r u, geom m 3 (by norm_num) r v)
            (geom m 2 (by norm_num) r (K₂.step u'), geom m 3 (by norm_num) r (K₃.step v')) < δ := by
          rw [Prod.dist_eq]; exact max_lt hd1 hd2
        have hFdist := hδ hd
        dsimp [F] at hFdist
        rw [geom_step m 2 (by norm_num) r u', geom_step m 3 (by norm_num) r v',
          Φ_equivariant] at hFdist
        exact qnormSq_sub_lt_quarter_of_dist_lt hFdist
      · right
        rcases hU2 with ⟨σ, hσ, hu', hu⟩
        have hd1 : dist (geom m 2 (by norm_num) r u') (geom m 2 (by norm_num) r (K₂.step u)) < δ :=
          (geom_dist_le m 2 hm1 (by norm_num) r σ hσ u' hu' (K₂.step u) hu).trans_lt hr
        have hd2 : dist (geom m 3 (by norm_num) r v') (geom m 3 (by norm_num) r (K₃.step v)) < δ :=
          (geom_dist_le m 3 hm1 (by norm_num) r τ hτ v' hv' (K₃.step v) hv).trans_lt hr
        have hd : dist (geom m 2 (by norm_num) r u', geom m 3 (by norm_num) r v')
            (geom m 2 (by norm_num) r (K₂.step u), geom m 3 (by norm_num) r (K₃.step v)) < δ := by
          rw [Prod.dist_eq]; exact max_lt hd1 hd2
        have hFdist := hδ hd
        dsimp [F] at hFdist
        rw [geom_step m 2 (by norm_num) r u, geom_step m 3 (by norm_num) r v,
          Φ_equivariant] at hFdist
        exact qnormSq_sub_lt_quarter_of_dist_lt hFdist
    exact s3Color_ne_of_borsuk_adj hborsuk (e256.injective heq)

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12015.main :=
  reduce_to_ge ⟨256, exists_high_chi_product_256⟩

end MainTheorem






