import OMAStatements.S_mo_324372

/-!
Disproof of MathOverflow #324372 ("Noncommutative Fredholm operators").

Take the unital commutative C*-algebra `A = C([0, 1], ℂ)` and the diagonal operator
`F(a_0, a_1, ...) = (m_t * a_0, a_1, ...)` on `H_A = l^2(A)`, where `m_t(t) = t`.
Then `F` is self-adjoint, bounded (`‖F x‖ ≤ ‖x‖`), and `F - I` is the rank-1 operator
`x ↦ (e_0 • (m_t - 1)) • ⟪e_0, x⟫`, so `F` is invertible modulo compact operators (Fredholm).
However, `coker(F) = H_A / ran(F)` cannot carry any `A`-valued inner product: the class `[e_0]`
is nonzero (since `1 ∉ m_t A` at `t = 0`) while `[e_0] • m_t = [F(e_0)] = 0`, forcing
`⟪[e_0], [e_0]⟫ * m_t = 0` in `C([0, 1], ℂ)`, hence `⟪[e_0], [e_0]⟫ = 0` by continuity at `0`,
contradicting positive definiteness.
-/

namespace OMA.MO324372Disproof

open OMA.S_mo_324372

abbrev I01 : Type := Set.Icc (0 : ℝ) 1
abbrev CA : Type := C(I01, ℂ)

def mt : CA :=
  ⟨fun t => (t.1 : ℂ), by fun_prop⟩

lemma star_mt : star mt = mt := by
  ext t
  simp [mt]

lemma mt_zero : mt ⟨0, by norm_num, by norm_num⟩ = 0 := by
  simp [mt]

noncomputable def e0 (a : CA) : StdHilbertModule CA :=
  ⟨fun n => if n = 0 then a else 0, by
    change Summable (fun n : ℕ => star (if n = 0 then a else 0) * (if n = 0 then a else 0))
    refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
    simp [Finset.mem_singleton.not.mp hn]⟩

lemma stdInner_e0_one (x : StdHilbertModule CA) :
    stdInner (e0 1) x = x.1 0 := by
  unfold stdInner
  rw [tsum_eq_single 0]
  · simp [e0]
  · intro n hn
    simp [e0, hn]

noncomputable def diagFun (x : StdHilbertModule CA) : StdHilbertModule CA :=
  ⟨fun n => if n = 0 then mt * x.1 0 else x.1 n, by
    change Summable (fun n : ℕ =>
      star (if n = 0 then mt * x.1 0 else x.1 n) * (if n = 0 then mt * x.1 0 else x.1 n))
    have hdiff : Summable (fun n : ℕ =>
        (star (if n = 0 then mt * x.1 0 else x.1 n) * (if n = 0 then mt * x.1 0 else x.1 n)) -
          star (x.1 n) * x.1 n) := by
      refine summable_of_ne_finset_zero (s := {0}) (fun n hn => ?_)
      simp [Finset.mem_singleton.not.mp hn]
    have hsum := hdiff.add x.2
    simpa using hsum⟩

lemma stdNorm_diagFun_le (x : StdHilbertModule CA) :
    stdNorm (diagFun x) ≤ 1 * stdNorm x := by
  rw [one_mul]
  unfold stdNorm
  apply Real.sqrt_le_sqrt
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  have heval : ∀ y : StdHilbertModule CA,
      ‖(stdInner y y) t‖ = ∑' n : ℕ, ‖y.1 n t‖ ^ 2 := by
    intro y
    let ev : CA →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ t
    have hsum : stdInner y y t = ∑' n : ℕ, ((‖y.1 n t‖ ^ 2 : ℝ) : ℂ) := by
      change ev (∑' n : ℕ, star (y.1 n) * y.1 n) = _
      rw [ev.map_tsum y.2]
      congr 1
      ext n
      change star (y.1 n t) * y.1 n t = ((‖y.1 n t‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hs : Summable (fun n : ℕ => ‖y.1 n t‖ ^ 2) := by
      have hsC : Summable (fun n : ℕ => ((‖y.1 n t‖ ^ 2 : ℝ) : ℂ)) := by
        simpa [ev, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow] using (ev.summable y.2)
      exact (Complex.summable_ofReal).mp hsC
    rw [hsum, ← Complex.ofReal_tsum, Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)]
  rw [heval (diagFun x)]
  have hterm : ∀ n : ℕ, ‖(diagFun x).1 n t‖ ^ 2 ≤ ‖x.1 n t‖ ^ 2 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · change ‖mt t * x.1 0 t‖ ^ 2 ≤ ‖x.1 0 t‖ ^ 2
      have hmt : ‖mt t‖ ≤ 1 := by
        change ‖(t.1 : ℂ)‖ ≤ 1
        rw [Complex.norm_real, Real.norm_of_nonneg t.2.1]
        exact t.2.2
      have hmul : ‖mt t * x.1 0 t‖ ≤ ‖x.1 0 t‖ := by
        rw [norm_mul]
        simpa [one_mul] using mul_le_mul_of_nonneg_right hmt (norm_nonneg (x.1 0 t))
      exact pow_le_pow_left₀ (norm_nonneg _) hmul 2
    · change ‖(if n = 0 then mt * x.1 0 else x.1 n) t‖ ^ 2 ≤ ‖x.1 n t‖ ^ 2
      simp [hn]
  have hs1 : Summable (fun n : ℕ => ‖(diagFun x).1 n t‖ ^ 2) := by
    have hsC : Summable (fun n : ℕ => ((‖(diagFun x).1 n t‖ ^ 2 : ℝ) : ℂ)) := by
      simpa [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow] using ((ContinuousMap.evalCLM ℂ t).summable (diagFun x).2)
    exact (Complex.summable_ofReal).mp hsC
  have hs2 : Summable (fun n : ℕ => ‖x.1 n t‖ ^ 2) := by
    have hsC : Summable (fun n : ℕ => ((‖x.1 n t‖ ^ 2 : ℝ) : ℂ)) := by
      simpa [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow] using ((ContinuousMap.evalCLM ℂ t).summable x.2)
    exact (Complex.summable_ofReal).mp hsC
  calc ∑' n : ℕ, ‖(diagFun x).1 n t‖ ^ 2
      ≤ ∑' n : ℕ, ‖x.1 n t‖ ^ 2 := hs1.tsum_le_tsum hterm hs2
    _ = ‖(stdInner x x) t‖ := (heval x).symm
    _ ≤ ‖stdInner x x‖ := ContinuousMap.norm_coe_le_norm _ t

noncomputable def F_op : AdjointableOp CA where
  toFun := diagFun
  map_add' x y := Subtype.ext (by
    funext n
    change (if n = 0 then mt * (x.1 0 + y.1 0) else x.1 n + y.1 n) =
      (if n = 0 then mt * x.1 0 else x.1 n) + (if n = 0 then mt * y.1 0 else y.1 n)
    split_ifs <;> simp [mul_add])
  map_smul_complex' c x := Subtype.ext (by
    funext n
    change (if n = 0 then mt * (c • x.1 0) else c • x.1 n) =
      c • (if n = 0 then mt * x.1 0 else x.1 n)
    split_ifs <;> simp [mul_smul_comm])
  map_smul_alg' a x := Subtype.ext (by
    funext n
    change (if n = 0 then mt * (x.1 0 * MulOpposite.unop a) else x.1 n * MulOpposite.unop a) =
      (if n = 0 then mt * x.1 0 else x.1 n) * MulOpposite.unop a
    split_ifs <;> simp [mul_assoc])
  bounded' := ⟨1, stdNorm_diagFun_le⟩
  adjoint' := ⟨diagFun, fun x y => by
    unfold stdInner
    have hseq : (fun n : ℕ => star ((diagFun x).1 n) * y.1 n) =
        fun n : ℕ => star (x.1 n) * (diagFun y).1 n := by
      funext n
      rcases eq_or_ne n 0 with rfl | hn
      · change star (mt * x.1 0) * y.1 0 = star (x.1 0) * (mt * y.1 0)
        rw [star_mul, star_mt, mul_assoc]
      · simp [diagFun, hn]
    rw [hseq]⟩

noncomputable def id_op : AdjointableOp CA where
  toFun x := x
  map_add' _ _ := rfl
  map_smul_complex' _ _ := rfl
  map_smul_alg' _ _ := rfl
  bounded' := ⟨1, fun x => by simp⟩
  adjoint' := ⟨fun x => x, fun _ _ => rfl⟩

lemma F_op_fredholm : IsFredholmOp F_op := by
  refine ⟨id_op, ?_, ?_⟩
  all_goals
    intro ε hε
    refine ⟨1, fun _ => e0 (mt - 1), fun _ => e0 1, fun x => ?_⟩
    have hzero : F_op x - x - ∑ _ : Fin 1, MulOpposite.op (stdInner (e0 1) x) • e0 (mt - 1) = 0 := by
      apply Subtype.ext
      funext n
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, stdInner_e0_one]
      change (if n = 0 then mt * x.1 0 else x.1 n) - x.1 n -
        (if n = 0 then mt - 1 else 0) * x.1 0 = 0
      rcases eq_or_ne n 0 with rfl | hn
      · simp [sub_mul]
      · simp [hn]
    change stdNorm (F_op x - x - ∑ _ : Fin 1, MulOpposite.op (stdInner (e0 1) x) • e0 (mt - 1)) ≤
      ε * stdNorm x
    rw [hzero]
    simp only [stdNorm, stdInner,
      show (fun n : ℕ => star ((0 : StdHilbertModule CA).1 n) * (0 : StdHilbertModule CA).1 n) =
        fun _ => 0 by funext n; simp, tsum_zero, norm_zero, Real.sqrt_zero]
    exact mul_nonneg hε.le (Real.sqrt_nonneg _)

end OMA.MO324372Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324372.main) := by
  intro h
  obtain ⟨_, _, ⟨hstruct⟩⟩ := h OMA.MO324372Disproof.CA OMA.MO324372Disproof.F_op
    OMA.MO324372Disproof.F_op_fredholm
  let q : OMA.S_mo_324372.cokerModule OMA.MO324372Disproof.F_op :=
    Submodule.Quotient.mk (OMA.MO324372Disproof.e0 1)
  have hq_ne : q ≠ 0 := by
    intro hq0
    rw [Submodule.Quotient.mk_eq_zero] at hq0
    obtain ⟨y, hy⟩ := hq0
    have hy0 := congr_arg (fun z : OMA.S_mo_324372.StdHilbertModule OMA.MO324372Disproof.CA =>
      (z.1 0) ⟨0, by norm_num, by norm_num⟩) hy
    change OMA.MO324372Disproof.mt ⟨0, by norm_num, by norm_num⟩ *
      y.1 0 ⟨0, by norm_num, by norm_num⟩ = 1 at hy0
    rw [OMA.MO324372Disproof.mt_zero, zero_mul] at hy0
    exact zero_ne_one hy0
  have hq_mt : MulOpposite.op OMA.MO324372Disproof.mt • q = 0 := by
    change Submodule.Quotient.mk (MulOpposite.op OMA.MO324372Disproof.mt •
      OMA.MO324372Disproof.e0 1) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨OMA.MO324372Disproof.e0 1, Subtype.ext ?_⟩
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · change OMA.MO324372Disproof.mt * 1 = 1 * OMA.MO324372Disproof.mt
      simp
    · change (if n = 0 then _ else (OMA.MO324372Disproof.e0 1).1 n) =
        (OMA.MO324372Disproof.e0 1).1 n * OMA.MO324372Disproof.mt
      simp only [if_neg hn, OMA.MO324372Disproof.e0, zero_mul]
  have hinner_zero : hstruct.inner q 0 = 0 := by
    have hadd := hstruct.inner_add_right q 0 0
    rw [add_zero] at hadd
    exact left_eq_add.mp hadd
  have hmul : hstruct.inner q q * OMA.MO324372Disproof.mt = 0 := by
    rw [← hstruct.inner_smul_right_alg, hq_mt, hinner_zero]
  have hg_pos : ∀ t : OMA.MO324372Disproof.I01, 0 < t.1 → hstruct.inner q q t = 0 := by
    intro t ht
    have hpt := congr_arg (fun f : OMA.MO324372Disproof.CA => f t) hmul
    change hstruct.inner q q t * (t.1 : ℂ) = 0 at hpt
    have htC : (t.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    exact (mul_eq_zero.mp hpt).resolve_right htC
  have hg_zero : hstruct.inner q q = 0 := by
    ext t
    rcases eq_or_lt_of_le t.2.1 with ht0 | htpos
    · have ht_eq : t = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext ht0.symm
      rw [ht_eq]
      let seq : ℕ → OMA.MO324372Disproof.I01 :=
        fun n => ⟨1 / ((n : ℝ) + 1), by positivity, by
          rw [div_le_one (by positivity)]; linarith⟩
      have htend : Filter.Tendsto seq Filter.atTop (nhds ⟨0, by norm_num, by norm_num⟩) := by
        rw [tendsto_subtype_rng]
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat
      have hcont : Filter.Tendsto (fun n => hstruct.inner q q (seq n)) Filter.atTop
          (nhds (hstruct.inner q q ⟨0, by norm_num, by norm_num⟩)) :=
        (hstruct.inner q q).continuous.continuousAt.tendsto.comp htend
      have hconst : (fun n => hstruct.inner q q (seq n)) = fun _ => 0 := by
        ext n
        exact hg_pos (seq n) (by change 0 < 1 / ((n : ℝ) + 1); positivity)
      rw [hconst] at hcont
      exact (tendsto_const_nhds_iff.mp hcont).symm
    · exact hg_pos t htpos
  exact hq_ne (hstruct.inner_self_eq_zero q hg_zero)
