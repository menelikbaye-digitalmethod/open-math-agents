import OMAStatements.S_mo_434049

namespace OMA.S_mo_434049

open scoped lp
open WeakDual


noncomputable section

private lemma disk_bound (a : Disk) : ‖(a : ℂ)‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using a.property

private lemma product_bound (z : Polydisk) (m : Multiset Nat.Primes) :
    ‖(m.map (fun p => (z p : ℂ))).prod‖ ≤ 1 := by
  induction m using Multiset.induction with
  | empty => simp
  | cons p m ih =>
    simpa using mul_le_one₀ (disk_bound (z p)) (norm_nonneg _) ih

private lemma product_continuous (m : Multiset Nat.Primes) :
    Continuous (fun z : Polydisk => (m.map (fun p => (z p : ℂ))).prod) := by
  induction m using Multiset.induction with
  | empty => simpa using (continuous_const : Continuous (fun _ : Polydisk => (1 : ℂ)))
  | cons p m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact ((continuous_subtype_val.comp (continuous_apply p)).mul ih)

private def primeWeight (z : Polydisk) : ℕ+ →* ℂ where
  toFun := monomial z
  map_one' := by
    simp [monomial]
    rfl
  map_mul' a b := by
    change ((a * b).factorMultiset.map _).prod = _
    rw [PNat.factorMultiset_mul]
    exact (congrArg Multiset.prod (Multiset.map_add _ _ _)).trans (Multiset.prod_add _ _)

private lemma monomial_prime (z : Polydisk) (p : Nat.Primes) :
    monomial z p = z p := by
  simp [monomial, PNat.factorMultiset_ofPrime, PrimeMultiset.ofPrime]

private def extendWeight (w : ℕ+ →* ℂ) : ℕ →* ℂ where
  toFun n := if hn : 0 < n then w ⟨n, hn⟩ else 0
  map_one' := by simp
  map_mul' a b := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    simp only [ha, hb, Nat.mul_pos ha hb, dite_true]
    exact w.map_mul ⟨a, ha⟩ ⟨b, hb⟩

private lemma weight_at_pos (w : ℕ+ →* ℂ) (n : ℕ+) : extendWeight w n = w n := by
  change dite _ _ _ = _
  rw [dif_pos n.pos]
  rfl

private def twist (w : ℕ →* ℂ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => f n * w n, by simp⟩

private lemma twist_mul (w : ℕ →* ℂ) (f g : ArithmeticFunction ℂ) :
    twist w (f * g) = twist w f * twist w g := by
  ext n
  change (∑ i ∈ n.divisorsAntidiagonal, f i.1 * g i.2) * w n =
    ∑ i ∈ n.divisorsAntidiagonal, (f i.1 * w i.1) * (g i.2 * w i.2)
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← (Nat.mem_divisorsAntidiagonal.mp hi).1, map_mul]
  ring

private lemma term_twist (w : ℕ →* ℂ) (f : ArithmeticFunction ℂ) (t : ℂ) (n : ℕ) :
    LSeries.term (twist w f) t n = LSeries.term f t n * w n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn]
  change (f n * w n) / (n : ℂ) ^ t = f n / (n : ℂ) ^ t * w n
  ring

private lemma term_bound {s t : ℂ} (ht : s.re ≤ t.re) (w : ℕ →* ℂ)
    (hw : ∀ n, ‖w n‖ ≤ 1) (f : D s) (n : ℕ) :
    ‖LSeries.term (twist w f.val) t n‖ ≤ ‖LSeries.term f.val s n‖ := by
  rw [term_twist, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans
    (LSeries.norm_term_le_of_re_le_re _ ht _)

private lemma twist_summable {s t : ℂ} (ht : s.re ≤ t.re) (w : ℕ →* ℂ)
    (hw : ∀ n, ‖w n‖ ≤ 1) (f : D s) : LSeriesSummable (twist w f.val) t := by
  have hf : LSeriesSummable (f.val : ℕ → ℂ) s := f.property
  exact hf.norm.of_norm_bounded (term_bound ht w hw f)

private lemma norm_formula {s : ℂ} (f : D s) :
    ‖f‖ = ∑' n : ℕ, ‖LSeries.term f.val s n‖ := by
  change ‖coordinates s f‖ = _
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simpa [coordinates] using
    (tsum_pnat_eq_tsum_of_eq_zero (f := fun n => ‖LSeries.term f.val s n‖) (by simp))

/-- Twisting coefficients by a bounded completely multiplicative weight
and evaluating the resulting Dirichlet series gives a character. -/
private def seriesCharacter {s t : ℂ} (ht : s.re ≤ t.re) (w : ℕ →* ℂ)
    (hw : ∀ n, ‖w n‖ ≤ 1) : characterSpace ℂ (D s) := by
  let L : D s →ₗ[ℂ] ℂ :=
    { toFun := fun f => LSeries (twist w f.val) t
      map_add' := by
        intro f g
        convert LSeries_add (twist_summable ht w hw f) (twist_summable ht w hw g) using 2
        funext n
        exact add_mul _ _ _
      map_smul' := by
        intro c f
        change LSeries _ t = c * LSeries _ t
        rw [← LSeries_smul]
        congr 1
        funext n
        exact mul_assoc _ _ _ }
  let F := L.mkContinuous 1 (by
    intro f
    rw [one_mul, norm_formula]
    exact (norm_tsum_le_tsum_norm (twist_summable ht w hw f).norm).trans
      (Summable.tsum_le_tsum (term_bound ht w hw f) (twist_summable ht w hw f).norm
        (show LSeriesSummable (f.val : ℕ → ℂ) s from f.property).norm))
  refine ⟨F, ?_, ?_⟩
  · intro h
    have hz := DFunLike.congr_fun h (1 : D s)
    change (∑' n, LSeries.term (twist w (1 : ArithmeticFunction ℂ)) t n) = 0 at hz
    rw [tsum_eq_single 1] at hz
    · simp [twist] at hz
    · intro n hn
      simp [twist, LSeries.term, hn]
  · intro f g
    change LSeries (twist w (f.val * g.val)) t = _ * _
    rw [twist_mul]
    exact ArithmeticFunction.LSeries_mul' (twist_summable ht w hw f) (twist_summable ht w hw g)

private def fromDisk (s : ℂ) (z : Polydisk) : characterSpace ℂ (D s) :=
  seriesCharacter (s := s) (t := s) le_rfl (extendWeight (primeWeight z)) (by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [extendWeight]
    · simpa [extendWeight, hn, primeWeight, monomial] using
        product_bound z (PNat.factorMultiset ⟨n, hn⟩))

private lemma fromDisk_apply (s : ℂ) (z : Polydisk) (f : D s) :
    fromDisk s z f = ∑' n, coordinates s f n * monomial z n := by
  change (∑' n : ℕ, LSeries.term (twist _ f.val) s n) = _
  rw [← tsum_pnat_eq_tsum_of_eq_zero (f := LSeries.term _ s) (by simp)]
  apply tsum_congr
  intro n
  rw [term_twist, weight_at_pos]
  rfl

/-- The normalized point mass at a positive integer has weighted norm one. -/
private def atom (s : ℂ) (a : ℕ+) : D s := by
  let f : ArithmeticFunction ℂ :=
    ⟨fun k => if k = (a : ℕ) then ((a : ℕ) : ℂ) ^ s else 0, by simp [a.ne_zero.symm]⟩
  refine ⟨f, ?_⟩
  apply summable_of_ne_finset_zero (s := {(a : ℕ)})
  intro n hn
  have h : n ≠ a := by simpa using hn
  simp [LSeries.term, f, h]

private lemma atom_apply (s : ℂ) (a : ℕ+) (n : ℕ) :
    (atom s a).val n = if n = a then ((a : ℕ) : ℂ) ^ s else 0 := rfl

private lemma atom_coords (s : ℂ) (a : ℕ+) :
    coordinates s (atom s a) = lp.single 1 a (1 : ℂ) := by
  apply lp.ext
  funext n
  change LSeries.term _ s (n : ℕ) = _
  by_cases h : n = a
  · subst n
    simp [a.ne_zero, atom_apply]
  · simp [n.ne_zero, atom_apply, PNat.coe_injective.ne h, Pi.single_eq_of_ne h]

private lemma atom_mul (s : ℂ) (a b : ℕ+) : atom s (a*b) = atom s a * atom s b := by
  apply Subtype.ext
  apply ArithmeticFunction.ext
  intro k
  change (atom s (a*b)).val k = ((atom s a).val * (atom s b).val) k
  rw [ArithmeticFunction.mul_apply, atom_apply, PNat.mul_coe]
  have hzero (i : ℕ × ℕ) (h : i ≠ ((a : ℕ), (b : ℕ))) :
      (atom s a).val i.1 * (atom s b).val i.2 = 0 := by
    by_cases ha : i.1 = a
    · have hb : i.2 ≠ b := fun hb => h (Prod.ext ha hb)
      simp [atom_apply, hb]
    · simp [atom_apply, ha]
  by_cases hk : k = (a : ℕ) * (b : ℕ)
  · subst k
    have hab : ((a : ℕ), (b : ℕ)) ∈ ((a : ℕ) * (b : ℕ)).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero a.ne_zero b.ne_zero⟩
    rw [Finset.sum_eq_single_of_mem _ hab (fun i _ hi => hzero i hi)]
    simp [atom_apply, Complex.natCast_mul_natCast_cpow]
  · rw [if_neg hk, Finset.sum_eq_zero]
    intro i hi
    apply hzero
    rintro rfl
    exact hk (Nat.mem_divisorsAntidiagonal.mp hi).1.symm

private def atomHom (s : ℂ) : ℕ+ →* D s where
  toFun := atom s
  map_one' := by
    apply Subtype.ext
    apply ArithmeticFunction.ext
    intro k
    change (atom s 1).val k = (1 : ArithmeticFunction ℂ) k
    simp [atom_apply, ArithmeticFunction.one_apply]
  map_mul' := atom_mul s

private lemma atom_norm (s : ℂ) (a : ℕ+) : ‖atom s a‖ = 1 := by
  change ‖coordinates s (atom s a)‖ = 1
  rw [atom_coords, lp.norm_single (by simp), norm_one]

private lemma atom_expansion {s : ℂ} (f : D s) :
    HasSum (fun n : ℕ+ => coordinates s f n • atom s n) f := by
  have hi : Isometry (coordinates s) :=
    AddMonoidHomClass.isometry_of_norm (coordinates s) (fun _ => rfl)
  apply hi.isEmbedding.tendsto_nhds_iff.mpr
  have hx := lp.hasSum_single (by simp : (1 : ENNReal) ≠ ⊤) (coordinates s f)
  unfold HasSum at hx
  simpa only [Function.comp_def, map_sum, map_smul, atom_coords, ← lp.single_smul, smul_eq_mul, mul_one] using hx

private lemma apply_atom (s : ℂ) (z : Polydisk) (n : ℕ+) :
    fromDisk s z (atom s n) = monomial z n := by
  rw [fromDisk_apply, atom_coords, tsum_eq_single n]
  · simp
  · intro k hk
    rw [lp.single_apply_ne _ _ _ hk, zero_mul]

private lemma fromDisk_injective (s : ℂ) : Function.Injective (fromDisk s) := by
  intro z y h
  funext p
  apply Subtype.ext
  simpa only [apply_atom, monomial_prime] using
    congrArg (fun φ : characterSpace ℂ (D s) => φ (atom s p)) h

private lemma fromDisk_surjective (s : ℂ) : Function.Surjective (fromDisk s) := by
  intro φ
  let w : ℕ+ →* ℂ := (CharacterSpace.toAlgHom φ).toMonoidHom.comp (atomHom s)
  have hw (n : ℕ+) : ‖w n‖ ≤ 1 := by
    by_contra! h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖CharacterSpace.toCLM φ‖ h
    have hb := (CharacterSpace.toCLM φ).le_opNorm (atom s (n ^ k))
    rw [atom_norm, mul_one] at hb
    change ‖w (n ^ k)‖ ≤ _ at hb
    rw [map_pow, norm_pow] at hb
    exact hk.not_ge hb
  let z : Polydisk := fun p => ⟨w p, by simpa only [Metric.mem_closedBall, dist_zero_right] using hw p⟩
  have hmon (n : ℕ+) : monomial z n = w n := by
    have he := w.map_multiset_prod (n.factorMultiset : Multiset ℕ+)
    rw [← PrimeMultiset.prod, PNat.prod_factorMultiset] at he
    rw [he]
    exact (congrArg Multiset.prod (Multiset.map_map w ((↑) : Nat.Primes → ℕ+) n.factorMultiset)).symm
  refine ⟨z, CharacterSpace.ext fun f => ?_⟩
  rw [fromDisk_apply]
  have hsum := (CharacterSpace.toCLM φ).hasSum (atom_expansion f)
  simp_rw [hmon]
  exact (by simpa only [Function.comp_def, map_smul, smul_eq_mul] using hsum.tsum_eq :
    (∑' n, coordinates s f n * (CharacterSpace.toCLM φ) (atom s n)) = (CharacterSpace.toCLM φ) f)

private lemma fromDisk_continuous (s : ℂ) : Continuous (fromDisk s) := by
  apply continuous_induced_rng.mpr
  apply WeakDual.continuous_of_continuous_eval
  intro f
  change Continuous (fun z => fromDisk s z f)
  simp only [fromDisk_apply]
  apply continuous_tsum (u := fun n => ‖coordinates s f n‖)
  · intro n
    exact continuous_const.mul (product_continuous n.factorMultiset)
  · simpa using (coordinates s f).property.summable
  · intro n z
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (product_bound z n.factorMultiset)

private lemma gelfand_injective (s : ℂ) : Function.Injective (gelfandTransform ℂ (D s)) := by
  intro f g h
  have hf : LSeriesSummable (f.val : ℕ → ℂ) s := f.property
  have hg : LSeriesSummable (g.val : ℕ → ℂ) s := g.property
  have he : (fun x : ℝ => LSeries f.val x) =ᶠ[Filter.atTop] fun x : ℝ => LSeries g.val x := by
    filter_upwards [Filter.eventually_ge_atTop s.re] with x hx
    let φ := seriesCharacter (s := s) (t := (x : ℂ)) hx (1 : ℕ →* ℂ) (by simp)
    have heval (a : D s) : φ a = LSeries a.val x := by
      change LSeries (twist (1 : ℕ →* ℂ) a.val) x = _
      apply LSeries_congr
      intro n _
      simp [twist]
    exact (heval f).symm.trans ((DFunLike.congr_fun h φ).trans (heval g))
  apply Subtype.ext
  apply ArithmeticFunction.ext
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact LSeries.eq_of_LSeries_eventually_eq (hf.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _))
      (hg.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)) he hn

private lemma atom_dirichlet (s t : ℂ) (a : ℕ+) :
    LSeries (atom s a).val t = ((a : ℕ) : ℂ) ^ s / ((a : ℕ) : ℂ) ^ t := by
  rw [LSeries, tsum_eq_single (a : ℕ)]
  · simp [a.ne_zero, atom_apply]
  · intro k hk
    simp [LSeries.term, atom_apply, hk]

private lemma extra_character (s : ℂ) :
    ∃ χ : characterSpace ℂ (D s),
      (¬ ∀ f : D s, χ f = f.val 1) ∧
      ∀ t : ℂ, s.re ≤ t.re → ¬ ∀ f : D s, χ f = LSeries (f.val : ℕ → ℂ) t := by
  let z : Polydisk := fun p => ⟨if (p : ℕ) = 2 then 0 else 1, by split <;> simp⟩
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let q : Nat.Primes := ⟨3, Nat.prime_three⟩
  refine ⟨fromDisk s z, ?_, ?_⟩
  · intro h
    have he := h (atom s q)
    rw [apply_atom, monomial_prime, atom_apply] at he
    change (if (3 : ℕ) = 2 then (0 : ℂ) else 1) =
      (if (1 : ℕ) = 3 then (3 : ℂ) ^ s else 0) at he
    norm_num at he
  · intro t _ h
    have he := h (atom s p)
    rw [apply_atom, monomial_prime, atom_dirichlet] at he
    change (if (2 : ℕ) = 2 then (0 : ℂ) else 1) = (2 : ℂ) ^ s / (2 : ℂ) ^ t at he
    simpa [Complex.cpow_ne_zero_iff] using he.symm

end
end OMA.S_mo_434049

open OMA.S_mo_434049 in
theorem OMA.solution : type_of% @OMA.S_mo_434049.main := by
  intro s
  let e := Equiv.ofBijective (fromDisk s) ⟨fromDisk_injective s, fromDisk_surjective s⟩
  exact ⟨⟨Continuous.homeoOfEquivCompactToT2 (f := e) (fromDisk_continuous s),
    fromDisk_apply s⟩, gelfand_injective s, extra_character s⟩
